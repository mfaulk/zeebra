//! Dedicated Montgomery squaring against `mul(a, a)` and against `ark-ff`, over the 4-limb fields
//! (#1365).
//!
//! Every arm runs in one process, interleaved, over the same operands, and every arm is checked
//! against `ark-ff` on random and boundary operands before any timing is taken.
//!
//! Kernels, over cache-resident operands:
//!
//! - `square_chain` — `x = x^2`, a dependent chain: latency.
//! - `square_map`   — `c[i] = a[i]^2`, independent: throughput.
//! - `pow`          — `a^(p - 2)`, Fermat's inverse exponent, so about 254 squarings and 127
//!   multiplications: what squaring is for.
//!
//! Arms: `mul_self` is `a * a` (and, for `pow`, the shipped walk with `a * a` in place of the
//! squaring), `square` is the shipped `FiniteField::square` and `pow_limbs`, and `ark_*` are
//! `ark-ff`'s `square` and `pow`.
//!
//! ```text
//! cargo run --release --example field_square
//! ```
//!
//! Output is one tab-separated line per (field, kernel, arm) with the minimum ns/op over the
//! in-process repetitions. Run it several times in fresh processes and take medians of those
//! minima.

use std::{
    hint::black_box,
    time::{Duration, Instant},
};

use ark_ff::{
    fields::{Fp256, MontBackend, MontConfig},
    BigInt, PrimeField,
};
use rand::{prelude::StdRng, RngCore, SeedableRng};
use zeebra::{
    fields::{Bls12_381FrModulus, Bn254FrModulus, PrimeFieldElement256, PrimeModulus256},
    FiniteField, KnownOrder, Zero,
};

const N: usize = 4096;
const POW_N: usize = 64;
const REPS: usize = 31;

// `MontConfig` expands to a check of ark-ff's own `asm` feature, which this crate does not declare.
#[allow(unexpected_cfgs)]
mod oracle {
    use super::{Fp256, MontBackend, MontConfig};

    #[derive(MontConfig)]
    #[modulus = "21888242871839275222246405745257275088548364400416034343698204186575808495617"]
    #[generator = "5"]
    pub struct ArkBn254FrConfig;
    pub type ArkBn254Fr = Fp256<MontBackend<ArkBn254FrConfig, 4>>;

    #[derive(MontConfig)]
    #[modulus = "52435875175126190479447740508185965837690552500527637822603658699938581184513"]
    #[generator = "7"]
    pub struct ArkBls12_381FrConfig;
    pub type ArkBls12_381Fr = Fp256<MontBackend<ArkBls12_381FrConfig, 4>>;
}
use oracle::{ArkBls12_381Fr, ArkBn254Fr};

/// `pow_limbs`'s upward walk with `a * a` for the squaring: the shipped exponentiation as it was
/// before the squaring hook, kept here as the same-build control.
fn pow_mul_self<F: FiniteField>(base: F, exponent: &[u64]) -> F {
    let highest = exponent.len() * 64 - 1 - exponent.last().unwrap().leading_zeros() as usize;
    let mut result = F::one();
    let mut square = base;
    for index in 0..=highest {
        if (exponent[index / 64] >> (index % 64)) & 1 == 1 {
            result *= square;
        }
        if index < highest {
            square = square * square;
        }
    }
    result
}

/// `p - 2` as little-endian limbs.
fn fermat_exponent(order: &[u64]) -> Vec<u64> {
    let mut e = order.to_vec();
    let (low, borrow) = e[0].overflowing_sub(2);
    e[0] = low;
    assert!(
        !borrow,
        "the low limb of an odd prime above 2 is at least 3"
    );
    e
}

/// Minimum ns per `per_call` operations over `REPS` repetitions, each at least ~0.2 ms long.
fn time_min(per_call: usize, mut f: impl FnMut()) -> f64 {
    let mut inner = 1usize;
    loop {
        let t = Instant::now();
        for _ in 0..inner {
            f();
        }
        if t.elapsed() >= Duration::from_micros(200) {
            break;
        }
        inner *= 2;
    }
    let mut best = f64::INFINITY;
    for _ in 0..REPS {
        let t = Instant::now();
        for _ in 0..inner {
            f();
        }
        best = best.min(t.elapsed().as_nanos() as f64 / (inner * per_call) as f64);
    }
    best
}

fn bench<M: PrimeModulus256, O: PrimeField<BigInt = BigInt<4>>>(name: &str, seed: u64) {
    type Z<M> = PrimeFieldElement256<M>;
    let to_zeebra = |a: O| Z::<M>::from_canonical_limbs(a.into_bigint().0).expect("reduced");

    let mut rng = StdRng::seed_from_u64(seed);
    let mut ark: Vec<O> = (0..N)
        .map(|_| {
            let mut bytes = [0u8; 32];
            rng.fill_bytes(&mut bytes);
            O::from_le_bytes_mod_order(&bytes)
        })
        .collect();
    ark[..3].copy_from_slice(&[O::ZERO, O::ONE, -O::ONE]);
    let zeebra: Vec<Z<M>> = ark.iter().map(|&a| to_zeebra(a)).collect();
    let exponent = fermat_exponent(Z::<M>::order_limbs());

    // Correctness before any timing.
    for (&a, &z) in ark.iter().zip(&zeebra) {
        assert_eq!(to_zeebra(a.square()), z.square(), "square");
        assert_eq!(z.square(), z * z, "square against mul");
    }
    for (&a, &z) in ark.iter().zip(&zeebra).take(POW_N) {
        let expected = to_zeebra(a.pow(&exponent));
        assert_eq!(z.pow_limbs(&exponent), expected, "pow");
        assert_eq!(pow_mul_self(z, &exponent), expected, "pow, mul_self walk");
    }

    let emit = |kernel: &str, arm: &str, ns: f64| println!("{name}\t{kernel}\t{arm}\t{ns:.3}");
    let mut out_z = vec![Z::<M>::zero(); N];
    let mut out_a = vec![O::ZERO; N];

    // Interleaved rounds, so drift in clock or load lands on every arm alike.
    let rounds = 3;
    let mut rows: Vec<(&str, &str, f64)> = Vec::new();
    for _ in 0..rounds {
        let mut round = vec![
            (
                "square_chain",
                "mul_self",
                time_min(N, || {
                    let mut x = black_box(zeebra[3]);
                    for _ in 0..N {
                        x = x * x;
                    }
                    black_box(x);
                }),
            ),
            (
                "square_chain",
                "square",
                time_min(N, || {
                    let mut x = black_box(zeebra[3]);
                    for _ in 0..N {
                        x = x.square();
                    }
                    black_box(x);
                }),
            ),
            (
                "square_chain",
                "ark_square",
                time_min(N, || {
                    let mut x = black_box(ark[3]);
                    for _ in 0..N {
                        x.square_in_place();
                    }
                    black_box(x);
                }),
            ),
            (
                "square_chain",
                "ark_mul_self",
                time_min(N, || {
                    let mut x = black_box(ark[3]);
                    for _ in 0..N {
                        x = x * x;
                    }
                    black_box(x);
                }),
            ),
        ];
        round.push((
            "square_map",
            "mul_self",
            time_min(N, || {
                for (o, &a) in out_z.iter_mut().zip(black_box(&zeebra)) {
                    *o = a * a;
                }
                black_box(&out_z);
            }),
        ));
        round.push((
            "square_map",
            "square",
            time_min(N, || {
                for (o, a) in out_z.iter_mut().zip(black_box(&zeebra)) {
                    *o = a.square();
                }
                black_box(&out_z);
            }),
        ));
        round.push((
            "square_map",
            "ark_square",
            time_min(N, || {
                for (o, a) in out_a.iter_mut().zip(black_box(&ark)) {
                    *o = a.square();
                }
                black_box(&out_a);
            }),
        ));
        round.push((
            "pow",
            "mul_self",
            time_min(POW_N, || {
                for &a in black_box(&zeebra[..POW_N]) {
                    black_box(pow_mul_self(a, &exponent));
                }
            }),
        ));
        round.push((
            "pow",
            "square",
            time_min(POW_N, || {
                for a in black_box(&zeebra[..POW_N]) {
                    black_box(a.pow_limbs(&exponent));
                }
            }),
        ));
        round.push((
            "pow",
            "ark_pow",
            time_min(POW_N, || {
                for a in black_box(&ark[..POW_N]) {
                    black_box(a.pow(&exponent));
                }
            }),
        ));
        for (i, row) in round.into_iter().enumerate() {
            match rows.get_mut(i) {
                Some(best) => best.2 = best.2.min(row.2),
                None => rows.push(row),
            }
        }
    }
    for (kernel, arm, ns) in rows {
        emit(kernel, arm, ns);
    }
}

fn main() {
    println!("field\tkernel\tarm\tns_per_op");
    bench::<Bn254FrModulus, ArkBn254Fr>("bn254_fr", 1365);
    bench::<Bls12_381FrModulus, ArkBls12_381Fr>("bls12_381_fr", 1366);
}
