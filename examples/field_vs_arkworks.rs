//! Zeebra's 4-limb prime fields against `ark-ff` on every overlapping field operation (#1364,
//! stage 1).
//!
//! Two fields, BN254 Fr and BLS12-381 Fr, each declared to `ark-ff` from its modulus through
//! `MontConfig` (as the dev-dependency note in `Cargo.toml` explains). Every operation is checked
//! against the other implementation on random and boundary operands before any timing is taken,
//! so a fast wrong arm cannot be reported.
//!
//! Operations, each over cache-resident operands unless the size says otherwise:
//!
//! - `mul_chain` — `x = x * y[i]`, a dependent chain: latency.
//! - `mul`, `square`, `add`, `sub`, `neg`, `double`, `add_self` — `c[i] = f(a[i], b[i])`, independent:
//!   throughput. `add_self` is Zeebra's `a + a` against the comparand's `double`, which was the
//!   `double` row before Zeebra had a doubling (#1893).
//! - `inverse` — one element at a time, nonzero operands.
//! - `pow` — a fixed exponent with bit 253 set, the same limbs for both arms.
//! - `sqrt` — over squares only, so both arms take the full Tonelli-Shanks path. Zeebra's draws a
//!   quadratic non-residue per call from a seeded `StdRng`; `ark-ff` reads one precomputed.
//! - `batch_inverse/2^k` — Montgomery's trick in place, `k` = 8, 10, …, 20. Each timed call inverts
//!   twice, which restores the input, and the figure is per element inverted. `ark-ff` is built
//!   without its `parallel` feature, so its `batch_inversion` is the serial one.
//!
//! ```text
//! cargo run --profile release-fat --example field_vs_arkworks          # both fields
//! cargo run --release --example field_vs_arkworks -- bn254_fr          # one field
//! cargo run --release --example field_vs_arkworks -- bn254_fr quick    # batch sizes to 2^14
//! ```
//!
//! The `asm` arm (stage 2) is this file built again by `tools/external/ark-asm-driver`, with
//! `ark-ff`'s x86-64 assembly for `mul` and `square`. That assembly needs `bmi2` and `adx` at
//! compile time, so build it with `RUSTFLAGS="-C target-cpu=native"` on an x86-64 host. A binary
//! that has the `asm` feature but compiled the assembly out refuses to run, so an inert arm cannot
//! be reported as the `asm` one.
//!
//! Output is one tab-separated line per (field, op) with each arm's minimum ns/op across the
//! interleaved rounds, the ratio of those minima (`zeebra / ark`, below 1 means Zeebra is faster)
//! and the median of the per-round ratios, which is the figure that survives load drift. Laptop
//! runs are indicative; published figures come from the bench host (`docs/guide/benchmarking.md`).

#[path = "support/timing.rs"]
mod timing;
use timing::upper_median as median;

use std::{
    hint::black_box,
    time::{Duration, Instant},
};

use ark_ff::{
    batch_inversion,
    fields::{Fp256, MontBackend, MontConfig},
    BigInt, PrimeField,
};
use rand::{prelude::StdRng, RngCore, SeedableRng};
use zeebra::{
    fields::{
        batch_invert, Bls12_381FrModulus, Bn254FrModulus, PrimeFieldElement256, PrimeModulus256,
    },
    FiniteField, KnownOrder, Zero,
};

/// Operands per throughput kernel: 2 x 4096 x 32 bytes in, 128 KiB out.
const N: usize = 4096;
const INV_N: usize = 256;
const POW_N: usize = 64;
const SQRT_N: usize = 64;
const ROUNDS: usize = 5;
const MAX_SAMPLES: usize = 31;
const MIN_SAMPLES: usize = 3;
const SAMPLE_BUDGET: Duration = Duration::from_millis(300);

/// Whether this build asked for `ark-ff`'s assembly: only `tools/external/ark-asm-driver` declares
/// the feature, and `#[derive(MontConfig)]` reads it from the crate that builds this file.
#[allow(unexpected_cfgs)]
const ASM_REQUESTED: bool = cfg!(feature = "asm");
/// Whether the assembly was compiled in, which takes the same conditions `ark-ff` gates it on.
#[allow(unexpected_cfgs)]
const ASM_LIVE: bool = cfg!(all(
    feature = "asm",
    target_arch = "x86_64",
    target_feature = "bmi2",
    target_feature = "adx"
));

// `MontConfig` expands to a check of an `asm` feature, which the root crate does not declare.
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

type Z<M> = PrimeFieldElement256<M>;

/// The same operands in both representations: index 0 is zero, 1 is one, 2 is -1, the rest random.
struct Operands<M: PrimeModulus256, O> {
    ark_a: Vec<O>,
    ark_b: Vec<O>,
    zb_a: Vec<Z<M>>,
    zb_b: Vec<Z<M>>,
    /// Squares of random elements, for `sqrt`.
    ark_sq: Vec<O>,
    zb_sq: Vec<Z<M>>,
    /// Little-endian limbs of a 254-bit exponent.
    exponent: [u64; 4],
}

fn to_zeebra<M: PrimeModulus256, O: PrimeField<BigInt = BigInt<4>>>(a: O) -> Z<M> {
    Z::<M>::from_canonical_limbs(a.into_bigint().0).expect("ark-ff output is reduced")
}

fn random<O: PrimeField>(rng: &mut StdRng) -> O {
    let mut bytes = [0u8; 32];
    rng.fill_bytes(&mut bytes);
    O::from_le_bytes_mod_order(&bytes)
}

fn operands<M: PrimeModulus256, O: PrimeField<BigInt = BigInt<4>>>(
    n: usize,
    seed: u64,
) -> Operands<M, O> {
    let mut rng = StdRng::seed_from_u64(seed);
    let mut ark_a: Vec<O> = (0..n).map(|_| random(&mut rng)).collect();
    let ark_b: Vec<O> = (0..n).map(|_| random(&mut rng)).collect();
    ark_a[..3].copy_from_slice(&[O::ZERO, O::ONE, -O::ONE]);
    let ark_sq: Vec<O> = (0..SQRT_N.min(n))
        .map(|_| random::<O>(&mut rng).square())
        .collect();
    let mut exponent = [0u64; 4];
    for limb in &mut exponent {
        *limb = rng.next_u64();
    }
    exponent[3] = (exponent[3] & ((1 << 62) - 1)) | (1 << 61);
    Operands {
        zb_a: ark_a.iter().map(|&a| to_zeebra(a)).collect(),
        zb_b: ark_b.iter().map(|&b| to_zeebra(b)).collect(),
        zb_sq: ark_sq.iter().map(|&a| to_zeebra(a)).collect(),
        ark_a,
        ark_b,
        ark_sq,
        exponent,
    }
}

/// Every operation agrees between the two implementations; panics on the first disagreement.
fn check<M: PrimeModulus256, O: PrimeField<BigInt = BigInt<4>>>(
    n: usize,
    batch_sizes: &[usize],
    seed: u64,
) {
    let ops = operands::<M, O>(n, seed);
    let z = to_zeebra::<M, O>;
    let mut rng = StdRng::seed_from_u64(seed ^ 0x5157);
    assert_eq!(
        ops.exponent[3] >> 61,
        1,
        "the exponent has exactly 254 bits"
    );

    for i in 0..n {
        let (a, b, za, zb) = (ops.ark_a[i], ops.ark_b[i], ops.zb_a[i], ops.zb_b[i]);
        assert_eq!(z(a * b), za * zb, "mul at {i}");
        assert_eq!(z(a.square()), za.square(), "square at {i}");
        assert_eq!(z(a + b), za + zb, "add at {i}");
        assert_eq!(z(a - b), za - zb, "sub at {i}");
        assert_eq!(z(-a), -za, "neg at {i}");
        assert_eq!(z(a.double()), za + za, "double at {i}");
        if !a.is_zero() {
            assert_eq!(
                z(a.inverse().expect("nonzero")),
                za.inverse(),
                "inverse at {i}"
            );
        }
    }
    for i in 0..POW_N.min(n) {
        assert_eq!(
            z(ops.ark_a[i].pow(ops.exponent)),
            ops.zb_a[i].pow_limbs(&ops.exponent),
            "pow at {i}"
        );
    }
    for (i, (&a, &za)) in ops.ark_sq.iter().zip(&ops.zb_sq).enumerate() {
        let root = za.sqrt(&mut rng).expect("a square has a root");
        assert_eq!(root.square(), za, "zeebra sqrt at {i}");
        let ark_root = z(a.sqrt().expect("a square has a root"));
        assert!(
            ark_root == root || ark_root == -root,
            "sqrt roots differ at {i}"
        );
    }
    // Non-squares: both must refuse. -1 is a non-residue for neither field's q = 1 (mod 4), so
    // take the generators, which are non-residues by construction.
    let g = O::GENERATOR;
    assert!(g.sqrt().is_none());
    assert!(z(g).sqrt(&mut rng).is_none());

    let mut rng = StdRng::seed_from_u64(seed ^ 0xba7c);
    for &size in batch_sizes {
        let mut ark: Vec<O> = (0..size).map(|_| random(&mut rng)).collect();
        ark[0] = O::ZERO;
        let mut zb: Vec<Z<M>> = ark.iter().map(|&a| z(a)).collect();
        batch_inversion(&mut ark);
        batch_invert(&mut zb);
        assert!(zb[0].is_zero(), "batch inverse leaves zero alone");
        assert!(
            ark.iter().map(|&a| z(a)).eq(zb.iter().copied()),
            "batch inverse at 2^{}",
            size.trailing_zeros()
        );
    }
}

/// Minimum ns per `per_call` operations: samples of at least 0.2 ms, up to `MAX_SAMPLES` of them
/// or `SAMPLE_BUDGET`, whichever ends first, and never fewer than `MIN_SAMPLES`.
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
    let start = Instant::now();
    let mut best = f64::INFINITY;
    for sample in 0..MAX_SAMPLES {
        if sample >= MIN_SAMPLES && start.elapsed() >= SAMPLE_BUDGET {
            break;
        }
        let t = Instant::now();
        for _ in 0..inner {
            f();
        }
        best = best.min(t.elapsed().as_nanos() as f64 / (inner * per_call) as f64);
    }
    best
}

/// One (op, zeebra ns, ark ns) per row, per round.
type Round = Vec<(String, f64, f64)>;

fn round<M: PrimeModulus256, O: PrimeField<BigInt = BigInt<4>>>(
    ops: &Operands<M, O>,
    batch: &mut [(Vec<Z<M>>, Vec<O>)],
    rng: &mut StdRng,
) -> Round {
    let (za, zb, aa, ab) = (&ops.zb_a, &ops.zb_b, &ops.ark_a, &ops.ark_b);
    let mut out_z = vec![Z::<M>::zero(); N];
    let mut out_a = vec![O::ZERO; N];
    let mut rows = Round::new();

    macro_rules! map {
        ($name:expr, |$x:ident, $y:ident| $zf:expr, $af:expr) => {{
            let zt = time_min(N, || {
                for ((o, &$x), &$y) in out_z.iter_mut().zip(black_box(za)).zip(black_box(zb)) {
                    *o = $zf;
                }
                black_box(&out_z);
            });
            let at = time_min(N, || {
                for ((o, &$x), &$y) in out_a.iter_mut().zip(black_box(aa)).zip(black_box(ab)) {
                    *o = $af;
                }
                black_box(&out_a);
            });
            rows.push(($name.to_string(), zt, at));
        }};
    }

    let zt = time_min(N, || {
        let mut x = black_box(za[3]);
        for &y in black_box(zb) {
            x *= y;
        }
        black_box(x);
    });
    let at = time_min(N, || {
        let mut x = black_box(aa[3]);
        for &y in black_box(ab) {
            x *= y;
        }
        black_box(x);
    });
    rows.push(("mul_chain".into(), zt, at));

    map!("mul", |x, y| x * y, x * y);
    #[allow(unused_variables)]
    {
        map!("square", |x, y| x.square(), x.square());
        map!("neg", |x, y| -x, -x);
        map!("double", |x, y| x.double(), x.double());
        map!("add_self", |x, y| x + x, x.double());
    }
    map!("add", |x, y| x + y, x + y);
    map!("sub", |x, y| x - y, x - y);

    let zt = time_min(INV_N, || {
        for a in black_box(&za[1..=INV_N]) {
            black_box(a.inverse());
        }
    });
    let at = time_min(INV_N, || {
        for a in black_box(&aa[1..=INV_N]) {
            black_box(a.inverse());
        }
    });
    rows.push(("inverse".into(), zt, at));

    let e = ops.exponent;
    let zt = time_min(POW_N, || {
        for a in black_box(&za[..POW_N]) {
            black_box(a.pow_limbs(&e));
        }
    });
    let at = time_min(POW_N, || {
        for a in black_box(&aa[..POW_N]) {
            black_box(a.pow(e));
        }
    });
    rows.push(("pow".into(), zt, at));

    let zt = time_min(SQRT_N, || {
        for a in black_box(&ops.zb_sq) {
            black_box(a.sqrt(rng));
        }
    });
    let at = time_min(SQRT_N, || {
        for a in black_box(&ops.ark_sq) {
            black_box(a.sqrt());
        }
    });
    rows.push(("sqrt".into(), zt, at));

    for (zv, av) in batch.iter_mut() {
        let n = zv.len();
        let zt = time_min(2 * n, || {
            batch_invert(black_box(&mut zv[..]));
            batch_invert(black_box(&mut zv[..]));
        });
        let at = time_min(2 * n, || {
            batch_inversion(black_box(&mut av[..]));
            batch_inversion(black_box(&mut av[..]));
        });
        rows.push((format!("batch_inverse/2^{}", n.trailing_zeros()), zt, at));
    }
    rows
}

fn bench<M: PrimeModulus256, O: PrimeField<BigInt = BigInt<4>>>(
    name: &str,
    max_log: u32,
    seed: u64,
) {
    let batch_sizes: Vec<usize> = (8..=max_log).step_by(2).map(|k| 1 << k).collect();
    check::<M, O>(N, &batch_sizes, seed);

    let ops = operands::<M, O>(N, seed);
    let mut rng = StdRng::seed_from_u64(seed ^ 0xba7c);
    let mut batch: Vec<(Vec<Z<M>>, Vec<O>)> = batch_sizes
        .iter()
        .map(|&size| {
            let ark: Vec<O> = (0..size).map(|_| random(&mut rng)).collect();
            (ark.iter().map(|&a| to_zeebra(a)).collect(), ark)
        })
        .collect();

    // Interleaved rounds, so drift in clock or load lands on both arms of a row alike.
    let mut sqrt_rng = StdRng::seed_from_u64(seed ^ 0x5157);
    let rounds: Vec<Round> = (0..ROUNDS)
        .map(|_| round(&ops, &mut batch, &mut sqrt_rng))
        .collect();
    for (i, (op, _, _)) in rounds[0].iter().enumerate() {
        let zmin = rounds.iter().map(|r| r[i].1).fold(f64::INFINITY, f64::min);
        let amin = rounds.iter().map(|r| r[i].2).fold(f64::INFINITY, f64::min);
        let ratio = median(rounds.iter().map(|r| r[i].1 / r[i].2).collect::<Vec<f64>>());
        println!(
            "{name}\t{op}\t{zmin:.3}\t{amin:.3}\t{:.3}\t{ratio:.3}",
            zmin / amin
        );
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let quick = args.iter().any(|a| a == "quick");
    let only = args.iter().find(|a| *a != "quick").map(String::as_str);
    let max_log = if quick { 14 } else { 20 };

    if ASM_REQUESTED && !ASM_LIVE {
        eprintln!(
            "error: built with ark-ff's `asm` feature, but the assembly needs x86_64 with bmi2 and \
             adx at compile time; rebuild with RUSTFLAGS=\"-C target-cpu=native\" on such a host"
        );
        std::process::exit(2);
    }
    eprintln!("# isa floor: {}", zeebra::util::isa_floor());
    eprintln!(
        "# ark-ff 0.6, features: std{} (no parallel); ratio = zeebra / ark",
        if ASM_LIVE {
            ", asm (live)"
        } else {
            " (no asm)"
        }
    );
    println!("field\top\tzeebra_ns\tark_ns\tratio_of_min\tmedian_round_ratio");
    if only.is_none() || only == Some("bn254_fr") {
        bench::<Bn254FrModulus, ArkBn254Fr>("bn254_fr", max_log, 1364);
    }
    if only.is_none() || only == Some("bls12_381_fr") {
        bench::<Bls12_381FrModulus, ArkBls12_381Fr>("bls12_381_fr", max_log, 1365);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every timed operation agrees with `ark-ff` over BN254 Fr, boundary operands included.
    #[test]
    fn bn254_fr_agrees_with_ark_ff() {
        check::<Bn254FrModulus, ArkBn254Fr>(256, &[1, 2, 256], 1);
    }

    /// Every timed operation agrees with `ark-ff` over BLS12-381 Fr, boundary operands included.
    #[test]
    fn bls12_381_fr_agrees_with_ark_ff() {
        check::<Bls12_381FrModulus, ArkBls12_381Fr>(256, &[1, 2, 256], 2);
    }
}
