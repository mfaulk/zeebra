//! Zeebra's transforms and dense univariate polynomials against `ark-poly` (#1364, stages 3–4).
//!
//! **Stage 3**, over BN254 Fr and BLS12-381 Fr, declared to `ark-ff` from their moduli as in
//! `examples/field_vs_arkworks.rs`. One row per operation and size `n = 2^k`:
//!
//! - `fft` — `n` coefficients to `n` evaluations. Zeebra: `evaluate`; ark: `Radix2EvaluationDomain::fft`.
//! - `ifft` — the inverse. Zeebra: `interpolate`; ark: `ifft`. This is also each library's
//!   interpolation over a domain: `Evaluations::interpolate` is `ifft_in_place` on the same vector,
//!   so a separate row would time the same code twice.
//! - `coset_fft` — evaluation over `g * <w>`, `g` the field's multiplicative generator. Zeebra has
//!   no coset transform, so its arm is the composition on the public API: scale coefficient `i` by
//!   `g^i`, then `evaluate`. ark: `fft` over `get_coset(g)`.
//! - `eval_domain` — a polynomial of `n / 2` coefficients evaluated over `n` points, the 2x
//!   low-degree extension. Zeebra: `evaluate`; ark: `evaluate_over_domain_by_ref`.
//! - `mul` — two polynomials of `n / 2` coefficients, so the product fills `n` points. Both arms
//!   are the `*` operator, which builds its domain per call in both libraries.
//! - `divrem` — `n` coefficients by `n / 2`. Zeebra: `Polynomial::div_with_remainder`; ark:
//!   `DenseOrSparsePolynomial::divide_with_q_and_r`.
//!
//! Domains (Zeebra's `FFTDomain`, which holds the `n` powers, and ark's `Radix2EvaluationDomain`,
//! which recomputes its twiddles per call) are built outside the timed region. Both arms use the
//! same root of unity: Zeebra's domain is built from ark's `group_gen`.
//!
//! **Stage 4**, one confirming arm at word size: BabyBear (`2^31 - 2^27 + 1`) and Goldilocks
//! (`2^64 - 2^32 + 1`), each against two `ark-ff` representations, the one-limb Montgomery
//! `Fp64<MontBackend<_, 1>>` and `SmallFp`, which `ark-ff` 0.6.0 has. Rows: `mul` (throughput),
//! `mul_chain` (latency) and `fft`.
//!
//! **Opt-in multilinear comparison** (#1370): `mle` runs evaluation, prefix fixing, equality
//! weights and two-factor sumcheck on BN254 Fr and BabyBear. See `support/mle.rs` for the
//! operations implemented on top of ark's tables. Only this mode requires `min >= 1`.
//!
//! Every row is checked, arm against arm, before it is timed, so a fast wrong arm cannot be
//! reported; the same checks run as this example's unit tests. Each round times both arms back to
//! back, alternating which goes first; the figure per arm is the minimum per round, and the ratio
//! is `zeebra / ark`, below 1 meaning Zeebra is faster. Output is one tab-separated line per row:
//! both arms' minima across rounds in microseconds, the ratio of the minima and the median
//! per-round ratio, which is the figure that survives load drift.
//!
//! ```text
//! cargo run --release --example poly_vs_arkworks                        # both stages
//! cargo run --release --example poly_vs_arkworks -- stage3 max=24 poly-max=20
//! cargo run --release --example poly_vs_arkworks -- stage4 quick
//! cargo run --release --example poly_vs_arkworks -- mle min=10 max=20
//! ```
//!
//! `zworkers=K` runs Zeebra's `fft` and `ifft` arms through `evaluate_parallel` and
//! `interpolate_parallel` on `K` workers (#1367; default 1, the serial transform), and `ops=fft,ifft`
//! restricts stage 3 to the listed rows.
//!
//! `min=K` starts every size range at `2^K` (default 10; above 10 the multiplication kernels are
//! skipped), `max=K` caps the transform rows at `2^K` (default 20), `poly-max=K` the polynomial rows
//! (default 18), `quick` sets both to 14, and a field name (`bn254_fr`, `bls12_381_fr`,
//! `babybear`, `goldilocks`) restricts the run to that field.
//!
//! ark is serial here. Its `parallel` arm is this file built again by
//! `tools/external/ark-poly-driver`, with the worker count set by `RAYON_NUM_THREADS`. Zeebra's
//! transform is serial unless `zworkers` is given.

#[path = "support/mle.rs"]
mod mle;
#[path = "support/timing.rs"]
mod timing;
use timing::upper_median as median;

use std::{
    hint::black_box,
    time::{Duration, Instant},
};

use ark_ff::{
    fields::{Fp256, Fp64, MontBackend, MontConfig},
    FftField, PrimeField, SmallFp,
};
use ark_poly::{
    univariate::{DenseOrSparsePolynomial, DensePolynomial},
    DenseUVPolynomial, EvaluationDomain, Radix2EvaluationDomain,
};
use rand::{prelude::StdRng, RngCore, SeedableRng};
use zeebra::{
    evaluate, evaluate_parallel,
    fields::{
        BabyBear, Bls12_381FrModulus, Bn254FrModulus, PrimeFieldElement256, PrimeModulus256,
        Zp18446744069414584321,
    },
    interpolate_parallel, FFTDomain, FiniteField, Polynomial, UnivariatePolynomial,
};

/// Zeebra's workers on the `fft` and `ifft` rows (`zworkers=K`, #1367); 1 is the serial transform.
static ZEEBRA_WORKERS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(1);

fn zeebra_workers() -> usize {
    ZEEBRA_WORKERS.load(std::sync::atomic::Ordering::Relaxed)
}

const ROUNDS: usize = 5;
/// Rounds from `2^LARGE` up, where a single call takes most of a second.
const LARGE_ROUNDS: usize = 3;
const LARGE: u32 = 22;
const MAX_SAMPLES: usize = 31;
const MIN_SAMPLES: usize = 3;
const SAMPLE_BUDGET: Duration = Duration::from_millis(300);
/// Operands per word-size multiplication kernel.
const N: usize = 4096;

/// Whether this build turned on `ark-poly`'s `parallel` feature: only
/// `tools/external/ark-poly-driver` declares it.
#[allow(unexpected_cfgs)]
const ARK_PARALLEL: bool = cfg!(feature = "parallel");

// `MontConfig` expands to a check of an `asm` feature, which the root crate does not declare.
#[allow(unexpected_cfgs)]
mod oracle {
    use super::{Fp256, Fp64, MontBackend, MontConfig, SmallFp};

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

    #[derive(MontConfig)]
    #[modulus = "2013265921"]
    #[generator = "31"]
    pub struct ArkBabyBearConfig;
    pub type ArkBabyBear = Fp64<MontBackend<ArkBabyBearConfig, 1>>;

    #[derive(ark_ff::ark_ff_macros::SmallFpConfig)]
    #[modulus = "2013265921"]
    #[generator = "31"]
    pub struct ArkBabyBearSmallConfig;
    pub type ArkBabyBearSmall = SmallFp<ArkBabyBearSmallConfig>;

    #[derive(MontConfig)]
    #[modulus = "18446744069414584321"]
    #[generator = "7"]
    pub struct ArkGoldilocksConfig;
    pub type ArkGoldilocks = Fp64<MontBackend<ArkGoldilocksConfig, 1>>;

    #[derive(ark_ff::ark_ff_macros::SmallFpConfig)]
    #[modulus = "18446744069414584321"]
    #[generator = "7"]
    pub struct ArkGoldilocksSmallConfig;
    pub type ArkGoldilocksSmall = SmallFp<ArkGoldilocksSmallConfig>;
}
use oracle::{
    ArkBabyBear, ArkBabyBearSmall, ArkBls12_381Fr, ArkBn254Fr, ArkGoldilocks, ArkGoldilocksSmall,
};

type Goldilocks = Zp18446744069414584321;

/// A Zeebra element from the canonical little-endian limbs `ark-ff` reports.
trait FromLimbs: FiniteField + Copy {
    fn from_limbs(limbs: &[u64]) -> Self;
}

impl<M: PrimeModulus256> FromLimbs for PrimeFieldElement256<M> {
    fn from_limbs(limbs: &[u64]) -> Self {
        let limbs: [u64; 4] = limbs.try_into().expect("four limbs");
        Self::from_canonical_limbs(limbs).expect("ark-ff output is reduced")
    }
}

impl FromLimbs for BabyBear {
    fn from_limbs(limbs: &[u64]) -> Self {
        assert!(limbs[0] < 2013265921, "ark-ff output is reduced");
        Self::new(limbs[0])
    }
}

impl FromLimbs for Goldilocks {
    fn from_limbs(limbs: &[u64]) -> Self {
        assert!(limbs[0] < 18446744069414584321, "ark-ff output is reduced");
        Self::new(limbs[0])
    }
}

fn z<Z: FromLimbs, A: PrimeField>(a: A) -> Z {
    Z::from_limbs(a.into_bigint().as_ref())
}

fn zs<Z: FromLimbs, A: PrimeField>(a: &[A]) -> Vec<Z> {
    a.iter().map(|&x| z(x)).collect()
}

fn random_vec<A: PrimeField>(n: usize, rng: &mut StdRng) -> Vec<A> {
    (0..n)
        .map(|_| {
            let mut bytes = [0u8; 40];
            rng.fill_bytes(&mut bytes);
            A::from_le_bytes_mod_order(&bytes)
        })
        .collect()
}

/// `n` random coefficients with a nonzero leading one, so both libraries see degree `n - 1`.
fn random_poly<A: PrimeField>(n: usize, rng: &mut StdRng) -> Vec<A> {
    let mut c = random_vec::<A>(n, rng);
    if c[n - 1].is_zero() {
        c[n - 1] = A::ONE;
    }
    c
}

/// The same `n`-point domain in both libraries.
fn domains<Z: FromLimbs, A: FftField + PrimeField>(
    n: usize,
) -> (FFTDomain<Z>, Radix2EvaluationDomain<A>) {
    let ark = Radix2EvaluationDomain::<A>::new(n).expect("the field is two-adic enough");
    assert_eq!(ark.size(), n);
    let zb = FFTDomain::try_from_generator(z(ark.group_gen()), n).expect("a primitive root");
    (zb, ark)
}

/// Zeebra's coset evaluation, composed from the public API: scale, then transform.
fn zeebra_coset_fft<Z: FromLimbs>(coefficients: &[Z], offset: Z, domain: &FFTDomain<Z>) -> Vec<Z> {
    let mut scaled = coefficients.to_vec();
    let mut power = Z::one();
    for c in scaled.iter_mut() {
        *c *= power;
        power *= offset;
    }
    evaluate(&UnivariatePolynomial::new(&scaled), domain)
}

/// The operands and domains of one stage-3 size.
struct Case<Z: FromLimbs, A: FftField + PrimeField> {
    n: usize,
    zd: FFTDomain<Z>,
    ad: Radix2EvaluationDomain<A>,
    ad_coset: Radix2EvaluationDomain<A>,
    /// `n` coefficients, for the transforms and as the dividend.
    a_full: Vec<A>,
    z_full: UnivariatePolynomial<Z>,
    z_full_coeffs: Vec<Z>,
    /// `n` values, for the inverse transform.
    a_values: Vec<A>,
    z_values: Vec<Z>,
    /// Two polynomials of `n / 2` coefficients.
    a_half: [DensePolynomial<A>; 2],
    z_half: [UnivariatePolynomial<Z>; 2],
    /// The dividend, `n` coefficients, as a polynomial.
    a_dividend: DensePolynomial<A>,
}

impl<Z: FromLimbs, A: FftField + PrimeField> Case<Z, A> {
    fn new(n: usize, seed: u64) -> Self {
        assert!(n >= 4 && n.is_power_of_two());
        let mut rng = StdRng::seed_from_u64(seed ^ n as u64);
        let (zd, ad) = domains::<Z, A>(n);
        let ad_coset = ad.get_coset(A::GENERATOR).expect("a coset");
        let a_full = random_poly::<A>(n, &mut rng);
        let a_values = random_vec::<A>(n, &mut rng);
        let h0 = random_poly::<A>(n / 2, &mut rng);
        let h1 = random_poly::<A>(n / 2, &mut rng);
        let z_full_coeffs = zs(&a_full);
        Self {
            n,
            zd,
            ad,
            ad_coset,
            z_full: UnivariatePolynomial::new(&z_full_coeffs),
            z_full_coeffs,
            a_dividend: DensePolynomial::from_coefficients_slice(&a_full),
            a_full,
            z_values: zs(&a_values),
            a_values,
            z_half: [
                UnivariatePolynomial::new(&zs(&h0)),
                UnivariatePolynomial::new(&zs(&h1)),
            ],
            a_half: [
                DensePolynomial::from_coefficients_vec(h0),
                DensePolynomial::from_coefficients_vec(h1),
            ],
        }
    }
}

/// The stage-3 operations, in the order each size runs them.
const STAGE3_OPS: [&str; 6] = ["fft", "ifft", "coset_fft", "eval_domain", "mul", "divrem"];

/// Every stage-3 operation agrees between the two libraries at this size; panics on the first
/// disagreement.
fn check_case<Z: FromLimbs, A: FftField + PrimeField>(c: &Case<Z, A>, ops: &[&str]) {
    let n = c.n;
    let k = n.trailing_zeros();
    for &op in ops {
        match op {
            "fft" => assert_eq!(
                zs::<Z, A>(&c.ad.fft(&c.a_full)),
                evaluate_parallel(&c.z_full, &c.zd, zeebra_workers()),
                "fft at 2^{k}"
            ),
            "ifft" => {
                let zb = interpolate_parallel(&c.z_values, &c.zd, zeebra_workers());
                let mut ark = c.ad.ifft(&c.a_values);
                while ark.last().is_some_and(|x| x.is_zero()) {
                    ark.pop();
                }
                assert_eq!(zs::<Z, A>(&ark), zb.coefficients(), "ifft at 2^{k}");
            }
            "coset_fft" => assert_eq!(
                zs::<Z, A>(&c.ad_coset.fft(&c.a_full)),
                zeebra_coset_fft(&c.z_full_coeffs, z(A::GENERATOR), &c.zd),
                "coset_fft at 2^{k}"
            ),
            "eval_domain" => assert_eq!(
                zs::<Z, A>(&c.a_half[0].evaluate_over_domain_by_ref(c.ad).evals),
                evaluate(&c.z_half[0], &c.zd),
                "eval_domain at 2^{k}"
            ),
            "mul" => {
                let ark = &c.a_half[0] * &c.a_half[1];
                let zb = &c.z_half[0] * &c.z_half[1];
                assert_eq!(ark.coeffs.len(), n - 1);
                assert_eq!(zs::<Z, A>(&ark.coeffs), zb.coefficients(), "mul at 2^{k}");
            }
            "divrem" => {
                let (aq, ar) = DenseOrSparsePolynomial::from(&c.a_dividend)
                    .divide_with_q_and_r(&DenseOrSparsePolynomial::from(&c.a_half[0]))
                    .expect("a nonzero divisor");
                let (zq, zr) = c.z_full.div_with_remainder(&c.z_half[0]);
                assert_eq!(
                    zs::<Z, A>(&aq.coeffs),
                    zq.coefficients(),
                    "quotient at 2^{k}"
                );
                assert_eq!(
                    zs::<Z, A>(&ar.coeffs),
                    zr.coefficients(),
                    "remainder at 2^{k}"
                );
                assert!(zr.coefficients().len() < n / 2);
            }
            _ => panic!("unknown operation {op}"),
        }
    }
}

/// Minimum ns per call: samples of at least 0.2 ms, up to `MAX_SAMPLES` of them or
/// `SAMPLE_BUDGET`, whichever ends first, and never fewer than `MIN_SAMPLES`.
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

/// Interleaved rounds of the two arms of one row; prints the row.
fn row(
    field: &str,
    op: &str,
    size: &str,
    rounds: usize,
    per_call: usize,
    mut zf: impl FnMut(),
    mut af: impl FnMut(),
) {
    let mut zt = Vec::with_capacity(rounds);
    let mut at = Vec::with_capacity(rounds);
    for r in 0..rounds {
        if r % 2 == 0 {
            zt.push(time_min(per_call, &mut zf));
            at.push(time_min(per_call, &mut af));
        } else {
            at.push(time_min(per_call, &mut af));
            zt.push(time_min(per_call, &mut zf));
        }
    }
    let zmin = zt.iter().copied().fold(f64::INFINITY, f64::min);
    let amin = at.iter().copied().fold(f64::INFINITY, f64::min);
    let ratio = median(zt.iter().zip(&at).map(|(z, a)| z / a).collect::<Vec<f64>>());
    // Per-call rows in microseconds; per-element rows (the word-size kernels) in ns.
    let (zv, av) = if per_call == 1 {
        (zmin / 1e3, amin / 1e3)
    } else {
        (zmin, amin)
    };
    let unit = if per_call == 1 { "us" } else { "ns" };
    println!(
        "{field}\t{op}\t{size}\t{unit}\t{zv:.3}\t{av:.3}\t{:.3}\t{ratio:.3}",
        zmin / amin
    );
}

fn time_case<Z: FromLimbs, A: FftField + PrimeField>(field: &str, c: &Case<Z, A>, ops: &[&str]) {
    let size = format!("2^{}", c.n.trailing_zeros());
    let rounds = if c.n >= 1 << LARGE {
        LARGE_ROUNDS
    } else {
        ROUNDS
    };
    let offset: Z = z(A::GENERATOR);
    for &op in ops {
        match op {
            "fft" => row(
                field,
                op,
                &size,
                rounds,
                1,
                || {
                    drop(black_box(evaluate_parallel(
                        black_box(&c.z_full),
                        &c.zd,
                        zeebra_workers(),
                    )))
                },
                || drop(black_box(c.ad.fft(black_box(&c.a_full)))),
            ),
            "ifft" => row(
                field,
                op,
                &size,
                rounds,
                1,
                || {
                    drop(black_box(interpolate_parallel(
                        black_box(&c.z_values),
                        &c.zd,
                        zeebra_workers(),
                    )))
                },
                || drop(black_box(c.ad.ifft(black_box(&c.a_values)))),
            ),
            "coset_fft" => row(
                field,
                op,
                &size,
                rounds,
                1,
                || {
                    drop(black_box(zeebra_coset_fft(
                        black_box(&c.z_full_coeffs),
                        offset,
                        &c.zd,
                    )))
                },
                || drop(black_box(c.ad_coset.fft(black_box(&c.a_full)))),
            ),
            "eval_domain" => row(
                field,
                op,
                &size,
                rounds,
                1,
                || drop(black_box(evaluate(black_box(&c.z_half[0]), &c.zd))),
                || {
                    drop(black_box(
                        black_box(&c.a_half[0]).evaluate_over_domain_by_ref(c.ad),
                    ))
                },
            ),
            "mul" => row(
                field,
                op,
                &size,
                rounds,
                1,
                || drop(black_box(black_box(&c.z_half[0]) * &c.z_half[1])),
                || drop(black_box(black_box(&c.a_half[0]) * &c.a_half[1])),
            ),
            "divrem" => row(
                field,
                op,
                &size,
                rounds,
                1,
                || {
                    drop(black_box(
                        black_box(&c.z_full).div_with_remainder(&c.z_half[0]),
                    ))
                },
                || {
                    drop(black_box(
                        DenseOrSparsePolynomial::from(black_box(&c.a_dividend))
                            .divide_with_q_and_r(&DenseOrSparsePolynomial::from(&c.a_half[0])),
                    ))
                },
            ),
            _ => panic!("unknown operation {op}"),
        }
    }
}

/// Stage 3 over one field: transforms from `2^min_log` to `2^max_log`, polynomial rows to `2^poly_max`.
fn stage3<Z: FromLimbs, A: FftField + PrimeField>(
    field: &str,
    min_log: u32,
    max_log: u32,
    poly_max: u32,
    seed: u64,
    only_ops: &[String],
) {
    for k in (min_log..=max_log.max(poly_max)).step_by(2) {
        let ops: Vec<&str> = STAGE3_OPS
            .iter()
            .copied()
            .filter(|op| only_ops.is_empty() || only_ops.iter().any(|o| o == op))
            .filter(|op| {
                let transform = matches!(*op, "fft" | "ifft" | "coset_fft");
                k <= if transform { max_log } else { poly_max }
            })
            .collect();
        let c = Case::<Z, A>::new(1 << k, seed);
        check_case(&c, &ops);
        time_case(field, &c, &ops);
    }
}

/// The word-size multiplication kernels agree; panics on the first disagreement.
fn check_mul<Z: FromLimbs, A: PrimeField>(a: &[A], b: &[A]) {
    let mut x = a[3];
    let mut zx: Z = z(a[3]);
    for (i, (&p, &q)) in a.iter().zip(b).enumerate() {
        assert_eq!(z::<Z, A>(p * q), z::<Z, A>(p) * z::<Z, A>(q), "mul at {i}");
        x *= q;
        zx *= z::<Z, A>(q);
    }
    assert_eq!(z::<Z, A>(x), zx, "mul_chain");
}

/// Stage 4 over one (field, ark representation) pair: `mul`, `mul_chain`, and `fft` to `2^max_log`.
fn stage4<Z: FromLimbs, A: FftField + PrimeField>(
    field: &str,
    min_log: u32,
    max_log: u32,
    seed: u64,
) {
    let mut rng = StdRng::seed_from_u64(seed);
    let mut aa = random_vec::<A>(N, &mut rng);
    let ab = random_vec::<A>(N, &mut rng);
    aa[..3].copy_from_slice(&[A::ZERO, A::ONE, -A::ONE]);
    check_mul::<Z, A>(&aa, &ab);
    let (za, zb): (Vec<Z>, Vec<Z>) = (zs(&aa), zs(&ab));
    let mut out_z = vec![Z::one(); N];
    let mut out_a = vec![A::ONE; N];

    // The multiplication kernels belong to the first size range, so a large-size run skips them.
    if min_log <= 10 {
        row(
            field,
            "mul_chain",
            "4096",
            ROUNDS,
            N,
            || {
                let mut x = black_box(za[3]);
                for &y in black_box(&zb) {
                    x *= y;
                }
                black_box(x);
            },
            || {
                let mut x = black_box(aa[3]);
                for &y in black_box(&ab) {
                    x *= y;
                }
                black_box(x);
            },
        );
        row(
            field,
            "mul",
            "4096",
            ROUNDS,
            N,
            || {
                for ((o, &x), &y) in out_z.iter_mut().zip(black_box(&za)).zip(black_box(&zb)) {
                    *o = x * y;
                }
                black_box(&out_z);
            },
            || {
                for ((o, &x), &y) in out_a.iter_mut().zip(black_box(&aa)).zip(black_box(&ab)) {
                    *o = x * y;
                }
                black_box(&out_a);
            },
        );
    }
    for k in (min_log..=max_log).step_by(2) {
        let c = Case::<Z, A>::new(1 << k, seed);
        check_case(&c, &["fft"]);
        time_case(field, &c, &["fft"]);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let flag = |name: &str| args.iter().any(|a| a == name);
    let value = |name: &str, default: u32| {
        args.iter()
            .find_map(|a| a.strip_prefix(name)?.strip_prefix('='))
            .map_or(default, |v| v.parse().expect("a number"))
    };
    let quick = flag("quick");
    ZEEBRA_WORKERS.store(
        value("zworkers", 1).max(1) as usize,
        std::sync::atomic::Ordering::Relaxed,
    );
    let only_ops: Vec<String> = args
        .iter()
        .find_map(|a| a.strip_prefix("ops="))
        .map_or_else(Vec::new, |v| v.split(',').map(str::to_string).collect());
    let min_log = value("min", 10);
    let max_log = value("max", if quick { 14 } else { 20 });
    let poly_max = value("poly-max", if quick { 14 } else { 18 });
    let (s3, s4) = match (flag("stage3"), flag("stage4")) {
        (false, false) => (true, true),
        other => other,
    };
    let fields = ["bn254_fr", "bls12_381_fr", "babybear", "goldilocks"];
    let only: Vec<&str> = fields.iter().copied().filter(|f| flag(f)).collect();
    let run = |f: &str| only.is_empty() || only.contains(&f);

    eprintln!("# isa floor: {}", zeebra::util::isa_floor());
    eprintln!("# zeebra fft/ifft workers: {}", zeebra_workers());
    eprintln!(
        "# ark-ff/ark-poly 0.6, features: std{}; ratio = zeebra / ark",
        if ARK_PARALLEL {
            format!(
                ", parallel (RAYON_NUM_THREADS={})",
                std::env::var("RAYON_NUM_THREADS").unwrap_or_else(|_| "unset".into())
            )
        } else {
            " (serial)".into()
        }
    );
    println!("field\top\tsize\tunit\tzeebra\tark\tratio_of_min\tmedian_round_ratio");
    if flag("mle") {
        assert!(!flag("stage3") && !flag("stage4"), "run mle separately");
        assert!(min_log > 0 && min_log <= max_log && max_log < usize::BITS);
        assert!(
            run("bn254_fr") || run("babybear"),
            "mle requires BN254 Fr or BabyBear"
        );
        for k in (min_log..=max_log).step_by(2) {
            if run("bn254_fr") {
                mle::compare::<PrimeFieldElement256<Bn254FrModulus>, ArkBn254Fr>(
                    "bn254_fr", k, true,
                );
            }
            if run("babybear") {
                mle::compare::<BabyBear, ArkBabyBear>("babybear/fp64", k, true);
                mle::compare::<BabyBear, ArkBabyBearSmall>("babybear/smallfp", k, true);
            }
        }
        return;
    }
    if s3 && run("bn254_fr") {
        stage3::<PrimeFieldElement256<Bn254FrModulus>, ArkBn254Fr>(
            "bn254_fr", min_log, max_log, poly_max, 1364, &only_ops,
        );
    }
    if s3 && run("bls12_381_fr") {
        stage3::<PrimeFieldElement256<Bls12_381FrModulus>, ArkBls12_381Fr>(
            "bls12_381_fr",
            min_log,
            max_log,
            poly_max,
            1365,
            &only_ops,
        );
    }
    if s4 && run("babybear") {
        stage4::<BabyBear, ArkBabyBear>("babybear/fp64", min_log, max_log, 1366);
        stage4::<BabyBear, ArkBabyBearSmall>("babybear/smallfp", min_log, max_log, 1366);
    }
    if s4 && run("goldilocks") {
        stage4::<Goldilocks, ArkGoldilocks>("goldilocks/fp64", min_log, max_log, 1367);
        stage4::<Goldilocks, ArkGoldilocksSmall>("goldilocks/smallfp", min_log, max_log, 1367);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn all_ops<Z: FromLimbs, A: FftField + PrimeField>(seed: u64) {
        // 2^10 puts ark's division on its Hensel route (divisor degree 511 >= 256).
        for k in [2, 4, 10] {
            check_case(&Case::<Z, A>::new(1 << k, seed), &STAGE3_OPS);
        }
    }

    /// The `zworkers` arms agree with `ark-poly` above the parallel size gate; other tests sharing
    /// the setting are unaffected, since the parallel transforms equal the serial ones.
    #[test]
    fn parallel_transforms_agree_with_ark_poly() {
        ZEEBRA_WORKERS.store(4, std::sync::atomic::Ordering::Relaxed);
        let c = Case::<PrimeFieldElement256<Bn254FrModulus>, ArkBn254Fr>::new(1 << 12, 1367);
        check_case(&c, &["fft", "ifft"]);
    }

    /// Every stage-3 operation agrees with `ark-poly` over BN254 Fr.
    #[test]
    fn bn254_fr_agrees_with_ark_poly() {
        all_ops::<PrimeFieldElement256<Bn254FrModulus>, ArkBn254Fr>(1);
    }

    /// Every stage-3 operation agrees with `ark-poly` over BLS12-381 Fr.
    #[test]
    fn bls12_381_fr_agrees_with_ark_poly() {
        all_ops::<PrimeFieldElement256<Bls12_381FrModulus>, ArkBls12_381Fr>(2);
    }

    /// The word-size arms agree with both `ark-ff` representations, multiplication and transform.
    #[test]
    fn word_size_fields_agree_with_ark() {
        fn one<Z: FromLimbs, A: FftField + PrimeField>(seed: u64) {
            let mut rng = StdRng::seed_from_u64(seed);
            let mut a = random_vec::<A>(256, &mut rng);
            let b = random_vec::<A>(256, &mut rng);
            a[..3].copy_from_slice(&[A::ZERO, A::ONE, -A::ONE]);
            check_mul::<Z, A>(&a, &b);
            for k in [2, 10] {
                check_case(&Case::<Z, A>::new(1 << k, seed), &STAGE3_OPS);
            }
        }
        one::<BabyBear, ArkBabyBear>(3);
        one::<BabyBear, ArkBabyBearSmall>(3);
        one::<Goldilocks, ArkGoldilocks>(4);
        one::<Goldilocks, ArkGoldilocksSmall>(4);
    }
}
