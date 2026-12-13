//! #1656: `GradedEngine::Adaptive` against conventional F4 over the test and benchmark corpus,
//! before the default engine changes (#1354). The quick tier runs with the default tests and the
//! nightly tier in the nightly optimized job. The laptop sweep writes the tables of
//! `docs/research/adaptive-equality-corpus.md`:
//!
//! ```text
//! ZEEBRA_EQUALITY_OUT=<dir> ZEEBRA_EQUALITY_JOBS=6 cargo test --release --lib -- --ignored \
//!     --nocapture sigf4::equality_corpus::test_the_laptop_sweep_finds_no_difference
//! ```
//!
//! `ZEEBRA_EQUALITY_WALL_S` (default 120) is the sweep's wall budget for one solve.

use std::{
    collections::BTreeMap,
    io::Write as _,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Mutex,
    },
    time::Duration,
};

use super::{
    dispatch::{
        signature_options, signature_route, signature_team, ShippingReason, SignatureRoute,
    },
    sig_f4_reported, SignatureTuning,
};
use crate::{
    fields::{
        BabyBear, PrimeFieldElement32, Zp18446744069414584321, Zp18446744073709551557, Zp2,
        Zp2147483647, Zp32003,
    },
    grobner::{
        benchmark_systems::{cyclic, eco, katsura, noon, reimer},
        differential::{CaseField, GeneratedSystem, SystemShape},
        f4::{
            f4_reported, F4Error, F4Limits, F4Options, F4Parallel, F4Reduction, GradedEngine,
            ParallelForward, ParallelSymbolic,
        },
    },
    poly::{BlockOrder, BlockOrderKind, MonomialOrder, WeightedTieBreak},
    util::sha256_hex,
    KnownOrder, Monomial, MultivariatePolynomial,
};

type Zp65521 = PrimeFieldElement32<65521>;
type Goldilocks = Zp18446744069414584321;
type Wide = Zp18446744073709551557;
type System<const N: usize, F> = Vec<MultivariatePolynomial<N, F>>;

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const GRADED: [&str; 2] = ["grevlex", "grlex"];
const NON_GRADED: [&str; 3] = ["lex", "block", "weighted"];
const WORKERS: [usize; 2] = [1, 4];
const ROUTE_WORKERS: [usize; 4] = [1, 4, 8, 16];

/// The cheapest run a case's orders belong to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Tier {
    Quick,
    Nightly,
    Laptop,
    Never,
}
use Tier::{Laptop, Never, Nightly, Quick};

fn order<const N: usize>(label: &str) -> MonomialOrder {
    match label {
        "grevlex" => GREVLEX,
        "grlex" => MonomialOrder::GradedLexicographic,
        "lex" => MonomialOrder::Lexicographic,
        "block" => MonomialOrder::Block(
            BlockOrder::checked(
                N,
                N / 2,
                BlockOrderKind::GradedReverseLexicographic,
                BlockOrderKind::GradedReverseLexicographic,
            )
            .expect("two blocks"),
        ),
        "weighted" => {
            let weights: Vec<u32> = (0..N).map(|i| 1 + (i % 2) as u32).collect();
            MonomialOrder::weighted(&weights, WeightedTieBreak::ReverseLexicographic)
                .expect("positive weights")
        }
        other => panic!("no order {other}"),
    }
}

/// What a sweep turns on beyond the defaults.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Arm {
    Default,
    Measured,
    /// #1805's three row-sized rules and #1878's sparse cubic rule, under a ceiling nothing
    /// reaches so that the derived-share rule is live.
    Rules,
    /// #1843's small-prime lane under its reuse rule, with #1840's interreduction lane: what
    /// `SignatureTuning::SMALL_PRIME_LANE_BY_DEFAULT` would ship, read before it does.
    SmallLane,
    /// #1949: the same arm with a minimum mean column occupancy for the final sweep.
    GatedSweep,
    /// #1874: the pair loop on the team, read before `SignatureTuning::pairs_team` is a default.
    PairsTeam,
}

fn options(engine: GradedEngine, workers: usize, limits: F4Limits, arm: Arm) -> F4Options {
    let options = F4Options {
        reduction: F4Reduction {
            graded_engine: engine,
            ..F4Reduction::conventional()
        },
        parallel: F4Parallel {
            forward: ParallelForward::Forced { workers },
            symbolic: if workers == 1 {
                ParallelSymbolic::Serial
            } else {
                ParallelSymbolic::Auto {
                    max_workers: workers,
                }
            },
        },
        limits,
        ..F4Options::conventional()
    };
    // #1759: keep the default resident_live_share without a ceiling, including on the
    // explicit live-byte and entry ladders. Neither cap may turn into an RSS watch.
    if arm != Arm::Rules {
        let mut options = options;
        options.signature.narrow_by_terms = false;
        options.signature.sparse_high_degree = false;
        // On by default since #1878: these arms keep the unnarrowed sparse cubic rule in the
        // corpus, and the rules arm reads the narrowed one.
        options.signature.sparse_cubic_linear = false;
        options.diagnostics.measure_stages = arm == Arm::Measured;
        if matches!(arm, Arm::SmallLane | Arm::GatedSweep) {
            options.lanes.small_prime_lane = true;
            options.signature.small_prime_lane_min_reuse =
                SignatureTuning::SMALL_PRIME_LANE_MIN_REUSE;
            options.signature.interreduction_lane = true;
            if arm == Arm::GatedSweep {
                options.signature.interreduction_lane_min_column_entries = 512;
            }
        }
        if arm == Arm::PairsTeam {
            options.signature.pairs_team = true;
        }
        return options;
    }
    let mut options = options.with_memory_ceiling(1 << 40);
    options.limits.max_wall_time = limits.max_wall_time;
    options.signature.team_by_work = Some(super::dispatch::SIGNATURE_TEAM_WORK);
    options.signature.narrow_by_terms = true;
    options.signature.sparse_high_degree = true;
    options.signature.resident_live_share = true;
    options.signature.sparse_cubic_linear = true;
    options
}

fn field_label<F: KnownOrder>() -> String {
    match F::characteristic_u128().expect("a prime field") {
        2_147_483_647 => "2^31-1".into(),
        2_013_265_921 => "BabyBear".into(),
        18_446_744_069_414_584_321 => "Goldilocks".into(),
        18_446_744_073_709_551_557 => "2^64-59".into(),
        p => format!("GF({p})"),
    }
}

/// `m33-basis-v1`, the digest `examples/support/basis_digest.rs` and
/// `tools/external/basis_digest.py` compute: independent of element and term order.
fn digest<const N: usize, F: KnownOrder>(basis: &[MultivariatePolynomial<N, F>]) -> String {
    let mut elements: Vec<Vec<u8>> = basis
        .iter()
        .filter(|p| !p.is_zero())
        .map(|p| {
            let mut terms: Vec<_> = p.terms().iter().collect();
            terms.sort_unstable_by(|a, b| a.0.exponents().cmp(b.0.exponents()));
            let mut bytes = Vec::new();
            for (monomial, coefficient) in terms {
                for &e in monomial.exponents() {
                    let mut e = e;
                    while e >= 0x80 {
                        bytes.push((e as u8 & 0x7f) | 0x80);
                        e >>= 7;
                    }
                    bytes.push(e as u8);
                }
                write!(bytes, "{coefficient};").expect("a Vec write");
            }
            bytes
        })
        .collect();
    elements.sort_unstable();
    let modulus = F::characteristic_u128().expect("a prime field");
    let mut data = format!("m33-basis-v1 {modulus} {N}\n").into_bytes();
    for element in &elements {
        data.extend_from_slice(&(element.len() as u32).to_le_bytes());
        data.extend_from_slice(element);
    }
    sha256_hex(&data)
}

/// What one engine returned: a basis by digest and size, or the name of the limit it stopped on.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Outcome {
    Basis { digest: String, elements: usize },
    Stop(String),
}

impl Outcome {
    fn of<const N: usize, F: KnownOrder>(result: &Result<System<N, F>, F4Error>) -> Self {
        match result {
            Ok(basis) => Self::Basis {
                digest: digest(basis),
                elements: basis.len(),
            },
            Err(error) => Self::Stop(stop_name(error)),
        }
    }

    fn cell(&self) -> String {
        match self {
            Self::Basis { digest, elements } => format!("{}:{elements}", &digest[..12]),
            Self::Stop(name) => name.clone(),
        }
    }

    fn is_wall(&self) -> bool {
        // `TimeBudgetExceeded` and `InterreductionTimeBudgetExceeded`.
        matches!(self, Self::Stop(name) if name.ends_with("TimeBudgetExceeded"))
    }
}

fn stop_name(error: &F4Error) -> String {
    let text = format!("{error:?}");
    text.split([' ', '{', '(']).next().unwrap_or("").to_string()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Verdict {
    /// Both engines returned the same basis, element for element.
    Equal,
    /// Both returned a basis and the two differ: a bug.
    Different,
    /// One engine stopped on a size limit and the other completed.
    StopAndComplete,
    /// Both stopped on a size limit.
    BothStop,
    /// A solve crossed the sweep's wall budget: outside the laptop budget, not compared.
    Budget,
}

impl Verdict {
    fn mark(self) -> &'static str {
        match self {
            Self::Equal => "=",
            Self::Different => "DIFF",
            Self::StopAndComplete => "s/c",
            Self::BothStop => "s/s",
            Self::Budget => "t",
        }
    }
}

#[derive(Clone, Debug)]
struct Row {
    instance: String,
    field: String,
    order: &'static str,
    workers: usize,
    /// The route `Adaptive` reported, or `-` where it ran conventional F4 undispatched.
    route: String,
    conventional: Outcome,
    adaptive: Outcome,
    /// The two bases as returned, element order included.
    identical: bool,
    batches: [usize; 2],
}

impl Row {
    fn verdict(&self) -> Verdict {
        match (&self.conventional, &self.adaptive) {
            (a, b) if a.is_wall() || b.is_wall() => Verdict::Budget,
            (Outcome::Basis { .. }, Outcome::Basis { .. }) => {
                if self.identical && self.conventional == self.adaptive {
                    Verdict::Equal
                } else {
                    Verdict::Different
                }
            }
            (Outcome::Stop(_), Outcome::Stop(_)) => Verdict::BothStop,
            _ => Verdict::StopAndComplete,
        }
    }

    fn tsv(&self) -> String {
        format!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            self.instance,
            self.field,
            self.order,
            self.workers,
            self.verdict().mark(),
            self.route,
            self.conventional.cell(),
            self.adaptive.cell(),
            self.batches[0],
            self.batches[1],
        )
    }
}

fn route_label(route: &SignatureRoute) -> String {
    match route {
        SignatureRoute::Signature => "Signature".into(),
        SignatureRoute::Shipping(ShippingReason::Fallback(limit)) => {
            format!("Fallback({})", stop_name(limit))
        }
        SignatureRoute::Shipping(reason) => format!("{reason:?}"),
    }
}

/// Both engines on one system, order and worker count. Panics if `Adaptive` reports a route other
/// than the one `signature_route` decides, a size fallback apart.
fn compare<const N: usize, F: KnownOrder>(
    instance: &str,
    system: &[MultivariatePolynomial<N, F>],
    label: &'static str,
    workers: usize,
    limits: F4Limits,
    arm: Arm,
) -> Row {
    let order = order::<N>(label);
    let started = std::time::Instant::now();
    let conventional = f4_reported(
        system,
        order,
        &options(GradedEngine::Conventional, workers, limits, arm),
    );
    let adaptive_options = options(GradedEngine::Adaptive, workers, limits, arm);
    let adaptive = f4_reported(system, order, &adaptive_options);
    assert_eq!(conventional.1.graded_route, None, "{instance} {label}");
    let route = match (&adaptive.1.graded_route, GRADED.contains(&label)) {
        (Some(report), true) => {
            let decided = signature_route(system, order, &adaptive_options).expect("graded");
            if !matches!(
                report.route,
                SignatureRoute::Shipping(ShippingReason::Fallback(_))
            ) {
                assert_eq!(report.route, decided.route, "{instance} {label} {workers}");
            }
            assert_eq!(report.workers, decided.workers, "{instance} {label}");
            route_label(&report.route)
        }
        (None, false) => "-".into(),
        other => panic!("{instance} {label}: route {other:?}"),
    };
    if std::env::var_os("ZEEBRA_EQUALITY_VERBOSE").is_some() {
        eprintln!(
            "{:8.2} s  {instance} {} {label} {workers}",
            started.elapsed().as_secs_f64(),
            field_label::<F>()
        );
    }
    Row {
        instance: instance.to_string(),
        field: field_label::<F>(),
        order: label,
        workers,
        route,
        identical: conventional.0 == adaptive.0,
        conventional: Outcome::of(&conventional.0),
        adaptive: Outcome::of(&adaptive.0),
        batches: [conventional.1.batches, adaptive.1.batches],
    }
}

/// The dispatch decision for the graded orders at every worker count of [`ROUTE_WORKERS`], as TSV
/// lines.
fn routes<const N: usize, F: KnownOrder>(
    instance: &str,
    system: &[MultivariatePolynomial<N, F>],
) -> Vec<String> {
    let mut lines = Vec::new();
    for label in GRADED {
        let decided: Vec<_> = ROUTE_WORKERS
            .iter()
            .map(|&workers| {
                let options = options(
                    GradedEngine::Adaptive,
                    workers,
                    F4Limits::default(),
                    Arm::Default,
                );
                signature_route(system, order::<N>(label), &options).expect("graded")
            })
            .collect();
        let f = decided[0].features;
        lines.push(format!(
            "{instance}\t{}\t{label}\t{}\t{}\t{}\t{}..{}\t{}\t{}",
            field_label::<F>(),
            decided
                .iter()
                .map(|d| route_label(&d.route))
                .collect::<Vec<_>>()
                .join("\t"),
            f.variables,
            f.generators,
            f.min_nonlinear_degree,
            f.max_degree,
            f.terms,
            f.infinity_witness
                .map_or("-".to_string(), |k| format!("x{}", k + 1)),
        ));
    }
    lines
}

type Solve = Box<dyn Fn(&'static str, usize, F4Limits, Arm) -> Row + Send + Sync>;

struct Case {
    graded: Tier,
    non_graded: Tier,
    solve: Solve,
    routes: Box<dyn Fn() -> Vec<String> + Send + Sync>,
}

fn case<const N: usize, F: KnownOrder + 'static>(
    instance: &str,
    graded: Tier,
    non_graded: Tier,
    build: fn() -> System<N, F>,
) -> Case {
    let name = instance.to_string();
    let routed = instance.to_string();
    Case {
        graded,
        non_graded,
        solve: Box::new(move |label, workers, limits, arm| {
            compare(&name, &build(), label, workers, limits, arm)
        }),
        routes: Box::new(move || routes(&routed, &build())),
    }
}

/// The differential harness's seeded quadratic system, as `external::corpus::random_mq_instance`
/// builds `mq-random-N`: at most `4N` terms a generator.
fn mq_seeded<const N: usize, F: KnownOrder>(seed: u64) -> System<N, F> {
    let characteristic = F::characteristic_u128().expect("a prime field") as u64;
    let shape = SystemShape {
        variables: N,
        max_degree: 2,
        max_terms: 4 * N,
    };
    let generated = GeneratedSystem::generate(seed, shape, CaseField::prime(characteristic));
    let names: [&str; N] = std::array::from_fn(|i| generated.variables[i].as_str());
    generated
        .render()
        .iter()
        .map(|g| MultivariatePolynomial::parse(g, names).expect("a generator parses"))
        .collect()
}

fn mq_random<const N: usize, F: KnownOrder>() -> System<N, F> {
    mq_seeded(N as u64)
}

/// `N` quadratics with every monomial of degree at most two and nonzero seeded coefficients.
fn mq_dense<const N: usize, F: KnownOrder>() -> System<N, F> {
    let mut state = N as u64;
    let mut monomials = vec![[0u32; N]];
    for i in 0..N {
        let mut e = [0; N];
        e[i] = 1;
        monomials.push(e);
        for j in i..N {
            let mut e = [0; N];
            e[i] += 1;
            e[j] += 1;
            monomials.push(e);
        }
    }
    (0..N)
        .map(|_| {
            let terms: Vec<_> = monomials
                .iter()
                .map(|e| {
                    state = state
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407);
                    (Monomial::new(e), F::new(1 + (state >> 33) % 30000))
                })
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// [`mq_dense`] without one variable's square, so the top forms share a zero at infinity: the
/// shape the `WorkerCrossover` rule reads.
fn mq_witnessed<const N: usize, F: KnownOrder>() -> System<N, F> {
    let mut square = [0u32; N];
    square[N / 2] = 2;
    let square = Monomial::new(&square);
    mq_dense::<N, F>()
        .iter()
        .map(|p| {
            let terms: Vec<_> = p
                .terms()
                .iter()
                .filter(|(m, _)| **m != square)
                .map(|(m, c)| (*m, *c))
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// RFC §10.1's constructions (`sigf4::corpus`, which needs `research-sigf4`), rebuilt here.
fn katsura_minus_last<const N: usize, F: KnownOrder>() -> System<N, F> {
    let mut system = katsura::<N, F>();
    system.pop();
    system
}

fn katsura_squared<const N: usize, F: KnownOrder>() -> System<N, F> {
    katsura::<N, F>().iter().map(|p| p * p).collect()
}

fn mq_overdetermined<const N: usize, F: KnownOrder>() -> System<N, F> {
    let mut system = mq_seeded::<N, F>(10);
    system.extend(mq_seeded::<N, F>(1));
    system
}

macro_rules! over {
    ($cases:ident, $name:expr, $n:literal, $graded:expr, $non_graded:expr, $build:ident;
     $($field:ty),+) => {$(
        $cases.push(case::<$n, $field>($name, $graded, $non_graded, $build::<$n, $field>));
    )+};
}

/// `N` seeded linear forms in `N` variables: the dispatch's `Linear` rule.
fn linear<const N: usize, F: KnownOrder>() -> System<N, F> {
    let mut state = 1 + N as u64;
    (0..N)
        .map(|_| {
            let terms: Vec<_> = (0..=N)
                .map(|i| {
                    let mut e = [0u32; N];
                    if i < N {
                        e[i] = 1;
                    }
                    state = state
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407);
                    (Monomial::new(&e), F::new(1 + (state >> 33) % 30000))
                })
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// Every case: the generators of `benchmark_systems`, the ladder's seeded MQ rungs, RFC §10.1's
/// constructions, dense quadratics and a linear system, at a small prime, a 31-bit prime and a
/// 64-bit prime, with GF(65521), BabyBear, Goldilocks and GF(2) on a subset. The tiers are by
/// measured cost; `Never` is a non-graded sweep known to pass the laptop budget at another field.
fn corpus() -> Vec<Case> {
    let mut c = Vec::new();
    // Under six variables: the `Small` rule.
    over!(c, "katsura-3", 3, Quick, Quick, katsura; Zp32003, Zp2147483647, Wide);
    over!(c, "katsura-4", 4, Quick, Quick, katsura;
        Zp32003, Zp2147483647, Wide, Zp65521, BabyBear, Goldilocks, Zp2);
    over!(c, "cyclic-4", 4, Quick, Quick, cyclic; Zp32003, Zp2147483647, Wide, Zp2);
    over!(c, "noon-4", 4, Nightly, Laptop, noon; Zp32003, Zp2147483647, Wide);
    over!(c, "reimer-4", 4, Quick, Nightly, reimer; Zp32003, Zp2147483647, Wide);
    over!(c, "katsura-4-minus-last", 4, Quick, Quick, katsura_minus_last; Zp32003, Goldilocks);
    over!(c, "katsura-4-squared", 4, Nightly, Laptop, katsura_squared; Zp32003, Goldilocks);
    over!(c, "katsura-5", 5, Quick, Nightly, katsura; Zp32003, Zp2147483647, Wide);
    over!(c, "cyclic-5", 5, Quick, Nightly, cyclic; Zp32003, Zp2147483647, Wide);
    over!(c, "eco-5", 5, Quick, Nightly, eco; Zp32003, Zp2147483647, Wide);
    over!(c, "noon-5", 5, Nightly, Laptop, noon; Zp32003, Zp2147483647, Wide);
    over!(c, "reimer-5", 5, Nightly, Laptop, reimer; Zp32003, Zp2147483647, Wide);
    // Six variables and up: the rules that choose between the engines.
    over!(c, "linear-6", 6, Quick, Quick, linear; Zp32003, Zp2147483647, Wide);
    over!(c, "katsura-6", 6, Quick, Nightly, katsura; Zp32003, Zp2147483647, Wide);
    over!(c, "katsura-6", 6, Nightly, Nightly, katsura; Zp65521, BabyBear, Goldilocks, Zp2);
    over!(c, "cyclic-6", 6, Quick, Nightly, cyclic; Zp2147483647);
    over!(c, "cyclic-6", 6, Nightly, Nightly, cyclic;
        Zp32003, Wide, Zp65521, BabyBear, Goldilocks, Zp2);
    over!(c, "eco-6", 6, Quick, Nightly, eco; Zp32003, Zp2147483647, Wide);
    over!(c, "eco-6", 6, Nightly, Nightly, eco; Zp65521, BabyBear, Goldilocks);
    // #1674: the `Packed` rule.
    over!(c, "eco-6", 6, Quick, Nightly, eco; Zp2);
    over!(c, "noon-6", 6, Nightly, Laptop, noon; Zp32003, Zp2147483647, Wide);
    over!(c, "reimer-6", 6, Nightly, Laptop, reimer; Zp32003, Zp2147483647, Wide);
    over!(c, "mq-random-6", 6, Quick, Laptop, mq_random; Zp32003);
    over!(c, "mq-random-6", 6, Quick, Never, mq_random; Zp2147483647, Wide);
    over!(c, "mq-random-6", 6, Nightly, Never, mq_random; Zp65521, BabyBear, Goldilocks, Zp2);
    over!(c, "mq-dense-6", 6, Nightly, Laptop, mq_dense; Zp32003);
    over!(c, "mq-dense-6", 6, Nightly, Never, mq_dense; Zp2147483647, Wide);
    over!(c, "katsura-7", 7, Nightly, Laptop, katsura; Zp32003);
    over!(c, "katsura-7", 7, Nightly, Never, katsura;
        Zp2147483647, Wide, Zp65521, BabyBear, Goldilocks, Zp2);
    over!(c, "cyclic-7", 7, Nightly, Laptop, cyclic; Zp32003);
    over!(c, "cyclic-7", 7, Nightly, Never, cyclic; Zp2147483647, Wide);
    over!(c, "cyclic-7", 7, Laptop, Never, cyclic; Zp65521, BabyBear, Goldilocks, Zp2);
    over!(c, "eco-7", 7, Nightly, Laptop, eco; Zp32003, Zp2147483647, Wide);
    over!(c, "noon-7", 7, Nightly, Laptop, noon; Zp32003, Zp2147483647, Wide);
    over!(c, "katsura-8", 8, Nightly, Laptop, katsura; Zp32003, Zp2147483647, Wide);
    over!(c, "katsura-8", 8, Nightly, Never, katsura; Zp65521, BabyBear, Goldilocks, Zp2);
    over!(c, "cyclic-8", 8, Laptop, Never, cyclic; Zp32003, Zp2147483647, Wide);
    over!(c, "eco-8", 8, Nightly, Laptop, eco; Zp32003, Zp2147483647, Wide);
    over!(c, "eco-8", 8, Nightly, Never, eco; Zp65521, BabyBear, Goldilocks, Zp2);
    over!(c, "noon-8", 8, Laptop, Never, noon; Zp32003, Zp2147483647, Wide);
    over!(c, "mq-dense-8", 8, Nightly, Laptop, mq_dense; Zp32003, Zp2147483647, Wide);
    over!(c, "katsura-9", 9, Nightly, Never, katsura; Zp32003, Zp2147483647, Wide);
    over!(c, "eco-9", 9, Nightly, Never, eco; Zp32003, Zp2147483647, Wide);
    over!(c, "noon-9", 9, Laptop, Never, noon; Zp32003, Zp2147483647, Wide);
    over!(c, "katsura-10", 10, Laptop, Never, katsura; Zp32003, Zp2147483647, Wide);
    over!(c, "eco-10", 10, Nightly, Never, eco; Zp32003, Zp2147483647, Wide);
    over!(c, "noon-10", 10, Laptop, Never, noon; Zp2147483647);
    over!(c, "mq-random-10", 10, Nightly, Never, mq_random; Zp32003, Zp2147483647, Wide);
    over!(c, "mq-random-10", 10, Laptop, Never, mq_random;
        Zp65521, BabyBear, Goldilocks, Zp2);
    over!(c, "mq-random-10-overdetermined", 10, Nightly, Laptop, mq_overdetermined;
        Zp32003, Goldilocks);
    over!(c, "mq-dense-10", 10, Laptop, Never, mq_dense; Zp32003, Zp2147483647, Wide);
    over!(c, "mq-witnessed-10", 10, Laptop, Never, mq_witnessed; Zp32003, Zp2147483647, Wide);
    // The benchmark rows a laptop reaches, at the development field.
    over!(c, "katsura-11", 11, Laptop, Never, katsura; Zp32003, Zp2147483647, Wide);
    over!(c, "eco-11", 11, Laptop, Never, eco; Zp32003, Zp2147483647, Wide);
    over!(c, "katsura-12", 12, Laptop, Never, katsura; Zp2147483647);
    over!(c, "eco-12", 12, Laptop, Never, eco; Zp2147483647);
    over!(c, "eco-13", 13, Laptop, Never, eco; Zp2147483647);
    c
}

fn jobs() -> usize {
    std::env::var("ZEEBRA_EQUALITY_JOBS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or_else(|| {
            let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
            (cpus / 4).clamp(1, 4)
        })
}

/// Runs `units` on [`jobs`] threads, in order of arrival.
fn in_parallel<T: Send>(units: Vec<Box<dyn FnOnce() -> T + Send + '_>>) -> Vec<T> {
    let total = units.len();
    let units: Vec<_> = units.into_iter().map(|u| Mutex::new(Some(u))).collect();
    let next = AtomicUsize::new(0);
    let done = Mutex::new(Vec::with_capacity(total));
    std::thread::scope(|scope| {
        for _ in 0..jobs().min(total.max(1)) {
            scope.spawn(|| loop {
                let index = next.fetch_add(1, Ordering::Relaxed);
                let Some(unit) = units.get(index) else { break };
                let unit = unit.lock().expect("unpoisoned").take().expect("taken once");
                let result = unit();
                done.lock().expect("unpoisoned").push((index, result));
            });
        }
    });
    let mut done = done.into_inner().expect("unpoisoned");
    done.sort_by_key(|(index, _)| *index);
    done.into_iter().map(|(_, result)| result).collect()
}

/// Every row of the cases whose tier is at most `tier`.
fn sweep(tier: Tier, wall: Option<Duration>, arm: Arm) -> Vec<Row> {
    let cases = corpus();
    let limits = F4Limits {
        max_wall_time: wall,
        ..F4Limits::default()
    };
    let mut units: Vec<Box<dyn FnOnce() -> Row + Send + '_>> = Vec::new();
    for case in &cases {
        let orders = GRADED
            .iter()
            .filter(|_| case.graded <= tier)
            .chain(NON_GRADED.iter().filter(|_| case.non_graded <= tier));
        for &label in orders {
            for workers in WORKERS {
                units.push(Box::new(move || (case.solve)(label, workers, limits, arm)));
            }
        }
    }
    in_parallel(units)
}

fn tally(rows: &[Row]) -> BTreeMap<Verdict, usize> {
    let mut counts = BTreeMap::new();
    for row in rows {
        *counts.entry(row.verdict()).or_insert(0) += 1;
    }
    counts
}

fn differences(rows: &[Row]) -> Vec<String> {
    rows.iter()
        .filter(|row| row.verdict() == Verdict::Different)
        .map(Row::tsv)
        .collect()
}

/// Which size limit a ladder tightens.
#[derive(Clone, Copy, Debug)]
enum Cap {
    Rows,
    Columns,
    LiveBytes,
    LiveNonzeros,
    BasisElements,
}

const CAPS: [Cap; 5] = [
    Cap::Rows,
    Cap::Columns,
    Cap::LiveBytes,
    Cap::LiveNonzeros,
    Cap::BasisElements,
];

impl Cap {
    fn limits(self, value: usize) -> F4Limits {
        let limits = F4Limits::default();
        match self {
            Self::Rows => F4Limits {
                max_matrix_rows: value,
                ..limits
            },
            Self::Columns => F4Limits {
                max_matrix_columns: value,
                ..limits
            },
            Self::LiveBytes => F4Limits {
                max_live_bytes: value,
                ..limits
            },
            Self::LiveNonzeros => F4Limits {
                max_live_nonzeros: value,
                ..limits
            },
            Self::BasisElements => F4Limits {
                max_basis_elements: Some(value),
                ..limits
            },
        }
    }
}

/// One limit at one value: what each engine returned, grevlex.
struct LimitCell {
    value: usize,
    row: Row,
}

/// Tightens `cap` from 1 upward by `factor` until both engines complete at two values running.
/// Panics on a wrong answer: a basis under a limit that is not the unlimited basis.
fn limit_ladder<const N: usize, F: KnownOrder>(
    instance: &str,
    system: &[MultivariatePolynomial<N, F>],
    cap: Cap,
    workers: usize,
    factor: usize,
) -> Vec<LimitCell> {
    let reference = compare(
        instance,
        system,
        "grevlex",
        workers,
        F4Limits::default(),
        Arm::Default,
    );
    assert_eq!(reference.verdict(), Verdict::Equal, "{instance} unlimited");
    let mut cells = Vec::new();
    let (mut value, mut complete) = (1usize, 0);
    while complete < 2 && value < 1 << 40 {
        let row = compare(
            instance,
            system,
            "grevlex",
            workers,
            cap.limits(value),
            Arm::Default,
        );
        for outcome in [&row.conventional, &row.adaptive] {
            if matches!(outcome, Outcome::Basis { .. }) {
                assert_eq!(
                    outcome, &reference.conventional,
                    "{instance} {cap:?} = {value}, {workers} workers: a wrong answer under a limit"
                );
            }
        }
        complete = if row.verdict() == Verdict::Equal {
            complete + 1
        } else {
            0
        };
        cells.push(LimitCell { value, row });
        value *= factor;
    }
    cells
}

/// A ladder as TSV: one line for each run of values with the same pair of outcomes.
fn ladder_lines(
    instance: &str,
    field: &str,
    cap: Cap,
    workers: usize,
    cells: &[LimitCell],
) -> Vec<String> {
    let class = |cell: &LimitCell| {
        let name = |outcome: &Outcome| match outcome {
            Outcome::Basis { .. } => "complete".to_string(),
            Outcome::Stop(name) => name.clone(),
        };
        (
            name(&cell.row.conventional),
            name(&cell.row.adaptive),
            cell.row.route.clone(),
        )
    };
    let mut lines = Vec::new();
    let mut start = 0;
    for end in 1..=cells.len() {
        if end == cells.len() || class(&cells[end]) != class(&cells[start]) {
            let (conventional, adaptive, route) = class(&cells[start]);
            lines.push(format!(
                "{instance}\t{field}\t{cap:?}\t{workers}\t{}\t{}\t{conventional}\t{adaptive}\t{route}",
                cells[start].value,
                cells[end - 1].value,
            ));
            start = end;
        }
    }
    lines
}

fn ladders<const N: usize, F: KnownOrder>(
    instance: &str,
    build: fn() -> System<N, F>,
    worker_counts: &[usize],
    factor: usize,
) -> Vec<String> {
    let system = build();
    let mut lines = Vec::new();
    for cap in CAPS {
        for &workers in worker_counts {
            let cells = limit_ladder(instance, &system, cap, workers, factor);
            lines.extend(ladder_lines(
                instance,
                &field_label::<F>(),
                cap,
                workers,
                &cells,
            ));
        }
    }
    lines
}

/// Conventional F4 and the forced signature engine on one grevlex input, as the dispatch would
/// configure each: batches, products and the largest matrix, as TSV lines. Panics if the two
/// bases differ.
fn route_work<const N: usize, F: KnownOrder>(
    instance: &str,
    system: &[MultivariatePolynomial<N, F>],
    workers: usize,
) -> Vec<String> {
    let adaptive = options(
        GradedEngine::Adaptive,
        workers,
        F4Limits::default(),
        Arm::Default,
    );
    let decided = signature_route(system, GREVLEX, &adaptive).expect("graded");
    let (basis, f4) = f4_reported(
        system,
        GREVLEX,
        &options(
            GradedEngine::Conventional,
            workers,
            F4Limits::default(),
            Arm::Default,
        ),
    );
    let basis = basis.expect("conventional F4 completes");
    let team = signature_team(&decided.features);
    let (forced, sig) = sig_f4_reported(system, GREVLEX, &signature_options::<F>(&adaptive, team));
    let head = format!(
        "{instance}\t{}\t{workers}\t{}",
        field_label::<F>(),
        route_label(&decided.route)
    );
    let conventional = format!(
        "{head}\tconventional\t{}\t{}\t{}\t{}x{}\t{}",
        f4.batches,
        f4.row_operations,
        f4.candidate_reduction.coefficient_products,
        f4.max_matrix_rows,
        f4.max_matrix_columns,
        basis.len(),
    );
    let signature = match forced {
        Ok(forced) => {
            assert_eq!(forced, basis, "{instance}: the forced signature basis");
            format!(
                "{head}\tsignature\t{}\t{}\t{}\t{}x{}\t{} ({} signature elements)",
                sig.batches,
                sig.coefficient_products,
                sig.interreduction_products,
                sig.max_matrix_rows,
                sig.max_matrix_columns,
                forced.len(),
                sig.signature_basis_elements,
            )
        }
        Err(error) => format!("{head}\tsignature\tstopped: {error:?}"),
    };
    vec![conventional, signature]
}

/// The quick tier: `Adaptive` returns conventional F4's basis on every row, under five orders at
/// 1 and 4 workers, and reports the route the dispatch decides.
#[test]
fn test_adaptive_equals_conventional_on_the_quick_corpus() {
    let rows = sweep(Quick, None, Arm::Default);
    assert!(rows.len() >= 80, "{} rows", rows.len());
    for row in &rows {
        assert_eq!(row.verdict(), Verdict::Equal, "{}", row.tsv());
    }
    let routed: Vec<&str> = rows.iter().map(|row| row.route.as_str()).collect();
    for route in [
        "Small",
        "Linear",
        "DegreeSpread",
        "Packed",
        "Signature",
        "Order",
        "-",
    ] {
        assert!(routed.contains(&route), "no {route} row");
    }
}

#[test]
fn measured_signature_rounds_keep_every_basis_on_the_quick_corpus() {
    let rows = sweep(Quick, None, Arm::Measured);
    assert!(rows.iter().any(|row| row.route == "Signature"));
    for row in rows {
        assert_eq!(row.verdict(), Verdict::Equal, "{}", row.tsv());
    }
}

/// #1805: with the three row-sized rules on, the quick tier still returns conventional F4's basis
/// on every row, so no digest moves with the switches.
#[test]
fn test_the_row_sized_rules_keep_every_basis_on_the_quick_corpus() {
    let rows = sweep(Quick, None, Arm::Rules);
    assert!(rows.len() >= 80, "{} rows", rows.len());
    for row in &rows {
        assert_eq!(row.verdict(), Verdict::Equal, "{}", row.tsv());
    }
}

/// #1805: the same on the nightly tier.
#[test]
#[ignore = "about a minute optimized; the nightly release job runs it"]
fn test_the_row_sized_rules_keep_every_basis_on_the_nightly_corpus() {
    for row in &sweep(Nightly, None, Arm::Rules) {
        assert_eq!(row.verdict(), Verdict::Equal, "{}", row.tsv());
    }
}

#[test]
fn gated_sweep_matches_the_quick_corpus() {
    let rows = sweep(Quick, None, Arm::GatedSweep);
    assert!(rows.len() >= 80);
    for row in &rows {
        assert_eq!(row.verdict(), Verdict::Equal, "{}", row.tsv());
    }
}

#[test]
#[ignore = "run optimized before changing the sweep gate"]
fn gated_sweep_matches_the_nightly_corpus() {
    for row in &sweep(Nightly, None, Arm::GatedSweep) {
        assert_eq!(row.verdict(), Verdict::Equal, "{}", row.tsv());
    }
}

/// #1843: with the small-prime lane under its reuse rule and the interreduction lane on, the
/// quick tier still returns conventional F4's basis on every row, so no digest moves with it.
#[test]
fn test_the_small_lane_rule_keeps_every_basis_on_the_quick_corpus() {
    let rows = sweep(Quick, None, Arm::SmallLane);
    assert!(rows.len() >= 80, "{} rows", rows.len());
    for row in &rows {
        assert_eq!(row.verdict(), Verdict::Equal, "{}", row.tsv());
    }
    // The arm is live: the options the dispatcher hands the signature engine take lane batches.
    let adaptive = options(
        GradedEngine::Adaptive,
        1,
        F4Limits::default(),
        Arm::SmallLane,
    );
    let system = katsura::<7, Zp32003>();
    let (basis, sig) = sig_f4_reported(
        &system,
        GREVLEX,
        &signature_options::<Zp32003>(&adaptive, 1),
    );
    assert!(basis.is_ok());
    assert!(sig.lane_batches > 0, "{} batches", sig.batches);
}

/// #1874: with the pair loop on the team, the quick tier still returns conventional F4's basis on
/// every row at 1 and 4 workers, so no digest moves with the switch.
#[test]
fn test_the_pairs_team_keeps_every_basis_on_the_quick_corpus() {
    let rows = sweep(Quick, None, Arm::PairsTeam);
    assert!(rows.len() >= 80, "{} rows", rows.len());
    for row in &rows {
        assert_eq!(row.verdict(), Verdict::Equal, "{}", row.tsv());
    }
    // The arm is live: the options the dispatcher hands the signature engine read blocks on a team.
    let adaptive = options(
        GradedEngine::Adaptive,
        4,
        F4Limits::default(),
        Arm::PairsTeam,
    );
    let system = katsura::<7, Zp32003>();
    let (basis, sig) = sig_f4_reported(
        &system,
        GREVLEX,
        &signature_options::<Zp32003>(&adaptive, 4),
    );
    assert!(basis.is_ok());
    assert!(sig.pairs_team_blocks > 0, "{} batches", sig.batches);
}

/// #1874: the same on the nightly tier.
#[test]
#[ignore = "about a minute optimized; run by hand before the pair loop's default changes"]
fn test_the_pairs_team_keeps_every_basis_on_the_nightly_corpus() {
    for row in &sweep(Nightly, None, Arm::PairsTeam) {
        assert_eq!(row.verdict(), Verdict::Equal, "{}", row.tsv());
    }
}

/// #1843: the same on the nightly tier, which holds Noon-4 to Noon-7 and dense MQ at GF(32003).
#[test]
#[ignore = "about a minute optimized; run by hand before the lane's default changes"]
fn test_the_small_lane_rule_keeps_every_basis_on_the_nightly_corpus() {
    for row in &sweep(Nightly, None, Arm::SmallLane) {
        assert_eq!(row.verdict(), Verdict::Equal, "{}", row.tsv());
    }
}

/// A size limit tightened from 1 upward on a signature-route input never yields a basis other
/// than the unlimited one under either engine, and both complete once the limit is loose.
#[test]
fn test_a_tightened_limit_is_a_stop_or_the_same_basis() {
    let lines = ladders::<6, Zp32003>("katsura-6", katsura, &[1], 8);
    assert!(
        lines.iter().any(|line| line.contains("\tTooMany")),
        "{lines:?}"
    );
    for cap in CAPS {
        let last = lines
            .iter()
            .rfind(|line| line.contains(&format!("\t{cap:?}\t")))
            .expect("a ladder for every limit");
        assert!(last.ends_with("complete\tcomplete\tSignature"), "{last}");
    }
}

/// The nightly tier: every row equal, the limit ladders free of wrong answers at 1 and 4 workers,
/// and the forced signature engine equal to conventional F4 on Cyclic-7 and on Eco-8 at GF(2),
/// which the dispatch refuses it (`DegreeSpread`, `Packed`).
#[test]
#[ignore = "about a minute optimized; the nightly release job runs it"]
fn test_adaptive_equals_conventional_on_the_nightly_corpus() {
    let rows = sweep(Nightly, None, Arm::Default);
    for row in &rows {
        assert_eq!(row.verdict(), Verdict::Equal, "{}", row.tsv());
    }
    ladders::<6, Zp32003>("katsura-6", katsura, &WORKERS, 2);
    ladders::<7, Zp2147483647>("eco-7", eco, &WORKERS, 2);
    ladders::<6, Wide>("noon-6", noon, &WORKERS, 2);
    route_work("cyclic-7", &cyclic::<7, Zp2147483647>(), 1);
    route_work("eco-8", &eco::<8, Zp2>(), 1);
}

fn write_out(name: &str, header: &str, lines: &[String]) {
    let Ok(directory) = std::env::var("ZEEBRA_EQUALITY_OUT") else {
        return;
    };
    std::fs::create_dir_all(&directory).expect("the output directory");
    let mut file = std::fs::File::create(format!("{directory}/{name}")).expect("an output file");
    writeln!(file, "{header}").expect("a write");
    for line in lines {
        writeln!(file, "{line}").expect("a write");
    }
}

/// The laptop sweep: no row differs. A stop on a size limit under one engine and a completion
/// under the other is recorded, not failed; so is a solve past the wall budget.
#[test]
#[ignore = "the full sweep: tens of CPU-minutes optimized, run by hand (see the file header)"]
fn test_the_laptop_sweep_finds_no_difference() {
    let wall = std::env::var("ZEEBRA_EQUALITY_WALL_S")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(120);
    let cases = corpus();
    let route_lines: Vec<String> = in_parallel(
        cases
            .iter()
            .map(|case| Box::new(|| (case.routes)()) as Box<dyn FnOnce() -> Vec<String> + Send>)
            .collect(),
    )
    .concat();
    write_out(
        "routes.tsv",
        "instance\tfield\torder\tw1\tw4\tw8\tw16\tvariables\tgenerators\tdegrees\tterms\tinfinity",
        &route_lines,
    );

    let rows = sweep(Laptop, Some(Duration::from_secs(wall)), Arm::Default);
    write_out(
        "rows.tsv",
        "instance\tfield\torder\tworkers\tverdict\troute\tconventional\tadaptive\tf4_batches\tadaptive_batches",
        &rows.iter().map(Row::tsv).collect::<Vec<_>>(),
    );
    println!(
        "{} cases, {} rows: {:?}",
        cases.len(),
        rows.len(),
        tally(&rows)
    );

    let mut limit_lines = Vec::new();
    limit_lines.extend(ladders::<6, Zp32003>("katsura-6", katsura, &WORKERS, 2));
    limit_lines.extend(ladders::<8, Zp32003>("katsura-8", katsura, &WORKERS, 2));
    limit_lines.extend(ladders::<8, Zp2147483647>(
        "katsura-8",
        katsura,
        &WORKERS,
        2,
    ));
    limit_lines.extend(ladders::<8, Wide>("katsura-8", katsura, &WORKERS, 2));
    limit_lines.extend(ladders::<7, Zp2147483647>("eco-7", eco, &WORKERS, 2));
    limit_lines.extend(ladders::<8, Zp2147483647>("eco-8", eco, &WORKERS, 2));
    limit_lines.extend(ladders::<6, Wide>("noon-6", noon, &WORKERS, 2));
    limit_lines.extend(ladders::<7, Zp2147483647>("noon-7", noon, &WORKERS, 2));
    limit_lines.extend(ladders::<8, Zp2147483647>(
        "mq-dense-8",
        mq_dense,
        &WORKERS,
        2,
    ));
    limit_lines.extend(ladders::<7, Zp2147483647>("cyclic-7", cyclic, &WORKERS, 2));
    limit_lines.extend(ladders::<5, Zp2147483647>(
        "katsura-5",
        katsura,
        &WORKERS,
        2,
    ));
    write_out(
        "limits.tsv",
        "instance\tfield\tlimit\tworkers\tfrom\tto\tconventional\tadaptive\troute",
        &limit_lines,
    );

    let mut work = Vec::new();
    for workers in [1, 4, 8] {
        work.extend(route_work("cyclic-7", &cyclic::<7, Zp32003>(), workers));
        work.extend(route_work(
            "cyclic-7",
            &cyclic::<7, Zp2147483647>(),
            workers,
        ));
        work.extend(route_work("cyclic-7", &cyclic::<7, Wide>(), workers));
        work.extend(route_work("cyclic-8", &cyclic::<8, Zp32003>(), workers));
        work.extend(route_work(
            "cyclic-8",
            &cyclic::<8, Zp2147483647>(),
            workers,
        ));
        work.extend(route_work("cyclic-8", &cyclic::<8, Wide>(), workers));
    }
    for workers in [1, 4, 8, 16] {
        work.extend(route_work(
            "mq-random-10",
            &mq_random::<10, Zp32003>(),
            workers,
        ));
        work.extend(route_work(
            "mq-random-10",
            &mq_random::<10, Zp2147483647>(),
            workers,
        ));
        work.extend(route_work(
            "mq-random-10",
            &mq_random::<10, Wide>(),
            workers,
        ));
        work.extend(route_work(
            "mq-random-10-overdetermined",
            &mq_overdetermined::<10, Zp32003>(),
            workers,
        ));
        work.extend(route_work(
            "mq-witnessed-10",
            &mq_witnessed::<10, Zp2147483647>(),
            workers,
        ));
    }
    // GF(2): the signature route leaves conventional F4's packed elimination unused.
    for workers in [1, 4] {
        work.extend(route_work("eco-8", &eco::<8, Zp2>(), workers));
        work.extend(route_work("mq-random-6", &mq_random::<6, Zp2>(), workers));
        work.extend(route_work("mq-random-10", &mq_random::<10, Zp2>(), workers));
    }
    write_out(
        "work.tsv",
        "instance\tfield\tworkers\troute\tengine\tbatches\tproducts\tsecond_products\tmax_matrix\tbasis",
        &work,
    );

    let different = differences(&rows);
    assert!(different.is_empty(), "{}", different.join("\n"));
}
