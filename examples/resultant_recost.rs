//! #2480: the bivariate resultant route re-costed per stage on today's kernels, beside the default
//! Gröbner route's counts, on synthetic pairs shaped like the corpus slices (M47 package R).
//!
//! ```text
//! cargo run --release --features research-work --example resultant_recost -- \
//!     --field m31|goldilocks|p32003 --degree D [--arm eliminant|points|grobner|all] \
//!     [--kernel dense|euclidean|half-gcd|all] [--early-termination off|on|both] \
//!     [--strategy lex|fglm|both] [--wall-s S] [--seed S] [--concurrency W]
//! ```
//!
//! One JSON line per arm. **Counts are the result; every `*_ns` field is a development figure**
//! from an unpinned laptop and is printed beside its count so a reader can see which stage the
//! count failed to explain.
//!
//! # The row
//!
//! Two random bivariate polynomials of total degree `D`, dense in that degree
//! (`random_bivariate_of_total_degree`), with one common point planted by moving each constant
//! term, so every arm has a verified point to reach and the two routes' point sets can be
//! compared. That is the shape the corpus rows of `resultant-elimination-findings.md` §3 had — degree `d`
//! in both variables, Sylvester order `2d`, proven bound `2d²`, observed resultant degree `d²` —
//! with `d = 3^rounds`. The corpus slices themselves (#2478) were not available when this was
//! written; the ladder `D = 3, 9, 27, 81` stands in for one to four rounds.
//!
//! # What is counted, and how
//!
//! No kernel on this route publishes a field-operation counter, so the eliminant's counts are
//! read off the shipped algorithms rather than measured inside them:
//!
//! - **dense kernel**: `crout_lu_pivoting`'s loops, replayed with counters and no arithmetic
//!   (`crout_ops`), which is exact for the order — the loop bounds do not depend on the data.
//! - **Euclidean and half-GCD kernels**: `exact_resultant` and `remainder_in_place` replayed
//!   with counters *and* the arithmetic (`euclid_ops`), on the pair specialized at the first
//!   sample points, since the remainder sequence's length depends on the data. The replica's
//!   value is asserted equal to the kernel's at every point it counts. Below the half-GCD
//!   crossover the half-GCD kernel *is* the Euclidean one, and the count says so.
//! - **specialization**: the forward-difference step is `deg c_j` additions per coefficient
//!   polynomial per sample, plus one table per polynomial per worker (`Specializer`).
//! - **validation**: the off-domain checks are dense whatever the kernel, by design.
//! - **the Newton tail** of the early stop: `s` subtractions at sample `s`.
//! - **interpolation**: above 64–128 points `lagrange_interpolate` takes the subproduct or
//!   transform tree, whose operation count is not read off here; the route and the wall are
//!   recorded and the stage is marked uncounted.
//!
//! The point route's later stages (roots, back-substitution, verification) have counts of
//! objects (roots, candidates, rejections) and walls, no field-operation counter; the record
//! says so. The Gröbner arm reads `linalg::work::measure`'s coefficient products (forward and
//! backward, per matrix), `F4Statistics`, `FglmStatistics` and `SolveStages`; nothing inside
//! the engines is added.

use std::time::{Duration, Instant};

use rand::{prelude::StdRng, SeedableRng};
use zeebra::{
    fields::{Zp18446744069414584321, Zp2147483647, Zp32003},
    grobner::{
        resultant::{
            bivariate_resultant_reference_with, random_bivariate_of_total_degree, resultant_points,
            DegreeSource, DeterminantKernel, EarlyTermination, ResultantOptions,
            ResultantPointOptions, ResultantPoints, ResultantStages,
        },
        solve_zero_dimensional_with_options, SolveOptions, SolveStrategy,
    },
    half_gcd_resultant_crossover_unstable,
    linalg::work::{measure, WorkReport},
    resultant_from_coefficients,
    util::{build_profile, Json},
    FiniteField, KnownOrder, Monomial, MultivariatePolynomial, Polynomial, UnivariatePolynomial,
};

/// Field operations, by kind. Products and inversions are what a cost model prices; additions
/// are kept apart because the forward-difference specialization turned products into them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Ops {
    products: u128,
    inversions: u128,
    additions: u128,
}

impl Ops {
    /// `x^e` by square-and-multiply, as `pow` costs it.
    fn pow(&mut self, e: usize) {
        if e >= 2 {
            let bits = usize::BITS - e.leading_zeros();
            self.products += u128::from(bits - 1) + u128::from(e.count_ones() - 1);
        }
    }

    fn scaled(self, by: u128) -> Self {
        Self {
            products: self.products * by,
            inversions: self.inversions * by,
            additions: self.additions * by,
        }
    }

    fn plus(self, other: Self) -> Self {
        Self {
            products: self.products + other.products,
            inversions: self.inversions + other.inversions,
            additions: self.additions + other.additions,
        }
    }

    fn json(&self) -> Json {
        Json::object([
            ("products", Json::int(self.products as i128)),
            ("inversions", Json::int(self.inversions as i128)),
            ("additions", Json::int(self.additions as i128)),
        ])
    }
}

/// The field operations of one dense Sylvester determinant of `order`, read off
/// `crout_lu_pivoting` and `Matrix::determinant`.
///
/// Column `j`: `i` multiply-adds for each row `i < j`, `j` for each row `i >= j`, one inverse of
/// the pivot and `order - j - 1` products below it; then the determinant's `2·order` products
/// along the diagonal. Exact, because no loop bound depends on the entries.
fn crout_ops(order: usize) -> Ops {
    let mut ops = Ops::default();
    for j in 0..order {
        for i in 0..j {
            ops.products += i as u128;
            ops.additions += i as u128 + 1;
        }
        for _ in j..order {
            ops.products += j as u128;
            ops.additions += j as u128 + 1;
        }
        ops.inversions += 1;
        ops.products += (order - j - 1) as u128;
    }
    ops.products += 2 * order as u128;
    ops
}

/// The closed form of [`crout_ops`]'s products, `n(n−1)(2n−1)/6 + n(n−1)/2 + 2n`: the `n³/3`
/// law every earlier note quotes, with its lower-order terms.
#[cfg(test)]
fn crout_products_closed_form(order: u128) -> u128 {
    order * (order - 1) * (2 * order - 1) / 6 + order * (order - 1) / 2 + 2 * order
}

fn trimmed<F: FiniteField>(coefficients: &[F]) -> Vec<F> {
    let mut out = coefficients.to_vec();
    while out.last().is_some_and(|c| c.is_zero()) {
        out.pop();
    }
    out
}

/// `resultant_from_coefficients` replayed with counters: the formal-degree corrections, then
/// `exact_resultant` over `remainder_in_place`. Returns the value so the caller can assert it
/// against the kernel's.
fn euclid_ops<F: FiniteField>(a: &[F], b: &[F], ops: &mut Ops) -> F {
    let (n, m) = (a.len() - 1, b.len() - 1);
    if m == 0 {
        ops.pow(n);
        return b[0].pow(n as u128);
    }
    if n == 0 {
        ops.pow(m);
        return a[0].pow(m as u128);
    }
    let a_true = trimmed(a);
    let b_true = trimmed(b);
    if a_true.is_empty() || b_true.is_empty() {
        return F::zero();
    }
    let (n_true, m_true) = (a_true.len() - 1, b_true.len() - 1);
    if n_true < n && m_true < m {
        return F::zero();
    }
    if n_true < n {
        let deficit = n - n_true;
        ops.pow(deficit);
        ops.products += 1;
        let corrected = b[m].pow(deficit as u128) * euclid_ops(&a_true, b, ops);
        return if (m * deficit) % 2 == 1 {
            -corrected
        } else {
            corrected
        };
    }
    if m_true < m {
        let deficit = m - m_true;
        ops.pow(deficit);
        ops.products += 1;
        return a[n].pow(deficit as u128) * euclid_ops(a, &b_true, ops);
    }
    exact_replica(&a_true, &b_true, ops)
}

/// `exact_resultant`, with every product, inversion and subtraction counted as it happens.
fn exact_replica<F: FiniteField>(a: &[F], b: &[F], ops: &mut Ops) -> F {
    let mut a = a.to_vec();
    let mut b = b.to_vec();
    let mut accumulated = F::one();
    if a.len() < b.len() {
        if ((a.len() - 1) * (b.len() - 1)) % 2 == 1 {
            accumulated = -accumulated;
        }
        std::mem::swap(&mut a, &mut b);
    }
    loop {
        let n = a.len() - 1;
        let m = b.len() - 1;
        if m == 0 {
            ops.pow(n);
            ops.products += 1;
            return accumulated * b[0].pow(n as u128);
        }
        if (n * m) % 2 == 1 {
            accumulated = -accumulated;
        }
        // `remainder_in_place`.
        ops.inversions += 1;
        let inverse = b[m].inverse();
        while a.len() > m {
            let top = a.len() - 1;
            ops.products += 1;
            let factor = a[top] * inverse;
            if !factor.is_zero() {
                for i in 0..=m {
                    ops.products += 1;
                    ops.additions += 1;
                    let value = factor * b[i];
                    a[top - m + i] -= value;
                }
            }
            a.pop();
            while a.last().is_some_and(|c| c.is_zero()) {
                a.pop();
            }
        }
        if a.is_empty() {
            return F::zero();
        }
        ops.pow(n - (a.len() - 1));
        ops.products += 1;
        accumulated *= b[m].pow((n - (a.len() - 1)) as u128);
        std::mem::swap(&mut a, &mut b);
    }
}

/// `f` as a polynomial in variable `eliminate` with coefficients in the other variable: what
/// `sylvester_setup` builds, rebuilt here because it is private to the route.
fn coefficients_in<F: FiniteField>(
    f: &MultivariatePolynomial<2, F>,
    eliminate: usize,
) -> Vec<UnivariatePolynomial<F>> {
    let keep = 1 - eliminate;
    let degree = f
        .terms()
        .keys()
        .map(|monomial| monomial.exponents()[eliminate] as usize)
        .max()
        .unwrap_or(0);
    let mut columns = vec![Vec::<F>::new(); degree + 1];
    for (monomial, coefficient) in f.terms() {
        let exponents = monomial.exponents();
        let column = &mut columns[exponents[eliminate] as usize];
        let other = exponents[keep] as usize;
        if column.len() <= other {
            column.resize(other + 1, F::zero());
        }
        column[other] += *coefficient;
    }
    columns
        .into_iter()
        .map(|c| {
            if c.is_empty() {
                <UnivariatePolynomial<F> as Polynomial<F>>::zero()
            } else {
                UnivariatePolynomial::new(&c)
            }
        })
        .collect()
}

/// The sum of the coefficient polynomials' degrees: the additions one forward-difference step of
/// the specialization costs per sample, and the products one Horner specialization costs.
fn coefficient_degree_sum<F: FiniteField>(c: &[UnivariatePolynomial<F>]) -> u128 {
    c.iter()
        .map(|p| if p.is_zero() { 0 } else { p.degree() as u128 })
        .sum()
}

/// The products and subtractions of building one forward-difference table per coefficient
/// polynomial: `e + 1` Horner evaluations of degree `e`, then `e(e+1)/2` differences.
fn difference_table_ops<F: FiniteField>(c: &[UnivariatePolynomial<F>]) -> Ops {
    let mut ops = Ops::default();
    for p in c {
        if p.is_zero() {
            continue;
        }
        let e = p.degree() as u128;
        ops.products += e * (e + 1);
        ops.additions += e * (e + 1) + e * (e + 1) / 2;
    }
    ops
}

/// The field named on the command line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Field {
    /// `2^31 − 1` at 64-bit storage, the 31-bit prime `points_tests.rs` uses.
    M31,
    /// Goldilocks, `2^64 − 2^32 + 1`.
    Goldilocks,
    /// 32 003, a 15-bit prime: the smallest in the crate with room for the degree-81 row's
    /// 13 123 samples and its 8 off-domain points.
    P32003,
}

impl Field {
    fn name(self) -> &'static str {
        match self {
            Self::M31 => "m31",
            Self::Goldilocks => "goldilocks",
            Self::P32003 => "p32003",
        }
    }
}

fn parse_field(s: &str) -> Field {
    match s {
        "m31" => Field::M31,
        "goldilocks" => Field::Goldilocks,
        "p32003" => Field::P32003,
        other => panic!("--field takes m31, goldilocks or p32003, not {other}"),
    }
}

fn parse_kernels(s: &str) -> Vec<DeterminantKernel> {
    match s {
        "dense" => vec![DeterminantKernel::Dense],
        "euclidean" => vec![DeterminantKernel::Euclidean],
        "half-gcd" => vec![DeterminantKernel::HalfGcd],
        "all" => vec![
            DeterminantKernel::Dense,
            DeterminantKernel::Euclidean,
            DeterminantKernel::HalfGcd,
        ],
        other => panic!("--kernel takes dense, euclidean, half-gcd or all, not {other}"),
    }
}

fn parse_early(s: &str) -> Vec<bool> {
    match s {
        "off" => vec![false],
        "on" => vec![true],
        "both" => vec![false, true],
        other => panic!("--early-termination takes off, on or both, not {other}"),
    }
}

fn parse_strategies(s: &str) -> Vec<SolveStrategy> {
    match s {
        "lex" => vec![SolveStrategy::DirectLexF4],
        "fglm" => vec![SolveStrategy::GrevlexF4ThenFglm],
        "both" => vec![SolveStrategy::DirectLexF4, SolveStrategy::GrevlexF4ThenFglm],
        other => panic!("--strategy takes lex, fglm or both, not {other}"),
    }
}

/// Everything the command line said.
struct Args {
    field: Field,
    degree: u32,
    arms: Vec<&'static str>,
    kernels: Vec<DeterminantKernel>,
    early: Vec<bool>,
    strategies: Vec<SolveStrategy>,
    wall: Duration,
    seed: u64,
    concurrency: usize,
    argv: Vec<String>,
}

fn parse_args() -> Args {
    let argv: Vec<String> = std::env::args().collect();
    let value = |flag: &str| -> Option<String> {
        let at = argv.iter().position(|a| a == flag)?;
        argv.get(at + 1).cloned()
    };
    let field = parse_field(&value("--field").expect("--field is required"));
    let degree: u32 = value("--degree")
        .expect("--degree is required")
        .parse()
        .expect("--degree takes an integer");
    assert!(degree >= 1, "a degree-0 pair has no resultant to take");
    let arms = match value("--arm").as_deref().unwrap_or("all") {
        "eliminant" => vec!["eliminant"],
        "points" => vec!["points"],
        "grobner" => vec!["grobner"],
        "all" => vec!["eliminant", "points", "grobner"],
        other => panic!("--arm takes eliminant, points, grobner or all, not {other}"),
    };
    Args {
        field,
        degree,
        arms,
        kernels: parse_kernels(value("--kernel").as_deref().unwrap_or("all")),
        early: parse_early(value("--early-termination").as_deref().unwrap_or("both")),
        strategies: parse_strategies(value("--strategy").as_deref().unwrap_or("both")),
        wall: Duration::from_secs(
            value("--wall-s").map_or(600, |s| s.parse().expect("--wall-s takes seconds")),
        ),
        seed: value("--seed").map_or(0, |s| s.parse().expect("--seed takes an integer")),
        concurrency: value("--concurrency")
            .map_or(1, |s| s.parse().expect("--concurrency takes an integer"))
            .max(1),
        argv,
    }
}

/// The row: the pair, with one point planted.
fn row<F: KnownOrder>(degree: u32, seed: u64) -> (Vec<MultivariatePolynomial<2, F>>, [F; 2]) {
    let mut rng = StdRng::seed_from_u64(seed ^ (u64::from(degree) << 32) ^ 0x2480);
    let f = random_bivariate_of_total_degree::<F, _>(degree, &mut rng);
    let g = random_bivariate_of_total_degree::<F, _>(degree, &mut rng);
    let point = [F::random(&mut rng), F::random(&mut rng)];
    let plant = |p: &MultivariatePolynomial<2, F>| {
        p - &MultivariatePolynomial::new(&[(Monomial::one(), p.eval(&point))])
    };
    (vec![plant(&f), plant(&g)], point)
}

fn point_strings<F: KnownOrder>(points: &[[F; 2]]) -> Vec<String> {
    let mut out: Vec<String> = points
        .iter()
        .map(|p| format!("({}, {})", p[0], p[1]))
        .collect();
    out.sort();
    out.dedup();
    out
}

fn kernel_name(kernel: DeterminantKernel) -> &'static str {
    match kernel {
        DeterminantKernel::Dense => "dense",
        DeterminantKernel::Euclidean => "euclidean",
        DeterminantKernel::HalfGcd => "half-gcd",
    }
}

fn degree_source_json(source: DegreeSource) -> Json {
    let (kind, degree) = match source {
        DegreeSource::Proven => ("proven", None),
        DegreeSource::PredictionHeld { degree } => ("prediction-held", Some(degree)),
        DegreeSource::PredictionFalsified { degree } => ("prediction-falsified", Some(degree)),
        DegreeSource::EarlyStopHeld { degree } => ("early-stop-held", Some(degree)),
        DegreeSource::EarlyStopFalsified { degree } => ("early-stop-falsified", Some(degree)),
    };
    Json::object([
        ("kind", Json::string(kind)),
        ("degree", degree.map_or(Json::Null, Json::size)),
    ])
}

/// Which recovery `lagrange_interpolate` runs at `points`: the quadratic Lagrange solve up to
/// the subproduct-tree crossover (64 points at 4-byte elements, 128 above), then the tree, whose
/// products go to the transform when the field has a root of unity for the domain.
fn interpolation_route<F: FiniteField>(points: usize) -> &'static str {
    let crossover = if std::mem::size_of::<F>() <= 4 {
        64
    } else {
        128
    };
    if points <= crossover {
        return "quadratic-lagrange";
    }
    let log = (points + 1).next_power_of_two().trailing_zeros();
    if F::transform_root_of_unity(log).is_some() {
        "transform-tree"
    } else {
        "karatsuba-tree"
    }
}

/// The eliminant's hand counts for one run.
struct EliminantCounts {
    per_sample: Ops,
    per_sample_method: String,
    per_sample_spread: Option<(u128, u128)>,
    sampling: Ops,
    validation: Ops,
    newton_tail_subtractions: u128,
}

fn count_eliminant<F: FiniteField>(
    fc: &[UnivariatePolynomial<F>],
    gc: &[UnivariatePolynomial<F>],
    kernel: DeterminantKernel,
    stages: &ResultantStages,
    early: bool,
    concurrency: usize,
) -> EliminantCounts {
    let order = stages.matrix_order;
    let samples = stages.samples as u128;
    let specialization_additions = coefficient_degree_sum(fc) + coefficient_degree_sum(gc);
    let tables = difference_table_ops(fc)
        .plus(difference_table_ops(gc))
        .scaled(concurrency as u128);

    let (per_sample, method, spread) = match kernel {
        DeterminantKernel::Dense => (
            crout_ops(order),
            "crout_lu_pivoting loop count at the Sylvester order".to_string(),
            None,
        ),
        DeterminantKernel::Euclidean | DeterminantKernel::HalfGcd => {
            // The remainder sequence's length depends on the data, so the replica runs on the
            // pair specialized at the first sample points, as the route specializes them.
            let probe = stages.samples.min(16);
            let mut total = Ops::default();
            let mut lo = u128::MAX;
            let mut hi = 0u128;
            for i in 0..probe {
                let at = F::new(i as u64);
                let a: Vec<F> = fc.iter().map(|c| c.eval(&at)).collect();
                let b: Vec<F> = gc.iter().map(|c| c.eval(&at)).collect();
                let mut ops = Ops::default();
                let value = euclid_ops(&a, &b, &mut ops);
                assert_eq!(
                    value,
                    resultant_from_coefficients(&a, &b),
                    "the counting replica must agree with the kernel"
                );
                lo = lo.min(ops.products);
                hi = hi.max(ops.products);
                total = total.plus(ops);
            }
            let probe = probe as u128;
            let mean = Ops {
                products: total.products.div_ceil(probe),
                inversions: total.inversions.div_ceil(probe),
                additions: total.additions.div_ceil(probe),
            };
            let crossover = half_gcd_resultant_crossover_unstable::<F>();
            let method = if kernel == DeterminantKernel::HalfGcd && order / 2 <= crossover {
                format!(
                    "exact_resultant replica, mean of {probe} sample points; the half-GCD kernel \
                     is the Euclidean one below its crossover ({crossover})"
                )
            } else if kernel == DeterminantKernel::HalfGcd {
                format!(
                    "exact_resultant replica, mean of {probe} sample points — NOT the half-GCD \
                     path, which the pair's degree reaches (crossover {crossover}); uncounted"
                )
            } else {
                format!("exact_resultant replica, mean of {probe} sample points")
            };
            (mean, method, Some((lo, hi)))
        }
    };

    let mut sampling = per_sample.scaled(samples).plus(tables);
    sampling.additions += specialization_additions * samples;

    // Off-domain checks: Horner specialization (the points are not a progression) and a dense
    // determinant, whatever the kernel.
    let checks = stages.off_domain_checks as u128;
    let mut validation = crout_ops(order).scaled(checks);
    validation.products += specialization_additions * checks;
    validation.additions += specialization_additions * checks;

    let newton_tail_subtractions = if early {
        samples * (samples.saturating_sub(1)) / 2
    } else {
        0
    };

    EliminantCounts {
        per_sample,
        per_sample_method: method,
        per_sample_spread: spread,
        sampling,
        validation,
        newton_tail_subtractions,
    }
}

fn stages_json<F: FiniteField>(stages: &ResultantStages) -> Json {
    Json::object([
        ("matrix_order", Json::size(stages.matrix_order)),
        ("degree_bound", Json::size(stages.degree_bound)),
        ("samples", Json::size(stages.samples)),
        ("concurrency", Json::size(stages.concurrency)),
        ("degree_source", degree_source_json(stages.degree_source)),
        ("off_domain_checks", Json::size(stages.off_domain_checks)),
        (
            "interpolation_route",
            Json::string(interpolation_route::<F>(stages.samples)),
        ),
        ("sampling_ns", Json::nanos(stages.sampling)),
        ("interpolation_ns", Json::nanos(stages.interpolation)),
        ("validation_ns", Json::nanos(stages.validation)),
        ("elapsed_ns", Json::nanos(stages.elapsed())),
    ])
}

fn common_fields(args: &Args, arm: &str, p: u128) -> Vec<(&'static str, Json)> {
    vec![
        ("schema", Json::string("resultant-recost-v1")),
        ("arm", Json::string(arm.to_string())),
        ("field", Json::string(args.field.name())),
        ("p", Json::int(p as i128)),
        ("degree", Json::size(args.degree as usize)),
        ("seed", Json::int(i128::from(args.seed))),
        ("build", Json::string(build_profile())),
        (
            "argv",
            Json::Array(args.argv.iter().cloned().map(Json::string).collect()),
        ),
    ]
}

fn field_order<F: KnownOrder>() -> u128 {
    F::order_u128().expect("every field here fits a u128")
}

fn eliminant_arm<F: KnownOrder + Send + Sync + std::fmt::Display>(
    args: &Args,
    pair: &[MultivariatePolynomial<2, F>],
    kernel: DeterminantKernel,
    early: bool,
) -> Json {
    let mut options = ResultantOptions::with_concurrency(args.concurrency).with_kernel(kernel);
    if early {
        options = options.with_early_termination(EarlyTermination::default());
    }
    let started = Instant::now();
    let (eliminant, stages) = bivariate_resultant_reference_with(&pair[0], &pair[1], 1, options)
        .expect("a dense pair has a resultant");
    let wall = started.elapsed();
    let fc = coefficients_in(&pair[0], 1);
    let gc = coefficients_in(&pair[1], 1);
    let counts = count_eliminant(&fc, &gc, kernel, &stages, early, args.concurrency);

    let mut fields = common_fields(args, "eliminant", field_order::<F>());
    fields.extend([
        ("kernel", Json::string(kernel_name(kernel))),
        ("early_termination", Json::Bool(early)),
        ("eliminant_degree", Json::size(eliminant.degree() as usize)),
        ("stages", stages_json::<F>(&stages)),
        ("wall_ns", Json::nanos(wall)),
        (
            "counts",
            Json::object([
                ("per_sample", counts.per_sample.json()),
                ("per_sample_method", Json::string(counts.per_sample_method)),
                (
                    "per_sample_products_spread",
                    match counts.per_sample_spread {
                        Some((lo, hi)) => {
                            Json::Array(vec![Json::int(lo as i128), Json::int(hi as i128)])
                        }
                        None => Json::Null,
                    },
                ),
                ("sampling", counts.sampling.json()),
                ("validation", counts.validation.json()),
                (
                    "newton_tail_subtractions",
                    Json::int(counts.newton_tail_subtractions as i128),
                ),
                (
                    "interpolation",
                    Json::string("uncounted: subproduct/transform tree above the crossover"),
                ),
            ]),
        ),
    ]);
    Json::object(fields)
}

fn points_arm<F: KnownOrder + Send + Sync + std::fmt::Display>(
    args: &Args,
    pair: &[MultivariatePolynomial<2, F>],
    planted: &[F; 2],
) -> Json {
    // The cheapest configuration this instrument measured on the eliminant: the later stages
    // are what this arm is for, and they do not depend on how the eliminant was sampled.
    let resultant = ResultantOptions::with_concurrency(args.concurrency)
        .with_kernel(DeterminantKernel::Euclidean)
        .with_early_termination(EarlyTermination::default());
    let options = ResultantPointOptions::default()
        .with_resultant(resultant)
        .eliminating(1);
    let started = Instant::now();
    let report = resultant_points(pair, &options, &mut StdRng::seed_from_u64(args.seed))
        .expect("a dense pair with a planted point");
    let wall = started.elapsed();
    let (outcome, points) = match &report.outcome {
        ResultantPoints::Verified(points) => ("verified", point_strings(points)),
        ResultantPoints::NoBaseFieldPoint => ("no-base-field-point", Vec::new()),
        ResultantPoints::Inconsistent => ("inconsistent", Vec::new()),
        ResultantPoints::Stopped(_) => ("stopped", Vec::new()),
    };
    let planted_found = points.contains(&format!("({}, {})", planted[0], planted[1]));
    let c = &report.counts;
    let mut fields = common_fields(args, "points", field_order::<F>());
    fields.extend([
        ("kernel", Json::string("euclidean")),
        ("early_termination", Json::Bool(true)),
        ("outcome", Json::string(outcome)),
        ("planted_found", Json::Bool(planted_found)),
        (
            "points",
            Json::Array(points.iter().cloned().map(Json::string).collect()),
        ),
        (
            "stages",
            report
                .stages
                .as_ref()
                .map_or(Json::Null, |s| stages_json::<F>(s)),
        ),
        (
            "later_stages",
            Json::object([
                ("eliminant_degree", Json::size(c.eliminant_degree)),
                ("roots", Json::size(c.roots)),
                ("empty_fibres", Json::size(c.empty_fibres)),
                ("candidates", Json::size(c.candidates)),
                ("rejected", Json::size(c.rejected)),
                ("verified", Json::size(c.verified)),
                ("root_finding_ns", Json::nanos(c.root_finding)),
                ("back_substitution_ns", Json::nanos(c.back_substitution)),
                ("verification_ns", Json::nanos(c.verification)),
                (
                    "field_operation_counter",
                    Json::string(
                        "none: roots is gcd(f, x^q − x) by pow_mod then equal-degree splitting; \
                         what would be counted is the ⌈log2 q⌉ modular squarings of degree D \
                         and the gcds, each a product plus a remainder",
                    ),
                ),
            ]),
        ),
        ("wall_ns", Json::nanos(wall)),
    ]);
    Json::object(fields)
}

fn work_json(report: &WorkReport) -> Json {
    let mut forward = 0u128;
    let mut backward = 0u128;
    let mut applications = 0u128;
    for batch in &report.batches {
        forward += batch.forward.coefficient_products as u128;
        backward += batch.backward.coefficient_products as u128;
        applications +=
            (batch.forward.pivot_applications + batch.backward.pivot_applications) as u128;
    }
    let outside = report.outside_batch.forward.coefficient_products as u128
        + report.outside_batch.backward.coefficient_products as u128;
    Json::object([
        ("matrices", Json::size(report.batches.len())),
        ("forward_products", Json::int(forward as i128)),
        ("backward_products", Json::int(backward as i128)),
        ("outside_batch_products", Json::int(outside as i128)),
        ("pivot_applications", Json::int(applications as i128)),
        (
            "coverage",
            Json::string("sparse and adaptive elimination; DenseRows arithmetic is not observed"),
        ),
    ])
}

fn grobner_arm<F: KnownOrder + Send + Sync + std::fmt::Display>(
    args: &Args,
    pair: &[MultivariatePolynomial<2, F>],
    planted: &[F; 2],
    strategy: SolveStrategy,
) -> Json {
    let mut options = SolveOptions::with_strategy(strategy);
    options.measure_stages = true;
    options.f4.limits.max_wall_time = Some(args.wall);
    let started = Instant::now();
    let (result, work) = measure(|| {
        solve_zero_dimensional_with_options(pair, &mut StdRng::seed_from_u64(args.seed), &options)
    });
    let wall = started.elapsed();
    let strategy_name = match strategy {
        SolveStrategy::DirectLexF4 => "direct-lex",
        SolveStrategy::GrevlexF4ThenFglm => "grevlex-fglm",
    };
    let mut fields = common_fields(args, "grobner", field_order::<F>());
    fields.push(("strategy", Json::string(strategy_name)));
    fields.push(("wall_ns", Json::nanos(wall)));
    fields.push(("work", work_json(&work)));
    match result {
        Ok((points, statistics)) => {
            let points = point_strings(&points);
            let planted_found = points.contains(&format!("({}, {})", planted[0], planted[1]));
            let f4 = statistics.f4.as_ref().map_or(Json::Null, |f4| {
                Json::object([
                    ("batches", Json::size(f4.common.batches)),
                    ("pairs_reduced", Json::size(f4.pairs_reduced)),
                    ("max_matrix_rows", Json::size(f4.common.max_matrix_rows)),
                    (
                        "max_matrix_columns",
                        Json::size(f4.common.max_matrix_columns),
                    ),
                    ("max_pair_degree", Json::int(f4.max_pair_degree)),
                    (
                        "candidate_products",
                        Json::size(f4.candidate_reduction.coefficient_products),
                    ),
                ])
            });
            let fglm = statistics.fglm.as_ref().map_or(Json::Null, |fglm| {
                let d = fglm.quotient_dimension as u128;
                Json::object([
                    (
                        "route",
                        Json::string(format!("{:?}", fglm.conversion_route)),
                    ),
                    ("quotient_dimension", Json::size(fglm.quotient_dimension)),
                    ("operator_entries", Json::size(fglm.operator_entries)),
                    ("operators_built", Json::size(fglm.operators_built)),
                    ("span_row_operations", Json::size(fglm.span_row_operations)),
                    (
                        "span_entry_operations",
                        Json::int((fglm.span_row_operations as u128 * 2 * d) as i128),
                    ),
                    ("wiedemann_products", Json::size(fglm.wiedemann_products)),
                    (
                        "wiedemann_entry_operations",
                        Json::int(
                            (fglm.wiedemann_products as u128 * fglm.operator_entries as u128
                                / (fglm.operators_built.max(1) as u128))
                                as i128,
                        ),
                    ),
                    ("batches", Json::size(fglm.batches.batches)),
                ])
            });
            let stages = statistics.stages.as_ref().map_or(Json::Null, |s| {
                Json::object([
                    ("basis_ns", Json::nanos(s.basis)),
                    ("operators_ns", Json::nanos(s.operators)),
                    ("sequence_ns", Json::nanos(s.sequence)),
                    ("dependence_ns", Json::nanos(s.dependence)),
                    ("extraction_ns", Json::nanos(s.extraction)),
                    ("check_ns", Json::nanos(s.check)),
                ])
            });
            fields.extend([
                ("status", Json::string("ok")),
                ("solutions", Json::size(statistics.solutions)),
                ("planted_found", Json::Bool(planted_found)),
                (
                    "points",
                    Json::Array(points.into_iter().map(Json::string).collect()),
                ),
                (
                    "lex_basis_elements",
                    Json::size(statistics.lex_basis_elements),
                ),
                ("branches", Json::size(statistics.branches)),
                ("f4", f4),
                ("fglm", fglm),
                ("stages", stages),
                (
                    "extraction_counter",
                    Json::string(
                        "none under the default eager extraction; RootStreamCounters (pow_mods, \
                         gcds, splits) exist under RootExtraction::Lazy",
                    ),
                ),
            ]);
        }
        Err(error) => {
            fields.extend([
                ("status", Json::string("error")),
                ("error", Json::string(error.to_string())),
            ]);
        }
    }
    Json::object(fields)
}

fn run<F: KnownOrder + Send + Sync + std::fmt::Display>(args: &Args) {
    let (pair, planted) = row::<F>(args.degree, args.seed);
    for arm in &args.arms {
        match *arm {
            "eliminant" => {
                for &kernel in &args.kernels {
                    for &early in &args.early {
                        emit(eliminant_arm(args, &pair, kernel, early));
                    }
                }
            }
            "points" => emit(points_arm(args, &pair, &planted)),
            "grobner" => {
                for &strategy in &args.strategies {
                    emit(grobner_arm(args, &pair, &planted, strategy));
                }
            }
            _ => unreachable!(),
        }
    }
}

fn emit(json: Json) {
    println!("{}", json.to_json().replace('\n', ""));
}

fn main() {
    let args = parse_args();
    match args.field {
        Field::M31 => run::<Zp2147483647>(&args),
        Field::Goldilocks => run::<Zp18446744069414584321>(&args),
        Field::P32003 => run::<Zp32003>(&args),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zeebra::{fields::Zp2147483647, One, Zero};

    type F = Zp2147483647;

    /// The loop count equals the `n³/3` closed form with its lower-order terms, at every order a
    /// row on the ladder has and one that none has.
    #[test]
    fn test_crout_loop_count_matches_the_closed_form() {
        for order in [2usize, 6, 18, 54, 162, 163] {
            assert_eq!(
                crout_ops(order).products,
                crout_products_closed_form(order as u128)
            );
            assert_eq!(crout_ops(order).inversions, order as u128);
        }
    }

    /// The Euclidean replica returns the kernel's value on random pairs and on the three
    /// specialization-trap shapes, and its product count is about `d²` for a generic pair.
    #[test]
    fn test_euclid_replica_agrees_with_the_kernel_and_counts_quadratically() {
        let mut rng = StdRng::seed_from_u64(7);
        for degree in [3u32, 9, 27] {
            let a: Vec<F> = (0..=degree).map(|_| F::random(&mut rng)).collect();
            let b: Vec<F> = (0..=degree).map(|_| F::random(&mut rng)).collect();
            let mut ops = Ops::default();
            assert_eq!(
                euclid_ops(&a, &b, &mut ops),
                resultant_from_coefficients(&a, &b)
            );
            let d = u128::from(degree);
            // Each step reduces a degree-`k+1` polynomial by a degree-`k` one: `2(k+1)` products
            // and one more for the leading-coefficient power, summed over `k`.
            assert!(ops.products >= d * d && ops.products <= 2 * d * d + 6 * d + 6);
            assert_eq!(ops.inversions, d);
        }
        // A vanishing leading coefficient on either side, and on both.
        let mut a: Vec<F> = (0..=4).map(|_| F::random(&mut rng)).collect();
        let mut b: Vec<F> = (0..=4).map(|_| F::random(&mut rng)).collect();
        a[4] = F::zero();
        let mut ops = Ops::default();
        assert_eq!(
            euclid_ops(&a, &b, &mut ops),
            resultant_from_coefficients(&a, &b)
        );
        b[4] = F::zero();
        assert_eq!(
            euclid_ops(&a, &b, &mut ops),
            resultant_from_coefficients(&a, &b)
        );
        a[4] = F::one();
        assert_eq!(
            euclid_ops(&a, &b, &mut ops),
            resultant_from_coefficients(&a, &b)
        );
    }

    /// The planted point is a common root, the pair has the degrees the shape claims, and the
    /// coefficient extraction gives a Sylvester order of `2d`.
    #[test]
    fn test_the_row_has_the_corpus_shape_and_a_planted_point() {
        let (pair, point) = row::<F>(9, 1);
        assert!(pair.iter().all(|p| p.eval(&point).is_zero()));
        let fc = coefficients_in(&pair[0], 1);
        let gc = coefficients_in(&pair[1], 1);
        assert_eq!(fc.len() + gc.len() - 2, 18);
        // Coefficient `j` of `y^j` has degree `9 - j` in `x`: the total-degree triangle.
        assert_eq!(coefficient_degree_sum(&fc), 45);
        assert_eq!(coefficient_degree_sum(&gc), 45);
    }

    #[test]
    fn test_pow_is_costed_by_square_and_multiply() {
        let mut ops = Ops::default();
        ops.pow(1);
        assert_eq!(ops.products, 0);
        ops.pow(2);
        assert_eq!(ops.products, 1);
        ops.pow(81); // 1010001: 6 squarings and 2 multiplications
        assert_eq!(ops.products, 9);
    }
}
