//! Tests of the early-terminating interpolation (#2481).
//!
//! Every test here is differential against the proven-bound route: the polynomial must be the
//! same, and the sample count is asserted, not only the result. The corpus rows of #2478 were not
//! available when these were written, so the rows are random pairs: dense bidegree pairs, whose
//! resultant attains the bound and must not stop early, and total-degree pairs, whose resultant
//! has exactly half the bound's degree. [`early_termination_row`] is the hook a corpus row plugs
//! into.

use rand::{rngs::StdRng, SeedableRng};

use super::{
    bivariate_resultant_predicted, bivariate_resultant_reference_with, random_bivariate,
    random_bivariate_of_total_degree, DegreeSource, DeterminantKernel, EarlyTermination,
    NewtonTail, ResultantError, ResultantOptions, ResultantRoute, ResultantStages,
};
use crate::{
    fields::{PrimeFieldElement64, Zp13, Zp541},
    poly::{Polynomial, UnivariatePolynomial},
    FiniteField, MultivariatePolynomial, Zero,
};

/// KoalaBear at 64-bit storage.
type Koala = PrimeFieldElement64<2_130_706_433>;
type Zp101 = PrimeFieldElement64<101>;
type Zp65537 = PrimeFieldElement64<65537>;
const VARS: [&str; 2] = ["x", "y"];

/// What one row of the determinants-saved table says.
#[derive(Clone, Copy, Debug)]
struct RowReport {
    /// `n·deg_x(f) + m·deg_x(g)`.
    bound: usize,
    /// Degree of the resultant the proven route returned.
    observed: usize,
    /// Determinants the early-terminating route evaluated, checks excluded.
    samples: usize,
    /// Dense determinants spent on the off-domain check.
    checks: usize,
    source: DegreeSource,
}

impl RowReport {
    /// Determinants the stop saved against the proven count, net of the checks it paid for.
    fn saved(&self) -> i64 {
        (self.bound as i64 + 1) - self.samples as i64 - self.checks as i64
    }
}

/// One row, both routes, asserted equal: the hook the #2478 corpus rows plug into.
///
/// `pair` is the two polynomials of a two-variable slice, `eliminate` the variable the resultant
/// removes. Asserts the early-terminating polynomial equals the proven one and that the sample
/// count is what the rule and the observed degree predict, then returns the row for the table.
fn early_termination_row<F: FiniteField + Send + Sync>(
    pair: &[MultivariatePolynomial<2, F>],
    eliminate: usize,
    rule: EarlyTermination,
    checks: usize,
) -> Result<RowReport, ResultantError> {
    assert_eq!(pair.len(), 2, "a slice row is a pair");
    let (f, g) = (&pair[0], &pair[1]);
    let plain = ResultantOptions::default()
        .with_kernel(DeterminantKernel::Euclidean)
        .with_off_domain_checks(checks);
    let (proven, proven_stages) = bivariate_resultant_reference_with(f, g, eliminate, plain)?;
    let (early, stages) =
        bivariate_resultant_reference_with(f, g, eliminate, plain.with_early_termination(rule))?;
    assert_eq!(
        early, proven,
        "the early stop must return the same resultant"
    );
    assert_eq!(stages.degree_bound, proven_stages.degree_bound);
    assert_eq!(
        stages.route,
        ResultantRoute::Lagrange {
            points: stages.samples
        }
    );
    let observed = if proven.is_zero() {
        0
    } else {
        proven.degree() as usize
    };
    assert_eq!(
        stages.samples,
        expected_samples(stages.degree_bound, observed, &stages.degree_source, rule),
        "sample count for bound {} observed {} under {:?}: {:?}",
        stages.degree_bound,
        observed,
        rule,
        stages.degree_source
    );
    Ok(RowReport {
        bound: stages.degree_bound,
        observed,
        samples: stages.samples,
        checks: stages.off_domain_checks,
        source: stages.degree_source,
    })
}

/// The sample count the rule predicts: the first batch boundary at which the observed degree has
/// been followed by `stable_samples` unchanged additions, or the proven count when there is none
/// below it or the stop was refused.
fn expected_samples(
    bound: usize,
    observed: usize,
    source: &DegreeSource,
    rule: EarlyTermination,
) -> usize {
    let proven = bound + 1;
    match source {
        DegreeSource::EarlyStopHeld { degree } => {
            assert_eq!(*degree, observed, "a held stop reports the observed degree");
            let needed = observed + 1 + rule.stable_samples;
            let at_boundary = needed.div_ceil(rule.batch) * rule.batch;
            assert!(at_boundary < proven, "a stop below the proven count");
            at_boundary
        }
        DegreeSource::EarlyStopFalsified { degree } => {
            assert!(
                *degree < observed,
                "a false stop claimed too small a degree"
            );
            proven
        }
        DegreeSource::Proven => {
            // Either no stop was possible below the bound, or the field had no room to check.
            proven
        }
        other => panic!("not a degree source of this route: {other:?}"),
    }
}

fn pair_of_total_degree<F: FiniteField>(
    degree: u32,
    seed: u64,
) -> Vec<MultivariatePolynomial<2, F>> {
    let mut rng = StdRng::seed_from_u64(seed);
    vec![
        random_bivariate_of_total_degree(degree, &mut rng),
        random_bivariate_of_total_degree(degree, &mut rng),
    ]
}

fn dense_pair<F: FiniteField>(
    degree_x: u32,
    degree_y: u32,
    seed: u64,
) -> Vec<MultivariatePolynomial<2, F>> {
    let mut rng = StdRng::seed_from_u64(seed);
    vec![
        random_bivariate(degree_x, degree_y, &mut rng),
        random_bivariate(degree_x, degree_y, &mut rng),
    ]
}

/// The Newton tail reports the interpolant's degree and how long it has been stable.
///
/// Samples of a known polynomial at `0, 1, 2, …`: the degree is reached after `d + 1` samples and
/// every later sample is a stable one.
#[test]
fn test_the_newton_tail_tracks_the_interpolant_degree() {
    let p =
        UnivariatePolynomial::new(&[Koala::new(3), Koala::new(0), Koala::new(5), Koala::new(7)]);
    let mut tail = NewtonTail::<Koala>::new();
    for i in 0..12u64 {
        tail.push(p.eval(&Koala::new(i)));
        let samples = (i + 1) as usize;
        if samples <= 4 {
            assert_eq!(
                tail.observed_degree(),
                samples - 1,
                "after {samples} samples"
            );
            assert_eq!(tail.stable_samples(), 0);
        } else {
            assert_eq!(tail.observed_degree(), 3, "after {samples} samples");
            assert_eq!(tail.stable_samples(), samples - 4);
        }
    }
    assert_eq!(tail.len(), 12);

    // The zero polynomial: every sample is stable and the degree is reported as zero.
    let mut zero = NewtonTail::<Koala>::new();
    for _ in 0..5 {
        zero.push(Koala::zero());
    }
    assert_eq!(zero.observed_degree(), 0);
    assert_eq!(zero.stable_samples(), 5);

    // A constant: one sample fixes it, the rest are stable.
    let mut constant = NewtonTail::<Koala>::new();
    for _ in 0..5 {
        constant.push(Koala::new(9));
    }
    assert_eq!(constant.observed_degree(), 0);
    assert_eq!(constant.stable_samples(), 4);
}

/// A pair whose resultant has half the bound's degree stops at the observed degree plus the
/// stable samples, and returns the proven route's polynomial.
#[test]
fn test_a_stop_is_taken_at_the_observed_degree_on_a_total_degree_pair() {
    for degree in 2..=5u32 {
        let pair = pair_of_total_degree::<Koala>(degree, 0x2481 + degree as u64);
        for stable in [1usize, 2, 3] {
            let rule = EarlyTermination::after(stable).with_batch(1);
            let row = early_termination_row(&pair, 1, rule, 4).expect("both involve y");
            let d = degree as usize;
            assert_eq!(row.bound, 2 * d * d, "degree {degree}");
            assert_eq!(row.observed, d * d, "Bézout is attained by a generic pair");
            assert_eq!(
                row.source,
                DegreeSource::EarlyStopHeld { degree: d * d },
                "degree {degree}, {stable} stable samples"
            );
            assert_eq!(row.samples, d * d + 1 + stable, "one sample per batch");
            assert!(row.samples < row.bound + 1, "{row:?}");
            // At total degree 2 the four dense checks cost more than the two samples saved; the
            // stop pays from degree 3 up. That is the price of validating, not a defect.
            if degree >= 3 {
                assert!(row.saved() > 0, "{row:?}");
            }
        }
    }
}

/// With a batch of more than one sample the stop lands on the next batch boundary.
#[test]
fn test_a_stop_lands_on_a_batch_boundary() {
    let pair = pair_of_total_degree::<Koala>(4, 0x0024_8104);
    for batch in [1usize, 3, 7, 16] {
        let rule = EarlyTermination::after(2).with_batch(batch);
        let row = early_termination_row(&pair, 1, rule, 4).expect("both involve y");
        assert_eq!(row.observed, 16);
        assert_eq!(row.source, DegreeSource::EarlyStopHeld { degree: 16 });
        // 16 + 1 + 2 = 19 samples are needed, rounded up to the batch; the bound is 32.
        assert_eq!(
            row.samples,
            19usize.div_ceil(batch) * batch,
            "batch {batch}"
        );
        assert!(row.samples <= 33, "never past the proven count");
    }
}

/// A dense bidegree pair attains the bound, so no stop is possible and none is charged.
///
/// The route must not pay for checks it cannot use: on a resultant whose degree *is* the bound
/// the proven count is reached before any stop is tried, and the stages say `Proven` with no
/// off-domain checks.
#[test]
fn test_a_pair_that_attains_the_bound_takes_the_proven_count_unchecked() {
    for (dx, dy) in [(2u32, 2u32), (3, 2), (2, 4), (4, 4)] {
        let pair = dense_pair::<Koala>(dx, dy, 0x0024_8100 + (dx * 10 + dy) as u64);
        let row = early_termination_row(&pair, 1, EarlyTermination::default(), 4)
            .expect("both involve y");
        assert_eq!(
            row.observed, row.bound,
            "a generic dense pair attains the bound"
        );
        assert_eq!(row.source, DegreeSource::Proven);
        assert_eq!(row.samples, row.bound + 1);
        assert_eq!(row.checks, 0, "no check was taken, so none is charged");
        assert_eq!(row.saved(), 0);
    }
}

/// Equal resultant to the proven route on random pairs over several small fields, with the
/// sample count asserted on every row and the false stops counted.
///
/// A false stop — `stable_samples` consecutive Newton coefficients vanishing by chance — happens
/// at a rate near `p^-stable_samples` per sample, so over GF(101) with one stable sample it is
/// seen; the test is that it is caught off the domain and corrected, never that it is absent.
#[test]
fn test_early_termination_agrees_with_the_proven_route_over_small_fields() {
    fn sweep<F: FiniteField + Send + Sync>(
        name: &str,
        stable: usize,
        checks: usize,
    ) -> (usize, usize) {
        let mut rows = 0;
        let mut false_stops = 0;
        for degree in 1..=3u32 {
            for seed in 0..6u64 {
                let seed = 0x2481_0000 + degree as u64 * 100 + seed;
                let total = pair_of_total_degree::<F>(degree, seed);
                let dense = dense_pair::<F>(degree, degree, seed);
                for pair in [total, dense] {
                    for eliminate in [0usize, 1] {
                        let rule = EarlyTermination::after(stable).with_batch(1);
                        let row = early_termination_row(&pair, eliminate, rule, checks)
                            .unwrap_or_else(|e| panic!("{name}: {e}"));
                        rows += 1;
                        if matches!(row.source, DegreeSource::EarlyStopFalsified { .. }) {
                            false_stops += 1;
                        }
                    }
                }
            }
        }
        (rows, false_stops)
    }

    let (rows, false_101) = sweep::<Zp101>("GF(101)", 1, 4);
    assert_eq!(
        rows,
        3 * 6 * 2 * 2,
        "degrees, seeds, shapes, eliminated variables"
    );
    let (_, false_541) = sweep::<Zp541>("GF(541)", 1, 4);
    let (_, false_65537) = sweep::<Zp65537>("GF(65537)", 2, 4);
    let (_, false_koala) = sweep::<Koala>("KoalaBear", 2, 4);
    println!(
        "false early stops: GF(101) k=1: {false_101}, GF(541) k=1: {false_541}, \
         GF(65537) k=2: {false_65537}, KoalaBear k=2: {false_koala}, of {rows} rows each"
    );
    // The small field with one stable sample is where false stops live; the 31-bit field with two
    // is where they do not. Both are facts about the rate, pinned by the fixed seeds.
    assert!(false_101 > 0, "GF(101) at k = 1 should show a false stop");
    assert_eq!(false_koala, 0, "KoalaBear at k = 2 should show none");
}

/// A false stop is corrected: the fallback returns the proven polynomial at the proven count and
/// the stages record the refused degree.
///
/// Found by search over seeds rather than constructed: the first GF(101) row whose stop is
/// falsified at one stable sample. The fixed seed makes the search reproducible.
#[test]
fn test_a_false_stop_is_caught_and_the_proven_route_answers() {
    let options = ResultantOptions::default()
        .with_off_domain_checks(4)
        .with_early_termination(EarlyTermination::after(1).with_batch(1));
    let mut seen = None;
    for seed in 0..400u64 {
        let pair = pair_of_total_degree::<Zp101>(3, 0x2481_f000 + seed);
        let (early, stages) =
            bivariate_resultant_reference_with(&pair[0], &pair[1], 1, options).expect("ok");
        if let DegreeSource::EarlyStopFalsified { degree } = stages.degree_source {
            let (proven, _) = bivariate_resultant_reference_with(
                &pair[0],
                &pair[1],
                1,
                ResultantOptions::default(),
            )
            .expect("ok");
            assert_eq!(
                early, proven,
                "seed {seed}: the fallback is the real resultant"
            );
            assert_eq!(stages.samples, stages.degree_bound + 1, "the proven count");
            assert!(
                degree < proven.degree() as usize,
                "the refused candidate was short"
            );
            assert_eq!(
                stages.off_domain_checks, 4,
                "the checks that refused it are charged"
            );
            seen = Some(seed);
            break;
        }
    }
    assert!(seen.is_some(), "no false stop in 400 GF(101) rows at k = 1");
}

/// A field with no room outside the sample set cannot validate a stop and takes the proven route.
#[test]
fn test_a_field_with_no_room_for_the_check_takes_the_proven_route() {
    // Total degree 2 over GF(13): bound 8, nine sample points, and eight checks do not fit.
    let pair = pair_of_total_degree::<Zp13>(2, 0x0024_810d);
    let options = ResultantOptions::default()
        .with_early_termination(EarlyTermination::after(1).with_batch(1));
    let (early, stages) =
        bivariate_resultant_reference_with(&pair[0], &pair[1], 1, options).expect("ok");
    let (proven, _) =
        bivariate_resultant_reference_with(&pair[0], &pair[1], 1, ResultantOptions::default())
            .expect("ok");
    assert_eq!(early, proven);
    assert_eq!(stages.degree_source, DegreeSource::Proven);
    assert_eq!(stages.samples, stages.degree_bound + 1);
    assert_eq!(stages.off_domain_checks, 0, "no check could be taken");

    // With room for the checks the same pair does stop.
    let row =
        early_termination_row(&pair, 1, EarlyTermination::after(1).with_batch(1), 2).expect("ok");
    assert!(
        matches!(
            row.source,
            DegreeSource::EarlyStopHeld { .. } | DegreeSource::EarlyStopFalsified { .. }
        ),
        "{row:?}"
    );
}

/// A common factor gives the zero resultant, which stops after the stable samples alone.
#[test]
fn test_the_zero_resultant_stops_at_once() {
    let f = MultivariatePolynomial::<2, Koala>::parse("y^2 - x^2", VARS).expect("parses");
    let g = MultivariatePolynomial::<2, Koala>::parse("y^3 - x^2*y", VARS).expect("parses");
    let options = ResultantOptions::default()
        .with_early_termination(EarlyTermination::after(2).with_batch(1));
    let (resultant, stages) = bivariate_resultant_reference_with(&f, &g, 1, options).expect("ok");
    assert!(resultant.is_zero());
    assert_eq!(
        stages.degree_source,
        DegreeSource::EarlyStopHeld { degree: 0 }
    );
    assert_eq!(stages.samples, 2, "two zero samples are two stable samples");
    assert!(stages.samples < stages.degree_bound + 1);
}

/// The early route is identical at concurrency 1, 8 and 32, polynomial and stages alike.
#[test]
fn test_early_termination_is_identical_at_every_concurrency() {
    let pair = pair_of_total_degree::<Koala>(4, 0x0024_81c0);
    let rule = EarlyTermination::after(2).with_batch(8);
    let single = bivariate_resultant_reference_with(
        &pair[0],
        &pair[1],
        1,
        ResultantOptions::default().with_early_termination(rule),
    )
    .expect("ok");
    assert_eq!(
        single.1.degree_source,
        DegreeSource::EarlyStopHeld { degree: 16 }
    );
    for workers in [8usize, 32] {
        let options = ResultantOptions::with_concurrency(workers).with_early_termination(rule);
        let (concurrent, stages) =
            bivariate_resultant_reference_with(&pair[0], &pair[1], 1, options).expect("ok");
        assert_eq!(concurrent, single.0, "{workers} workers");
        assert_eq!(stages.samples, single.1.samples);
        assert_eq!(stages.degree_source, single.1.degree_source);
        assert_eq!(stages.concurrency, workers);
    }
}

/// Every kernel stops at the same point with the same polynomial: the stop reads the samples,
/// and the samples do not depend on how they were evaluated.
#[test]
fn test_every_kernel_stops_alike() {
    let pair = pair_of_total_degree::<Koala>(3, 0x0024_81e5);
    let mut first: Option<(UnivariatePolynomial<Koala>, ResultantStages)> = None;
    for kernel in [
        DeterminantKernel::Dense,
        DeterminantKernel::Euclidean,
        DeterminantKernel::HalfGcd,
    ] {
        let options = ResultantOptions::default()
            .with_kernel(kernel)
            .with_early_termination(EarlyTermination::after(2).with_batch(4));
        let (resultant, stages) =
            bivariate_resultant_reference_with(&pair[0], &pair[1], 1, options).expect("ok");
        match &first {
            None => first = Some((resultant, stages)),
            Some((polynomial, reference)) => {
                assert_eq!(&resultant, polynomial, "{kernel}");
                assert_eq!(stages.samples, reference.samples, "{kernel}");
                assert_eq!(stages.degree_source, reference.degree_source, "{kernel}");
            }
        }
    }
}

/// A falsified prediction falls back through the reference route, which may then stop early.
///
/// The predicted route owns the degree source — `PredictionFalsified` — and the fallback's sample
/// count is the early stop's, below the proven count.
#[test]
fn test_the_predicted_route_falls_back_through_the_early_stop() {
    let pair = pair_of_total_degree::<Koala>(4, 0x0024_819d);
    let options = ResultantOptions::default()
        .with_early_termination(EarlyTermination::after(2).with_batch(1));
    // The resultant has degree 16; predict 7 and the check refuses it.
    let (resultant, stages) =
        bivariate_resultant_predicted(&pair[0], &pair[1], 1, 7, options).expect("ok");
    let (proven, _) =
        bivariate_resultant_reference_with(&pair[0], &pair[1], 1, ResultantOptions::default())
            .expect("ok");
    assert_eq!(resultant, proven);
    assert_eq!(
        stages.degree_source,
        DegreeSource::PredictionFalsified { degree: 7 }
    );
    assert_eq!(stages.samples, 16 + 1 + 2, "the fallback stopped early");
    assert!(stages.samples < stages.degree_bound + 1);
}

/// An early stop that needs no agreement is refused.
#[test]
#[should_panic(expected = "at least one agreeing sample")]
fn test_zero_stable_samples_is_refused() {
    let _ = EarlyTermination::after(0);
}

/// A batch of no samples is refused.
#[test]
#[should_panic(expected = "at least one sample")]
fn test_an_empty_batch_is_refused() {
    let _ = EarlyTermination::default().with_batch(0);
}

/// The determinants-saved table for #2481, on random rows in place of the #2478 corpus rows.
///
/// Prints bound, observed degree, samples, checks and the net saving per row, at the default
/// rule, over KoalaBear. The total-degree rows are the shape whose observed degree is half the
/// bound; the dense rows attain it and save nothing. Run with `--no-capture` to read the table.
#[test]
fn test_the_determinants_saved_table() {
    let checks = ResultantOptions::DEFAULT_OFF_DOMAIN_CHECKS;
    let print = |name: &str, rule: EarlyTermination, row: &RowReport| {
        println!(
            "{name:<18} k={} batch={:<3} {:>5}  {:>8}  {:>7}  {:>6}  {:>5}  {:?}",
            rule.stable_samples,
            rule.batch,
            row.bound,
            row.observed,
            row.samples,
            row.checks,
            row.saved(),
            row.source
        );
    };
    println!("row                rule          bound  observed  samples  checks  saved  source");
    let mut total_saved = 0i64;
    for degree in [3u32, 4, 5, 6, 7, 9, 12] {
        let pair = pair_of_total_degree::<Koala>(degree, 0x2481_07ab + degree as u64);
        for rule in [
            EarlyTermination::default(),
            EarlyTermination::default().with_batch(1),
        ] {
            let row = early_termination_row(&pair, 1, rule, checks).expect("ok");
            print(&format!("total degree {degree}"), rule, &row);
            assert_eq!(
                row.source,
                DegreeSource::EarlyStopHeld {
                    degree: (degree * degree) as usize
                }
            );
            if rule.batch == 1 {
                assert_eq!(
                    row.samples,
                    (degree * degree) as usize + 1 + rule.stable_samples
                );
                total_saved += row.saved();
            }
        }
    }
    for degree in [3u32, 4, 5] {
        let pair = dense_pair::<Koala>(degree, degree, 0x2481_07bb + degree as u64);
        let rule = EarlyTermination::default();
        let row = early_termination_row(&pair, 1, rule, checks).expect("ok");
        print(&format!("bidegree ({degree}, {degree})"), rule, &row);
        assert_eq!(row.source, DegreeSource::Proven);
        assert_eq!(row.saved(), 0);
    }
    assert!(total_saved > 0, "the total-degree rows save determinants");
}
