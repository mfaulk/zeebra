//! Tests of the point route (#2482), differential against the default Gröbner route.
//!
//! The corpus rows of #2478 were not available when these were written, so the rows are random
//! pairs with planted points, random systems reduced to two variables by the affine elimination,
//! and random systems sliced to two variables; each is compared with `solve_zero_dimensional` on
//! exactly the same point set. [`points_on_row`] is the hook a corpus row plugs into (#2496).

use std::time::Duration;

use rand::{rngs::StdRng, SeedableRng};

use super::{
    forecast_bytes, multiplicity, resultant_points, resultant_points_on_slice, ResultantBudget,
    ResultantPointOptions, ResultantPointReport, ResultantPoints, ResultantStop,
};
use crate::{
    fields::{PrimeFieldElement64, Zp2147483647},
    grobner::{
        resultant::{
            random_bivariate_of_total_degree, DegreeSource, DeterminantKernel, EarlyTermination,
            ResultantError, ResultantOptions,
        },
        solve_zero_dimensional,
        transform::Specialization,
    },
    poly::UnivariatePolynomial,
    FiniteField, KnownOrder, Monomial, MultivariatePolynomial, Zero,
};

/// The test fields are all 64-bit prime fields, which have no `Ord`; points are ordered by value.
type Zp<const P: u64> = PrimeFieldElement64<P>;

/// KoalaBear at 64-bit storage.
type Koala = PrimeFieldElement64<2_130_706_433>;
/// `2^31 − 1`, where `−1` is a non-square.
type M31 = Zp2147483647;
const VARS: [&str; 2] = ["x", "y"];

/// Two random conics over KoalaBear through the planted point `(3, 5)`: total degree 2, so the
/// bound is 8 and the resultant has degree 4, the half-bound shape early termination is for.
fn planted_conics() -> (Vec<MultivariatePolynomial<2, Koala>>, [Koala; 2]) {
    let mut rng = StdRng::seed_from_u64(0x0024_82c0);
    let point = [Koala::new(3), Koala::new(5)];
    let pair = (0..2)
        .map(|_| plant(&random_bivariate_of_total_degree(2, &mut rng), &point))
        .collect();
    (pair, point)
}

fn parse<const N: usize, F: KnownOrder>(
    strings: &[&str],
    vars: [&str; N],
) -> Vec<MultivariatePolynomial<N, F>> {
    strings
        .iter()
        .map(|s| MultivariatePolynomial::parse(s, vars).expect("parses"))
        .collect()
}

fn sorted<const N: usize, const P: u64>(points: &[[Zp<P>; N]]) -> Vec<[Zp<P>; N]> {
    let mut points = points.to_vec();
    points.sort_by_key(|point| point.map(|c| c.value()));
    points.dedup();
    points
}

/// `f − f(point)`: `f` with its constant term moved so that `point` is a root.
fn plant<const N: usize, F: KnownOrder>(
    f: &MultivariatePolynomial<N, F>,
    point: &[F; N],
) -> MultivariatePolynomial<N, F> {
    let value = f.eval(point);
    f - &MultivariatePolynomial::new(&[(Monomial::one(), value)])
}

/// One row, both routes, the same point set asserted: the hook the #2478 corpus rows plug into.
///
/// `pair` is a two-variable slice as two polynomials; the default Gröbner route enumerates every
/// base-field point, the resultant route returns its verified ones, and the two sets must agree
/// exactly. Returns the resultant route's report for the row.
fn points_on_row<const P: u64>(
    pair: &[MultivariatePolynomial<2, Zp<P>>],
    options: &ResultantPointOptions,
    seed: u64,
) -> ResultantPointReport<2, Zp<P>> {
    let expected = sorted(
        &solve_zero_dimensional(pair, &mut StdRng::seed_from_u64(seed))
            .expect("the Gröbner route completes on the row"),
    );
    let report =
        resultant_points(pair, options, &mut StdRng::seed_from_u64(seed)).expect("a valid row");
    let found = match &report.outcome {
        ResultantPoints::Verified(points) => sorted(points),
        ResultantPoints::NoBaseFieldPoint | ResultantPoints::Inconsistent => Vec::new(),
        ResultantPoints::Stopped(stop) => panic!("an unlimited run stopped: {stop}"),
    };
    assert_eq!(
        found, expected,
        "the two routes must agree on the point set"
    );
    assert_eq!(report.counts.verified, found.len());
    assert_eq!(
        report.counts.verified + report.counts.rejected,
        report.counts.candidates
    );
    for point in &found {
        assert!(
            pair.iter().all(|p| p.eval(point).is_zero()),
            "{point:?} is not a point of the pair"
        );
    }
    report
}

/// The textbook pair: `y = x` meets `y² = 4` at `(2, 2)` and `(−2, −2)`.
#[test]
fn test_a_linear_and_a_quadratic_meet_in_two_verified_points() {
    let pair = parse::<2, M31>(&["y - x", "y^2 - 4"], VARS);
    let report = points_on_row(&pair, &ResultantPointOptions::default(), 1);
    let points = sorted(report.outcome.points().expect("two points"));
    assert_eq!(
        points,
        sorted(&[[M31::new(2), M31::new(2)], [-M31::new(2), -M31::new(2)]])
    );
    assert!(report.outcome.is_evidence_about_the_original_system());
    assert_eq!(report.counts.eliminant_degree, 2);
    assert_eq!(report.counts.roots, 2);
    assert_eq!(report.counts.candidates, 2);
    assert_eq!(report.counts.rejected, 0);
    assert_eq!(report.counts.empty_fibres, 0);
    let stages = report.stages.expect("the eliminant was reached");
    assert_eq!(stages.degree_source, DegreeSource::Proven);
    assert_eq!(stages.samples, stages.degree_bound + 1);
    assert_eq!(report.eliminant_roots.len(), 2);
    assert!(report.eliminant_roots.iter().all(|(_, m)| *m == 1));
}

/// Eliminating the other variable gives the same points.
#[test]
fn test_either_variable_can_be_eliminated() {
    let pair = parse::<2, M31>(&["x*y - 6", "x + y - 5"], VARS);
    let by_y = points_on_row(&pair, &ResultantPointOptions::default(), 2);
    let by_x = points_on_row(&pair, &ResultantPointOptions::default().eliminating(0), 2);
    let expected = sorted(&[[M31::new(2), M31::new(3)], [M31::new(3), M31::new(2)]]);
    assert_eq!(sorted(by_y.outcome.points().unwrap()), expected);
    assert_eq!(sorted(by_x.outcome.points().unwrap()), expected);
}

/// A leading coefficient that vanishes at the root: the specialization drops degree and the
/// gcd still finds the common root. `Res_y(x·y² + y − x, y − x) = x³`, root 0 of multiplicity 3.
#[test]
fn test_a_vanishing_leading_coefficient_at_the_root() {
    let pair = parse::<2, M31>(&["x*y^2 + y - x", "y - x"], VARS);
    let report = points_on_row(&pair, &ResultantPointOptions::default(), 3);
    assert_eq!(
        report.outcome,
        ResultantPoints::Verified(vec![[M31::zero(), M31::zero()]])
    );
    assert_eq!(
        report.eliminant_roots,
        vec![(M31::zero(), 3)],
        "x³: multiplicity three"
    );
    assert_eq!(report.counts.eliminant_degree, 3);
}

/// A resultant whose degree is below the bound: two conics have bound 8 and an eliminant of
/// degree 4. With early termination on, the stop is taken, the stages say so, and the point set
/// is the same.
#[test]
fn test_early_termination_reaches_the_same_point() {
    let (pair, planted) = planted_conics();
    let plain = points_on_row(&pair, &ResultantPointOptions::default(), 4);
    let early = points_on_row(
        &pair,
        &ResultantPointOptions::default().with_resultant(
            ResultantOptions::default()
                .with_early_termination(EarlyTermination::after(1).with_batch(1)),
        ),
        4,
    );
    assert_eq!(plain.outcome, early.outcome);
    assert!(plain.outcome.points().expect("planted").contains(&planted));
    assert_eq!(
        plain.stages.expect("reached").samples,
        9,
        "the proven count"
    );
    let stages = early.stages.expect("reached");
    assert_eq!(stages.degree_bound, 8);
    assert_eq!(
        stages.degree_source,
        DegreeSource::EarlyStopHeld { degree: 4 }
    );
    assert_eq!(stages.samples, 6, "degree 4 needs 5, one more confirms it");
}

/// No base-field point: `y² + 1` has no root over `2^31 − 1`, so `Res_y(y² + 1, y − x) = x² + 1`
/// has none either and the outcome is typed, not an empty list.
#[test]
fn test_no_base_field_point_is_its_own_outcome() {
    let pair = parse::<2, M31>(&["y^2 + 1", "y - x"], VARS);
    let report = points_on_row(&pair, &ResultantPointOptions::default(), 5);
    assert_eq!(report.outcome, ResultantPoints::NoBaseFieldPoint);
    assert!(!report.outcome.is_evidence_about_the_original_system());
    assert_eq!(report.counts.roots, 0);
    assert_eq!(report.counts.candidates, 0);
    assert!(report.stages.is_some(), "the eliminant was computed");
}

/// Necessary, not sufficient: the eliminant has a base-field root whose fibre is empty over the
/// base field. `y² + 1` and `y² + x` share a root exactly at `x = 1`, and it lies in `GF(p²)`.
#[test]
fn test_a_root_of_the_eliminant_with_an_empty_fibre_is_counted_not_returned() {
    let pair = parse::<2, M31>(&["y^2 + 1", "y^2 + x"], VARS);
    let report = points_on_row(&pair, &ResultantPointOptions::default(), 6);
    assert_eq!(report.outcome, ResultantPoints::NoBaseFieldPoint);
    assert_eq!(report.counts.roots, 1, "x = 1 is a root of the eliminant");
    assert_eq!(report.eliminant_roots[0].0, M31::new(1));
    assert_eq!(
        report.counts.empty_fibres, 1,
        "and its fibre has no base-field point"
    );
    assert_eq!(report.counts.candidates, 0);
}

/// A common factor in the eliminated variable makes the eliminant vanish identically: refused.
#[test]
fn test_a_common_factor_is_refused() {
    let pair = parse::<2, M31>(&["y^2 - x^2", "y^3 - x^2*y"], VARS);
    let error = resultant_points(
        &pair,
        &ResultantPointOptions::default(),
        &mut StdRng::seed_from_u64(7),
    )
    .expect_err("the pair shares y − x");
    assert_eq!(error, ResultantError::IdenticallyZero);
}

/// A line in the variety: both polynomials divisible by `x − 1`, so at the root `x = 1` both
/// specializations vanish and the fibre is a whole line. Refused as positive-dimensional.
#[test]
fn test_a_line_in_the_variety_is_refused() {
    let pair = parse::<2, M31>(&["x*y + x - y - 1", "x*y^2 + 2*x - y^2 - 2"], VARS);
    let error = resultant_points(
        &pair,
        &ResultantPointOptions::default(),
        &mut StdRng::seed_from_u64(8),
    )
    .expect_err("x = 1 is in the variety");
    assert_eq!(error, ResultantError::PositiveDimensionalFibre);
}

/// Anything but two polynomials is refused by count.
#[test]
fn test_a_row_that_is_not_a_pair_is_refused() {
    let one = parse::<2, M31>(&["y - x"], VARS);
    let three = parse::<2, M31>(&["y - x", "y^2 - 4", "x - 2"], VARS);
    let options = ResultantPointOptions::default();
    let mut rng = StdRng::seed_from_u64(9);
    assert_eq!(
        resultant_points(&one, &options, &mut rng).err(),
        Some(ResultantError::NotAPair { generators: 1 })
    );
    assert_eq!(
        resultant_points(&three, &options, &mut rng).err(),
        Some(ResultantError::NotAPair { generators: 3 })
    );
}

/// Random total-degree pairs with a planted point: the same point set as the Gröbner route,
/// over a small field and a 31-bit one, with and without early termination.
#[test]
fn test_random_pairs_with_planted_points_agree_with_the_grobner_route() {
    fn sweep<const P: u64>(name: &str, early: bool) -> (usize, usize) {
        let mut rows = 0;
        let mut planted_found = 0;
        for degree in 2..=3u32 {
            for seed in 0..5u64 {
                let seed = 0x2482_0000 + degree as u64 * 100 + seed;
                let mut rng = StdRng::seed_from_u64(seed);
                let point = [Zp::<P>::random(&mut rng), Zp::<P>::random(&mut rng)];
                let pair: Vec<MultivariatePolynomial<2, Zp<P>>> = (0..2)
                    .map(|_| plant(&random_bivariate_of_total_degree(degree, &mut rng), &point))
                    .collect();
                let mut options = ResultantPointOptions::default().with_resultant(
                    ResultantOptions::default().with_kernel(DeterminantKernel::Euclidean),
                );
                if early {
                    options.resultant = options
                        .resultant
                        .with_off_domain_checks(4)
                        .with_early_termination(EarlyTermination::after(2).with_batch(1));
                }
                let report = points_on_row(&pair, &options, seed);
                rows += 1;
                let points = report.outcome.points().unwrap_or_else(|| {
                    panic!("{name}: the planted point {point:?} was not found: {report:?}")
                });
                assert!(points.contains(&point), "{name}: planted point missing");
                planted_found += 1;
                assert_eq!(
                    report.counts.rejected, 0,
                    "{name}: a gcd root satisfies both"
                );
            }
        }
        (rows, planted_found)
    }
    for early in [false, true] {
        assert_eq!(sweep::<101>("GF(101)", early), (10, 10));
        assert_eq!(sweep::<2_130_706_433>("KoalaBear", early), (10, 10));
    }
}

/// A system in three variables with an affine generator: the elimination removes the determined
/// variable, the pair is solved, the points are lifted and verified against all three generators.
#[test]
fn test_an_affine_system_is_reduced_to_a_pair_and_lifted() {
    let vars = ["x", "y", "z"];
    // z is determined by the affine generator; the planted point is (2, 3, 2 + 6 + 1 = 9).
    let system = parse::<3, M31>(
        &["z - x - 2*y - 1", "x*y + z - 15", "x^2 + y^2 - z - 4"],
        vars,
    );
    let planted = [M31::new(2), M31::new(3), M31::new(9)];
    assert!(system.iter().all(|p| p.eval(&planted).is_zero()));

    let mut rng = StdRng::seed_from_u64(10);
    let expected = sorted(&solve_zero_dimensional(&system, &mut rng).expect("zero-dimensional"));
    let report = resultant_points_on_slice(
        &system,
        &Specialization::none(),
        &ResultantPointOptions::default(),
        &mut rng,
    )
    .expect("a pair survives");
    let found = sorted(report.outcome.points().expect("the planted point at least"));
    assert_eq!(found, expected);
    assert!(found.contains(&planted));
    assert_eq!(report.counts.rejected, 0);
}

/// A slice of a four-variable system fixed at two coordinates: the pins are eliminated, the
/// surviving pair is solved, and the lifted points carry the pinned values and satisfy the system.
#[test]
fn test_a_two_variable_slice_of_a_larger_system() {
    let vars = ["a", "b", "c", "d"];
    // Two equations in four unknowns, positive-dimensional as given. Fixing `a` and `d` leaves two
    // conics in `(b, c)` — quadratic in both survivors, so the affine sweep removes only the pins.
    let system = parse::<4, M31>(&["a*b^2 + c^2*d - 7", "a^2*c + b*c + d*b^2 - 2"], vars);
    // Which slice has a base-field point is found by search, not assumed.
    let mut chosen = None;
    for seed in 0..40u64 {
        let slice = Specialization::<4, M31>::seeded(&[0, 3], seed).expect("valid indices");
        let sliced = slice.apply(&system);
        let points = solve_zero_dimensional(&sliced, &mut StdRng::seed_from_u64(seed))
            .expect("two conics plus pins are zero-dimensional");
        if !points.is_empty() {
            chosen = Some((slice, sorted(&points)));
            break;
        }
    }
    let (slice, expected) = chosen.expect("some slice has a base-field point");

    let report = resultant_points_on_slice(
        &system,
        &slice,
        &ResultantPointOptions::default(),
        &mut StdRng::seed_from_u64(11),
    )
    .expect("two variables survive");
    let found = sorted(report.outcome.points().expect("the slice has points"));
    assert_eq!(found, expected);
    for point in &found {
        for (index, value) in slice.fixed() {
            assert_eq!(point[*index], *value, "the pinned coordinate");
        }
        assert!(system.iter().all(|p| p.eval(point).is_zero()));
    }
}

/// A slice with a third generator that excludes a candidate: the resultant of two generators
/// over-approximates, the lift and verification reject the extra point, and the rejection is
/// counted.
#[test]
fn test_a_candidate_the_other_generators_exclude_is_rejected_and_counted() {
    let vars = ["x", "y"];
    // x·y = 4 and y² = 4 meet at (2, 2) and (−2, −2); x − 2 keeps only the first.
    let system = parse::<2, M31>(&["x*y - 4", "y^2 - 4", "x - 2"], vars);
    let mut rng = StdRng::seed_from_u64(12);
    let expected = sorted(&solve_zero_dimensional(&system, &mut rng).expect("ok"));
    assert_eq!(expected, vec![[M31::new(2), M31::new(2)]]);

    // `x − 2` is affine, so the sweep removes x; the substitution then turns `x·y − 4` into
    // `2y − 4`, affine in y, and the sweep removes y as well. Nothing survives: not bivariate.
    let error = resultant_points_on_slice(
        &system,
        &Specialization::none(),
        &ResultantPointOptions::default(),
        &mut rng,
    )
    .expect_err("both variables are determined by affine generators");
    assert_eq!(error, ResultantError::NotBivariate { surviving: 0 });

    // A nonlinear third generator that still excludes (−2, −2): x² − 2x, zero at 0 and 2.
    let system = parse::<2, M31>(&["x*y - 4", "y^2 - 4", "x^2 - 2*x"], vars);
    let report = resultant_points_on_slice(
        &system,
        &Specialization::none(),
        &ResultantPointOptions::default(),
        &mut rng,
    )
    .expect("two variables survive");
    assert_eq!(
        report.outcome,
        ResultantPoints::Verified(vec![[M31::new(2), M31::new(2)]])
    );
    assert_eq!(report.counts.candidates, 2);
    assert_eq!(
        report.counts.rejected, 1,
        "(−2, −2) fails x² − 2x and is counted"
    );
    assert_eq!(report.counts.verified, 1);
}

/// A slice that reduces a generator to a nonzero constant is inconsistent, and says so.
#[test]
fn test_an_inconsistent_slice_is_typed() {
    let vars = ["x", "y", "z"];
    let system = parse::<3, M31>(&["z - 1", "x*y - z", "x^2 + y^2 - 2"], vars);
    let slice = Specialization::new(&[(2, M31::new(5))]).expect("valid");
    let report = resultant_points_on_slice(
        &system,
        &slice,
        &ResultantPointOptions::default(),
        &mut StdRng::seed_from_u64(13),
    )
    .expect("refusals are errors, inconsistency is an outcome");
    assert_eq!(report.outcome, ResultantPoints::Inconsistent);
    assert!(report.stages.is_none());
}

/// Each budget stops the route where it says, before the eliminant, and none is an answer.
#[test]
fn test_each_budget_stops_the_route_where_it_says() {
    let pair = parse::<2, Koala>(&["x^3*y^3 + x*y + 1", "x^3*y^3 - y + x + 7"], VARS);
    let mut rng = StdRng::seed_from_u64(14);

    // Samples: the bound is 3·3 + 3·3 = 18, nineteen determinants; allow ten.
    let report = resultant_points(
        &pair,
        &ResultantPointOptions::default()
            .with_budget(ResultantBudget::UNLIMITED.with_max_samples(10)),
        &mut rng,
    )
    .expect("a stop is an outcome");
    match report.outcome {
        ResultantPoints::Stopped(ResultantStop::Samples {
            limit,
            taken,
            proven,
        }) => {
            assert_eq!(limit, 10);
            assert!(taken <= 10, "{taken}");
            assert_eq!(proven, 19);
        }
        other => panic!("{other:?}"),
    }
    assert!(report.stages.is_none());
    assert!(!report.outcome.is_evidence_about_the_original_system());

    // Deadline: zero wall clock is crossed before the first batch.
    let report = resultant_points(
        &pair,
        &ResultantPointOptions::default()
            .with_budget(ResultantBudget::UNLIMITED.with_deadline(Duration::ZERO)),
        &mut rng,
    )
    .expect("a stop is an outcome");
    assert!(
        matches!(
            report.outcome,
            ResultantPoints::Stopped(ResultantStop::Deadline { samples: 0, .. })
        ),
        "{:?}",
        report.outcome
    );

    // Memory: the forecast for an order-6 dense matrix exceeds one byte.
    let report = resultant_points(
        &pair,
        &ResultantPointOptions::default().with_budget(ResultantBudget::UNLIMITED.with_max_bytes(1)),
        &mut rng,
    )
    .expect("a stop is an outcome");
    match report.outcome {
        ResultantPoints::Stopped(ResultantStop::Memory { limit, forecast }) => {
            assert_eq!(limit, 1);
            assert_eq!(
                forecast,
                forecast_bytes::<Koala>(6, 18, &ResultantOptions::default())
            );
        }
        other => panic!("{other:?}"),
    }

    // And with every budget unlimited the same pair completes.
    let report = resultant_points(&pair, &ResultantPointOptions::default(), &mut rng).expect("ok");
    assert!(report.stages.is_some());
}

/// A sample budget large enough for an early stop but not for the proven count lets the stop
/// through: the budget is checked against what the route takes, not against the bound.
#[test]
fn test_a_sample_budget_below_the_bound_admits_an_early_stop() {
    let (pair, planted) = planted_conics();
    // Bound 8, so nine determinants prove it; the early stop needs six.
    let options = ResultantPointOptions::default()
        .with_resultant(
            ResultantOptions::default()
                .with_early_termination(EarlyTermination::after(1).with_batch(1)),
        )
        .with_budget(ResultantBudget::UNLIMITED.with_max_samples(6));
    let report = resultant_points(&pair, &options, &mut StdRng::seed_from_u64(15)).expect("ok");
    assert!(report
        .outcome
        .points()
        .expect("the stop held")
        .contains(&planted));
    assert_eq!(report.stages.expect("reached").samples, 6);

    // Without the stop the same budget refuses the row.
    let options = ResultantPointOptions::default()
        .with_budget(ResultantBudget::UNLIMITED.with_max_samples(6));
    let report = resultant_points(&pair, &options, &mut StdRng::seed_from_u64(15)).expect("ok");
    assert!(matches!(
        report.outcome,
        ResultantPoints::Stopped(ResultantStop::Samples { proven: 9, .. })
    ));
}

/// The forecast grows with the order for the dense kernel and barely for the Euclidean one.
#[test]
fn test_the_memory_forecast_distinguishes_the_kernels() {
    let dense = ResultantOptions::default();
    let euclid = ResultantOptions::default().with_kernel(DeterminantKernel::Euclidean);
    assert!(forecast_bytes::<Koala>(1458, 13_122, &dense) > 4 * 1458 * 1458 * 8);
    assert!(forecast_bytes::<Koala>(1458, 13_122, &euclid) < 1458 * 1458 * 8);
    assert!(
        forecast_bytes::<Koala>(1458, 13_122, &ResultantOptions::with_concurrency(8))
            > forecast_bytes::<Koala>(1458, 13_122, &dense)
    );
}

/// Multiplicity by repeated division: `(x − 2)³ (x − 5)` has 2 three times and 5 once.
#[test]
fn test_multiplicity_by_repeated_division() {
    let p = UnivariatePolynomial::<M31>::from_zeros(&[
        M31::new(2),
        M31::new(2),
        M31::new(2),
        M31::new(5),
    ]);
    assert_eq!(multiplicity(&p, M31::new(2)), 3);
    assert_eq!(multiplicity(&p, M31::new(5)), 1);
    assert_eq!(multiplicity(&p, M31::new(7)), 0);
}

/// An eliminated-variable index outside the pair is refused.
#[test]
#[should_panic(expected = "variables 0 and 1")]
fn test_an_eliminated_variable_outside_the_pair_is_refused() {
    let _ = ResultantPointOptions::default().eliminating(2);
}
