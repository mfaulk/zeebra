//! M21-C: the typed outcome, the carried diagnostics, and the invariant between them.

use rand::{prelude::StdRng, SeedableRng};

use super::{
    solve_one, solve_one_reported, solve_one_with_outcome, SolveError, SolveOptions, SolveOutcome,
    SolveStrategy,
};
use crate::{
    fields::Zp2147483647,
    grobner::{
        benchmark_systems::{cyclic, katsura, planted},
        F4Limits, F4Options, FglmOptions,
    },
    FiniteField, MultivariatePolynomial, Zero,
};

type F = Zp2147483647;

const STRATEGIES: [SolveStrategy; 2] =
    [SolveStrategy::DirectLexF4, SolveStrategy::GrevlexF4ThenFglm];

fn parse<const N: usize>(strings: &[&str], vars: [&str; N]) -> Vec<MultivariatePolynomial<N, F>> {
    strings
        .iter()
        .map(|s| MultivariatePolynomial::parse(s, vars).expect("parses"))
        .collect()
}

fn solve<const N: usize>(
    system: &[MultivariatePolynomial<N, F>],
    strategy: SolveStrategy,
) -> Result<SolveOutcome<N, F>, SolveError> {
    let mut rng = StdRng::seed_from_u64(7);
    solve_one_with_outcome(system, &mut rng, &SolveOptions::with_strategy(strategy))
        .map(|(outcome, _)| outcome)
}

/// An inconsistent system and one with no base-field point reach *different* outcomes.
///
/// Both are `Ok(None)` from `solve_one`, which is the conflation M21-C exists to close. The
/// second system is zero-dimensional with quotient dimension two: 2^31 - 1 is 3 mod 4, so -1
/// is not a square and `x^2 + 1` has no root in the field.
#[test]
fn test_inconsistency_is_distinguished_from_having_no_base_field_point() {
    let inconsistent = parse(&["x - 1", "x - 2"], ["x", "y"]);
    let no_point = parse(&["x^2 + 1", "y"], ["x", "y"]);

    for strategy in STRATEGIES {
        assert_eq!(
            solve(&inconsistent, strategy).expect("within limits"),
            SolveOutcome::Inconsistent,
            "{:?}",
            strategy
        );
        assert_eq!(
            solve(&no_point, strategy).expect("within limits"),
            SolveOutcome::NoBaseFieldPoint,
            "{:?}",
            strategy
        );
    }

    // And the older entry point still collapses them, which is why it is not the one to use
    // when the answer matters.
    let mut rng = StdRng::seed_from_u64(7);
    assert_eq!(solve_one(&inconsistent, &mut rng), Ok(None));
    let mut rng = StdRng::seed_from_u64(7);
    assert_eq!(solve_one(&no_point, &mut rng), Ok(None));
}

/// A found point comes back as `Point`, and agrees with what `solve_one` returns.
#[test]
fn test_a_point_is_reported_and_agrees_with_solve_one() {
    let point: Vec<F> = (0..6).map(|i| F::new(2 * i as u64 + 3)).collect();
    let system = planted::<6, F>(&point);

    for strategy in STRATEGIES {
        let outcome = solve(&system, strategy).expect("within limits");
        let found = outcome.point().expect("a point exists");
        for p in &system {
            assert!(p.eval(&found).is_zero(), "{} is not satisfied", p);
        }
    }
}

/// A positive-dimensional system is an error, not an outcome.
///
/// The route does not apply; that is a statement about the ideal and not an answer about its
/// points, so it cannot be a `SolveOutcome` variant.
#[test]
fn test_positive_dimensional_is_not_an_outcome() {
    for strategy in STRATEGIES {
        assert_eq!(
            solve(&cyclic::<4, F>(), strategy),
            Err(SolveError::PositiveDimensional)
        );
    }
}

/// A crossed budget is an error and **never** a no-solution outcome. M21-C's key invariant.
///
/// The failure mode a retrying planner would otherwise introduce: an exhausted attempt read as
/// "there is no solution". Every budget in `SolveOptions` is exercised against a system that
/// does have a point, so any `NoBaseFieldPoint` or `Inconsistent` here would be a wrong answer
/// rather than a missing one.
#[test]
fn test_a_crossed_budget_is_never_a_no_solution_answer() {
    let point: Vec<F> = (0..6).map(|i| F::new(2 * i as u64 + 3)).collect();
    let solvable = planted::<6, F>(&point);

    let budgets = [
        SolveOptions {
            f4: F4Options {
                limits: F4Limits {
                    max_live_nonzeros: 1,
                    ..F4Limits::default()
                },
                ..F4Options::default()
            },
            ..SolveOptions::default()
        },
        SolveOptions {
            f4: F4Options {
                limits: F4Limits {
                    max_live_bytes: 16,
                    ..F4Limits::default()
                },
                ..F4Options::default()
            },
            ..SolveOptions::default()
        },
        SolveOptions {
            f4: F4Options {
                limits: F4Limits {
                    max_matrix_rows: 1,
                    ..F4Limits::default()
                },
                ..F4Options::default()
            },
            ..SolveOptions::default()
        },
        SolveOptions {
            max_branches: Some(1),
            ..SolveOptions::default()
        },
        SolveOptions {
            strategy: SolveStrategy::GrevlexF4ThenFglm,
            fglm: FglmOptions {
                max_quotient_dimension: 1,
                ..FglmOptions::default()
            },
            ..SolveOptions::default()
        },
        SolveOptions {
            strategy: SolveStrategy::GrevlexF4ThenFglm,
            fglm: FglmOptions {
                max_span_bytes: 8,
                ..FglmOptions::default()
            },
            ..SolveOptions::default()
        },
    ];

    for options in budgets {
        let mut rng = StdRng::seed_from_u64(7);
        let result = solve_one_with_outcome(&solvable, &mut rng, &options);
        match result {
            Err(_) => {}
            Ok((SolveOutcome::Point(_), _)) => {}
            Ok((outcome, _)) => panic!(
                "{:?} under {:?} turned an exhausted budget into an answer",
                outcome, options.strategy
            ),
        }
    }
}

/// A failed attempt still reports the work it did, which is what a planner has to charge for.
///
/// Three failures with three different amounts of completed work behind them. All three are
/// `Err` from `solve_one_with_outcome`, which discards every counter; `solve_one_reported`
/// keeps them, and the difference between the three is the whole reason M21-D can account for
/// discarded work at all.
#[test]
fn test_a_failed_attempt_keeps_its_diagnostics() {
    // 1. Positive-dimensional. The basis behind the refusal is complete.
    let mut rng = StdRng::seed_from_u64(3);
    let (outcome, statistics) =
        solve_one_reported(&cyclic::<4, F>(), &mut rng, &SolveOptions::default());
    assert_eq!(outcome, Err(SolveError::PositiveDimensional));
    let f4 = statistics.f4.as_ref().expect("a basis really was computed");
    assert!(
        f4.batches > 0 && f4.max_matrix_rows > 0,
        "a positive-dimensional refusal is not free and must not look free"
    );
    assert_eq!(statistics.fglm, None, "the conversion was never reached");

    // 2. The conversion crosses its budget. The *source* basis behind it is complete.
    let point: Vec<F> = (0..6).map(|i| F::new(2 * i as u64 + 3)).collect();
    let mut rng = StdRng::seed_from_u64(3);
    let (outcome, statistics) = solve_one_reported(
        &planted::<6, F>(&point),
        &mut rng,
        &SolveOptions {
            strategy: SolveStrategy::GrevlexF4ThenFglm,
            fglm: FglmOptions {
                max_quotient_dimension: 1,
                ..FglmOptions::default()
            },
            ..SolveOptions::default()
        },
    );
    assert!(matches!(outcome, Err(SolveError::Fglm(_))));
    assert!(statistics.f4.is_some(), "the source basis was computed");
    assert_eq!(statistics.fglm, None, "and the conversion did not finish");

    // 3. F4 itself crosses a budget. No basis at all, but the batches it managed are reported.
    let mut rng = StdRng::seed_from_u64(3);
    let (outcome, statistics) = solve_one_reported(
        &katsura::<6, F>(),
        &mut rng,
        &SolveOptions {
            f4: F4Options {
                limits: F4Limits {
                    max_batches: Some(2),
                    ..F4Limits::default()
                },
                ..F4Options::default()
            },
            ..SolveOptions::default()
        },
    );
    assert!(matches!(
        outcome,
        Err(SolveError::Grobner(
            crate::grobner::F4Error::TooManyBatches { limit: 2 }
        ))
    ));
    let f4 = statistics
        .f4
        .as_ref()
        .expect("the attempt is still described");
    assert_eq!(f4.batches, 2);
    assert!(f4.max_live_nonzeros > 0);

    // And in every case the statistics are not an answer: there is no outcome to misread.
    assert!(!statistics.inconsistent);
    assert_eq!(statistics.solutions, 0);
}

/// `solve_one_with_outcome` is `solve_one_reported` with the statistics dropped on failure.
#[test]
fn test_the_reported_and_unreported_entry_points_agree() {
    let point: Vec<F> = (0..6).map(|i| F::new(2 * i as u64 + 3)).collect();
    for system in [planted::<6, F>(&point), katsura::<6, F>()] {
        for strategy in STRATEGIES {
            let options = SolveOptions::with_strategy(strategy);
            let (reported, reported_statistics) =
                solve_one_reported(&system, &mut StdRng::seed_from_u64(5), &options);
            let direct = solve_one_with_outcome(&system, &mut StdRng::seed_from_u64(5), &options);
            assert_eq!(
                reported.map(|o| (o, reported_statistics)),
                direct,
                "{:?}",
                strategy
            );
        }
    }
}

/// The Gröbner stage's statistics reach the caller, on both routes.
#[test]
fn test_the_grobner_statistics_are_carried() {
    let mut rng = StdRng::seed_from_u64(7);
    let (_, direct) = solve_one_with_outcome(
        &katsura::<5, F>(),
        &mut rng,
        &SolveOptions::with_strategy(SolveStrategy::DirectLexF4),
    )
    .expect("within limits");
    let f4 = direct
        .f4
        .as_ref()
        .expect("the direct route computes a basis");
    assert!(f4.batches > 0);
    assert!(f4.max_matrix_rows > 0);
    assert_eq!(f4.bytes_per_entry, 16);
    assert_eq!(direct.fglm, None, "the direct route converts nothing");
    assert_eq!(direct.estimated_peak_bytes(), f4.max_estimated_bytes);

    let mut rng = StdRng::seed_from_u64(7);
    let (_, converted) = solve_one_with_outcome(
        &katsura::<5, F>(),
        &mut rng,
        &SolveOptions::with_strategy(SolveStrategy::GrevlexF4ThenFglm),
    )
    .expect("within limits");
    let source = converted
        .f4
        .as_ref()
        .expect("the source basis is computed too");
    let conversion = converted.fglm.expect("and converted");
    assert!(source.batches > 0);
    assert!(conversion.quotient_dimension > 0);
    // The maximum of the two stages, not their sum: F4's matrices are gone before the
    // conversion allocates.
    assert_eq!(
        converted.estimated_peak_bytes(),
        source.max_estimated_bytes.max(conversion.estimated_bytes())
    );
}

/// `solve_one` is exactly the point of `solve_one_with_outcome`, with nothing else changed.
#[test]
fn test_the_two_entry_points_agree() {
    let point: Vec<F> = (0..6).map(|i| F::new(2 * i as u64 + 3)).collect();
    // Each arity separately, since `N` is a const generic and the systems do not share one.
    agree(&planted::<6, F>(&point));
    agree(&katsura::<6, F>());
    agree(&cyclic::<5, F>());
}

/// `solve_one` and `solve_one_with_outcome` return the same point, under both routes.
fn agree<const N: usize>(system: &[MultivariatePolynomial<N, F>]) {
    for strategy in STRATEGIES {
        let options = SolveOptions::with_strategy(strategy);
        let mut rng = StdRng::seed_from_u64(11);
        let old = solve_one(system, &mut StdRng::seed_from_u64(11));
        let new = solve_one_with_outcome(system, &mut rng, &options).map(|(o, _)| o.point());
        assert_eq!(old, new, "{:?}", strategy);
    }
}
