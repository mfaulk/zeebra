//! M45 P1 (#2329): the propagation probe as the opening step of every one-point entry point.
//!
//! Over 2^31 - 1 in two and three variables, rings the other solve tests already put through
//! the pipeline: the optimized test harness compiles at the CI runner's memory limit, and each
//! new (variables, field) pair is another copy of F4 and FGLM in it.

use std::{
    sync::atomic::AtomicBool,
    time::{Duration, Instant},
};

use rand::{prelude::StdRng, SeedableRng};

use super::{
    solve_one, solve_one_controlled, solve_one_reported, solve_one_with_outcome,
    solve_zero_dimensional_with_options, PointProbe, SolveError, SolveOptions, SolveOutcome,
    SolveStatistics, SolveStrategy,
};
use crate::{
    fields::Zp2147483647 as F,
    grobner::{first_point::Stop, transform::satisfies, FglmControl},
    FiniteField, MultivariatePolynomial,
};

const STRATEGIES: [SolveStrategy; 2] =
    [SolveStrategy::DirectLexF4, SolveStrategy::GrevlexF4ThenFglm];

fn parse<const N: usize>(rows: &[&str], vars: [&str; N]) -> Vec<MultivariatePolynomial<N, F>> {
    rows.iter()
        .map(|row| MultivariatePolynomial::parse(row, vars).expect("parses"))
        .collect()
}

/// A chain in the AIR chain's shape: each generator has one unknown once the ones before it are
/// solved, and the point is (2, 8, 16).
fn chain() -> Vec<MultivariatePolynomial<3, F>> {
    parse(&["y - x^3", "x - 2", "z - x*y"], ["x", "y", "z"])
}

fn run<const N: usize>(
    system: &[MultivariatePolynomial<N, F>],
    options: &SolveOptions,
    seed: u64,
) -> (Result<SolveOutcome<N, F>, SolveError>, SolveStatistics) {
    solve_one_reported(system, &mut StdRng::seed_from_u64(seed), options)
}

/// The probe is on in the default options at its stated work limit with no forks, and `complete_only` and `PointProbe::off` are the complete route alone.
#[test]
fn the_default_options_open_with_the_probe() {
    let default = SolveOptions::default();
    assert_eq!(default.probe, PointProbe::default());
    assert!(!default.probe.is_off());
    assert_eq!(default.probe.max_passes, PointProbe::DEFAULT_MAX_PASSES);
    assert_eq!(default.probe.max_forks, 0);
    for strategy in STRATEGIES {
        assert!(!SolveOptions::with_strategy(strategy).probe.is_off());
    }
    assert!(SolveOptions::default().complete_only().probe.is_off());
    assert!(PointProbe::off().is_off());
}

/// On a chain every one-point entry point returns the probe's point, which satisfies every generator and is the complete route's point, with a probe record and no basis computed.
#[test]
fn a_chain_is_solved_by_the_probe_and_agrees_with_the_complete_route() {
    let system = chain();
    let point = solve_one(&system, &mut StdRng::seed_from_u64(1))
        .unwrap()
        .expect("a point");
    assert!(satisfies(&system, &point));
    for strategy in STRATEGIES {
        let options = SolveOptions::with_strategy(strategy);
        let (outcome, statistics) = run(&system, &options, 1);
        assert_eq!(outcome, Ok(SolveOutcome::Point(point)));
        let probe = statistics.probe.expect("the probe ran");
        assert!(probe.found());
        assert!(probe.work > 0 && probe.work <= probe.work_limit);
        assert_eq!(statistics.solutions, 1);
        assert!(statistics.f4.is_none() && statistics.fglm.is_none());

        let (complete, statistics) = run(&system, &options.clone().complete_only(), 1);
        assert_eq!(complete, Ok(SolveOutcome::Point(point)));
        assert_eq!(statistics.probe, None);
        assert!(statistics.f4.is_some());
    }
}

/// With no generator in one variable the probe does no work and the answer, the statistics and the error are the complete route's.
#[test]
fn a_system_the_probe_does_not_apply_to_gets_the_complete_routes_answer() {
    for strategy in STRATEGIES {
        let options = SolveOptions::with_strategy(strategy);
        for system in [
            parse(&["x^2 + y^2 - 5", "x*y - 2"], ["x", "y"]),
            parse(&["x^2 + y^2 - 3", "x*y - 1", "x + y - 1"], ["x", "y"]),
            parse(&["x*y - 6"], ["x", "y"]),
        ] {
            let (outcome, statistics) = run(&system, &options, 5);
            let (complete, mut expected) = run(&system, &options.clone().complete_only(), 5);
            assert_eq!(outcome, complete);
            let probe = statistics.probe.expect("the probe ran");
            assert_eq!(probe.stop, Some(Stop::Inapplicable));
            assert_eq!(probe.work, 0);
            expected.probe = statistics.probe;
            assert_eq!(statistics, expected);
        }
    }
}

/// A probe that starts and cannot finish draws nothing from the caller's generator: among several points the complete route returns the one it returns with the probe off.
#[test]
fn a_stalled_probe_leaves_the_complete_routes_point_unchanged() {
    // x is forced; y has two roots, which the probe may not choose between without a fork.
    let system = parse(&["x - 1", "y^2 - 4", "z - y"], ["x", "y", "z"]);
    for strategy in STRATEGIES {
        let options = SolveOptions::with_strategy(strategy);
        for seed in 0..8 {
            let (outcome, statistics) = run(&system, &options, seed);
            let (complete, _) = run(&system, &options.clone().complete_only(), seed);
            assert_eq!(outcome, complete, "seed {seed}");
            let Ok(SolveOutcome::Point(point)) = outcome else {
                panic!("{outcome:?}")
            };
            assert!(satisfies(&system, &point));
            let probe = statistics.probe.expect("the probe ran");
            assert_eq!(probe.stop, Some(Stop::BoundReached));
            assert!(statistics.f4.is_some());
        }
    }
}

/// The work limit is counted and not timed: a chain needs the same work on every run, a limit below it stops the probe with `BoundReached` at no more than the limit, and the complete route then returns the same point.
#[test]
fn the_probe_limit_is_work_and_is_deterministic() {
    let system = chain();
    let terms: u64 = system.iter().map(|row| row.terms().len() as u64).sum();
    let (found, full) = run(&system, &SolveOptions::default(), 1);
    let full = full.probe.unwrap();
    assert_eq!(
        full.work_limit,
        u64::from(PointProbe::DEFAULT_MAX_PASSES) * terms
    );
    for _ in 0..3 {
        assert_eq!(
            run(&system, &SolveOptions::default(), 9).1.probe,
            Some(full)
        );
    }
    // One pass pays for the incidence lists and nothing else.
    let mut options = SolveOptions::default();
    options.probe.max_passes = 1;
    let (outcome, statistics) = run(&system, &options, 1);
    assert_eq!(outcome, found);
    let limited = statistics.probe.unwrap();
    assert_eq!(limited.stop, Some(Stop::BoundReached));
    assert_eq!(limited.work_limit, terms);
    assert!(limited.work <= full.work);
    assert!(statistics.f4.is_some());
}

/// Only the complete route reports absence: where propagation itself meets the contradiction, the answer still comes from a basis, as `Inconsistent` or `NoBaseFieldPoint`.
#[test]
fn the_probe_never_reports_absence() {
    for (rows, expected) in [
        (
            &["x - 2", "x*y - 6", "y - 4"][..],
            SolveOutcome::Inconsistent,
        ),
        // 3 is not a square modulo 2^31 - 1.
        (&["x - 3", "y^2 - x"][..], SolveOutcome::NoBaseFieldPoint),
    ] {
        let system = parse(rows, ["x", "y"]);
        for strategy in STRATEGIES {
            let (outcome, statistics) = run(&system, &SolveOptions::with_strategy(strategy), 3);
            assert_eq!(outcome, Ok(expected));
            assert!(!statistics.probe.expect("the probe ran").found());
            assert!(statistics.f4.is_some());
        }
    }
}

/// The documented change of answer: a system that is not zero-dimensional and has one base-field point the probe reaches returns that point by default, and `PositiveDimensional` from the complete route alone.
#[test]
fn a_positive_dimensional_system_with_a_forced_point_returns_it() {
    // x (x^2 - 3) and (x^2 - 3)(y - 3): 3 is not a square modulo 2^31 - 1, so x = 0 and then
    // y = 3 over the base field, while y is free on x^2 = 3 over the closure.
    let system = parse(&["x^3 - 3*x", "x^2*y - 3*x^2 - 3*y + 9"], ["x", "y"]);
    for strategy in STRATEGIES {
        let options = SolveOptions::with_strategy(strategy);
        let (outcome, statistics) = run(&system, &options, 2);
        assert_eq!(outcome, Ok(SolveOutcome::Point([F::new(0), F::new(3)])));
        assert!(statistics.probe.unwrap().found());
        let (complete, _) = run(&system, &options.complete_only(), 2);
        assert_eq!(complete, Err(SolveError::PositiveDimensional));
    }
}

/// With `measure_stages` the probe's time is its own stage, counted in the sum, whether or not it found the point.
#[test]
fn the_probe_is_a_stage() {
    let measured = SolveOptions {
        measure_stages: true,
        ..SolveOptions::default()
    };
    let (_, found) = run(&chain(), &measured, 1);
    let stages = found.stages.expect("measured");
    assert!(stages.probe > Duration::ZERO);
    assert_eq!(stages.sum(), stages.probe);
    let stalled = parse(&["x - 1", "y^2 - 4", "z - y"], ["x", "y", "z"]);
    let (_, statistics) = run(&stalled, &measured, 1);
    let stages = statistics.stages.expect("measured");
    assert!(stages.probe > Duration::ZERO && stages.basis > Duration::ZERO);
    assert!(stages.sum() >= stages.probe + stages.basis);
}

/// The all-solutions entry point never probes.
#[test]
fn the_all_solutions_entry_point_does_not_probe() {
    let (points, statistics) = solve_zero_dimensional_with_options(
        &chain(),
        &mut StdRng::seed_from_u64(1),
        &SolveOptions::default(),
    )
    .unwrap();
    assert_eq!(points.len(), 1);
    assert_eq!(statistics.probe, None);
    assert!(statistics.f4.is_some());
}

/// A control that has expired or been cancelled gives an error from every stage it reaches and never an answer, on a system the probe would solve and on one it would not; an unlimited control is `solve_one_with_outcome`.
#[test]
fn a_stopped_control_is_an_error_and_never_an_answer() {
    let systems = [
        chain(),
        parse(&["x - 1", "y^2 - 4", "z - y"], ["x", "y", "z"]),
        parse(&["x + y - 5", "x*y - 6", "z - x*y*z - 1"], ["x", "y", "z"]),
    ];
    let cancel = AtomicBool::new(true);
    for system in &systems {
        for strategy in STRATEGIES {
            let options = SolveOptions::with_strategy(strategy);
            for control in [
                FglmControl::unlimited().with_deadline(Instant::now()),
                FglmControl::unlimited().with_cancellation(&cancel),
            ] {
                let (outcome, _) =
                    solve_one_controlled(system, &mut StdRng::seed_from_u64(4), &options, &control);
                let error = outcome.expect_err("a stop is never an answer");
                assert!(error.is_resource_failure(), "{error:?}");
            }
            let (controlled, statistics) = solve_one_controlled(
                system,
                &mut StdRng::seed_from_u64(4),
                &options,
                &FglmControl::unlimited(),
            );
            let plain = solve_one_with_outcome(system, &mut StdRng::seed_from_u64(4), &options);
            assert_eq!(controlled.map(|outcome| (outcome, statistics)), plain);
        }
    }
}
