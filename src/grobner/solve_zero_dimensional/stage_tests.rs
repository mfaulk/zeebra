//! #1803 item 2: the point task's stage clocks, under `SolveOptions::measure_stages`.

use std::time::Duration;

use rand::{prelude::StdRng, SeedableRng};

use super::{
    solve_one_reported, solve_zero_dimensional_with_options, SolveOptions, SolveOutcome,
    SolveStrategy,
};
use crate::{
    fields::Zp2147483647,
    grobner::{benchmark_systems::planted, ConversionStrategy, FglmOptions},
    FiniteField,
};

type F = Zp2147483647;

fn planted_system() -> Vec<crate::MultivariatePolynomial<6, F>> {
    let point: Vec<F> = (0..6).map(|i| F::new(2 * i as u64 + 3)).collect();
    planted::<6, F>(&point)
}

fn measured(strategy: SolveStrategy, conversion: ConversionStrategy) -> SolveOptions {
    SolveOptions {
        measure_stages: true,
        fglm: FglmOptions {
            conversion_strategy: conversion,
            ..FglmOptions::default()
        },
        ..SolveOptions::with_strategy(strategy)
    }
}

/// The converting route's reply carries every stage it ran, and the point is the unmeasured one.
#[test]
fn test_a_measured_point_solve_reports_its_stages() {
    let system = planted_system();
    for conversion in [ConversionStrategy::Classical, ConversionStrategy::Wiedemann] {
        let options = measured(SolveStrategy::GrevlexF4ThenFglm, conversion);
        let (outcome, statistics) =
            solve_one_reported(&system, &mut StdRng::seed_from_u64(7), &options);
        let outcome = outcome.expect("within limits");
        assert!(matches!(outcome, SolveOutcome::Point(_)), "{outcome:?}");
        let stages = statistics.stages.expect("measured");
        assert!(stages.basis > Duration::ZERO, "{stages:?}");
        assert!(stages.operators > Duration::ZERO, "{stages:?}");
        assert!(stages.dependence > Duration::ZERO, "{stages:?}");
        assert!(stages.extraction > Duration::ZERO, "{stages:?}");
        assert!(stages.check > Duration::ZERO, "{stages:?}");
        let fglm = statistics.fglm.expect("converted").timings;
        assert_eq!(stages.sequence, fglm.scalar_sequence, "{conversion:?}");
        assert_eq!(
            stages.sequence + stages.dependence,
            fglm.dependence,
            "{conversion:?}"
        );

        let unmeasured = SolveOptions {
            measure_stages: false,
            ..options
        };
        let (plain, plain_statistics) =
            solve_one_reported(&system, &mut StdRng::seed_from_u64(7), &unmeasured);
        assert_eq!(plain.expect("within limits"), outcome);
        assert_eq!(plain_statistics.stages, None);
    }
}

/// The direct route converts nothing, and the every-point search reports its stages too.
#[test]
fn test_the_direct_route_has_no_conversion_stages() {
    let system = planted_system();
    let options = measured(SolveStrategy::DirectLexF4, ConversionStrategy::default());
    let (points, statistics) =
        solve_zero_dimensional_with_options(&system, &mut StdRng::seed_from_u64(7), &options)
            .expect("within limits");
    assert!(!points.is_empty());
    let stages = statistics.stages.expect("measured");
    assert!(stages.basis > Duration::ZERO, "{stages:?}");
    assert_eq!(
        (stages.operators, stages.sequence, stages.dependence),
        (Duration::ZERO, Duration::ZERO, Duration::ZERO)
    );
    assert!(stages.extraction > Duration::ZERO, "{stages:?}");
    assert!(stages.check > Duration::ZERO, "{stages:?}");
    assert_eq!(
        stages.sum(),
        stages.basis + stages.extraction + stages.check
    );
}
