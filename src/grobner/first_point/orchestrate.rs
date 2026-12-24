use std::time::{Duration, Instant};

use rand::{CryptoRng, RngCore};

use super::{Attempt, Certificate, Complete, Report, Stop};
use crate::{
    grobner::{
        solve_zero_dimensional::{complete_point, probe_point},
        FglmControl, SolveError, SolveOptions, SolveOutcome, SolveStatistics,
    },
    KnownOrder, MultivariatePolynomial,
};

/// A cooperative wall for one system, verification included, around the one-point pipeline
/// [`solve_one`](crate::grobner::solve_one) runs.
#[derive(Clone, Debug)]
pub struct Options {
    pub wall: Duration,
    /// A wall limit on the propagation probe, beside the work limit of
    /// [`SolveOptions::probe`]. Zero skips the probe.
    pub probe_limit: Duration,
    /// The pipeline's options: the probe's work limit, the complete route's strategy, its F4
    /// and conversion limits and its search budgets.
    pub solve: SolveOptions,
}

impl Options {
    /// Allow the probe up to two percent of the total, under the default [`SolveOptions`].
    pub fn new(wall: Duration) -> Self {
        Self {
            wall,
            probe_limit: wall / 50,
            solve: SolveOptions::default(),
        }
    }
}

#[derive(Clone, Copy)]
struct Clock {
    start: Instant,
    limit: Duration,
}

impl Clock {
    fn remaining(self) -> Duration {
        self.limit.saturating_sub(self.start.elapsed())
    }

    fn expired(self) -> bool {
        self.remaining().is_zero()
    }

    fn deadline(self) -> Option<Instant> {
        self.start.checked_add(self.limit)
    }
}

fn attempt<const N: usize, F: Copy>(
    attempts: &mut Vec<Attempt<N, F>>,
    route: &'static str,
    total: Clock,
    limit: Duration,
    run: impl FnOnce(Clock) -> Complete<N, F>,
) -> Complete<N, F> {
    let clock = Clock {
        start: Instant::now(),
        limit: limit.min(total.remaining()),
    };
    let result = if clock.expired() {
        Complete::Unknown(Stop::Budget)
    } else {
        run(clock)
    };
    let wall = clock.start.elapsed();
    let outcome = if wall >= clock.limit {
        Complete::Unknown(Stop::Budget)
    } else {
        result
    };
    attempts.push(Attempt {
        route,
        outcome,
        wall,
        peak_bytes: None,
    });
    outcome
}

/// Seek one verified point. Only the complete route can certify absence.
/// Deadlines are checked between units of work. An individual operation can
/// overrun, in which case its result is discarded and its full time charged.
pub fn solve<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    options: &Options,
    rng: &mut R,
) -> Report<N, F> {
    solve_with_control(system, options, &FglmControl::unlimited(), rng)
}

/// As [`solve`], under the caller's conversion control as well: its certificate and
/// product-team settings, its cancellation, and the earlier of its deadline and the wall.
pub fn solve_with_control<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    options: &Options,
    control: &FglmControl<'_>,
    rng: &mut R,
) -> Report<N, F> {
    let total = Clock {
        start: Instant::now(),
        limit: options.wall,
    };
    let mut attempts = Vec::new();
    let mut statistics = SolveStatistics::default();
    let limit = options.probe_limit;
    if !limit.is_zero() && !options.solve.probe.is_off() && !total.expired() {
        let outcome = attempt(&mut attempts, "propagation", total, limit, |clock| {
            let expired = || clock.expired() || control.expired();
            match probe_point(system, &options.solve, &expired, &mut statistics) {
                Some(point) => Complete::Found(point),
                None => Complete::Unknown(
                    statistics
                        .probe
                        .and_then(|probe| probe.stop)
                        .unwrap_or(Stop::Budget),
                ),
            }
        });
        if matches!(outcome, Complete::Found(_)) {
            return Report {
                outcome,
                attempts,
                error: None,
                statistics,
            };
        }
    }
    let mut error = None;
    let outcome = attempt(&mut attempts, "complete", total, options.wall, |clock| {
        let bounded = control.bounded_by(clock.deadline());
        match complete_point(system, rng, &options.solve, &bounded, &mut statistics) {
            Ok(SolveOutcome::Point(point)) => Complete::verify(system, point),
            Ok(SolveOutcome::NoBaseFieldPoint) => {
                Complete::NoneCertified(Certificate::NoBaseFieldPoint)
            }
            Ok(SolveOutcome::Inconsistent) => Complete::NoneCertified(Certificate::Inconsistent),
            Err(stopped) => {
                error = Some(stopped);
                Complete::Unknown(match stopped {
                    SolveError::PositiveDimensional => Stop::Inapplicable,
                    _ => Stop::Budget,
                })
            }
        }
    });
    Report {
        outcome,
        attempts,
        error,
        statistics,
    }
}

/// Solve in input order with a fresh wall allowance per system and a shared RNG.
pub fn solve_batch<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    systems: &[Vec<MultivariatePolynomial<N, F>>],
    options: &Options,
    rng: &mut R,
) -> Vec<Report<N, F>> {
    systems
        .iter()
        .map(|system| solve(system, options, rng))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::{Zp13 as F, Zp2147483647},
        grobner::{
            solve_one_with_outcome,
            solve_zero_dimensional::first_until,
            transform::{propagation::propagate_until, satisfies},
            PointProbe, SolveStrategy,
        },
        FiniteField, Monomial, One,
    };
    use rand::{rngs::StdRng, SeedableRng};
    use std::sync::atomic::AtomicBool;

    type Poly = MultivariatePolynomial<2, F>;

    /// Debug-build allowance past a wall, well under the setup it must interrupt.
    const SLACK: Duration = Duration::from_millis(100);

    fn rows(generators: &[&str]) -> Vec<Poly> {
        generators
            .iter()
            .map(|g| Poly::parse(g, ["x", "y"]).unwrap())
            .collect()
    }

    #[test]
    fn batch_stops_at_first_verified_witness_in_original_coordinates() {
        let systems = [rows(&["x - 2", "x*y - 2"]), rows(&["y - 1", "x*y - 2"])];
        let reports = solve_batch(
            &systems,
            &Options::new(Duration::from_secs(300)),
            &mut StdRng::seed_from_u64(1),
        );
        assert_eq!(reports.len(), 2);
        for (i, report) in reports.iter().enumerate() {
            let Complete::Found(point) = report.outcome else {
                panic!("{report:?}")
            };
            assert!(satisfies(&systems[i], point.point()));
            let [attempt] = report.attempts.as_slice() else {
                panic!("{report:?}")
            };
            assert_eq!(attempt.route, "propagation");
            assert_eq!(attempt.outcome, report.outcome);
            // The probe's answer has a record, and no basis behind it.
            let probe = report.statistics.probe.expect("the probe ran");
            assert!(probe.found() && probe.work > 0 && probe.work <= probe.work_limit);
            assert!(report.statistics.f4.is_none() && report.error.is_none());
        }
    }

    /// The outcome rule on its three sides: a point is returned only after it satisfies every
    /// generator, whichever step found it; absence is the complete route's alone, even when the
    /// probe itself ran into the contradiction; and a refusal carries the complete route's own
    /// error and is never read as absence.
    #[test]
    fn an_answer_is_a_verified_point_a_proof_of_none_or_a_refusal() {
        let options = Options::new(Duration::from_secs(300));
        let solve = |system: &[Poly]| solve(system, &options, &mut StdRng::seed_from_u64(11));
        // Found, by the probe and by the complete route.
        for (system, by) in [
            (rows(&["x - 2", "x*y - 6"]), "propagation"),
            (rows(&["x + y - 5", "x*y - 6"]), "complete"),
        ] {
            let report = solve(&system);
            let Complete::Found(point) = report.outcome else {
                panic!("{report:?}")
            };
            assert!(satisfies(&system, point.point()), "{by}");
            assert_eq!(report.attempts.last().unwrap().route, by);
            assert_eq!(report.error, None);
        }
        // Proven none. In the second system propagation assigns x and then meets `x - 1`.
        for (system, expected) in [
            (rows(&["x^2 - 2", "y"]), Certificate::NoBaseFieldPoint),
            (rows(&["x", "x - 1", "y"]), Certificate::Inconsistent),
            (
                rows(&["x - 2", "x*y - 6", "y - 4"]),
                Certificate::Inconsistent,
            ),
        ] {
            let report = solve(&system);
            assert_eq!(report.outcome, Complete::NoneCertified(expected));
            let [probe, complete] = report.attempts.as_slice() else {
                panic!("{report:?}")
            };
            assert!(matches!(probe.outcome, Complete::Unknown(_)), "{probe:?}");
            assert_eq!(complete.route, "complete");
            assert_eq!(report.error, None);
        }
        // Refused: a curve, and a search the caller's own branch budget stops.
        let curve = solve(&rows(&["x*y - 1"]));
        assert_eq!(curve.outcome, Complete::Unknown(Stop::Inapplicable));
        assert_eq!(curve.error, Some(SolveError::PositiveDimensional));
        let mut capped = Options::new(Duration::from_secs(300));
        capped.solve.max_branches = Some(0);
        let system = rows(&["x + y - 5", "x*y - 6"]);
        let report = super::solve(&system, &capped, &mut StdRng::seed_from_u64(11));
        assert_eq!(report.outcome, Complete::Unknown(Stop::Budget));
        assert_eq!(report.error, Some(SolveError::TooManyBranches { limit: 0 }));
    }

    /// The orchestrator's complete route is `solve_one`'s: with the probe off it returns the
    /// point, the statistics and the error `solve_one_with_outcome` returns under the same
    /// options and seed.
    #[test]
    fn the_complete_route_is_the_one_solve_one_runs() {
        for strategy in [SolveStrategy::DirectLexF4, SolveStrategy::GrevlexF4ThenFglm] {
            let mut options = Options::new(Duration::from_secs(300));
            options.solve.strategy = strategy;
            options.solve.probe = PointProbe::off();
            for system in [
                rows(&["x^2 + y^2 - 5", "x*y - 2"]),
                rows(&["x^2 - 2", "y"]),
                rows(&["x*y - 1"]),
            ] {
                let report = solve(&system, &options, &mut StdRng::seed_from_u64(21));
                let direct =
                    solve_one_with_outcome(&system, &mut StdRng::seed_from_u64(21), &options.solve);
                match direct {
                    Ok((SolveOutcome::Point(point), statistics)) => {
                        let Complete::Found(found) = report.outcome else {
                            panic!("{report:?}")
                        };
                        assert_eq!(found.point(), &point);
                        assert_eq!(report.statistics, statistics);
                    }
                    Ok((_, statistics)) => {
                        assert!(matches!(report.outcome, Complete::NoneCertified(_)));
                        assert_eq!(report.statistics, statistics);
                    }
                    Err(error) => {
                        assert!(matches!(report.outcome, Complete::Unknown(_)));
                        assert_eq!(report.error, Some(error));
                    }
                }
                assert_eq!(report.attempts.len(), 1);
            }
        }
    }

    /// A caller's control reaches the pipeline: a cancellation set before the call stops the
    /// probe and the complete route, and the report is a refusal, never an answer.
    #[test]
    fn a_cancelled_control_is_a_refusal() {
        let cancel = AtomicBool::new(true);
        let control = FglmControl::unlimited().with_cancellation(&cancel);
        for system in [rows(&["x - 2", "x*y - 6"]), rows(&["x + y - 5", "x*y - 6"])] {
            let report = solve_with_control(
                &system,
                &Options::new(Duration::from_secs(300)),
                &control,
                &mut StdRng::seed_from_u64(31),
            );
            assert_eq!(
                report.outcome,
                Complete::Unknown(Stop::Budget),
                "{report:?}"
            );
            assert!(report.error.is_some_and(|e| e.is_resource_failure()));
        }
    }

    #[test]
    fn only_complete_route_certifies_absence() {
        for strategy in [SolveStrategy::DirectLexF4, SolveStrategy::GrevlexF4ThenFglm] {
            let mut options = Options::new(Duration::from_secs(300));
            options.solve.strategy = strategy;
            for (system, expected) in [
                (rows(&["x^2 - 2", "y"]), Certificate::NoBaseFieldPoint),
                (rows(&["x", "x - 1", "y"]), Certificate::Inconsistent),
            ] {
                let report = solve(&system, &options, &mut StdRng::seed_from_u64(2));
                assert_eq!(report.outcome, Complete::NoneCertified(expected));
                assert_eq!(report.attempts.len(), 2);
                assert!(matches!(report.attempts[0].outcome, Complete::Unknown(_)));
                assert_eq!(report.attempts[1].route, "complete");
            }
        }
    }

    /// Every product `x_i x_j` minus another variable: many generators and pairs to set up.
    fn wide<const N: usize>() -> Vec<MultivariatePolynomial<N, Zp2147483647>> {
        let mut system = Vec::new();
        for i in 0..N {
            for j in i..N {
                let mut exponents = [0u32; N];
                exponents[i] += 1;
                exponents[j] += 1;
                system.push(MultivariatePolynomial::new(&[
                    (Monomial::new(&exponents), Zp2147483647::one()),
                    (
                        Monomial::univariate((i + j + 1) % N, 1),
                        -Zp2147483647::one(),
                    ),
                ]));
            }
        }
        system
    }

    /// A one-millisecond wall stops the complete route inside F4's setup instead of after it.
    #[test]
    fn a_tiny_wall_binds_inside_the_complete_route() {
        let system = wide::<48>();
        let mut options = Options::new(Duration::from_millis(1));
        options.probe_limit = Duration::ZERO;
        let report = solve(&system, &options, &mut StdRng::seed_from_u64(5));
        assert_eq!(report.outcome, Complete::Unknown(Stop::Budget));
        let [attempt] = report.attempts.as_slice() else {
            panic!("{report:?}")
        };
        assert_eq!(attempt.route, "complete");
        assert!(
            attempt.wall <= Duration::from_millis(1) + SLACK,
            "{:?}",
            attempt.wall
        );
    }

    /// The probe stops within its one-millisecond share, and the whole report within the wall,
    /// even when the wall falls in F4's pair seeding.
    // An optimized build completes this system in about 290 ms on the bench host, so the wall is
    // well under that; at 400 ms the nightly release run found the point (#2065).
    #[test]
    fn shares_and_the_total_bind_inside_routes() {
        let mut system = wide::<48>();
        system.push(MultivariatePolynomial::new(&[
            (Monomial::univariate(47, 1), Zp2147483647::one()),
            (Monomial::univariate(46, 1), -Zp2147483647::new(2)),
        ]));
        let wall = Duration::from_millis(40);
        let mut options = Options::new(wall);
        options.probe_limit = Duration::from_millis(1);
        let start = Instant::now();
        let report = solve(&system, &options, &mut StdRng::seed_from_u64(6));
        let elapsed = start.elapsed();
        assert_eq!(
            report.outcome,
            Complete::Unknown(Stop::Budget),
            "{:?}",
            report.attempts
        );
        let routes: Vec<_> = report.attempts.iter().map(|a| a.route).collect();
        assert_eq!(routes, ["propagation", "complete"]);
        let probe = &report.attempts[0];
        assert!(matches!(probe.outcome, Complete::Unknown(_)), "{probe:?}");
        assert!(probe.wall <= options.probe_limit + SLACK, "{probe:?}");
        assert!(elapsed <= wall + SLACK, "{elapsed:?}");
    }

    /// An affine generator with no univariate one is not a probe's to take: propagation does not
    /// apply, and the complete route answers (the fill-gated projection left with M45, #2329).
    #[test]
    fn an_affine_generator_is_left_to_the_complete_route() {
        let system = rows(&["x + y - 3", "x*y - 2"]);
        let report = solve(
            &system,
            &Options::new(Duration::from_secs(60)),
            &mut StdRng::seed_from_u64(7),
        );
        let routes: Vec<_> = report.attempts.iter().map(|a| a.route).collect();
        assert_eq!(routes, ["propagation", "complete"]);
        assert_eq!(
            report.attempts[0].outcome,
            Complete::Unknown(Stop::Inapplicable)
        );
        let Complete::Found(point) = report.outcome else {
            panic!("{report:?}")
        };
        assert!(satisfies(&system, point.point()));
    }

    #[test]
    fn stops_are_inconclusive() {
        let mut rng = StdRng::seed_from_u64(3);
        let mut options = Options::new(Duration::ZERO);
        let system = rows(&["x", "y"]);
        assert_eq!(
            solve(&system, &options, &mut rng).outcome,
            Complete::Unknown(Stop::Budget)
        );
        options.wall = Duration::from_secs(60);
        assert_eq!(
            solve(&rows(&["x*y - 1"]), &options, &mut rng).outcome,
            Complete::Unknown(Stop::Inapplicable)
        );
        let report = solve(&system, &options, &mut rng);
        assert_eq!(report.attempts.len(), 1);
        assert!(matches!(report.outcome, Complete::Found(_)));
        assert!(first_until(
            &system,
            &system,
            &SolveOptions::default(),
            &mut SolveStatistics::default(),
            &mut rng,
            Some(Instant::now())
        )
        .unwrap()
        .is_none());
        assert_eq!(
            propagate_until(&system, 0, &mut rng, || true).outcome,
            Complete::Unknown(Stop::Budget)
        );
    }
}
