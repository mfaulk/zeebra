use std::time::{Duration, Instant};

use rand::{CryptoRng, RngCore};

use super::{Attempt, Certificate, Complete, Report, Stop};
use crate::{
    grobner::{
        classify_ideal,
        f4::f4_cancellable_reported,
        fglm_to_lex_with_control,
        solve_zero_dimensional::first_until,
        transform::{
            fill_gate::{eliminate_until, is_affine},
            propagation::propagate_until,
            FillGate,
        },
        F4Options, FglmControl, FglmOptions, SolveOptions, SolveOutcome, SolveStatistics,
        SolveStrategy,
    },
    KnownOrder, MonomialOrder, MultivariatePolynomial,
};

/// Cooperative wall limits for one system, including verification.
#[derive(Clone, Debug)]
pub struct Options {
    pub wall: Duration,
    /// Maximum time per preliminary route. Zero skips both.
    pub probe_limit: Duration,
    pub max_forks: usize,
    /// Disable affine elimination with `None`.
    pub projection: Option<FillGate>,
    /// Exact strategy for both projected and original systems.
    pub strategy: SolveStrategy,
    pub f4: F4Options,
    pub fglm: FglmOptions,
}

impl Options {
    /// Allow each preliminary route up to two percent of the total.
    pub fn new(wall: Duration) -> Self {
        Self {
            wall,
            probe_limit: wall / 50,
            max_forks: 0,
            projection: Some(FillGate::default()),
            strategy: SolveStrategy::default(),
            f4: F4Options::default(),
            fglm: FglmOptions::default(),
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

fn witness_only<const N: usize, F>(result: Complete<N, F>) -> Complete<N, F> {
    match result {
        Complete::NoneCertified(_) => Complete::Unknown(Stop::BoundReached),
        other => other,
    }
}

/// Seek one verified point. Only the final exact solve can certify absence.
/// Deadlines are checked between units of work. An individual operation can
/// overrun, in which case its result is discarded and its full time charged.
pub fn solve<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    options: &Options,
    rng: &mut R,
) -> Report<N, F> {
    let total = Clock {
        start: Instant::now(),
        limit: options.wall,
    };
    let mut attempts = Vec::new();
    let limit = options.probe_limit;
    if !limit.is_zero() && !total.expired() {
        let outcome = attempt(&mut attempts, "propagation", total, limit, |clock| {
            witness_only(
                propagate_until(system, options.max_forks, rng, || clock.expired()).outcome,
            )
        });
        if matches!(outcome, Complete::Found(_)) {
            return Report { outcome, attempts };
        }
        if let Some(gate) = options.projection.filter(|_| !total.expired()) {
            let outcome = attempt(&mut attempts, "projection", total, limit, |clock| {
                if !system.iter().any(|row| clock.expired() || is_affine(row)) {
                    return Complete::Unknown(Stop::Inapplicable);
                }
                let Some(gated) = eliminate_until(system, &gate, || clock.expired()) else {
                    return Complete::Unknown(Stop::Budget);
                };
                if gated.record.is_empty() {
                    return Complete::Unknown(Stop::Inapplicable);
                }
                let pinned = gated.record.pin(&gated.reduced);
                match exact(&pinned, options, clock, rng) {
                    Complete::Found(point) => {
                        Complete::verify(system, gated.record.reconstruct(point.point()))
                    }
                    other => witness_only(other),
                }
            });
            if matches!(outcome, Complete::Found(_)) {
                return Report { outcome, attempts };
            }
        }
    }
    let outcome = attempt(&mut attempts, "complete", total, options.wall, |clock| {
        exact(system, options, clock, rng)
    });
    Report { outcome, attempts }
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

fn exact<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    options: &Options,
    clock: Clock,
    rng: &mut R,
) -> Complete<N, F> {
    let budget = Complete::Unknown(Stop::Budget);
    let mut f4 = options.f4.clone();
    let left = clock.remaining();
    if left.is_zero() {
        return budget;
    }
    f4.limits.max_wall_time = Some(f4.limits.max_wall_time.map_or(left, |cap| cap.min(left)));
    let order = match options.strategy {
        SolveStrategy::DirectLexF4 => MonomialOrder::Lexicographic,
        SolveStrategy::GrevlexF4ThenFglm => MonomialOrder::GradedReverseLexicographic,
    };
    let stop = || clock.expired();
    let Ok(basis) = f4_cancellable_reported(system, order, &f4, Some(&stop)).0 else {
        return budget;
    };
    if clock.expired() {
        return budget;
    }
    let lex = match options.strategy {
        SolveStrategy::DirectLexF4 => basis,
        SolveStrategy::GrevlexF4ThenFglm => {
            if !classify_ideal(&basis, order).is_finite_dimensional() {
                return Complete::Unknown(Stop::Inapplicable);
            }
            let control = FglmControl::unlimited().with_time_limit(clock.remaining());
            let (lex, _) = fglm_to_lex_with_control(&basis, order, &options.fglm, &control);
            let Ok(lex) = lex else { return budget };
            lex
        }
    };
    if clock.expired() {
        return budget;
    }
    match first_until(
        &lex,
        system,
        &SolveOptions::default(),
        &mut SolveStatistics::default(),
        rng,
        clock.start.checked_add(clock.limit),
    ) {
        Ok(Some(SolveOutcome::Point(point))) => Complete::verify(system, point),
        Ok(Some(SolveOutcome::NoBaseFieldPoint)) => {
            Complete::NoneCertified(Certificate::NoBaseFieldPoint)
        }
        Ok(Some(SolveOutcome::Inconsistent)) => Complete::NoneCertified(Certificate::Inconsistent),
        Err(crate::grobner::SolveError::PositiveDimensional) => {
            Complete::Unknown(Stop::Inapplicable)
        }
        _ => budget,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::{Zp13 as F, Zp2147483647},
        grobner::transform::satisfies,
        FiniteField, Monomial, One,
    };
    use rand::{rngs::StdRng, SeedableRng};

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
        let systems = [rows(&["x - 2", "x*y - 2"]), rows(&["x + y - 3", "x*y - 2"])];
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
            assert_eq!(report.attempts.len(), i + 1);
            assert_eq!(report.attempts[i].route, ["propagation", "projection"][i]);
            assert_eq!(report.attempts[i].outcome, report.outcome);
        }
    }

    #[test]
    fn only_complete_route_certifies_absence() {
        for strategy in [SolveStrategy::DirectLexF4, SolveStrategy::GrevlexF4ThenFglm] {
            let mut options = Options::new(Duration::from_secs(300));
            options.strategy = strategy;
            for (system, expected) in [
                (rows(&["x^2 - 2", "y"]), Certificate::NoBaseFieldPoint),
                (rows(&["x", "x - 1", "y"]), Certificate::Inconsistent),
            ] {
                let report = solve(&system, &options, &mut StdRng::seed_from_u64(2));
                assert_eq!(report.outcome, Complete::NoneCertified(expected));
                assert_eq!(report.attempts.len(), 3);
                assert!(report.attempts[..2]
                    .iter()
                    .all(|a| matches!(a.outcome, Complete::Unknown(_))));
                assert_eq!(report.attempts[2].route, "complete");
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

    /// Each probe stops within its one-millisecond share, and the whole report within the wall,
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
        assert_eq!(routes, ["propagation", "projection", "complete"]);
        for probe in &report.attempts[..2] {
            assert!(matches!(probe.outcome, Complete::Unknown(_)), "{probe:?}");
            assert!(probe.wall <= options.probe_limit + SLACK, "{probe:?}");
        }
        assert!(elapsed <= wall + SLACK, "{elapsed:?}");
    }

    /// The projection route refuses a substitution that would grow the system, which blind
    /// elimination would make, and leaves the answer to the complete route.
    #[test]
    fn projection_is_fill_gated() {
        let system = rows(&["x^4 + y^4 - 1", "x + y - 3"]);
        let (_, blind) = crate::grobner::transform::eliminate_affine(&system);
        assert!(!blind.is_empty());
        let report = solve(
            &system,
            &Options::new(Duration::from_secs(60)),
            &mut StdRng::seed_from_u64(7),
        );
        assert_eq!(report.attempts[1].route, "projection");
        assert_eq!(
            report.attempts[1].outcome,
            Complete::Unknown(Stop::Inapplicable)
        );
        assert_eq!(report.attempts[2].route, "complete");
        assert_eq!(report.attempts[2].outcome, report.outcome);
        assert!(!matches!(report.outcome, Complete::Unknown(_)));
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
        assert!(eliminate_until(&system, &FillGate::default(), || true).is_none());
        assert_eq!(
            propagate_until(&system, 0, &mut rng, || true).outcome,
            Complete::Unknown(Stop::Budget)
        );
    }
}
