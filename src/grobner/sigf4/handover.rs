//! #1324 (M36 package D, plan §3 B2): a signature prefix, then Monte Carlo conventional F4.
//!
//! The prefix is #1076's carry in `Continue` mode: the signature engine stops after a finished
//! degree with work left, and conventional F4 starts from the elements at minimal leads plus the
//! inputs. Here that leg screens its zero rows ([`MonteCarloZeros`]), which the exact carry could
//! not, so the result is probabilistic and carries the conventional leg's bound.
//!
//! Soundness. Every prefix element is in the input ideal and the seed contains the inputs, so
//! the seed generates the input ideal exactly: the prefix adds no error. The leg's whole-call
//! bound and its output check, both stated over the seed, are therefore statements about the
//! input ideal. A prefix that finishes before the boundary is an exact signature run.

use std::time::{Duration, Instant};

use super::{
    carry::{Boundary, Carry, CarryMode},
    conventional_options, engine, SigF4Error, SigF4Options, SigF4Statistics,
};
use crate::{
    fields::KnownOrder,
    grobner::{
        f4::{f4_monte_carlo, F4Statistics, MonteCarloZeros},
        probabilistic::{
            OutputCheckOutcome, ProbabilisticBasis, ProbabilisticGuarantee, ProbabilisticRoute,
        },
    },
    poly::MonomialOrder,
    MultivariatePolynomial,
};

/// A handover's configuration.
#[derive(Clone, Debug)]
pub struct HandoverOptions {
    /// When the signature prefix stops.
    pub boundary: Boundary,
    /// The conventional leg's screening.
    pub monte_carlo: MonteCarloZeros,
    /// The prefix's options; its `carry` is overwritten. Its workers and wall budget also bound
    /// the conventional leg.
    pub signature: SigF4Options,
}

impl Default for HandoverOptions {
    fn default() -> Self {
        Self {
            boundary: Boundary::LeadFall,
            monte_carlo: MonteCarloZeros::new(0),
            signature: SigF4Options::default(),
        }
    }
}

/// What a handover did.
#[derive(Clone, Debug, Default)]
pub struct HandoverStatistics {
    /// The prefix, or the whole run when the boundary was never reached.
    pub signature: SigF4Statistics,
    /// The conventional leg; `None` when the signature run finished.
    pub conventional: Option<F4Statistics>,
    /// The last signature degree finished before the handover.
    pub degree: Option<u64>,
    /// Polynomials the conventional leg was given, inputs included.
    pub seed: usize,
    /// Wall time of the prefix.
    pub prefix: Duration,
    /// Wall time of the conventional leg.
    pub leg: Duration,
}

/// The reduced Gröbner basis by a signature prefix and Monte Carlo conventional F4.
///
/// # Errors
/// As [`super::sig_f4`] for the prefix, and [`SigF4Error::Budget`] for the conventional leg.
pub fn f4_handover<const N: usize, F: KnownOrder>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &HandoverOptions,
) -> Result<ProbabilisticBasis<N, F, HandoverStatistics>, SigF4Error> {
    let started = Instant::now();
    let signature = SigF4Options {
        research: crate::grobner::sigf4::SignatureResearch {
            carry: Some(Carry {
                boundary: options.boundary,
                mode: CarryMode::Continue,
            }),
            ..(options.signature.clone()).research
        },
        ..options.signature.clone()
    };
    engine::refuse_sketch(&signature)?;
    let mut statistics = HandoverStatistics::default();
    let mut exported = None;
    let basis = engine::run_to(
        generators,
        order,
        &signature,
        &mut statistics.signature,
        Some(&mut exported),
    )?;
    statistics.prefix = started.elapsed();
    let configuration = options.monte_carlo.resolved::<F>();
    let Some((degree, _, seed)) = exported else {
        return Ok(ProbabilisticBasis {
            basis,
            guarantee: ProbabilisticGuarantee {
                route: ProbabilisticRoute::Handover,
                seed: configuration.seed,
                seed_source: configuration.seed_source,
                atom: crate::grobner::f4::monte_carlo::atom::<F>(),
                run_bound: 0.0,
                failures: 0,
                output_check: OutputCheckOutcome::NotRun,
                certified: false,
            },
            statistics,
        });
    };
    statistics.degree = Some(degree);
    statistics.seed = seed.len();
    let remaining = signature
        .max_wall_time
        .map(|budget| budget.saturating_sub(started.elapsed()));
    let mut leg = conventional_options(&signature, remaining);
    leg.verification.monte_carlo = Some(configuration);
    let clock = Instant::now();
    let run = f4_monte_carlo(&seed, order, &leg).map_err(SigF4Error::Budget)?;
    statistics.leg = clock.elapsed();
    statistics.conventional = Some(run.statistics);
    Ok(ProbabilisticBasis {
        basis: run.basis,
        guarantee: ProbabilisticGuarantee {
            route: ProbabilisticRoute::Handover,
            ..run.guarantee
        },
        statistics,
    })
}
