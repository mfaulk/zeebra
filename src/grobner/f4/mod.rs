//! F4 batch matrices span pair relations and reducer multiples; only new-leading rows enter the basis.

mod batch_stop;
pub mod budget;
// Public only so `examples/block_density.rs` can time the production backward pass (#803).
#[doc(hidden)]
pub mod candidate;
pub mod certify;
pub mod checkpoint;
pub mod count_route;
pub mod degrees;
pub mod divmask;
mod faugere_lachartre;
pub mod hilbert_driven;
pub(crate) mod interreduce;
#[cfg(feature = "research-work")]
pub mod live_symbolic;
pub mod macaulay;
// Mount the harness at its historical public path until the facade owns these exports (#1886).
#[path = "../external/matrix_corpus.rs"]
pub mod matrix_corpus;
pub mod membership;
pub mod monte_carlo;
pub mod observer;
pub mod options;
mod packed;
pub mod packed_residual;
mod parallel;
pub mod reduction;
pub mod replay;
mod sparse_symbolic;
pub mod statistics;
pub mod structured;
pub mod symbolic;
pub mod tracing;
// The serial-merge path ships behind `F4Parallel::symbolic` (#861); the rest of the
// module — the sharded merge, the live override, the replay entry points — is #860's research.
#[cfg(feature = "research-work")]
pub mod symbolic_intern;
#[cfg(not(feature = "research-work"))]
mod symbolic_intern;

#[cfg(test)]
mod tests;

pub use budget::{Allowance, BudgetApproach, BudgetLine, BudgetReport};
pub use certify::{
    certify_f4_output, certify_f4_output_with_workers, certify_f4_output_within,
    certify_submitted_basis, CertificationReport, CertificationStage, CertificationStopped,
    Provenance,
};
pub use checkpoint::{
    f4_checkpointed, f4_resumable, CarriedCounters, CheckpointError, CheckpointIdentity,
    CheckpointSchedule, F4Checkpoint, ResumableError, CHECKPOINT_FORMAT_VERSION,
};
pub use count_route::{CountDisabled, CountRefusal, CountRoute};
pub use degrees::{DegreeProfile, DegreeStatistics};
pub use divmask::{DivmaskCalibration, DIVMASK_BITS};
pub use hilbert_driven::{HilbertSelection, SelectionLimits};
pub use macaulay::digest::digest_of;
pub use macaulay::{BuildBudgetExceeded, MacaulayMatrix, ScatterPrefix, ScatterPrefixTiming};
pub use matrix_corpus::{
    capture_matrix, corpus, fingerprint_of, rebuild_matrix, walk_corpus, walk_corpus_with,
    BatchSelector, CapturedMatrix, CorpusError, CorpusVisitor, Drift, MatrixFingerprint,
    MatrixSpec, OptionsPreset, Regime,
};
pub use membership::{
    certify_submitted_basis_with_witnesses, verify_ideal_membership, MembershipLimits,
    MembershipStatus, WitnessCertificationReport, WitnessError, WitnessLimit,
};
pub use monte_carlo::{
    BlockPolicy, MonteCarloStatistics, MonteCarloZeros, ScreeningState, ZeroTestPolicy,
    MAX_ZERO_TESTS,
};
pub use observer::{trace_batches, BatchObserver, BatchTrace, TracedBatch};
pub use options::{
    BatchOrder, F4Diagnostics, F4Error, F4Lanes, F4Limits, F4Options, F4Pairs, F4Parallel,
    F4Reduction, F4Verification, Gf2Elimination, GradedEngine, InterreductionRoute, PairMultiples,
    ParallelForward, ParallelSymbolic, ReducerSelection, ReductionStrategy, StopKind,
};
pub use reduction::{
    build_batch_matrix, reduce_batch, reduce_batch_in, reduce_batch_observed_in, BatchOutcome,
    BuiltMatrix,
};
pub use replay::{
    LearnedWork, ReplayCheck, ReplayFallback, ReplayOutcome, ReplayStatistics, ReplayTrace,
};
pub use statistics::{
    BatchStatistics, CandidateReductionStatistics, ConstructionTimings, F4Statistics, F4Work,
    HilbertCounts, MatrixInterreduction, MatrixRefusal, PackedGf2Statistics,
    ParallelForwardStatistics, StageClock, StageTimings,
};
pub use symbolic::{
    symbolic_preprocessing, symbolic_preprocessing_seeded, symbolic_preprocessing_with,
    symbolic_preprocessing_within, CacheMode, MonicBasis, MonicElement, MonomialHandle,
    Preprocessed, PreprocessedRow, ReducerCache, RowBudgetExceeded, RowKind, SymbolicCounts,
};

use crate::grobner::team_idle::{self, Stage};
use std::time::Instant;

use crate::{
    grobner::{
        buchberger::{
            minimal_basis_for_interreduction, reduce_grobner_basis_counted,
            reduce_grobner_basis_measured, reduce_grobner_basis_until, InterreductionReport,
        },
        column_basis::{ColumnBasis, Output},
        f4::{
            count_route::{Step, ZeroSkip},
            hilbert_driven::HomogeneousStop,
            interreduce::{
                interreduce_by_matrix_with, MatrixInterreductionAborted,
                MatrixInterreductionMethod, MatrixInterreductionRefused,
            },
            symbolic::SparseSetup,
        },
        hilbert::is_homogeneous,
        pairs::{CriterionCounts, CriticalPair, PairQueue},
        probabilistic::{
            randomized_output_check, OutputCheckOutcome, ProbabilisticBasis,
            ProbabilisticGuarantee, ProbabilisticRoute,
        },
    },
    poly::MonomialOrder,
    FiniteField, KnownOrder, Monomial, MultivariatePolynomial,
};

/// The reduced Gröbner basis for the given polynomials, with respect to the given monomial order.
///
/// The same contract as [`super::buchberger`]: zero generators are ignored, duplicates are
/// dropped, the empty basis is returned for the zero ideal, `{1}` for an inconsistent system, and
/// the result is sorted by leading monomial in descending order. A reduced Gröbner basis is unique
/// for a given ideal and order, so the two functions return exactly the same thing.
///
/// # Errors
/// Returns an [`F4Error`] if a matrix or its elimination exceeds a limit in [`F4Options::default`].
/// A successful return is always a complete basis; nothing partial is ever returned as though it
/// were finished.
pub fn f4<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
) -> Result<Vec<MultivariatePolynomial<N, F>>, F4Error> {
    f4_with_options(generators, order, &F4Options::default()).map(|(basis, _)| basis)
}

/// As [`f4`], under the given limits, additionally reporting the work performed.
///
/// With [`F4Reduction::graded_engine`] at [`GradedEngine::Adaptive`], the default, a graded order
/// goes through [`f4_signature`]'s dispatch, which returns the same basis; every other order,
/// and [`GradedEngine::Conventional`], runs conventional F4. [`f4_reported`] routes the same way.
///
/// [`F4Reduction::graded_engine`]: crate::grobner::F4Reduction::graded_engine
/// [`f4_signature`]: crate::grobner::f4_signature
pub fn f4_with_options<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
) -> Result<(Vec<MultivariatePolynomial<N, F>>, F4Statistics), F4Error> {
    if let Some((basis, statistics)) = graded_engine(generators, order, options, false, None) {
        return basis.map(|basis| (basis.into_polynomials(), statistics));
    }
    f4_observed(generators, order, options, &mut observer::Ignore)
}

/// [`F4Reduction::graded_engine`]'s route, when it applies.
///
/// [`F4Reduction::graded_engine`]: crate::grobner::F4Reduction::graded_engine
#[inline]
fn graded_engine<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
    as_columns: bool,
    cancel: Option<&dyn Fn() -> bool>,
) -> Option<crate::grobner::sigf4::dispatch::Reported<N, F>> {
    // The Monte Carlo mode is conventional F4's; `f4_into` refuses it on these entry points.
    if options.verification.monte_carlo.is_some() {
        return None;
    }
    match options.reduction.graded_engine {
        GradedEngine::Conventional => None,
        GradedEngine::Adaptive => crate::grobner::sigf4::dispatch::adaptive_f4(
            generators, order, options, as_columns, cancel,
        ),
    }
}

/// As [`f4_with_options`], returning the statistics accumulated even when a limit is crossed.
///
/// The diagnostic entry point, for a caller that has to say *what the computation did* before it
/// ran out of room — how many batches it got through, how large the matrices became, how badly
/// they filled in. `f4` and `f4_with_options` discard exactly that on the error path, and a
/// resource failure is the case where it matters most.
///
/// **A crossed budget still cannot be mistaken for a finished one**: the basis lives inside the
/// `Result`, so an incomplete computation has no basis to hand back. The statistics beside it
/// describe work, never an answer.
///
/// ```
/// use zeebra::{fields::Zp13, grobner::{f4_reported, F4Limits, F4Options}, MonomialOrder, MultivariatePolynomial};
///
/// let system = vec![MultivariatePolynomial::<2, Zp13>::parse("x^2 - y", ["x", "y"]).unwrap()];
/// let budget = F4Options::default().configured(|options| {
///     options.limits = F4Limits { max_live_bytes: 16, ..F4Limits::default() };
/// });
/// let (result, statistics) = f4_reported(&system, MonomialOrder::Lexicographic, &budget);
/// // The field's entry size is known even when nothing was built.
/// assert_eq!(statistics.bytes_per_entry, 16);
/// assert!(result.is_ok() || statistics.batches == 0);
/// ```
pub fn f4_reported<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
) -> (
    Result<Vec<MultivariatePolynomial<N, F>>, F4Error>,
    F4Statistics,
) {
    f4_cancellable_reported(generators, order, options, None)
}

pub(crate) fn f4_cancellable_reported<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
    cancel: Option<&dyn Fn() -> bool>,
) -> (
    Result<Vec<MultivariatePolynomial<N, F>>, F4Error>,
    F4Statistics,
) {
    if let Some((basis, statistics)) = graded_engine(generators, order, options, false, cancel) {
        return (basis.map(Output::into_polynomials), statistics);
    }
    if let Some(cancel) = cancel {
        return f4_observed_reported(generators, order, options, &mut observer::Cancel(cancel));
    }
    let mut statistics = new_statistics::<F>();
    let basis = f4_into(
        generators,
        order,
        options,
        &mut observer::Ignore,
        &mut statistics,
    );
    (basis, statistics)
}

/// As [`f4_reported`], with the basis as a [`ColumnBasis`]: the same elements in the same order,
/// as sparse rows over one shared monomial list (#1342).
///
/// Under [`GradedEngine::Adaptive`], when the signature engine runs and its final interreduction
/// stays in its own columns, the reduced rows are returned as they are and no hash-map polynomial
/// is built. Every other route builds the polynomials first and converts them, which saves
/// nothing during the call. With [`F4Verification::certify`] the signature route certifies a copy
/// of the basis as polynomials, so the peak is then the polynomial entry point's.
///
/// [`F4Verification::certify`]: crate::grobner::F4Verification::certify
pub fn f4_columns_reported<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
) -> (Result<ColumnBasis<N, F>, F4Error>, F4Statistics) {
    if let Some((basis, statistics)) = graded_engine(generators, order, options, true, None) {
        return (basis.map(|basis| basis.into_columns(order)), statistics);
    }
    let mut statistics = new_statistics::<F>();
    let basis = f4_into(
        generators,
        order,
        options,
        &mut observer::Ignore,
        &mut statistics,
    );
    (
        basis.map(|basis| ColumnBasis::from_polynomials(basis, order)),
        statistics,
    )
}

/// [`f4_observed`] and [`f4_reported`] at once: an observer, and statistics even on refusal.
///
/// The combination exists for a computation that is **expected not to finish**. A frontier run
/// needs the statistics from a crossed budget, which [`f4_observed`] discards with its `Err`, and
/// it needs per-batch notification so that an external supervisor can say how far the computation
/// had got if it had to be abandoned outright.
///
/// For a wall clock, prefer [`F4Limits::max_wall_time`]: a cooperative stop **returns**, so the
/// statistics come back through this function's second element and the observer is not the only
/// account of the state. An external supervisor remains the right backstop for a single batch that
/// outlasts the budget, which no per-batch check can interrupt.
///
/// # Errors
/// As [`f4_with_options`], with the work done before the refusal in the statistics.
pub fn f4_observed_reported<const N: usize, F: FiniteField, O: BatchObserver<N, F>>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
    observer: &mut O,
) -> (
    Result<Vec<MultivariatePolynomial<N, F>>, F4Error>,
    F4Statistics,
) {
    let mut statistics = new_statistics::<F>();
    let basis = f4_into(generators, order, options, observer, &mut statistics);
    (basis, statistics)
}

/// As [`f4_with_options`], notifying `observer` of each batch before it is reduced.
///
/// The instrumentation entry point. Generic over the observer rather than taking a trait object,
/// so that [`observer::Ignore`] — which every ordinary call uses — compiles to nothing. See
/// [`observer`] for why measuring stages on real batches needs this rather than a reimplemented
/// main loop.
///
/// # Errors
/// As [`f4_with_options`], or [`F4Error::StoppedByObserver`] if the observer requests a stop
/// after matrix construction. A stopped computation never returns a partial basis.
pub fn f4_observed<const N: usize, F: FiniteField, O: BatchObserver<N, F>>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
    observer: &mut O,
) -> Result<(Vec<MultivariatePolynomial<N, F>>, F4Statistics), F4Error> {
    let mut statistics = new_statistics::<F>();
    let basis = f4_into(generators, order, options, observer, &mut statistics)?;
    Ok((basis, statistics))
}

/// An accumulator that already knows the field's entry size.
///
/// Set before anything else, so that a computation which returns early — the zero ideal, an
/// unsatisfiable option, a budget crossed in the first batch — still reports it rather than zero.
fn new_statistics<F: FiniteField>() -> F4Statistics {
    F4Statistics {
        bytes_per_entry: F4Options::bytes_per_entry::<F>(),
        ..F4Statistics::default()
    }
}

/// The main loop, accumulating into a caller-owned `statistics`.
///
/// A `&mut` parameter rather than a return value for one reason: the counters have to survive the
/// error path, and a function that returns them can only do so by returning them *in* the error,
/// which would put work and failure in one type and make every existing `match` on `F4Error`
/// stop compiling.
fn f4_into<const N: usize, F: FiniteField, O: BatchObserver<N, F>>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
    observer: &mut O,
    statistics: &mut F4Statistics,
) -> Result<Vec<MultivariatePolynomial<N, F>>, F4Error> {
    if options.verification.monte_carlo.is_some() {
        return Err(F4Error::InvalidOptions {
            reason: "monte_carlo is accepted only by f4_monte_carlo, whose result says it is \
                     probabilistic",
        });
    }
    f4_run(generators, order, options, observer, statistics, None)
}

/// The reduced basis under #1184's Monte Carlo zero skipping, with the bound it holds under.
///
/// Conventional F4 whatever [`F4Reduction::graded_engine`] says, with
/// `options.verification.monte_carlo` required. Every returned element is in the input ideal; the
/// basis is the reduced Gröbner basis with probability at least `1 -
/// guarantee.wrong_output_bound()`, which under the default policy is fixed before the run at
/// `2^-32` for every input.
///
/// Two options tighten that. [`MonteCarloZeros::output_check`] runs the randomized two-part check
/// and, on a rejection, recomputes the basis exactly. [`F4Verification::certify`] runs the exact
/// certificate, and a dropped relation is then [`F4Error::CertificationFailed`].
/// See `docs/guide/grobner-bases.md`, *Probabilistic bases*.
///
/// ```
/// use zeebra::{fields::Zp2147483647, grobner::{f4, f4_monte_carlo, F4Options, F4Verification, MonteCarloZeros},
///     MonomialOrder, MultivariatePolynomial};
///
/// let names = ["x", "y", "z"];
/// let system: Vec<MultivariatePolynomial<3, Zp2147483647>> =
///     ["x^2 + y*z - 1", "y^2 + x*z - 2", "z^2 + x*y - 3"]
///         .iter().map(|s| MultivariatePolynomial::parse(s, names).unwrap()).collect();
/// let order = MonomialOrder::GradedReverseLexicographic;
/// let options = F4Options::default().configured(|options| {
///     options.verification = F4Verification {
///         monte_carlo: Some(MonteCarloZeros::from_entropy()),
///         ..F4Verification::default()
///     };
/// });
/// let result = f4_monte_carlo(&system, order, &options).unwrap();
/// assert!(result.guarantee.wrong_output_bound() <= 0.5_f64.powi(32));
/// assert_eq!(result.basis, f4(&system, order).unwrap());
/// ```
///
/// # Errors
/// As [`f4_with_options`], and [`F4Error::InvalidOptions`] without `options.monte_carlo`.
///
/// [`F4Reduction::graded_engine`]: crate::grobner::F4Reduction::graded_engine
/// [`F4Verification::certify`]: crate::grobner::F4Verification::certify
pub fn f4_monte_carlo<const N: usize, F: KnownOrder>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
) -> Result<ProbabilisticBasis<N, F>, F4Error> {
    let Some(configuration) = options.verification.monte_carlo else {
        return Err(F4Error::InvalidOptions {
            reason: "f4_monte_carlo needs options.monte_carlo",
        });
    };
    let configuration = configuration.resolved::<F>();
    let screened = F4Options {
        verification: F4Verification {
            monte_carlo: Some(configuration),
            ..options.verification
        },
        ..options.clone()
    };
    let mut statistics = new_statistics::<F>();
    let mut basis = f4_run(
        generators,
        order,
        &screened,
        &mut observer::Ignore,
        &mut statistics,
        None,
    )?;
    let failures = statistics.monte_carlo.failed_blocks as u64;

    // The check's draws must not depend on the run's, so its seed is a separate stream of the
    // call's seed. A certified basis is already exact and is not checked again.
    let mut output_check = OutputCheckOutcome::NotRun;
    let repetitions = configuration.output_check;
    if repetitions > 0 && !options.verification.certify {
        let seed = configuration.for_batch(u64::MAX, 0).seed;
        if randomized_output_check(generators, &basis, order, seed, repetitions).accepted {
            output_check = OutputCheckOutcome::Accepted { repetitions };
        } else {
            let exact = F4Options {
                verification: F4Verification {
                    monte_carlo: None,
                    ..options.verification
                },
                ..options.clone()
            };
            statistics = new_statistics::<F>();
            basis = f4_run(
                generators,
                order,
                &exact,
                &mut observer::Ignore,
                &mut statistics,
                None,
            )?;
            output_check = OutputCheckOutcome::RejectedThenExact { repetitions };
        }
    }
    Ok(ProbabilisticBasis {
        basis,
        guarantee: ProbabilisticGuarantee {
            route: ProbabilisticRoute::ConventionalF4,
            seed: configuration.seed,
            seed_source: configuration.seed_source,
            atom: monte_carlo::atom::<F>(),
            run_bound: configuration.run_bound(),
            failures,
            output_check,
            certified: options.verification.certify,
        },
        statistics,
    })
}

/// The generators made monic, zeros and duplicates dropped, in input order: the basis F4 starts
/// from.
///
/// A zero generator contributes nothing to the ideal, and would otherwise reach
/// `leading_coefficient().inverse()` with a zero coefficient. Duplicates are dropped too, so they
/// cannot produce pairs with themselves. Identical to Buchberger's handling, deliberately.
fn normalized_generators<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
) -> Vec<MultivariatePolynomial<N, F>> {
    normalized_generators_on(generators, order, false, 1, &|| false).expect("never stopped")
}

/// A wide input with fewer bytes of exponents than this is set up on the calling thread: below it
/// a team's start costs more than the passes it shares out.
const TEAM_SETUP_MIN_BYTES: usize = 8 << 20;

/// The workers the setup of `generators` runs on (#1916): the caller's cap where the input's
/// monomials amount to [`TEAM_SETUP_MIN_BYTES`], and otherwise one.
pub(crate) fn setup_workers<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    options: &F4Options,
) -> usize {
    let terms: usize = generators.iter().map(|p| p.terms().len()).sum();
    if terms.saturating_mul(std::mem::size_of::<Monomial<N>>()) < TEAM_SETUP_MIN_BYTES {
        return 1;
    }
    let parallel = &options.parallel;
    parallel
        .forward
        .max_workers()
        .max(parallel.symbolic.workers())
}

/// The inverse of `p`'s leading coefficient, found with the keyed scan if `indexed`.
fn leading_inverse<const N: usize, F: FiniteField>(
    p: &MultivariatePolynomial<N, F>,
    order: MonomialOrder,
    indexed: bool,
) -> F {
    let lead = if indexed {
        let terms = p.terms();
        crate::sorting::largest_monomial_indexed(terms.keys(), order).map(|m| terms[m])
    } else {
        Some(p.leading_coefficient(order))
    };
    lead.expect("a nonzero generator has a leading term")
        .inverse()
}

/// `p` scaled monic, its leading coefficient found with the keyed scan if `indexed`.
fn monic_generator<const N: usize, F: FiniteField>(
    p: &MultivariatePolynomial<N, F>,
    order: MonomialOrder,
    indexed: bool,
) -> MultivariatePolynomial<N, F> {
    p.scale(&leading_inverse(p, order, indexed))
}

/// [`monic_generator`] over the nonzero generators, for a team where the field can cross threads.
struct NormalizeJob<'a, const N: usize, F: FiniteField> {
    generators: Vec<&'a MultivariatePolynomial<N, F>>,
    order: MonomialOrder,
    indexed: bool,
    workers: usize,
}

impl<const N: usize, F: FiniteField> crate::fields::ConcurrentJob<F> for NormalizeJob<'_, N, F> {
    type Output = Vec<MultivariatePolynomial<N, F>>;

    fn run(self) -> Self::Output
    where
        F: Send + Sync,
    {
        // #2555: the caller allocates each copy's table and a member writes it.
        let room = self
            .generators
            .iter()
            .map(|p| MultivariatePolynomial::with_room_for(p))
            .collect();
        crate::util::team::map_seeded(self.workers, room, |index, mut monic| {
            let p = self.generators[index];
            monic.copy_from(p);
            monic.scale_assign(&leading_inverse(p, self.order, self.indexed));
            monic
        })
    }
}

/// [`normalized_generators`], finding each leading coefficient with the keyed scan if `indexed`
/// ([`F4Reduction::indexed_term_sort`], #1941), on a team of `workers` where that is more than
/// one. The same basis, or `None` once `stop` holds: asked before each generator on one worker,
/// and before and after the team's pass on several.
fn normalized_generators_on<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    indexed: bool,
    workers: usize,
    stop: &dyn Fn() -> bool,
) -> Option<Vec<MultivariatePolynomial<N, F>>> {
    let mut basis: Vec<MultivariatePolynomial<N, F>> = Vec::new();
    if workers > 1 {
        if stop() {
            return None;
        }
        let job = NormalizeJob {
            generators: generators.iter().filter(|p| !p.is_zero()).collect(),
            order,
            indexed,
            workers,
        };
        if let Ok(scaled) = F::run_concurrent(job) {
            if stop() {
                return None;
            }
            for monic in scaled {
                if !basis.contains(&monic) {
                    basis.push(monic);
                }
            }
            return Some(basis);
        }
    }
    for p in generators.iter().filter(|p| !p.is_zero()) {
        if stop() {
            return None;
        }
        let monic = monic_generator(p, order, indexed);
        if !basis.contains(&monic) {
            basis.push(monic);
        }
    }
    Some(basis)
}

/// [`f4_into`] without the Monte Carlo refusal.
///
/// `session` is [`f4_resumable`]'s: `Some` to start from its checkpoint, if it holds one, and to
/// capture one at a stop. `None` on every other entry point, where nothing it guards runs.
fn f4_run<const N: usize, F: FiniteField, O: BatchObserver<N, F>>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
    observer: &mut O,
    statistics: &mut F4Statistics,
    mut session: Option<&mut checkpoint::Session<'_, N, F>>,
) -> Result<Vec<MultivariatePolynomial<N, F>>, F4Error> {
    if order.arity().is_some_and(|arity| arity != N) {
        return Err(F4Error::InvalidOptions {
            reason: "monomial order arity differs from the polynomial ring",
        });
    }
    let idle_stage = team_idle::stage(Stage::F4Setup);
    let total_clock = StageClock::new(options.diagnostics.measure_stages);

    // `Some` only when a time budget was asked for. An `Option<Instant>` rather than an always-on
    // clock because the shipping path must contain no timing at all: `None` means the per-batch
    // check below reads nothing. Separate from `total_clock`, whose activation is tied to stage
    // measurement and which a caller may therefore have left off.
    let wall_clock = options.limits.max_wall_time.map(|_| Instant::now());
    let _disarm = symbolic_intern::Disarm;

    // A batch of no pairs makes no progress, so a zero limit is unsatisfiable rather than merely
    // strict. Rejected here, which is also what keeps `PairQueue::select_batch`'s precondition
    // from being reachable through this function.
    if options.pairs.max_pairs_per_batch == Some(0) {
        return Err(F4Error::InvalidOptions {
            reason: "max_pairs_per_batch of zero would select no pairs and make no progress",
        });
    }

    // #997, #2459: the rules on the input's shape, resolved once against it.
    let resolved;
    let options = if options.reduction.reads_the_input() {
        resolved = options
            .clone()
            .configured(|o| o.reduction = o.reduction.resolved_for(generators, order));
        &resolved
    } else {
        options
    };

    // #1981: on a wide input, normalising and seeding the pairs can outlast a caller's wall, so a
    // stop is polled during them as well as in the batch loop.
    let setup_workers = setup_workers(generators, options);
    // #1228: a resumed run starts from the checkpoint's basis, which `f4_resumable` has checked
    // begins with exactly these generators.
    let resume = session.as_ref().and_then(|session| session.resume);
    // #2522: on a wide ring the basis keeps its terms as sparse keys, read once from the input;
    // `basis` is then an empty prefix of `monic`, as under ordered inserts.
    let sparse = match resume.is_none() && stores_sparse_terms::<N>(options) {
        true => match MonicBasis::from_generators_sparse(generators, order, setup_workers, &|| {
            observer.should_stop()
        }) {
            SparseSetup::Built(monic) => Some(*monic),
            SparseSetup::Refused => None,
            SparseSetup::Stopped => return Err(F4Error::StoppedByObserver),
        },
        false => None,
    };
    let (mut basis, mut monic) = match sparse {
        Some(monic) => {
            if monic.is_empty() {
                return Ok(Vec::new());
            }
            check_basis_size(monic.len(), options)?;
            (Vec::new(), monic)
        }
        None => {
            let Some(mut basis) = normalized_generators_on(
                generators,
                order,
                options.reduction.indexed_term_sort,
                setup_workers,
                &|| observer.should_stop(),
            ) else {
                return Err(F4Error::StoppedByObserver);
            };
            if let Some(checkpoint) = resume {
                basis = checkpoint.basis.clone();
            }
            if basis.is_empty() {
                return Ok(Vec::new());
            }

            // The limit is on the basis, so it applies to the generators the caller supplied and
            // not only to what F4 appends. Checking it solely after an append let a system whose
            // initial basis already exceeded the limit return successfully, provided no candidate
            // was ever produced — `<x, y>` under a limit of one has its only pair eliminated by
            // the product criterion, so nothing is appended and nothing was checked.
            check_basis_size(basis.len(), options)?;

            let (monic, setup_sort) = MonicBasis::new_timed(
                &basis,
                order,
                options.reduction.indexed_term_sort,
                options.reduction.support_term_sort,
                options.diagnostics.measure_stages,
                setup_workers,
            );
            statistics.signature_stages.setup_sort += setup_sort;
            (basis, monic)
        }
    };
    #[cfg(feature = "research-work")]
    live_symbolic::initialize(monic.len());
    if options.reduction.reducer_support_mask {
        monic.index_supports();
    }
    if options.reduction.sparse_symbolic {
        monic.index_sparse_terms();
        // #2754: graded only. Under lex a reducer's tail is not bounded by its lead's degree, and
        // a newer `G_min` reducer's tail can multiply the closure (chain-40 passed 20,000 rows).
        if options.reduction.minimal_reducers
            && matches!(
                order,
                MonomialOrder::GradedReverseLexicographic | MonomialOrder::GradedLexicographic
            )
        {
            monic.keep_minimal_reducers();
        }
    }
    if options.diagnostics.measure_divmask {
        // Calibrated from the system as read, not from the basis as it grows: thresholds that move
        // mid-run would make one batch's counters incomparable with the next's (#331).
        monic.probe_divmask_from(basis.iter());
    }

    // The leading monomials, maintained alongside the basis. Pair handling needs them and nothing
    // else, and taking them from a polynomial is a scan of its whole term map — which the pair
    // queue would otherwise repeat once per pair created.
    let mut leads: Vec<Monomial<N>> = monic.leading_monomials().collect();

    // How many terms each element has, which a pair cannot carry and a length-ranking schedule
    // needs. Maintained alongside `leads`, and append-only for the reason given on
    // `PairQueue::push_term_count`.
    let term_counts: Vec<usize> = (0..monic.len())
        .map(|index| monic.term_count(index))
        .collect();

    // Terms across the whole basis, maintained rather than rescanned: the basis is stored twice
    // while the loop runs and three times during interreduction, and a term costs several times
    // what a matrix entry does, so this is the figure that says how much of a run's memory the
    // entry budget cannot see. Incremental because the shipping path must not pay for an O(|G|)
    // scan per batch.
    let mut basis_terms: usize = term_counts.iter().sum();

    let mut criteria_counts = CriterionCounts::default();
    // #1939: at 32 variables or fewer a lead is short already, and the sparse update measured
    // slower on Cyclic-7.
    let sparse_leads = options.pairs.sparse_leads && N > 32;
    let mut pending = match resume {
        None => {
            let seeded = PairQueue::scheduled_in(options.pairs.schedule, order)
                .with_sparse_leads(sparse_leads)
                .with_minimal_pairs(options.pairs.minimal_pairs)
                .seeded_with(
                    &leads,
                    &term_counts,
                    &options.pairs.criteria,
                    &mut criteria_counts,
                    &|| observer.should_stop(),
                );
            let Some(seeded) = seeded else {
                return Err(F4Error::StoppedByObserver);
            };
            seeded
        }
        Some(checkpoint) => {
            checkpoint.counters.restore_into(statistics);
            criteria_counts = checkpoint.counters.criteria;
            PairQueue::restored(
                options.pairs.schedule,
                order,
                &leads,
                &term_counts,
                &checkpoint.pending,
                &checkpoint.handled,
                checkpoint.track_handled,
            )
            .with_sparse_leads(sparse_leads)
            .with_minimal_pairs(options.pairs.minimal_pairs)
        }
    };
    let mut cache = ReducerCache::new(options.reduction.reducer_cache);

    // The Hilbert prediction, computed once from the generators' degrees. A failure to compute it
    // is not fatal: the strategy becomes inert, which is counted, because a run whose cap was never
    // computed is not the same result as a run whose cap did not bite.
    let limits = if options.pairs.hilbert.is_active() {
        match SelectionLimits::new(generators, options.pairs.hilbert.slack()) {
            Ok(limits) => {
                statistics.hilbert.degree_of_regularity = limits.degree_of_regularity();
                Some(limits)
            }
            Err(_) => {
                statistics.hilbert.predictions_unavailable += 1;
                None
            }
        }
    } else {
        None
    };

    // The count route (#1080): on only when asked for and the input passes its predicate.
    let mut zero_skip = if options.pairs.hilbert.certifies_zeros() {
        match ZeroSkip::new(generators, order) {
            Ok(route) => Some(route),
            Err(refusal) => {
                statistics.hilbert.count_route = CountRoute::Refused(refusal);
                None
            }
        }
    } else {
        None
    };

    // The homogeneous degree truncation (#2497): exact, and only for a homogeneous input — on
    // which every pair above the first degree whose Hilbert count is zero provably reduces to
    // zero, so the degree loop may truncate there. See [`hilbert_driven::HomogeneousStop`].
    let mut homogeneous_stop = if options.pairs.homogeneous_stop && is_homogeneous(generators) {
        Some(HomogeneousStop::default())
    } else {
        None
    };

    // Terminates because each batch either consumes pairs without adding any, or produces a
    // candidate whose leading monomial is outside the leading-term ideal of the current basis —
    // which therefore grows strictly. An ascending chain of monomial ideals stabilizes, by
    // Dickson's lemma, so only finitely many candidates are ever produced.
    //
    // `has_work` rather than `!is_empty`: a selection strategy may have deferred pairs out of the
    // pending set, and a computation with deferred pairs left is not finished. Promoting them is
    // what makes such a strategy complete — see [`hilbert_driven`].
    // The previous batch's selection degree, and whether it produced a relation below it. Both are
    // needed to attribute a drop in degree: a drop can also follow an ordinary batch, since a new
    // element of the batch's own degree can pair low with an old one.
    let mut previous_degree: Option<u64> = statistics.step_degrees.last().copied();
    let mut previous_had_mutant = false;
    // Batches carried in by a resumed run (#1228), so the time check's one-batch rule counts this
    // call's batches and a resumed call under a small budget still makes progress.
    let batches_at_start = statistics.batches;
    // #1935: everything before the loop is setup. `total_clock` reads nothing when stages are not
    // measured, and neither does any clock below that is made from the same switch.
    let measuring = options.diagnostics.measure_stages;
    statistics.signature_stages.setup += total_clock.elapsed();
    drop(idle_stage);

    while pending.has_work() {
        if pending.is_empty() {
            statistics.hilbert.pairs_promoted += pending.promote_deferred();
            continue;
        }

        // The cap this batch is selected under: the caller's, and the prediction's where one
        // applies. The smaller of the two, so neither can be escaped by the other.
        let next_degree = pending.next_degree();
        if let (Some(route), Some(degree)) = (zero_skip.as_mut(), next_degree) {
            let step = route.open(degree, &leads);
            match apply_count_step(step, &mut pending, &mut statistics.hilbert) {
                CountAction::Proceed => {}
                CountAction::Reselect => continue,
                CountAction::Finish => break,
            }
        }
        // The homogeneous stop consults after the count route has spoken, so the route's own
        // finish — which rests on its certification — is recorded when both apply.
        if let (Some(stop), Some(degree)) = (homogeneous_stop.as_mut(), next_degree) {
            if stop.consult(degree, &leads) {
                // A deferred pair's degree is at most the current one, and the theorem covers
                // only the degrees above the zero: the run may end only once nothing is
                // deferred, so anything deferred is promoted and the loop continues with it.
                let promoted = pending.promote_deferred();
                if promoted == 0 {
                    statistics.hilbert.homogeneous_stop = stop.first_zero();
                    statistics.hilbert.homogeneous_pairs_skipped = pending.len();
                    break;
                }
                statistics.hilbert.pairs_promoted += promoted;
            }
        }
        let predicted_cap = match zero_skip.as_ref().filter(|route| route.is_live()) {
            Some(route) => route.cap(options.pairs.hilbert.slack()),
            None => limits
                .as_ref()
                .filter(|_| options.pairs.hilbert.limits())
                .and_then(|limits| {
                    let degree = next_degree?;
                    match limits.cap(degree, &leads) {
                        Some(cap) => Some(cap),
                        None => {
                            statistics.hilbert.predictions_unavailable += 1;
                            None
                        }
                    }
                }),
        };
        let cap = match (options.pairs.max_pairs_per_batch, predicted_cap) {
            (Some(caller), Some(predicted)) => Some(caller.min(predicted)),
            (caller, None) => caller,
            (None, predicted) => predicted,
        };

        // Pairs available *at this degree*, not in the whole queue: a batch is formed from one
        // degree, so charging the cap with withholding pairs at a higher degree — which it was
        // never offered and which no cap could have taken — would overstate it severalfold.
        //
        // Counted **only when a cap could have bound**. `pending_at_degree` is a scan of the whole
        // heap, so computing it unconditionally would put O(pending) per batch on the default path,
        // where `hilbert` is `Off` and the result is unused. The default path should not pay for an
        // experimental counter, and should not rely on the optimizer to notice.
        let available = match (predicted_cap, next_degree) {
            (Some(_), Some(degree)) => pending.pending_at_degree(degree),
            _ => 0,
        };
        let mut clock = StageClock::new(measuring);
        let idle_stage = team_idle::stage(Stage::F4Select);
        let selected = pending.select_batch(cap);
        statistics.signature_stages.selection += clock.lap();
        drop(idle_stage);
        if predicted_cap.is_some_and(|cap| cap < available) {
            statistics.hilbert.degrees_limited += 1;
            statistics.hilbert.pairs_withheld += available - selected.len();
        }
        statistics.pairs_considered += selected.len();
        for pair in &selected {
            statistics.max_pair_degree = statistics.max_pair_degree.max(pair.degree);
        }

        // One degree per batch: `select_batch` takes the pairs of the lowest degree available and
        // stops at the first pair above it. Read before filtering, so that a batch every criterion
        // discards is still filed under the degree it was selected at.
        let degree = selected.first().map_or(0, |pair| pair.degree);
        let considered = selected.len();

        // Did the schedule go *down*? F4 always selects the lowest pending degree, so a relation
        // that created lower-degree pairs is acted on at the very next batch — this records the
        // times that happened rather than arguing that it must. Counted before the criteria, since
        // the degree was selected whether or not a matrix follows.
        if let Some(previous) = previous_degree {
            if degree < previous {
                statistics.degree_regressions += 1;
                statistics.max_degree_drop = statistics.max_degree_drop.max(previous - degree);
                if previous_had_mutant {
                    statistics.regressions_after_mutants += 1;
                }
            }
        }
        previous_degree = Some(degree);
        previous_had_mutant = false;

        // The prediction's quota for this degree, recorded against what the degree yields. Taken
        // before the batch is reduced, since the basis grows during it.
        let quota = limits
            .as_ref()
            .and_then(|limits| limits.predicted_new_elements(degree, &leads));

        // The pair criteria, applied before anything is built. A pair a criterion discards is one
        // whose S-polynomial is guaranteed to reduce to zero modulo relations the computation
        // already has, so there is no reason to put its rows in a matrix.
        clock.lap();
        let idle_stage = team_idle::stage(Stage::F4Criteria);
        let batch = pending.filter_batch(
            selected,
            &leads,
            &options.pairs.criteria,
            &mut criteria_counts,
        );
        statistics.signature_stages.criteria += clock.lap();
        drop(idle_stage);
        if options.diagnostics.profile_degrees {
            statistics
                .degrees
                .record_selection(degree, considered, considered - batch.len());
        }
        if batch.is_empty() {
            continue;
        }
        statistics.pairs_reduced += batch.len();

        // #1505: under a graded order no row of the batch has a term above the pairs' lcm degree, so
        // one comparison keeps every exponent product in `u32`.
        let limit = u64::from(u32::MAX);
        if degree > limit
            && matches!(
                order,
                MonomialOrder::GradedReverseLexicographic | MonomialOrder::GradedLexicographic
            )
        {
            return Err(F4Error::DegreeTooLarge { degree, limit });
        }

        // Checked here rather than at the top of the loop, so the limit counts matrices actually
        // built. A pass whose every pair is eliminated by a criterion builds nothing and must not
        // consume a batch's worth of budget.
        if let Some(limit) = options.limits.max_batches {
            if statistics.batches >= limit {
                if let Some(session) = session.as_deref_mut() {
                    capture_before_batch(
                        session,
                        &basis,
                        &monic,
                        &pending,
                        &batch,
                        statistics,
                        criteria_counts,
                    );
                }
                return Err(F4Error::TooManyBatches { limit });
            }
        }

        // #1228 stage 3: `f4_checkpointed`'s periodic write, taken where a batch-limit stop is, so
        // the file resumes on the same trajectory. A failed write stops the run; the session
        // holds the error, and the observer-stop error is never surfaced.
        if let Some(session) = session.as_deref_mut() {
            if session.write_due(statistics.batches) {
                capture_before_batch(
                    session,
                    &basis,
                    &monic,
                    &pending,
                    &batch,
                    statistics,
                    criteria_counts,
                );
                if !session.write_captured(statistics.batches) {
                    return Err(F4Error::StoppedByObserver);
                }
            }
        }

        // The cooperative time check, beside the batch limit and for the same reason: a budget
        // crossed between batches leaves the statistics describing whole batches. `wall_clock` is
        // `Some` only when a budget was asked for, so the default path reads no clock at all —
        // which is why this is not folded into `total_clock`, whose own activation is tied to
        // stage measurement.
        //
        // One batch in this call is the one condition, and it is the point of the whole mechanism rather than a guard against an edge case: #284 exists because a time-bounded
        // run reported no matrix statistics at all, and a stop before the first matrix would
        // reproduce that with a different error. One batch is therefore always reduced, so the
        // report is never empty. A budget too small to admit a single batch is not satisfiable by
        // any faster code, only by a smaller problem.
        if let (Some(clock), Some(budget)) = (wall_clock.as_ref(), options.limits.max_wall_time) {
            let elapsed = clock.elapsed();
            if statistics.batches > batches_at_start && elapsed >= budget {
                if let Some(session) = session.as_deref_mut() {
                    capture_before_batch(
                        session,
                        &basis,
                        &monic,
                        &pending,
                        &batch,
                        statistics,
                        criteria_counts,
                    );
                }
                return Err(F4Error::TimeBudgetExceeded {
                    degree,
                    elapsed_millis: elapsed.as_millis().min(u128::from(u64::MAX)) as u64,
                    budget_millis: budget.as_millis().min(u128::from(u64::MAX)) as u64,
                });
            }
        }
        // #1730: the resident size against the memory ceiling, read only when one is stated.
        if let Some(stop) =
            crate::grobner::ResourcePolicy::resident_stop(options.limits.memory_ceiling)
        {
            if let Some(session) = session.as_deref_mut() {
                capture_before_batch(
                    session,
                    &basis,
                    &monic,
                    &pending,
                    &batch,
                    statistics,
                    criteria_counts,
                );
            }
            return Err(stop);
        }
        // #872: the parallel closure checks the same budget at its step boundaries, under the
        // same one-batch rule.
        symbolic_intern::arm_deadline(
            wall_clock
                .zip(options.limits.max_wall_time)
                .filter(|_| statistics.batches > batches_at_start),
        );

        // The structures no budget bounds, sampled once per batch. Every figure here is a field
        // read or a maintained running total, so this is not a scan; see
        // `F4Statistics::peak_pair_queue` for why the pair queue in particular has to be reported
        // separately from the matrix.
        statistics.peak_pair_queue = statistics.peak_pair_queue.max(&pending.footprint());
        statistics.peak_basis_elements = statistics.peak_basis_elements.max(monic.len());
        statistics.peak_basis_terms = statistics.peak_basis_terms.max(basis_terms);

        // Once per batch, after the basis and the queue have both been mutated by the previous
        // iteration and before this one reads them. Recomputes every cached field rather than
        // trusting it; see `MonicBasis::check`. Debug-only, so release pays nothing.
        #[cfg(debug_assertions)]
        {
            monic.check();
            pending.check(&leads);
        }

        // #2522: once the sparse closure has given up, the full-width one reads every element,
        // and so does an observer that reads the basis.
        if !monic.indexes_sparse_terms() || observer.reads_basis() {
            monic.spill();
        }
        observer.batch(&monic, &batch);
        heartbeat(statistics, "batch");

        // #1184: each batch screens under its own derived seed and what is left of the call's cap.
        let outcome = match options.verification.monte_carlo {
            None => {
                match reduce_batch_observed_in(&monic, &batch, order, options, &mut cache, observer)
                {
                    Ok(outcome) => outcome,
                    Err(error) => {
                        if let Some(session) = session.as_deref_mut() {
                            capture_before_batch(
                                session,
                                &basis,
                                &monic,
                                &pending,
                                &batch,
                                statistics,
                                criteria_counts,
                            );
                        }
                        return Err(error);
                    }
                }
            }
            Some(configuration) => {
                let batch_options = F4Options {
                    verification: F4Verification {
                        monte_carlo: Some(configuration.for_batch(
                            statistics.batches as u64,
                            statistics.monte_carlo.failed_blocks as u64,
                        )),
                        ..options.verification
                    },
                    ..options.clone()
                };
                reduce_batch_observed_in(
                    &monic,
                    &batch,
                    order,
                    &batch_options,
                    &mut cache,
                    observer,
                )?
            }
        };
        statistics.record(&outcome.statistics);
        // Beside `record`, which is what increments `batches`, so the sequence and the count stay
        // the same length by construction rather than by agreement.
        statistics.record_step_degree(degree);
        if options.diagnostics.profile_degrees {
            statistics.degrees.record(degree, &outcome.statistics);
        }
        if let Some(quota) = quota {
            statistics.hilbert.predicted_new_elements += quota;
            statistics.hilbert.observed_new_elements += outcome.statistics.candidates;
        }
        if outcome.statistics.candidates_below_batch_degree > 0 {
            statistics.batches_with_mutants += 1;
            previous_had_mutant = true;
            if let Some(lowest) = outcome.statistics.min_candidate_degree {
                statistics.max_mutant_degree_gap = statistics
                    .max_mutant_degree_gap
                    .max(degree.saturating_sub(lowest));
            }
        }

        // Having taken this degree's predicted quota, set the rest of it aside and move on. The
        // pairs are promoted back before the loop can end, so this reorders work and never skips
        // it — see [`hilbert_driven`] for why that is the only form of the idea the measurements
        // support.
        if options.pairs.hilbert.defers() && predicted_cap.is_some() {
            statistics.hilbert.pairs_deferred += pending.defer_degree(degree);
        }

        // Read before the candidates are consumed: how many rows were kept, and whether any fell.
        let count_step = zero_skip.as_mut().map(|route| {
            let fell = route.is_live()
                && (outcome.candidates.iter().any(|c| c.degree() < degree)
                    || (outcome.ordered_candidates.iter())
                        .any(|terms| reduction::terms_degree(terms, order) < degree)
                    || (outcome.sparse_candidates.iter())
                        .any(|terms| reduction::sparse_terms_degree(terms, order) < degree));
            let kept = outcome.candidates.len()
                + outcome.ordered_candidates.len()
                + outcome.sparse_candidates.len();
            route.record(degree, kept, fell)
        });

        let candidates = (outcome.candidates.into_iter().map(Candidate::Polynomial))
            .chain(
                outcome
                    .ordered_candidates
                    .into_iter()
                    .map(Candidate::Ordered),
            )
            .chain(outcome.sparse_candidates.into_iter().map(Candidate::Sparse));
        for candidate in candidates {
            let added = monic.len();
            let mut clock = StageClock::new(measuring);
            let idle_stage = team_idle::stage(Stage::F4Update);
            // Already monic: elimination normalized every pivot to one.
            match candidate {
                Candidate::Polynomial(polynomial) => {
                    monic.push(&polynomial, order);
                    // #2177: `basis` lags `monic` once an ordered row went in; it is caught up
                    // at a capture and at the end.
                    if basis.len() == added {
                        basis.push(polynomial);
                    }
                }
                Candidate::Ordered(terms) => monic.push_ordered(terms),
                Candidate::Sparse(terms) => monic.push_sparse(terms),
            }
            let terms = monic.term_count(added);
            statistics.max_terms = statistics.max_terms.max(terms);
            leads.push(*monic.leading_monomial(added));
            pending.push_term_count(terms);
            basis_terms += terms;
            statistics.inserted_terms += terms;
            statistics.elements_added += 1;
            statistics.signature_stages.update += clock.lap();
            team_idle::enter(Stage::F4Pairs);

            // Only the pairs involving the new element are new.
            pending.push_pairs_from_leads(
                &leads,
                added,
                &options.pairs.criteria,
                &mut criteria_counts,
            );
            statistics.signature_stages.pairs += clock.lap();
            drop(idle_stage);

            // After the element's pairs are in, so a checkpoint taken here is consistent: see
            // `capture_mid_batch`.
            if let Err(error) = check_basis_size(monic.len(), options) {
                if let Some(session) = session.as_deref_mut() {
                    capture_mid_batch(
                        session,
                        &basis,
                        &monic,
                        &pending,
                        &batch,
                        statistics,
                        criteria_counts,
                    );
                }
                return Err(error);
            }
        }

        // Sampled again here, and this is the sample that matters: the one above is taken after
        // `select_batch` drained a degree, which is a local *minimum* of the heap. The pairs of
        // this batch's new elements have just been pushed, so this is the high-water mark.
        statistics.peak_pair_queue = statistics.peak_pair_queue.max(&pending.footprint());

        // After the new elements' pairs are in, so a drop of this degree cannot miss one.
        if let Some(step) = count_step {
            if let CountAction::Finish =
                apply_count_step(step, &mut pending, &mut statistics.hilbert)
            {
                break;
            }
        }
    }

    if let Some(route) = zero_skip.as_ref() {
        statistics.hilbert.count_route = route.outcome();
        statistics.hilbert.degrees_certified = route.degrees_certified();
    }

    statistics.criteria = criteria_counts;
    statistics.pairs_eliminated_by_product_criterion = criteria_counts.product;
    statistics.pair_update = pending.update_counts();

    // The basis is largest when the loop ends, and the last batch's appends came after the last
    // per-batch sample. Taken before interreduction, which is where the basis is held three times
    // over.
    statistics.peak_basis_elements = statistics.peak_basis_elements.max(monic.len());
    statistics.peak_basis_terms = statistics.peak_basis_terms.max(basis_terms);

    // Timed separately: on katsura-6 under lex it is the majority of the computation, which no
    // per-batch counter would have revealed — 59 matrices and a six-element answer, with the cost
    // in the reduction between them.
    // The wall clock is checked **inside** this stage, not only in the batch loop above. #349
    // measured interreduction at 80.4% of `mq-random-10`, so a budget honored at every batch could
    // previously be overrun by four fifths of the computation (#395).
    // Everything the loop needed is dead here, and interreduction is where the basis peaks. Until
    // #304 the basis was live in **three** forms at this point: `basis`, `monic`, and the scaled
    // copy `minimize_grobner_basis` built. `monic`, `leads` and `pending` are dropped explicitly
    // rather than left to the end of the function, and `basis` is **moved** into the stage, so one
    // copy reaches it instead of three.
    // #1228: the loop is done, so a stop in interreduction resumes with no pairs left. The stage
    // consumes `basis`, so this is a second copy. Only the wall clock and the resident check
    // stop the stage, so a run with neither does not make it.
    let can_stop =
        options.limits.max_wall_time.is_some() || options.limits.memory_ceiling.is_some();
    let finished_loop = session.as_ref().filter(|_| can_stop).map(|_| {
        (
            materialized(&basis, &monic),
            pending.snapshot().1,
            pending.tracks_handled(),
            checkpoint::CarriedCounters::from_statistics(statistics, criteria_counts),
        )
    });
    if basis.len() < monic.len() {
        basis = minimal_materialized(basis, &monic);
    }
    drop(pending);
    drop(monic);
    drop(leads);
    drop(term_counts);

    heartbeat(statistics, "interreduction");
    let idle_stage = team_idle::stage(Stage::F4Interreduction);
    let mut interreduction_clock = StageClock::new(options.diagnostics.measure_stages);
    // #1744: the resident size too, at most once per interval and only under a ceiling.
    let resident =
        crate::grobner::resource_policy::ResidentWatch::new(options.limits.memory_ceiling);
    let should_stop = || {
        resident.over().is_some()
            || match (wall_clock.as_ref(), options.limits.max_wall_time) {
                (Some(clock), Some(budget)) => clock.elapsed() >= budget,
                _ => false,
            }
    };
    // The measured variant is the same code behind a const-generic flag, so the split and the
    // operation counters cannot drift from the path that runs when nothing is being measured.
    let mut report = InterreductionReport::default();
    let interreduction = if options.reduction.interreduction.builds_a_matrix(order) {
        // One matrix, not 247 divisions. The budgets are the batch loop's, so a basis whose
        // closure is too wide falls back rather than exceeding a limit the rest of the
        // computation obeyed — and the fallback is recorded, because a timing from a run that
        // fell back is a timing about the division route.
        let minimal = minimal_basis_for_interreduction(basis, order);
        // `minimal` is **moved** in, and handed back by `Refused` if a budget crosses, so the
        // fallback costs no clone. #304/#437 took this stage from three live copies of the basis
        // to one, and a fallback written with `minimal.clone()` would put a second one back for
        // the whole matrix pass.
        match interreduce_by_matrix_with(
            minimal,
            order,
            options.limits.max_matrix_rows,
            options.limits.max_matrix_columns,
            options.live_entry_allowance::<F>(),
            MatrixInterreductionMethod::FullEchelon,
            should_stop,
        ) {
            Ok((reduced, matrix)) => {
                statistics.interreduction_matrix = Some(MatrixInterreduction {
                    rows: matrix.rows,
                    columns: matrix.columns,
                    nonzeros: matrix.nonzeros,
                    peak_nonzeros: matrix.peak_nonzeros,
                    peak_entry_capacity: matrix.peak_entry_capacity,
                    elements: matrix.elements,
                    fell_back: false,
                    refused_by: None,
                });
                report.elements = matrix.elements;
                Ok(reduced)
            }
            Err(MatrixInterreductionAborted::Refused(reason, minimal, refused)) => {
                statistics.interreduction_matrix = Some(MatrixInterreduction {
                    // The shape as far as it was established before the refusal, so a `fell_back`
                    // row says *what* was refused. Zero throughout when the closure or the
                    // construction is what crossed, since there was no matrix to describe.
                    rows: refused.rows,
                    columns: refused.columns,
                    nonzeros: refused.nonzeros,
                    peak_nonzeros: refused.peak_nonzeros,
                    peak_entry_capacity: refused.peak_entry_capacity,
                    elements: minimal.len(),
                    fell_back: true,
                    refused_by: Some(match reason {
                        MatrixInterreductionRefused::Rows { limit } => {
                            MatrixRefusal::Rows { limit }
                        }
                        MatrixInterreductionRefused::Columns { limit } => {
                            MatrixRefusal::Columns { limit }
                        }
                        MatrixInterreductionRefused::Nonzeros { nonzeros } => {
                            MatrixRefusal::Nonzeros { nonzeros }
                        }
                        MatrixInterreductionRefused::LiveEntries { nonzeros } => {
                            MatrixRefusal::LiveEntries { nonzeros }
                        }
                    }),
                });
                // The division route always terminates inside the memory the old default used, so
                // a refusal is a fallback rather than a failure. It takes its own stop predicate,
                // at its own per-element granularity.
                reduce_grobner_basis_until(minimal, order, should_stop)
            }
            Err(MatrixInterreductionAborted::Stopped(stopped)) => Err(stopped),
        }
    } else if options.diagnostics.count_interreduction {
        reduce_grobner_basis_counted(basis, order, should_stop, &mut report)
    } else if options.diagnostics.measure_stages {
        reduce_grobner_basis_measured(basis, order, should_stop, &mut report)
    } else {
        reduce_grobner_basis_until(basis, order, should_stop)
    };
    statistics.stages.interreduction = interreduction_clock.lap();
    drop(idle_stage);
    // The stage clock is the authority on the total; the report refines it. They are measured by
    // different instruments over the same code, so they agree to clock granularity rather than
    // exactly, and the invariant asserted in tests is over the report's own two halves.
    statistics.stages.interreduction_minimize = report.minimize;
    statistics.stages.interreduction_reduce = report.reduce;
    // Two instruments over the same code: the stage clock brackets the call, the report times the
    // two halves inside it. The clock therefore reads at least the report's total and not much
    // more, and a split that drifted from the total it refines would be worse than no split.
    debug_assert!(
        !(options.diagnostics.measure_stages || options.diagnostics.count_interreduction)
            || report.total() <= statistics.stages.interreduction,
        "the interreduction split ({:?}) cannot exceed the stage clock ({:?})",
        report.total(),
        statistics.stages.interreduction
    );
    debug_assert!(
        !(options.diagnostics.measure_stages || options.diagnostics.count_interreduction)
            || report.elements == 0
            || (0.0..=1.0).contains(&report.reduce_share()),
        "a share is a fraction"
    );
    statistics.interreduction = report.counts;
    statistics.interreduction_elements = report.elements;
    let reduced = match interreduction {
        Ok(reduced) => reduced,
        Err(stopped) => {
            if let (Some(session), Some((basis, handled, track_handled, counters))) =
                (session, finished_loop)
            {
                session.capture(basis, Vec::new(), handled, track_handled, counters);
            }
            if let Some(over) = resident.stopped() {
                return Err(over.into());
            }
            // The stage time is recorded above before returning, so a stopped run still accounts
            // for where it spent the budget — which is the point of a cooperative stop.
            let elapsed = wall_clock
                .as_ref()
                .map(Instant::elapsed)
                .unwrap_or_default();
            return Err(F4Error::InterreductionTimeBudgetExceeded {
                elements_reduced: stopped.elements_reduced,
                elements: stopped.elements,
                elapsed_millis: elapsed.as_millis().min(u128::from(u64::MAX)) as u64,
                budget_millis: options
                    .limits
                    .max_wall_time
                    .unwrap_or_default()
                    .as_millis()
                    .min(u128::from(u64::MAX)) as u64,
            });
        }
    };

    // The independent check, when asked for. It is not what makes the computation complete — no
    // exact strategy here discards a pair on heuristic grounds, and the deferred set is drained by
    // the loop's own termination test. Under #1184's Monte Carlo mode it is what makes it exact — but a correctness claim that cannot fail is not a check, and
    // the plan's §8.5 needs its cost reported separately from the work it is checking.
    if options.verification.certify {
        // `certify_f4_output` and not the submitted-basis entry point: this *is* F4's output,
        // run on these generators, so the derivation invariant holds and `is_complete` means what
        // it says. A caller certifying a basis from elsewhere gets the weaker conclusion.
        //
        // On as many workers as the options let either parallel stage use: the report does not
        // depend on the count, and serially Eco-12's certificate outran its 600 s budget (#887).
        let workers = options
            .parallel
            .forward
            .max_workers()
            .max(options.parallel.symbolic.workers());
        //
        // Under its own budget when one is set, started here: the solver's `max_wall_time` clock
        // is not consulted, so verification time is never charged to the solver's budget. A stop
        // is its own error and leaves `statistics.certification` empty, so no partial report can
        // be read as a verdict (#899).
        let report = match options.verification.max_certify_time {
            None => certify::certify_f4_output_with_workers(generators, &reduced, order, workers),
            Some(budget) => {
                match certify::certify_f4_output_within(
                    generators, &reduced, order, workers, budget,
                ) {
                    Ok(report) => report,
                    Err(progress) => {
                        return Err(F4Error::CertificationTimeBudgetExceeded { progress })
                    }
                }
            }
        };
        statistics.certification = Some(report);
        if let Some(reason) = report.first_failure() {
            // Deliberately before `statistics.total` is set: a refusal has no total, and the
            // diagnostic entry point still carries everything above.
            return Err(F4Error::CertificationFailed { reason });
        }
    }

    // Read last, so that everything is inside the total. What the stages do not account for is
    // pair selection and basis bookkeeping, which is what `stage_coverage` reports.
    statistics.total = total_clock.elapsed();

    Ok(reduced)
}

/// What the main loop does after the count route has spoken.
enum CountAction {
    Proceed,
    Reselect,
    Finish,
}

/// Carry out a count-route step on the queue.
///
/// A certified degree's pairs are discarded, on affine input as on homogeneous input (see
/// [`count_route`]). A route that has just turned off leaves the rest of the run to plain F4.
fn apply_count_step<const N: usize>(
    step: Step,
    pending: &mut PairQueue<N>,
    counts: &mut HilbertCounts,
) -> CountAction {
    match step {
        Step::Continue | Step::Disabled => CountAction::Proceed,
        Step::DropDegree(degree) => {
            counts.pairs_certified_zero += pending.discard_degree(degree);
            CountAction::Reselect
        }
        Step::Complete => {
            counts.pairs_certified_zero += pending.discard_all();
            CountAction::Finish
        }
    }
}

/// #1228: the state at a stop after `batch` was selected and before it was reduced.
///
/// The batch's pairs go back to the pending set and leave the handled set, since they were not
/// processed; the pairs a criterion discarded at selection stay discarded. The counters drop the
/// batch's pairs, which the resumed run counts again when it reselects them, so the resumed run's
/// counters equal the uninterrupted run's.
fn capture_before_batch<const N: usize, F: FiniteField>(
    session: &mut checkpoint::Session<'_, N, F>,
    basis: &[MultivariatePolynomial<N, F>],
    monic: &MonicBasis<N, F>,
    pending: &PairQueue<N>,
    batch: &[CriticalPair<N>],
    statistics: &F4Statistics,
    criteria: CriterionCounts,
) {
    let mut counters = checkpoint::CarriedCounters::from_statistics(statistics, criteria);
    counters.pairs_considered -= batch.len();
    counters.pairs_reduced -= batch.len();
    let (pending_keys, handled) = unprocessed(pending, batch);
    session.capture(
        materialized(basis, monic),
        pending_keys,
        handled,
        pending.tracks_handled(),
        counters,
    );
}

/// #1907: conventional F4's clocks for the stage heartbeat, as a batch or the interreduction
/// begins. The stage clocks are zero unless `measure_stages` is set.
#[inline]
fn heartbeat(statistics: &F4Statistics, stage: &'static str) {
    crate::grobner::stage_heartbeat::publish(|| {
        let stages = &statistics.stages;
        crate::grobner::stage_heartbeat::Beat {
            engine: "f4",
            stage,
            counts: vec![
                ("batches", statistics.batches as u64),
                ("basis_elements", statistics.peak_basis_elements as u64),
                ("max_matrix_rows", statistics.max_matrix_rows as u64),
            ],
            stages: vec![
                ("symbolic_ns", stages.symbolic),
                ("construction_ns", stages.construction),
                ("elimination_ns", stages.elimination),
                ("extraction_ns", stages.extraction),
                ("interreduction_ns", stages.interreduction),
            ],
            remainder: None,
        }
    });
}

/// #1228: the state at a stop while `batch`'s candidates were being appended.
///
/// The appended candidates are in the ideal and their pairs are pending, so keeping them is
/// sound; the batch's own pairs go back to the pending set, since their S-polynomials are only
/// represented once every candidate is in. A resumed run therefore redoes the batch, and its
/// counters count it twice; its basis is still the reduced basis, which is unique.
fn capture_mid_batch<const N: usize, F: FiniteField>(
    session: &mut checkpoint::Session<'_, N, F>,
    basis: &[MultivariatePolynomial<N, F>],
    monic: &MonicBasis<N, F>,
    pending: &PairQueue<N>,
    batch: &[CriticalPair<N>],
    statistics: &F4Statistics,
    criteria: CriterionCounts,
) {
    let counters = checkpoint::CarriedCounters::from_statistics(statistics, criteria);
    let (pending_keys, handled) = unprocessed(pending, batch);
    session.capture(
        materialized(basis, monic),
        pending_keys,
        handled,
        pending.tracks_handled(),
        counters,
    );
}

/// #2177: `basis` followed by the elements `monic` holds beyond it, as polynomials. Under
/// [`F4Reduction::ordered_row_insert`] the loop appends to `monic` alone, so `basis` is a prefix.
fn materialized<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    monic: &MonicBasis<N, F>,
) -> Vec<MultivariatePolynomial<N, F>> {
    let mut all = basis.to_vec();
    all.extend((basis.len()..monic.len()).map(|index| monic.polynomial(index)));
    all
}

/// #2177: the basis interreduction starts from, when the loop appended to `monic` alone. An
/// element whose leading monomial another's divides is dropped before its polynomial is built,
/// by [`minimal_basis_for_interreduction`]'s rule; the survivors still generate the ideal and
/// their leads the leading ideal, so interreduction returns the same reduced basis.
fn minimal_materialized<const N: usize, F: FiniteField>(
    basis: Vec<MultivariatePolynomial<N, F>>,
    monic: &MonicBasis<N, F>,
) -> Vec<MultivariatePolynomial<N, F>> {
    let leads: Vec<Monomial<N>> = monic.leading_monomials().collect();
    let keep = undivided_leads(&leads);
    let prefix = basis.len();
    let mut basis = basis.into_iter();
    keep.iter()
        .enumerate()
        .filter_map(|(index, &kept)| {
            if index < prefix {
                return basis.next().filter(|_| kept);
            }
            if !kept {
                return None;
            }
            Some(monic.polynomial(index))
        })
        .collect()
}

/// Which of `leads` to keep so that none divides another: a lead no other lead properly divides,
/// and of equal leads the last. A lead's degree and folded support decide most of the tests
/// before any exponent is read (#1916).
fn undivided_leads<const N: usize>(leads: &[Monomial<N>]) -> Vec<bool> {
    let keys: Vec<(u64, u128)> = leads
        .iter()
        .map(|lead| (lead.degree(), symbolic::folded_support(lead)))
        .collect();
    (0..leads.len())
        .map(|i| {
            let (degree, support) = keys[i];
            !keys.iter().enumerate().any(|(j, &(d, s))| {
                if j == i || d > degree || s & !support != 0 {
                    return false;
                }
                // A divisor of equal degree is the same lead, and the later copy stays.
                (d < degree || j > i) && crate::grobner::pairs::divides(&leads[j], &leads[i])
            })
        })
        .collect()
}

/// A pair's two basis indices, smaller first.
type PairKey = (usize, usize);

/// The queue's pending and handled keys with `batch` returned to pending, both sorted.
fn unprocessed<const N: usize>(
    pending: &PairQueue<N>,
    batch: &[CriticalPair<N>],
) -> (Vec<PairKey>, Vec<PairKey>) {
    let (mut pending_keys, mut handled) = pending.snapshot();
    let keys: std::collections::HashSet<(usize, usize)> =
        batch.iter().map(|pair| (pair.left, pair.right)).collect();
    handled.retain(|key| !keys.contains(key));
    pending_keys.extend(keys);
    pending_keys.sort_unstable();
    pending_keys.dedup();
    (pending_keys, handled)
}

/// A batch's new row, in the form [`reduce_batch_observed_in`] handed it over.
enum Candidate<const N: usize, F: FiniteField> {
    Polynomial(MultivariatePolynomial<N, F>),
    Ordered(Vec<(Monomial<N>, F)>),
    Sparse(Vec<symbolic::SparseTerm<F>>),
}

/// #2522: whether F4's setup keeps the basis's terms as sparse keys
/// ([`F4Reduction::sparse_basis_terms`]): on a ring past 32 variables, under the options in which
/// the sparse closure serves the batches and new rows go in ordered.
fn stores_sparse_terms<const N: usize>(options: &F4Options) -> bool {
    let reduction = &options.reduction;
    reduction.sparse_basis_terms
        && reduction.sparse_symbolic
        && reduction.ordered_row_insert
        && reduction.reducer_selection == ReducerSelection::FirstApplicable
        && reduction.reducer_cache == CacheMode::Off
        && !options.diagnostics.measure_divmask
        && options.verification.monte_carlo.is_none()
        && N >= sparse_symbolic::MIN_VARIABLES
}

/// Reject a basis larger than `options` allows.
fn check_basis_size(elements: usize, options: &F4Options) -> Result<(), F4Error> {
    match options.limits.max_basis_elements {
        Some(limit) if elements > limit => Err(F4Error::TooManyBasisElements { elements, limit }),
        _ => Ok(()),
    }
}
