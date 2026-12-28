//! Zero-dimensionality guarantees a pure-power leader for every variable. Under lex,
//! substituting later variables therefore leaves a nonconstant univariate constraint for each
//! search step; no variable requires field enumeration. This invariant depends on classifying
//! a complete Gröbner basis before search (Cox–Little–O'Shea, Ch. 2 §2.2 and Ch. 5).

use std::{
    fmt::{Display, Formatter},
    time::{Duration, Instant},
};

use rand::{CryptoRng, RngCore};

use crate::{
    grobner::{
        f4::f4_cancellable_reported,
        f4_monte_carlo, f4_reported,
        fglm::{
            classify_ideal, fglm_to_lex_with_control, FglmControl, FglmError, FglmOptions,
            FglmStageTimings, FglmStatistics,
        },
        first_point::{Complete, Stop as ProbeStop, VerifiedPoint},
        solve::{is_nonzero_constant, univariate_constraints},
        transform::propagation::{propagate_metered, term_count},
        F4Error, F4Options, F4Statistics, F4Verification, MonteCarloZeros, StopKind,
    },
    poly::{roots, Polynomial, RootStream, RootStreamCounters, RootStreamError},
    FiniteField, KnownOrder, MonomialOrder, MultivariatePolynomial, UnivariatePolynomial,
};

/// Which route to the lexicographic basis solving needs.
///
/// Explicit rather than chosen for you. §10.2 of `docs/MILESTONE-FGLM-SOLVING.md` measures both:
/// conversion wins by 7.4x on cyclic-6 and is the only route at all on katsura-7, and loses by 65x
/// on planted-8. No heuristic yet distinguishes those in advance, and one that guessed would be
/// worse than a choice the caller makes knowingly.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum SolveStrategy {
    /// Compute the lex basis directly with F4. Faster on most systems, and the default.
    #[default]
    DirectLexF4,

    /// Compute a grevlex basis with F4 and convert it with FGLM.
    ///
    /// Slower on most systems and the only route on some: katsura-7's lex basis is beyond F4's
    /// default limits while its grevlex basis takes 30 ms.
    GrevlexF4ThenFglm,
}

/// Budgets and strategy for the zero-dimensional solvers.
///
/// Not `Copy`, because `F4Options` is not.
#[derive(Clone, Debug, Default)]
pub struct SolveOptions {
    pub strategy: SolveStrategy,

    /// Limits for the Gröbner basis computation.
    pub f4: F4Options,

    /// Limits for the conversion, used only by [`SolveStrategy::GrevlexF4ThenFglm`].
    pub fglm: FglmOptions,

    /// Candidate values tried across the whole search before it gives up. `None` for no limit.
    ///
    /// A zero-dimensional system's search tree is finite, so this is for a caller with a latency
    /// budget rather than for termination.
    pub max_branches: Option<usize>,

    /// Distinct solutions to find before giving up. `None` for no limit.
    ///
    /// Exceeding it is an error and not a truncated list: a list that looks complete and is not is
    /// worse than a failure. Ignored by [`solve_one`], which stops at one by construction.
    pub max_solutions: Option<usize>,

    /// How each search level gets its candidate values from the univariate constraints.
    ///
    /// Opt-in and experimental (#1166): the default is the original eager route, and the others
    /// return the same solution set.
    pub root_extraction: RootExtraction,

    /// Random attempts each root split may take under a streaming [`RootExtraction`] before the
    /// search stops with [`SolveError::RootExtraction`]. `None` for the default of 1000, which only
    /// a defect exhausts. Ignored by [`RootExtraction::Eager`].
    pub max_split_attempts: Option<usize>,

    /// Compute the Gröbner basis with [`f4_monte_carlo`] under this configuration, for the
    /// one-point entry points only (#1327). `None`, the default, is the exact pipeline.
    ///
    /// The answer is as certain as the exact pipeline's. A point found from the screened basis
    /// is substituted into the original generators before it is returned. Any other result of
    /// that attempt (no point, an inconsistent basis, a refusal) proves nothing, so it is
    /// discarded and the exact pipeline runs. [`SolveStatistics::randomized_point`] says which
    /// happened. Not the default: on the M36 development rows the exact signature route computes
    /// the basis faster than the screened conventional one
    /// (`docs/research/m36-point-solving.md`).
    pub monte_carlo: Option<MonteCarloZeros>,

    /// Clock the solve's stages into [`SolveStatistics::stages`] (#1803). Off by default.
    ///
    /// Sets [`FglmOptions::measure_stages`] for the conversion, whose operator loop reads a clock
    /// per column, and adds a few clock reads at each stage boundary. The basis computation's own
    /// split is [`F4Diagnostics::measure_stages`](crate::grobner::F4Diagnostics::measure_stages),
    /// which this does not set.
    pub measure_stages: bool,

    /// The propagation probe the one-point entry points run before the complete route (M45,
    /// #2329). On by default; [`PointProbe::off`], or [`Self::complete_only`], is the complete
    /// route alone, as before M45. Ignored by [`solve_zero_dimensional`], which needs every
    /// point.
    pub probe: PointProbe,
}

/// The probe a one-point solve opens with: solve each generator that is left with one unknown
/// variable, substitute, and repeat (`transform::propagate`). A point it finds is substituted
/// into every generator before it is returned; anything else it finds proves nothing, and the
/// complete route runs.
///
/// The probe is bounded by work and not by a clock, so one system stops at the same place on
/// every machine: it may evaluate [`Self::max_passes`] times the input's term count. On an input
/// with no generator in a single variable it does one scan and no work. With
/// [`Self::max_forks`] at zero every value it assigns is forced, so a point it returns is the
/// system's only point over the base field, and the complete route would return the same one
/// where it returns a point at all.
///
/// Two answers differ from the complete route's (`docs/guide/solving-systems.md`,
/// *The probe before the complete route*): a system that is not zero-dimensional and has
/// exactly one base-field point the probe reaches returns that point where the complete route
/// returns [`SolveError::PositiveDimensional`], and a system the complete route's budgets
/// refuse returns its point where they return their error.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PointProbe {
    /// Term evaluations the probe may spend, as a multiple of the input's term count. Zero
    /// skips the probe.
    pub max_passes: u32,

    /// Extra branches the probe may open at a generator with several roots. Zero, the default,
    /// takes forced values only.
    pub max_forks: usize,
}

impl PointProbe {
    /// The default work limit, in passes over the input. A chain the probe solves costs two, one
    /// to index the generators and one reduction of each, plus its root extractions (the AIR
    /// chain: exactly two at heights 1 to 4, `docs/research/2329-point-probe-cost.md`); the
    /// rest is room for the re-reductions a stalled pass makes before the probe gives up.
    pub const DEFAULT_MAX_PASSES: u32 = 64;

    /// No probe: the complete route alone.
    pub const fn off() -> Self {
        Self {
            max_passes: 0,
            max_forks: 0,
        }
    }

    /// Whether the probe is skipped.
    pub const fn is_off(&self) -> bool {
        self.max_passes == 0
    }
}

impl Default for PointProbe {
    fn default() -> Self {
        Self {
            max_passes: Self::DEFAULT_MAX_PASSES,
            max_forks: 0,
        }
    }
}

/// What a one-point solve's probe did, in [`SolveStatistics::probe`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProbeRecord {
    /// `None` when the probe returned the point; otherwise why it did not. `Inapplicable` is an
    /// input with no generator in one variable, or a propagation that ran out of them;
    /// `BoundReached` is the work or fork limit, or a propagation that ended in a contradiction,
    /// which the probe leaves to the complete route to report; `Budget` is a caller's deadline.
    pub stop: Option<ProbeStop>,

    /// Term evaluations spent.
    pub work: u64,

    /// Term evaluations allowed: [`PointProbe::max_passes`] times the input's term count.
    pub work_limit: u64,
}

impl ProbeRecord {
    /// Whether the probe returned the solve's point.
    pub fn found(&self) -> bool {
        self.stop.is_none()
    }
}

/// How a search level turns the constraints univariate in its variable into candidate values.
///
/// Every route tries exactly the common base-field roots of those constraints, so the solution
/// set is the same under each. What differs is how much splitting is done before the first
/// candidate is tried, which matters to [`solve_one`]: it stops at the first point and never
/// looks at the rest.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum RootExtraction {
    /// Every root of one constraint, then those the others also vanish at. The original route.
    #[default]
    Eager,

    /// A [`RootStream`] over one constraint, each emitted root filtered by the others. A dead
    /// branch resumes the stream for the next root.
    Lazy,

    /// The gcd of every constraint first, then a [`RootStream`] over that. Pays the extra gcds to
    /// make the one exponentiation, and every split, modulo a smaller polynomial.
    GcdFirst,
}

impl SolveOptions {
    /// The given strategy, with every other field at its default.
    pub fn with_strategy(strategy: SolveStrategy) -> Self {
        Self {
            strategy,
            ..Self::default()
        }
    }

    /// These options without the probe: the one-point entry points run the complete route
    /// alone, as they did before M45.
    pub fn complete_only(mut self) -> Self {
        self.probe = PointProbe::off();
        self
    }

    /// The basis computation's and the conversion's limits derived from one memory ceiling, in
    /// bytes ([`ResourcePolicy`](crate::grobner::ResourcePolicy), #1730).
    pub fn with_memory_ceiling(mut self, bytes: usize) -> Self {
        self.f4 = self.f4.with_memory_ceiling(bytes);
        self.fglm = self.fglm.with_memory_ceiling(bytes);
        self
    }
}

/// What a zero-dimensional solve did.
///
/// The figures `docs/MILESTONE-FGLM-SOLVING.md` §10.3 reports, so a caller can reproduce them
/// without an instrumented build. `branches` is the one that is otherwise invisible: it is what
/// [`SolveOptions::max_branches`] is enforced on, and the difference between finding one solution
/// and finding all of them shows up here before it shows up in the clock.
///
/// Not `Copy` since M21-C, because [`F4Statistics`] is not — the same reason
/// [`SolveOptions`] is not.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SolveStatistics {
    /// Elements of the lexicographic basis the search ran on.
    pub lex_basis_elements: usize,

    /// Candidate assignments tried, across the whole search.
    pub branches: usize,

    /// Distinct solutions returned.
    pub solutions: usize,

    /// The lexicographic basis contained a nonzero constant, so `1` is in the ideal.
    ///
    /// The distinction that was otherwise lost. An inconsistent system and a zero-dimensional one
    /// with no point over `F` both return no solutions, and they are different mathematical facts;
    /// this is which of the two happened. [`SolveOutcome`] is the typed form.
    pub inconsistent: bool,

    /// The seed of the Monte Carlo basis attempt [`SolveOptions::monte_carlo`] asked for, whether
    /// or not it produced the answer.
    pub randomized_seed: Option<u64>,

    /// The returned point came from the Monte Carlo basis. `false` with a `randomized_seed`
    /// means that attempt was discarded and every other field describes the exact pipeline.
    pub randomized_point: bool,

    /// What the Gröbner basis computation did.
    ///
    /// `None` only if it was never reached. Both routes compute one — under
    /// [`SolveStrategy::GrevlexF4ThenFglm`] this is the *source* basis, under
    /// [`SolveStrategy::DirectLexF4`] it is the lex basis itself.
    ///
    /// Carried since M21-C. It was computed and discarded before, which left a caller unable to
    /// say what either route cost and left `examples/solve_baseline.rs` re-running the whole
    /// pipeline to find out.
    pub f4: Option<F4Statistics>,

    /// What the conversion did, or `None` under [`SolveStrategy::DirectLexF4`].
    pub fglm: Option<FglmStatistics>,

    /// What a separate grevlex dimension check cost, even if it crossed a budget.
    ///
    /// Used after a direct-lex resource refusal, or before lex under
    /// [`SolvePolicy::ClassifyThenDirectLex`](super::SolvePolicy::ClassifyThenDirectLex).
    /// Separate from `f4` so each basis computation keeps its own counters; batch counts add
    /// and byte estimates take the maximum across the two stages.
    pub diagnosis: Option<F4Statistics>,

    /// Root-extraction work across every search level, under [`RootExtraction::Lazy`] or
    /// [`RootExtraction::GcdFirst`]. All zero under [`RootExtraction::Eager`], which does not
    /// count.
    pub roots: RootStreamCounters,

    /// Where the solve's time went, or `None` unless [`SolveOptions::measure_stages`] was set.
    ///
    /// Filled as each stage completes, so a solve that stops reports the stages it ran.
    pub stages: Option<SolveStages>,

    /// What the one-point entry points' probe did, or `None` when it was off or the solve was
    /// not a one-point solve. When [`ProbeRecord::found`] is true the point is the probe's and
    /// no basis was computed: `f4` and `fglm` are `None` and `solutions` is one.
    pub probe: Option<ProbeRecord>,
}

/// Where a solve's time went, stage by stage (#1803).
///
/// The stages run one after another and do not overlap. What they leave out is classifying the
/// basis and the conversion's bookkeeping between its stages, so [`Self::sum`] is slightly below
/// the call's wall. Under a Monte Carlo basis that produced the point, the stages are that
/// attempt's; when the attempt was discarded they are the exact pipeline's, like every other
/// field of [`SolveStatistics`].
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SolveStages {
    /// The one-point entry points' propagation probe, its final substitution included. Zero
    /// when the probe is off.
    pub probe: Duration,

    /// The Gröbner basis computation: grevlex under [`SolveStrategy::GrevlexF4ThenFglm`], lex
    /// under [`SolveStrategy::DirectLexF4`]. A direct-lex attempt's grevlex diagnosis is not in
    /// it.
    pub basis: Duration,

    /// The conversion's quotient basis and multiplication operators:
    /// [`FglmStageTimings::quotient_basis`] plus
    /// [`FglmStageTimings::operator_construction`]. Zero without a conversion.
    pub operators: Duration,

    /// The Wiedemann route's scalar Krylov sequence, across its attempts
    /// ([`FglmStageTimings::scalar_sequence`]). Zero on the classical walk.
    pub sequence: Duration,

    /// The rest of the conversion's dependence stage: the classical walk, or the Wiedemann route's
    /// reconstruction and certificate. `sequence + dependence` is
    /// [`FglmStageTimings::dependence`].
    pub dependence: Duration,

    /// The search: each level's univariate constraints, root extraction and back-substitution.
    pub extraction: Duration,

    /// Substituting each returned point into the original generators.
    pub check: Duration,
}

impl SolveStages {
    /// Every stage added together.
    pub fn sum(&self) -> Duration {
        self.probe
            + self.basis
            + self.operators
            + self.sequence
            + self.dependence
            + self.extraction
            + self.check
    }

    /// These stages with the conversion's three taken from `timings`, which a conversion fills
    /// under [`FglmOptions::measure_stages`]. For a caller that runs the pipeline's stages itself.
    pub fn with_conversion(self, timings: &FglmStageTimings) -> Self {
        Self {
            operators: timings.quotient_basis + timings.operator_construction(),
            sequence: timings.scalar_sequence,
            dependence: timings.dependence.saturating_sub(timings.scalar_sequence),
            ..self
        }
    }
}

/// A stage clock that reads the time only when the solve measures.
struct StageClock(Option<Instant>);

impl StageClock {
    fn start(options: &SolveOptions) -> Self {
        Self(options.measure_stages.then(Instant::now))
    }

    /// Add the time since the start to the stage `field` selects.
    fn charge(
        self,
        statistics: &mut SolveStatistics,
        field: impl FnOnce(&mut SolveStages) -> &mut Duration,
    ) {
        if let Some(started) = self.0 {
            *field(statistics.stages.get_or_insert_with(SolveStages::default)) += started.elapsed();
        }
    }
}

/// The conversion's options under `options`: its clocks are read when the solve measures.
fn conversion_options(options: &SolveOptions) -> FglmOptions {
    FglmOptions {
        measure_stages: options.fglm.measure_stages || options.measure_stages,
        ..options.fglm
    }
}

/// Record a completed conversion's stages, when the solve measures.
fn charge_conversion(options: &SolveOptions, statistics: &mut SolveStatistics) {
    if let (true, Some(fglm)) = (options.measure_stages, &statistics.fglm) {
        let stages = statistics.stages.unwrap_or_default();
        statistics.stages = Some(stages.with_conversion(&fglm.timings));
    }
}

impl SolveStatistics {
    /// Estimated bytes the largest stage held at once.
    ///
    /// The **maximum** of the Gröbner stage's estimate and the conversion's, not their sum: F4's
    /// matrices are dropped before the conversion allocates anything, so the two peaks are not
    /// live together and adding them would overstate the high-water mark.
    ///
    /// An *estimate*, of the representation only. It omits what
    /// [`F4Limits::max_live_bytes`] omits — the
    /// monomial-to-column map, the basis's term vectors, the backend's dense buffer, allocator
    /// overhead — and it omits the back-substitution search entirely. For the measured figure use
    /// [`peak_resident_bytes`]; on katsura-7 under lex the two
    /// differ by 4.1x, and §1.2 of `docs/research/resource-aware-solving-findings.md` is why.
    ///
    /// [`F4Limits::max_live_bytes`]: crate::grobner::F4Limits::max_live_bytes
    /// [`peak_resident_bytes`]: crate::util::peak_resident_bytes
    pub fn estimated_peak_bytes(&self) -> usize {
        let grobner = self.f4.as_ref().map_or(0, |s| s.max_estimated_bytes);
        let conversion = self.fglm.as_ref().map_or(0, |s| s.estimated_bytes());
        // The separate dimension check also runs without the other stages' matrices.
        let diagnosis = self.diagnosis.as_ref().map_or(0, |s| s.max_estimated_bytes);
        grobner.max(conversion).max(diagnosis)
    }
}

/// What a solve attempt established, as distinct mathematical facts.
///
/// [`solve_one`] returns `Option<[F; N]>`, which collapses two of these: an inconsistent system
/// and a zero-dimensional one with no point over `F` are both `None`. They are different answers
/// to a base-field point question — the first says the equations contradict each other, the second
/// says the variety is nonempty over an extension and has no base-field point — so
/// [`solve_one_with_outcome`] returns this instead.
///
/// **Every variant is an answer.** A crossed budget is a [`SolveError`] and can never appear here,
/// which is the invariant that keeps a resource failure from being read as "no solution".
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SolveOutcome<const N: usize, F: FiniteField> {
    /// A point, already verified against the original generators.
    Point([F; N]),

    /// The ideal is zero-dimensional and has no point over the base field.
    ///
    /// `x^2 + 1` over GF(3) is the small case: quotient dimension two, no roots.
    NoBaseFieldPoint,

    /// `1` is in the ideal, so the system has no solution over any extension either.
    Inconsistent,
}

impl<const N: usize, F: FiniteField> SolveOutcome<N, F> {
    /// The point, if there is one. The bridge to [`solve_one`]'s older return type.
    pub fn point(&self) -> Option<[F; N]> {
        match self {
            Self::Point(p) => Some(*p),
            _ => None,
        }
    }
}

/// Why a zero-dimensional solve stopped without an answer.
///
/// Note what is **not** here: having no solution over the base field. That is `Ok(None)` from
/// [`solve_one`] and an empty vector from [`solve_zero_dimensional`], because it is an answer. A
/// system can be zero-dimensional, have a quotient algebra of positive dimension, and still have
/// no points in `F` — `x^2 + 1` over GF(3) has quotient dimension two and no roots.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SolveError {
    /// The system is not zero-dimensional. Use [`solve`](super::solve) for those, which enumerates
    /// the field and is bounded by the field's order rather than by the solution count.
    ///
    /// Reported by both strategies, and since #376 from a grevlex basis computed for the purpose
    /// when the direct route's own lex basis never materialized — see `explain_lex_failure`.
    /// Nothing a budget can be raised to will help; for a system over a small field the usual
    /// remedy is [`with_field_equations`](super::with_field_equations).
    PositiveDimensional,

    /// The Gröbner basis computation crossed one of its limits.
    Grobner(F4Error),

    /// The conversion crossed one of its limits.
    Fglm(FglmError),

    /// The classical walk was **not attempted**: a computed quotient dimension put its dense blocks
    /// out of budget.
    ///
    /// Distinct from `Fglm(FglmError::SpanStorageExceeded)`, which means the walk ran and crossed
    /// the limit. Here no dense block was allocated: the source basis exists and its quotient basis
    /// was enumerated, and that was enough to know the walk could not fit. A predicted crossing
    /// reported as a real one would misattribute the cost. Under a strategy that may take
    /// Wiedemann, the conversion first builds its operators and offers the quotient to Wiedemann,
    /// and this is returned when Wiedemann declines (#1114).
    ///
    /// Produced only by the policy layer; the explicit strategies never predict.
    ConversionInfeasible {
        /// `D`, counted rather than estimated.
        dimension: usize,
        /// What the dense blocks would need, in the unit of the budget that bound.
        needed: usize,
        /// That budget's value.
        limit: usize,
        /// Which budget bound: `"span cells"` or `"span bytes"`.
        ///
        /// Named, because the two are different quantities over a wide field — a cell is 8 bytes
        /// over a 64-bit prime field and 32 over BN254 — and quoting one budget's value against
        /// the other's requirement would be wrong by that factor.
        budget: &'static str,
    },

    /// The search tried `limit` candidate assignments without exhausting the tree.
    TooManyBranches { limit: usize },

    /// More distinct solutions exist than the caller allowed.
    ///
    /// Carries only the limit, and no partial list: the solutions found so far are a prefix of an
    /// unknown whole, and returning them would be indistinguishable from completeness.
    TooManySolutions { limit: usize },

    /// A [`RootStream`] stopped without exhausting its roots, under [`RootExtraction::Lazy`] or
    /// [`RootExtraction::GcdFirst`].
    ///
    /// Never evidence of no solution: the roots it had not reached are still candidates.
    RootExtraction(RootStreamError),

    /// A caller's [`FglmControl`] stopped the solve outside the basis computation and the
    /// conversion, which report a stop as their own errors: its deadline passed during the
    /// search over the lexicographic basis, or it had expired or been cancelled when the search
    /// was due to start ([`solve_one_controlled`]).
    StoppedByControl,
}

impl Display for SolveError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::PositiveDimensional => write!(
                f,
                "the system is not zero-dimensional, so its solution set is not finite"
            ),
            Self::Grobner(e) => write!(f, "the Gröbner basis could not be computed: {}", e),
            Self::Fglm(e) => write!(f, "the basis could not be converted to lex: {}", e),
            Self::ConversionInfeasible {
                dimension,
                needed,
                limit,
                budget,
            } => write!(
                f,
                "classical conversion was not attempted: quotient dimension {} needs {} {}, over \
                 the limit \
                 of {}",
                dimension, needed, budget, limit
            ),
            Self::TooManyBranches { limit } => write!(
                f,
                "the search did not finish within {} candidate assignments",
                limit
            ),
            Self::TooManySolutions { limit } => {
                write!(f, "there are more than the {} solutions allowed", limit)
            }
            Self::RootExtraction(e) => write!(f, "root extraction stopped: {}", e),
            Self::StoppedByControl => write!(
                f,
                "the caller's deadline or cancellation stopped the search for a point"
            ),
        }
    }
}

impl SolveError {
    /// Whether this failure is about resources rather than about the ideal.
    ///
    /// The distinction a fallback turns on. [`Self::PositiveDimensional`] is a property of the
    /// ideal, so the other route would refuse it identically and trying is pure waste; an
    /// unsatisfiable `F4Options` is a caller error with the same property. Everything else is a
    /// budget, and a different route may fit a different one.
    pub fn is_resource_failure(&self) -> bool {
        !matches!(
            self,
            Self::PositiveDimensional
                | Self::Grobner(F4Error::InvalidOptions { .. })
                // Predicted infeasibility is not a spent budget. It is a *reason to switch*, which
                // the planner acts on directly, so it must not also license a retry of the route
                // that was just ruled out.
                | Self::ConversionInfeasible { .. }
        )
    }
}

impl std::error::Error for SolveError {}

impl From<F4Error> for SolveError {
    fn from(e: F4Error) -> Self {
        Self::Grobner(e)
    }
}

impl From<FglmError> for SolveError {
    /// A plain wrap, with no special case for `FglmError::PositiveDimensional`.
    ///
    /// There was one, and it was dead: `lex_basis` classifies the source basis itself before
    /// converting, so the conversion is never reached with a positive-dimensional ideal and never
    /// reports one. The conversion is on the grevlex route only, and that route always has a basis
    /// to classify; the direct route reaches the same variant through `explain_lex_failure` when
    /// it has none.
    fn from(e: FglmError) -> Self {
        Self::Fglm(e)
    }
}

/// One solution of `system` over `F`, or `Ok(None)` if it has none.
///
/// Stops at the first complete point rather than enumerating the solution set, backtracking when a
/// partial assignment cannot be completed.
///
/// # Errors
/// [`SolveError::PositiveDimensional`] if the system is not zero-dimensional, or a resource variant
/// if a limit in [`SolveOptions::default`] is crossed. Having no solution is `Ok(None)`.
pub fn solve_one<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    rng: &mut R,
) -> Result<Option<[F; N]>, SolveError> {
    solve_one_with_options(system, rng, &SolveOptions::default()).map(|(found, _)| found)
}

/// As [`solve_one`], under the given strategy and budgets, additionally reporting the work done.
#[allow(clippy::type_complexity)]
pub fn solve_one_with_options<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    rng: &mut R,
    options: &SolveOptions,
) -> Result<(Option<[F; N]>, SolveStatistics), SolveError> {
    solve_one_with_outcome(system, rng, options)
        .map(|(outcome, statistics)| (outcome.point(), statistics))
}

/// As [`solve_one_with_options`], distinguishing the two reasons there might be no point.
///
/// The entry point M21-C added, and the one to prefer when the *answer* matters rather than only
/// the point: `Ok(None)` cannot say whether the equations contradicted each other or merely had no
/// base-field solution, and [`SolveOutcome`] can. Nothing else differs — the same route, the same
/// budgets, the same statistics, and the same verification of the returned point against the
/// original generators.
///
/// # Errors
/// As [`solve_one`]. A crossed budget is an error here too, and **never** a `NoBaseFieldPoint`.
#[allow(clippy::type_complexity)]
pub fn solve_one_with_outcome<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    rng: &mut R,
    options: &SolveOptions,
) -> Result<(SolveOutcome<N, F>, SolveStatistics), SolveError> {
    let (outcome, statistics) = solve_one_reported(system, rng, options);
    outcome.map(|outcome| (outcome, statistics))
}

/// As [`solve_one_with_outcome`], returning the statistics even when the attempt fails.
///
/// The diagnostic entry point, and the analogue of
/// [`f4_reported`](crate::grobner::f4_reported) one level up. A route that fails has still done
/// work, and which work it did is the question a planner has to answer before it decides whether
/// to try the other one:
///
/// - a positive-dimensional system has a **complete** Gröbner basis behind the refusal: under
///   [`SolveStrategy::GrevlexF4ThenFglm`] it is `statistics.f4`, and under
///   [`SolveStrategy::DirectLexF4`] whose lex attempt crossed a budget it is the grevlex basis in
///   `statistics.diagnosis`, with `statistics.f4` describing the attempt that failed;
/// - a conversion that crosses its span budget has a complete *source* basis behind it, so
///   `statistics.f4` is present and `statistics.fglm` is not;
/// - an F4 computation that crosses a budget has no basis at all, and `statistics.f4` still says
///   how many batches it got through and how large the matrices became.
///
/// `solve_one_with_outcome` discards exactly that, because a `SolveError` cannot carry it: the
/// error type is `Copy`, every caller matches on it exhaustively, and putting work inside a failure
/// would conflate the two. Hence a tuple.
///
/// **Statistics are never an answer.** The outcome is in the `Result`, so a crossed budget has no
/// `SolveOutcome` to be mistaken for one.
#[allow(clippy::type_complexity)]
pub fn solve_one_reported<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    rng: &mut R,
    options: &SolveOptions,
) -> (Result<SolveOutcome<N, F>, SolveError>, SolveStatistics) {
    let mut statistics = SolveStatistics::default();
    let outcome = solve_one_into(system, rng, options, &mut statistics);
    (outcome, statistics)
}

/// As [`solve_one_reported`], under a caller's [`FglmControl`] (M45, #2329): its deadline and
/// cancellation stop the probe, the basis computation and the conversion, its deadline the
/// search, and its certificate and product-team settings are the conversion's.
///
/// A stop is the error of the stage it stopped: an [`F4Error`] time stop,
/// [`FglmError::DeadlineExceeded`] or [`FglmError::Cancelled`], or
/// [`SolveError::StoppedByControl`]. It is never an answer. The clock is cooperative, as
/// [`FglmControl`] describes, and the basis computation reads it between its own units of work.
///
/// ```
/// use std::time::Duration;
/// use rand::{rngs::StdRng, SeedableRng};
/// use zeebra::{fields::Zp13, grobner::{solve_one_controlled, FglmControl, SolveOptions,
///     SolveOutcome}, MultivariatePolynomial};
///
/// let system = ["x + y - 3", "x*y - 2"].map(|row|
///     MultivariatePolynomial::<2, Zp13>::parse(row, ["x", "y"]).unwrap());
/// let control = FglmControl::unlimited().with_time_limit(Duration::from_secs(60));
/// let (outcome, _) = solve_one_controlled(
///     &system, &mut StdRng::seed_from_u64(1), &SolveOptions::default(), &control);
/// assert!(matches!(outcome, Ok(SolveOutcome::Point(_))));
/// ```
#[allow(clippy::type_complexity)]
pub fn solve_one_controlled<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    rng: &mut R,
    options: &SolveOptions,
    control: &FglmControl<'_>,
) -> (Result<SolveOutcome<N, F>, SolveError>, SolveStatistics) {
    let mut statistics = SolveStatistics::default();
    let outcome = one_point(system, rng, options, control, &mut statistics);
    (outcome, statistics)
}

/// One solve, accumulating into a caller-owned `statistics`.
fn solve_one_into<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    rng: &mut R,
    options: &SolveOptions,
    statistics: &mut SolveStatistics,
) -> Result<SolveOutcome<N, F>, SolveError> {
    one_point(system, rng, options, &FglmControl::unlimited(), statistics)
}

/// The one-point pipeline every entry point runs: the probe, then the complete route, under
/// `control`. [`first_point::solve`](crate::grobner::first_point::solve) calls the two halves
/// itself, to clock them as separate attempts.
fn one_point<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    rng: &mut R,
    options: &SolveOptions,
    control: &FglmControl<'_>,
    statistics: &mut SolveStatistics,
) -> Result<SolveOutcome<N, F>, SolveError> {
    if let Some(point) = probe_point(system, options, &|| control.expired(), statistics) {
        return Ok(SolveOutcome::Point(*point.point()));
    }
    complete_point(system, rng, options, control, statistics)
}

/// Seed of the probe's own generator. The probe draws from it and never from the caller's, so
/// the complete route after a probe that found nothing is handed the generator it would have
/// been handed with the probe off, and returns the same point.
const PROBE_SEED: u64 = 0x2329_0001;

/// The probe of a one-point solve (M45, #2329): propagation under `options.probe`'s work limit,
/// stopped early by `expired`. Returns a point only after substituting it into every generator
/// of `system`, and records what it did in `statistics.probe`. `None` proves nothing.
pub(crate) fn probe_point<const N: usize, F: KnownOrder>(
    system: &[MultivariatePolynomial<N, F>],
    options: &SolveOptions,
    expired: &dyn Fn() -> bool,
    statistics: &mut SolveStatistics,
) -> Option<VerifiedPoint<N, F>> {
    use rand::SeedableRng;
    let probe = options.probe;
    if probe.is_off() {
        return None;
    }
    let clock = StageClock::start(options);
    let work_limit = u64::from(probe.max_passes).saturating_mul(term_count(system).max(1));
    let mut rng = rand::rngs::StdRng::seed_from_u64(PROBE_SEED);
    // #2339: the probe's two passes over the input run on the team F4's setup would use.
    let workers = crate::grobner::f4::setup_workers(system, &options.f4);
    let (propagation, work) = propagate_metered(
        system,
        probe.max_forks,
        &mut rng,
        work_limit,
        workers,
        expired,
    );
    clock.charge(statistics, |s| &mut s.probe);
    let (point, stop) = match propagation.outcome {
        Complete::Found(point) => (Some(point), None),
        // Sound, since every branch died on a generator, but the rule is that only the complete
        // route reports absence: it also tells an inconsistent system from one with no point.
        Complete::NoneCertified(_) => (None, Some(ProbeStop::BoundReached)),
        Complete::Unknown(stop) => (None, Some(stop)),
    };
    statistics.probe = Some(ProbeRecord {
        stop,
        work,
        work_limit,
    });
    if point.is_some() {
        statistics.solutions = 1;
    }
    point
}

/// The complete route of a one-point solve: an optional Monte Carlo screen, the lexicographic
/// basis, the search. `control` bounds all of it: its deadline and cancellation stop the basis
/// computation and the conversion, and its deadline the search.
pub(crate) fn complete_point<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    rng: &mut R,
    options: &SolveOptions,
    control: &FglmControl<'_>,
    statistics: &mut SolveStatistics,
) -> Result<SolveOutcome<N, F>, SolveError> {
    // The probe's record and clock outlive the screen's reset of the statistics below.
    let probe = statistics.probe;
    let probe_time = statistics.stages.map(|s| s.probe);
    let keep_probe = |statistics: &mut SolveStatistics| {
        statistics.probe = probe;
        if let Some(time) = probe_time {
            statistics
                .stages
                .get_or_insert_with(SolveStages::default)
                .probe = time;
        }
    };
    if let Some(monte_carlo) = options.monte_carlo {
        let seed = monte_carlo.resolved::<F>().seed;
        let mut attempt = SolveStatistics::default();
        let found = randomized_point(system, rng, options, monte_carlo, control, &mut attempt);
        if let Some(point) = found {
            *statistics = attempt;
            keep_probe(statistics);
            statistics.randomized_seed = Some(seed);
            statistics.randomized_point = true;
            return Ok(point);
        }
        statistics.randomized_seed = Some(seed);
    }
    let basis = lex_basis(system, options, control, statistics)?;
    if control.expired() {
        return Err(SolveError::StoppedByControl);
    }
    first_until(&basis, system, options, statistics, rng, control.deadline())?
        .ok_or(SolveError::StoppedByControl)
}

/// A verified point from a Monte Carlo basis, or `None` when that attempt yields anything else.
///
/// Only a point is evidence: the search substitutes it into `system`. A screened basis that
/// missed an element can make the ideal look positive-dimensional, lose every base-field point,
/// or fail the conversion, so none of those outcomes is reported from here.
fn randomized_point<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    rng: &mut R,
    options: &SolveOptions,
    monte_carlo: MonteCarloZeros,
    control: &FglmControl<'_>,
    statistics: &mut SolveStatistics,
) -> Option<SolveOutcome<N, F>> {
    let order = match options.strategy {
        SolveStrategy::DirectLexF4 => MonomialOrder::Lexicographic,
        SolveStrategy::GrevlexF4ThenFglm => MonomialOrder::GradedReverseLexicographic,
    };
    let screened = F4Options {
        verification: F4Verification {
            monte_carlo: Some(monte_carlo),
            ..options.f4.verification
        },
        ..options.f4.clone()
    };
    let clock = StageClock::start(options);
    let run = f4_monte_carlo(system, order, &screened).ok()?;
    clock.charge(statistics, |s| &mut s.basis);
    statistics.f4 = Some(run.statistics);
    if !classify_ideal(&run.basis, order).is_finite_dimensional() {
        return None;
    }
    let lex = match options.strategy {
        SolveStrategy::DirectLexF4 => run.basis,
        SolveStrategy::GrevlexF4ThenFglm => {
            let (lex, fglm) =
                fglm_to_lex_with_control(&run.basis, order, &conversion_options(options), control);
            let lex = lex.ok()?;
            statistics.fglm = Some(fglm);
            charge_conversion(options, statistics);
            lex
        }
    };
    match first_until(&lex, system, options, statistics, rng, control.deadline()) {
        Ok(Some(point @ SolveOutcome::Point(_))) => Some(point),
        _ => None,
    }
}

/// One point of `system`, from a lexicographic Gröbner basis already in hand.
///
/// The back-substitution half of [`solve_one_with_outcome`], split out so that a caller which
/// reached the lex basis by its own route — a planner weighing the two, a specialization that
/// solved a reduced system — runs the same search rather than a second copy of it.
///
/// `basis` must be a Gröbner basis of `system` under
/// [`MonomialOrder::Lexicographic`]. That is a precondition and is not checked, because checking it
/// means recomputing the basis; what *is* checked is zero-dimensionality, so a basis of the wrong
/// shape is refused rather than reaching the search's internal invariant.
///
/// The point is verified against `system` — the original generators, not `basis` — before it is
/// returned, exactly as the ordinary entry points do.
///
/// # Errors
/// [`SolveError::PositiveDimensional`] if `basis` does not generate a zero-dimensional ideal, or a
/// resource variant if a search limit in `options` is crossed.
pub fn solve_from_lex_basis<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    basis: &[MultivariatePolynomial<N, F>],
    system: &[MultivariatePolynomial<N, F>],
    options: &SolveOptions,
    rng: &mut R,
) -> Result<(SolveOutcome<N, F>, SolveStatistics), SolveError> {
    let mut statistics = SolveStatistics::default();
    let outcome = solve_from_lex_basis_into(basis, system, options, &mut statistics, rng);
    outcome.map(|outcome| (outcome, statistics))
}

/// [`solve_from_lex_basis`], accumulating into a caller-owned `statistics`.
fn solve_from_lex_basis_into<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    basis: &[MultivariatePolynomial<N, F>],
    system: &[MultivariatePolynomial<N, F>],
    options: &SolveOptions,
    statistics: &mut SolveStatistics,
    rng: &mut R,
) -> Result<SolveOutcome<N, F>, SolveError> {
    Ok(first_until(basis, system, options, statistics, rng, None)?.expect("no deadline"))
}

pub(super) fn first_until<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    basis: &[MultivariatePolynomial<N, F>],
    system: &[MultivariatePolynomial<N, F>],
    options: &SolveOptions,
    statistics: &mut SolveStatistics,
    rng: &mut R,
    deadline: Option<Instant>,
) -> Result<Option<SolveOutcome<N, F>>, SolveError> {
    // The unit ideal is zero-dimensional and `classify_ideal` says so, so this check does not
    // reject an inconsistent system; `search` reports that one as `Inconsistent` below.
    if !classify_ideal(basis, MonomialOrder::Lexicographic).is_finite_dimensional() {
        return Err(SolveError::PositiveDimensional);
    }
    let stop = Stop::AtFirst(deadline);
    let found = search(basis, system, stop, options, statistics, rng)?;
    // A deadline unwinds the search with a partial result. Never interpret it as exhaustion.
    if stop.expired() {
        return Ok(None);
    }

    Ok(Some(match found.into_iter().next() {
        Some(point) => SolveOutcome::Point(point),
        // `search` has already set `inconsistent` from the basis, so this reads a fact rather than
        // re-deriving one.
        None if statistics.inconsistent => SolveOutcome::Inconsistent,
        None => SolveOutcome::NoBaseFieldPoint,
    }))
}

/// Every distinct solution of `system` over `F`.
///
/// The order is unspecified. Distinctness is automatic rather than enforced: each level of the
/// search tries distinct roots, so two complete assignments differ in at least one coordinate.
///
/// # Errors
/// As [`solve_one`], plus [`SolveError::TooManySolutions`]. The result is never a truncated list.
pub fn solve_zero_dimensional<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    rng: &mut R,
) -> Result<Vec<[F; N]>, SolveError> {
    solve_zero_dimensional_with_options(system, rng, &SolveOptions::default())
        .map(|(found, _)| found)
}

/// As [`solve_zero_dimensional`], under the given strategy and budgets.
pub fn solve_zero_dimensional_with_options<
    const N: usize,
    F: KnownOrder,
    R: RngCore + CryptoRng,
>(
    system: &[MultivariatePolynomial<N, F>],
    rng: &mut R,
    options: &SolveOptions,
) -> Result<(Vec<[F; N]>, SolveStatistics), SolveError> {
    let mut statistics = SolveStatistics::default();
    let basis = lex_basis(system, options, &FglmControl::unlimited(), &mut statistics)?;
    let found = search(&basis, system, Stop::AtEvery, options, &mut statistics, rng)?;
    Ok((found, statistics))
}

/// The lexicographic Gröbner basis of a zero-dimensional system, by the chosen route.
///
/// Zero-dimensionality is decided from whichever basis the strategy computes first, which is the
/// grevlex one where there is a choice: classification is a question about leading monomials and
/// costs the same under any order, so it is asked of the cheaper basis.
///
/// `statistics` is filled in as each stage completes, **including when a later stage refuses**: a
/// positive-dimensional classification and a crossed span budget both sit behind a Gröbner basis
/// that really was computed, and discarding its counters would make the two failures look free.
fn lex_basis<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    options: &SolveOptions,
    control: &FglmControl<'_>,
    statistics: &mut SolveStatistics,
) -> Result<Vec<MultivariatePolynomial<N, F>>, SolveError> {
    let order = match options.strategy {
        SolveStrategy::DirectLexF4 => MonomialOrder::Lexicographic,
        SolveStrategy::GrevlexF4ThenFglm => MonomialOrder::GradedReverseLexicographic,
    };

    // `f4_reported` rather than `f4_with_options`, so that a crossed F4 budget still says how many
    // batches it managed and how large the matrices became.
    let clock = StageClock::start(options);
    let (basis, f4) = basis_under(system, order, &options.f4, control);
    clock.charge(statistics, |s| &mut s.basis);
    statistics.f4 = Some(f4);
    let basis = match basis {
        Ok(basis) => basis,
        Err(e) => {
            // A crossed lex budget leaves nothing to classify, so the route cannot tell a system
            // too large for the budget from one whose lex basis the search could never use. Only
            // the direct route needs asking: the other one already has a grevlex basis or failed
            // to get one.
            let diagnose = options.strategy == SolveStrategy::DirectLexF4;
            let (error, diagnosis) = explain_lex_failure(system, e, &options.f4, diagnose);
            statistics.diagnosis = diagnosis;
            return Err(error);
        }
    };

    // Classified from whichever basis the route computed first, which is the grevlex one where
    // there is a choice: classification is a question about leading monomials and costs the same
    // under any order, so it is asked of the cheaper basis. Doing it here rather than inside the
    // conversion also means a positive-dimensional system costs no quotient algebra and reports
    // the same variant under either route.
    if !classify_ideal(&basis, order).is_finite_dimensional() {
        return Err(SolveError::PositiveDimensional);
    }

    match options.strategy {
        SolveStrategy::DirectLexF4 => Ok(basis),
        SolveStrategy::GrevlexF4ThenFglm => {
            let (lex, fglm) =
                fglm_to_lex_with_control(&basis, order, &conversion_options(options), control);
            let lex = lex?;
            statistics.fglm = Some(fglm);
            charge_conversion(options, statistics);
            Ok(lex)
        }
    }
}

/// The basis computation of the complete route under `control`. A control that can stop
/// nothing is the plain call; otherwise F4 reads the control as a cancellation and takes what
/// is left of its deadline as a wall limit, beside the caller's own.
fn basis_under<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
    control: &FglmControl<'_>,
) -> (
    Result<Vec<MultivariatePolynomial<N, F>>, F4Error>,
    F4Statistics,
) {
    if !control.can_stop() {
        return f4_reported(system, order, options);
    }
    let mut bounded = options.clone();
    if let Some(deadline) = control.deadline() {
        let left = deadline.saturating_duration_since(Instant::now());
        let limits = &mut bounded.limits;
        limits.max_wall_time = Some(limits.max_wall_time.map_or(left, |cap| cap.min(left)));
    }
    let stop = || control.expired();
    f4_cancellable_reported(system, order, &bounded, Some(&stop))
}

/// What a crossed F4 budget under lex really means, and what finding out cost.
///
/// The fix for #376. A direct-lex attempt that crosses a resource limit has no basis to classify,
/// so a positive-dimensional ideal and a system merely too large for the budget arrive as the same
/// `F4Error` — and the resource reading is the actively harmful one, since raising
/// `max_matrix_columns` cannot produce a lex basis the search can use. A **grevlex** basis settles
/// it: classification is a question about leading monomials and is the same under any order, and
/// degrevlex keeps the matrices small on much of what lex elimination blows up on.
///
/// # It cannot relabel a genuine resource failure
///
/// [`SolveError::PositiveDimensional`] is returned only from a **complete** grevlex basis whose
/// leading monomials omit a pure power of some variable, which is a proof about the ideal and not
/// an inference from the failure. A grevlex run that crosses the budget too, or one that completes
/// and is zero-dimensional, leaves `error` exactly as it was.
///
/// # What it costs, and when it is declined
///
/// At most one more basis computation, under the same [`F4Options`] the caller already consented
/// to, and only on a path that has already failed. Declined when `diagnose` is false, and when the
/// crossed limit was not a resource one:
///
/// - [`StopKind::Time`] — a caller who bounded wall clock would have it silently doubled, and that
///   budget is the one resource a second computation cannot help spending;
/// - [`StopKind::Caller`] — unsatisfiable options would refuse the grevlex run identically;
/// - [`StopKind::Certification`] — a basis that failed its own check is a defect, not a dimension.
pub(crate) fn explain_lex_failure<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    error: F4Error,
    options: &F4Options,
    diagnose: bool,
) -> (SolveError, Option<F4Statistics>) {
    if !diagnose || error.stop_kind() != StopKind::Resource {
        return (SolveError::Grobner(error), None);
    }

    let grevlex = MonomialOrder::GradedReverseLexicographic;
    let (basis, statistics) = f4_reported(system, grevlex, options);
    let positive_dimensional =
        basis.is_ok_and(|basis| !classify_ideal(&basis, grevlex).is_finite_dimensional());

    let error = if positive_dimensional {
        SolveError::PositiveDimensional
    } else {
        SolveError::Grobner(error)
    };
    (error, Some(statistics))
}

/// Whether the search stops at the first solution or collects them all.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Stop {
    AtFirst(Option<Instant>),
    AtEvery,
}

impl Stop {
    fn expired(self) -> bool {
        matches!(self, Self::AtFirst(Some(end)) if Instant::now() >= end)
    }
}

/// What the search has spent, and what it is allowed to spend.
struct Budget {
    branches: usize,
    max_branches: Option<usize>,
    max_solutions: Option<usize>,
    root_extraction: RootExtraction,
    max_split_attempts: Option<usize>,
    roots: RootStreamCounters,
}

/// The candidate values for one search level, by the chosen [`RootExtraction`].
enum Candidates<F: KnownOrder> {
    Eager(std::vec::IntoIter<F>),
    Stream {
        stream: RootStream<F>,
        /// Constraints each emitted root must also satisfy. Empty under `GcdFirst`, whose stream
        /// already covers all of them.
        rest: Vec<UnivariatePolynomial<F>>,
        /// The stream's counters when last charged to the budget.
        charged: RootStreamCounters,
    },
}

impl<F: KnownOrder> Candidates<F> {
    fn new<R: RngCore + CryptoRng>(
        constraints: Vec<UnivariatePolynomial<F>>,
        route: RootExtraction,
        max_split_attempts: Option<usize>,
        rng: &mut R,
    ) -> Result<Self, SolveError> {
        let stream = |stream: Result<RootStream<F>, RootStreamError>, rest| {
            let mut stream = stream.map_err(SolveError::RootExtraction)?;
            if let Some(attempts) = max_split_attempts {
                stream = stream.with_max_split_attempts(attempts);
            }
            Ok(Self::Stream {
                stream,
                rest,
                charged: RootStreamCounters::default(),
            })
        };
        match route {
            RootExtraction::Eager => {
                // Exactly the original `candidate_values`, so the default consumes the generator
                // as it always has.
                let (first, rest) = constraints.split_first().expect("at least one constraint");
                let mut candidates = roots(first, rng);
                for constraint in rest {
                    candidates.retain(|value| constraint.eval(value).is_zero());
                }
                Ok(Self::Eager(candidates.into_iter()))
            }
            RootExtraction::Lazy => {
                let mut constraints = constraints;
                let first = constraints.remove(0);
                stream(RootStream::new(&first), constraints)
            }
            RootExtraction::GcdFirst => {
                stream(RootStream::of_common_roots(&constraints), Vec::new())
            }
        }
    }

    /// The next value satisfying every constraint, charging the stream's work to `counters`.
    fn next<R: RngCore + CryptoRng>(
        &mut self,
        rng: &mut R,
        counters: &mut RootStreamCounters,
    ) -> Result<Option<F>, SolveError> {
        match self {
            Self::Eager(values) => Ok(values.next()),
            Self::Stream {
                stream,
                rest,
                charged,
            } => {
                let found = loop {
                    match stream.next_root(rng) {
                        Ok(Some(v)) if rest.iter().all(|c| c.eval(&v).is_zero()) => {
                            break Ok(Some(v))
                        }
                        Ok(Some(_)) => continue,
                        Ok(None) => break Ok(None),
                        Err(e) => break Err(SolveError::RootExtraction(e)),
                    }
                };
                let now = stream.counters();
                add_counters(counters, &now, charged);
                *charged = now;
                found
            }
        }
    }
}

/// `total += now - before`, field by field.
fn add_counters(
    total: &mut RootStreamCounters,
    now: &RootStreamCounters,
    before: &RootStreamCounters,
) {
    total.pow_mods += now.pow_mods - before.pow_mods;
    total.traces += now.traces - before.traces;
    total.gcds += now.gcds - before.gcds;
    total.split_attempts += now.split_attempts - before.split_attempts;
    total.splits += now.splits - before.splits;
    total.roots_available += now.roots_available - before.roots_available;
    total.roots_emitted += now.roots_emitted - before.roots_emitted;
}

impl Budget {
    /// Charge one candidate assignment.
    fn charge_branch(&mut self) -> Result<(), SolveError> {
        self.branches += 1;
        match self.max_branches {
            Some(limit) if self.branches > limit => Err(SolveError::TooManyBranches { limit }),
            _ => Ok(()),
        }
    }
}

/// Assign variables from the last backwards, collecting the points that satisfy the whole basis.
fn search<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    basis: &[MultivariatePolynomial<N, F>],
    system: &[MultivariatePolynomial<N, F>],
    stop: Stop,
    options: &SolveOptions,
    statistics: &mut SolveStatistics,
    rng: &mut R,
) -> Result<Vec<[F; N]>, SolveError> {
    statistics.lex_basis_elements = basis.len();

    // The unit ideal: the system is inconsistent, so there is nothing to search. Recorded as
    // well as acted on, because "no solutions because 1 is in the ideal" and "no solutions in this
    // field" are different answers and the caller cannot otherwise tell them apart.
    if basis.iter().any(is_nonzero_constant) {
        statistics.inconsistent = true;
        return Ok(Vec::new());
    }

    let mut budget = Budget {
        branches: 0,
        max_branches: options.max_branches,
        // Irrelevant when stopping at the first solution: the search unwinds on its own.
        max_solutions: match stop {
            Stop::AtFirst(_) => None,
            Stop::AtEvery => options.max_solutions,
        },
        root_extraction: options.root_extraction,
        max_split_attempts: options.max_split_attempts,
        roots: RootStreamCounters::default(),
    };
    let mut solutions = Vec::new();
    let mut assignment = [F::zero(); N];

    let clock = StageClock::start(options);
    let extended = extend(
        basis,
        N,
        &mut assignment,
        &mut solutions,
        stop,
        &mut budget,
        rng,
    );
    clock.charge(statistics, |s| &mut s.extraction);
    extended?;

    let clock = StageClock::start(options);
    // Every returned point is checked against the polynomials the caller passed, not against the
    // basis derived from them. A basis is only as good as the computation that produced it.
    for point in &solutions {
        for p in system {
            assert!(
                p.eval(point).is_zero(),
                "{:?} does not satisfy {}, which the solver was asked about",
                point,
                p
            );
        }
    }

    clock.charge(statistics, |s| &mut s.check);
    statistics.branches = budget.branches;
    statistics.roots = budget.roots;
    statistics.solutions = solutions.len();
    Ok(solutions)
}

/// One level of the back-substitution.
///
/// `basis` always has the already-assigned variables substituted in, so at the deepest level every
/// polynomial is a constant.
fn extend<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    basis: &[MultivariatePolynomial<N, F>],
    remaining: usize,
    assignment: &mut [F; N],
    solutions: &mut Vec<[F; N]>,
    stop: Stop,
    budget: &mut Budget,
    rng: &mut R,
) -> Result<(), SolveError> {
    // Enough is enough. Checked on entry so that every level above unwinds as soon as the
    // deepest one succeeds, which is what makes this stop at the first point rather than find it
    // first and then keep going.
    if stop.expired() || (stop != Stop::AtEvery && !solutions.is_empty()) {
        return Ok(());
    }

    if remaining == 0 {
        if basis.iter().all(|p| p.is_zero()) {
            solutions.push(*assignment);
            if let Some(limit) = budget.max_solutions {
                if solutions.len() > limit {
                    return Err(SolveError::TooManySolutions { limit });
                }
            }
        }
        return Ok(());
    }

    let index = remaining - 1;
    let constraints = univariate_constraints(basis, index).unwrap_or_else(|| {
        panic!(
            "variable {} is unconstrained in a zero-dimensional ideal, which the elimination \
             property of lex forbids — see this module's header for the argument",
            index
        )
    });
    let mut candidates = Candidates::new(
        constraints,
        budget.root_extraction,
        budget.max_split_attempts,
        rng,
    )?;

    // Under a streaming route, a value is extracted only when the previous one's subtree is
    // exhausted, so stopping at the first point leaves the rest of the splitting undone.
    while let Some(value) = candidates.next(rng, &mut budget.roots)? {
        if stop.expired() {
            return Ok(());
        }
        budget.charge_branch()?;
        assignment[index] = value;
        let substituted: Vec<MultivariatePolynomial<N, F>> =
            basis.iter().map(|p| p.substitute(index, value)).collect();

        // A nonzero constant says this partial assignment already contradicts the system, so the
        // whole subtree below it is dead.
        //
        // **This never fired on any system in the test corpus**, and nor did the all-zero check
        // at the leaf. `candidate_values` keeps only the values satisfying *every* constraint
        // univariate in the current variable, which subsumes most of what these would catch, and
        // a dead branch dies instead by having no candidate roots at all.
        //
        // Both are kept rather than removed, because the argument that they are unreachable is
        // not airtight. A basis polynomial such as `x*y - 1` degenerates to the nonzero constant
        // `-1` if `y` is ever assigned zero, and `y` cannot be assigned zero only because a
        // candidate value is always a coordinate of a genuine solution over the algebraic
        // closure — which holds for a reduced lex basis of a zero-dimensional ideal but is not
        // proved here. A cheap check that bounds the damage from a mistake in that reasoning is
        // worth more than the lines it costs.
        if substituted.iter().any(is_nonzero_constant) {
            continue;
        }

        extend(
            &substituted,
            index,
            assignment,
            solutions,
            stop,
            budget,
            rng,
        )?;

        // Checked before asking for another candidate, which a streaming route would split for.
        if stop.expired() || (stop != Stop::AtEvery && !solutions.is_empty()) {
            return Ok(());
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod outcome_tests;

#[cfg(test)]
mod root_extraction_tests;

#[cfg(test)]
mod stage_tests;

#[cfg(test)]
mod probe_tests;
