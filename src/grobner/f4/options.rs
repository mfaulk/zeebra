//! Budgets bound matrix payload rather than process RSS. A refusal returns no partial basis;
//! changing a strategy must preserve the reduced basis under the same ideal and monomial order.

use std::{
    fmt::{Display, Formatter},
    mem::size_of,
};

mod diagnostics;
mod lanes;
mod limits;
mod pairs;
mod parallel;
mod reduction;
mod verification;

pub use diagnostics::F4Diagnostics;
pub use lanes::F4Lanes;
pub use limits::F4Limits;
pub use pairs::{F4Pairs, PairMultiples};
pub(crate) use parallel::available_parallelism;
pub use parallel::{F4Parallel, ParallelForward, ParallelSymbolic};
pub use reduction::{
    BatchOrder, F4Reduction, Gf2Elimination, GradedEngine, InterreductionRoute, ReducerSelection,
    ReductionStrategy,
};
pub use verification::F4Verification;

use crate::FiniteField;

/// The configuration of an F4 computation, grouped by concern (#1304).
///
/// Every group is a struct of public fields with the same presets, so a caller changes what it
/// cares about. A new knob, with its docs and its value at each preset, goes in its group's file
/// under `f4/options/`.
///
/// ```
/// use zeebra::grobner::{F4Options, F4Pairs};
///
/// let options = F4Options::default().configured(|options| {
///     options.pairs = F4Pairs { max_pairs_per_batch: Some(16), ..F4Pairs::default() };
/// });
/// assert_eq!(options.pairs.max_pairs_per_batch, Some(16));
/// // Everything else is the recommended configuration, which is what `default()` is.
/// assert_eq!(options.reduction, F4Options::recommended().reduction);
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct F4Options {
    /// The budgets an F4 computation is refused at. See [`F4Limits`].
    pub limits: F4Limits,

    /// Which critical pairs reach a matrix, in what order, and how many at once. See [`F4Pairs`].
    pub pairs: F4Pairs,

    /// How a batch is reduced, and by which engine. See [`F4Reduction`].
    pub reduction: F4Reduction,

    /// Which stages may use worker threads. See [`F4Parallel`].
    pub parallel: F4Parallel,

    /// Which delayed-reduction lanes ([`crate::linalg::lane`]) elimination may run in. See
    /// [`F4Lanes`].
    pub lanes: F4Lanes,

    /// Tuning for the signature engine under adaptive dispatch.
    pub signature: crate::grobner::sigf4::SignatureTuning,

    /// The independent check of the result, and the opt-in Monte Carlo mode. See
    /// [`F4Verification`].
    pub verification: F4Verification,

    /// What a run measures about itself, all off at every preset. See [`F4Diagnostics`].
    pub diagnostics: F4Diagnostics,
}

impl F4Options {
    /// Customize this preset with a closure, preserving the other settings.
    #[must_use]
    pub fn configured(mut self, configure: impl FnOnce(&mut Self)) -> Self {
        configure(&mut self);
        self
    }

    /// The configuration the preceding milestone measured: every optimization off.
    ///
    /// Named permanently, and separately from [`F4Options::default`], so that a comparison against
    /// the baseline stays possible after the default moves. An ablation study whose reference is
    /// "the default" measures something that changes underneath it.
    pub fn baseline() -> Self {
        Self {
            limits: F4Limits::baseline(),
            pairs: F4Pairs::baseline(),
            reduction: F4Reduction::baseline(),
            parallel: F4Parallel::baseline(),
            lanes: F4Lanes::baseline(),
            signature: crate::grobner::sigf4::SignatureTuning {
                prime31_lane: false,
                band: false,
                band_cascade: false,
                interreduction_team: false,
                parallel_symbolic: false,
                ranked_on_bilinear: false,
                ..crate::grobner::sigf4::SignatureTuning::default()
            },
            verification: F4Verification::baseline(),
            diagnostics: F4Diagnostics::baseline(),
        }
    }

    /// Permit the configured forward lanes if the preceding batch met the reuse threshold.
    pub(crate) fn forward_lanes(
        &self,
        previous: Option<(usize, usize)>,
    ) -> crate::linalg::dispatch::LaneOptions {
        let reused = match previous {
            None => self.lanes.forward_lane_min_reuse == 0,
            Some((operations, rows)) => {
                operations >= self.lanes.forward_lane_min_reuse.saturating_mul(rows)
            }
        };
        crate::linalg::dispatch::LaneOptions::new(
            false,
            reused && self.lanes.prime31_lane,
            reused && self.lanes.prime64_lane,
        )
    }

    /// Every strategy the milestone's measurements justified.
    ///
    /// Structured elimination, all pair criteria, and the dense accumulator, with
    /// [`GradedEngine::Adaptive`] choosing between conventional F4 and the signature engine under
    /// a graded order (#1354). This is what
    /// [`F4Options::default`] is, and it is named separately so that a caller can say which
    /// configuration it meant rather than inheriting whatever the default becomes next.
    /// [`conventional`](Self::conventional) is the same on conventional F4 alone.
    ///
    /// Two of M16's improvements are **not** here, because they are not options: a cheaper
    /// monomial hash in symbolic preprocessing and the rewritten final interreduction are
    /// unconditional and apply to [`F4Options::baseline`] too. The strategies that M16 measured
    /// and *rejected* are likewise absent: [`ReducerSelection::LargestLeadingMonomial`] remains
    /// selectable so its rejection can be reproduced, and reducer caching was removed outright
    /// because an option named for a behaviour it does not have is worse than no option.
    ///
    /// Chosen from the ablation in `docs/MILESTONE-F4-OPTIMIZATION.md` §8.1, where this
    /// combination is the fastest of twelve on ten of eleven instances. On the eleventh,
    /// katsura-6 under lex, the criteria have already reduced elimination to 9% of the total, so
    /// the dense accumulator's gain there is smaller than the harness's run-to-run variation and
    /// the ordering against `Structured + ALL` alone flips between runs. It is still selected,
    /// because on the instances where elimination dominates it is worth 1.9x on its own.
    ///
    /// # Live budgets (#659, #490, #1186)
    ///
    /// 187.5 million entries and 3 billion bytes: fixed constants, the same on every machine and at
    /// every worker count, so a refusal reproduces. They are the smallest round values that admit
    /// the rows #1186 lists as stopping on the earlier 32 million entries and 512 million bytes
    /// alone, with 29% headroom above the largest charge among them (2,318,108,944 bytes).
    /// See `docs/research/f4-live-budget.md` for each admitted row's measured peak resident
    /// size and for what still refuses. [`baseline`](Self::baseline) retains 20 million entries
    /// and 320 million bytes.
    ///
    /// The two recommended limits agree over a 16-byte entry. Raising either alone leaves the
    /// other binding; [`with_live_budget`](Self::with_live_budget) and
    /// [`with_live_entries`](Self::with_live_entries) set both. These are payload limits, not RSS.
    pub fn recommended() -> Self {
        Self {
            limits: F4Limits::recommended(),
            pairs: F4Pairs::recommended(),
            reduction: F4Reduction::recommended(),
            parallel: F4Parallel::recommended(),
            lanes: F4Lanes::recommended(),
            signature: crate::grobner::sigf4::SignatureTuning::default(),
            verification: F4Verification::recommended(),
            diagnostics: F4Diagnostics::recommended(),
        }
    }

    /// [`recommended`](Self::recommended) on conventional F4 under every order
    /// ([`F4Reduction::conventional`]). Named so that a measurement or a test of conventional F4
    /// says so, and keeps meaning it when the default engine moves (#1354).
    ///
    /// ```
    /// use zeebra::grobner::{F4Options, GradedEngine};
    ///
    /// let options = F4Options::conventional();
    /// assert_eq!(options.reduction.graded_engine, GradedEngine::Conventional);
    /// assert_eq!(options.limits, F4Options::recommended().limits);
    /// ```
    pub fn conventional() -> Self {
        Self {
            reduction: F4Reduction::conventional(),
            ..Self::recommended()
        }
    }

    /// These options with every switch that awaits M46's pinned read set (#2459,
    /// `docs/research/m46-r-rules.md`): the four shape rules, each an opt-in switch M45 left
    /// blocked on one row under a condition that keeps it off that row, and the two conventional
    /// switches whose one blocker was a peak reading that is not theirs (#2326),
    /// [`F4Reduction::uncounted_forward`] and the forward lanes ([`F4Lanes::prime31_lane`],
    /// [`F4Lanes::prime64_lane`]). The basis is the same with or without them. This is the arm
    /// the read takes against the presets; a preset changes only by its own pull request.
    ///
    /// ```
    /// use zeebra::grobner::F4Options;
    ///
    /// let pending = F4Options::default().with_pending_defaults();
    /// assert!(pending.signature.coprime_stop_on_overdetermined);
    /// assert!(!F4Options::default().signature.coprime_stop_on_overdetermined);
    /// ```
    #[must_use]
    pub fn with_pending_defaults(mut self) -> Self {
        self.signature.coprime_stop_on_overdetermined = true;
        self.signature.interreduction_lane_by_occupancy = true;
        self.signature.sparse_bilinear_parallel = true;
        self.reduction.promote_first_on_quadratic = true;
        self.reduction.uncounted_forward = true;
        self.lanes.prime31_lane = true;
        self.lanes.prime64_lane = true;
        self
    }

    /// Bytes one live matrix entry over `F` occupies.
    ///
    /// A [`SparseRow`] holds `Vec<(usize, F)>`, so this is the
    /// pair's size — including any padding the field's alignment forces, which is why it is
    /// `size_of::<(usize, F)>()` and not `8 + size_of::<F>()`.
    ///
    /// [`SparseRow`]: crate::linalg::sparse::SparseRow
    pub fn bytes_per_entry<F: FiniteField>() -> usize {
        size_of::<(usize, F)>()
    }

    /// The live entries this configuration admits over `F`.
    ///
    /// The smaller of [`max_live_nonzeros`](F4Limits::max_live_nonzeros) and what
    /// [`max_live_bytes`](F4Limits::max_live_bytes) pays for. One number, so construction and
    /// elimination cannot be checked against two budgets that disagree, and so the two cannot
    /// drift apart as either check moves.
    ///
    /// Never divides by zero: an entry carries a `usize` whatever `F` is, so the divisor is at
    /// least 8.
    pub fn live_entry_allowance<F: FiniteField>(&self) -> usize {
        self.live_entry_allowance_for(Self::bytes_per_entry::<F>())
    }

    /// [`live_entry_allowance`](Self::live_entry_allowance) for a caller holding the entry width
    /// rather than the field type.
    ///
    /// A [`F4Statistics`](super::F4Statistics) record outlives the type parameter it was produced
    /// under and carries
    /// [`bytes_per_entry`](super::F4Statistics::bytes_per_entry) instead, so the budget
    /// arithmetic has to be reachable from the number. Delegated to rather than duplicated, which
    /// is what keeps the two from drifting apart.
    ///
    /// `bytes_per_entry` of zero — a statistics record from a run that built no matrix — is read
    /// as one rather than dividing by zero.
    /// [`budget_pressure`](super::F4Statistics::budget_pressure) rejects that case before it gets
    /// here.
    pub fn live_entry_allowance_for(&self, bytes_per_entry: usize) -> usize {
        self.limits
            .max_live_nonzeros
            .min(self.limits.max_live_bytes / bytes_per_entry.max(1))
    }

    /// Both live budgets set to the same quantity of memory, stated in bytes.
    ///
    /// **Use this rather than assigning either field alone.** The effective limit is the `min` of
    /// the two, so assigning one leaves the other binding — and at
    /// [`recommended`](Self::recommended) over a 16-byte entry they are numerically identical, so
    /// a lift of `max_live_nonzeros` by itself changes the limit by exactly nothing (#322). There
    /// is nothing to keep in step here: the entry count is derived.
    ///
    /// Generic over `F` because an entry's cost is, and the derivation is wrong by a factor of 2.5
    /// if it assumes the wrong width.
    pub fn with_live_budget<F: FiniteField>(mut self, bytes: usize) -> Self {
        self.limits.max_live_bytes = bytes;
        self.limits.max_live_nonzeros = bytes / Self::bytes_per_entry::<F>();
        self
    }

    /// The live budgets and the matrix caps derived from the resident size the process may
    /// reach, in bytes, by [`ResourcePolicy`](crate::grobner::ResourcePolicy) (#1730).
    ///
    /// Records the ceiling in [`F4Limits::memory_ceiling`], which arms the resident check and
    /// replaces the signature engine's tenfold matrix caps with derived ones. The batch,
    /// wall-time and basis-size limits are kept.
    pub fn with_memory_ceiling(mut self, bytes: usize) -> Self {
        self.limits =
            crate::grobner::ResourcePolicy::from_memory_ceiling(bytes).f4_limits(self.limits);
        self
    }

    /// Both live budgets set to the same quantity of memory, stated in entries.
    ///
    /// [`with_live_budget`](Self::with_live_budget) from the other direction, which is the
    /// direction the run #322 was filed from came at it: the caller thought in entries, raised
    /// `max_live_nonzeros` alone, and was refused at the old limit.
    pub fn with_live_entries<F: FiniteField>(mut self, entries: usize) -> Self {
        self.limits.max_live_nonzeros = entries;
        self.limits.max_live_bytes = entries.saturating_mul(Self::bytes_per_entry::<F>());
        self
    }

    /// Whether [`max_live_bytes`](F4Limits::max_live_bytes) is the budget that binds over `F`.
    ///
    /// Strictly smaller, so that when the two budgets describe the same quantity the older error
    /// is the one reported and a figure recorded against it keeps its meaning.
    pub fn bytes_bind_first<F: FiniteField>(&self) -> bool {
        self.bytes_bind_first_for(Self::bytes_per_entry::<F>())
    }

    /// [`bytes_bind_first`](Self::bytes_bind_first) for a caller holding the entry width rather
    /// than the field type. See [`live_entry_allowance_for`](Self::live_entry_allowance_for).
    pub fn bytes_bind_first_for(&self, bytes_per_entry: usize) -> bool {
        self.live_entry_allowance_for(bytes_per_entry) < self.limits.max_live_nonzeros
    }

    /// The live-memory allowance that binds over `F`, as prose for a provenance record.
    ///
    /// **A record has to quote the budget that bound, not whichever of the pair was written down.**
    /// The effective limit is the `min` of the two (#322). Historically,
    /// `max_live_bytes: 400_000_000` with a 20-million entry cap bound at 320 MB
    /// over a 16-byte entry and the 400 MB is slack that never binds. A scoreboard row that
    /// recorded the slack figure overstated its own budget by 25%, and a reader reconciling a
    /// `stopped_at_limit` against it got the wrong number to compare with (#469).
    ///
    /// Derived rather than written out at the call site, which is what stops the text and the
    /// allowance drifting apart a second time. Names the field that bound, the same name
    /// [`F4Error::limit_name`] reports, so a record and the refusal it explains agree.
    ///
    /// Megabytes are powers of ten, matching how the budgets themselves are written.
    pub fn live_budget_policy<F: FiniteField>(&self) -> String {
        let entries = self.live_entry_allowance::<F>();
        format!(
            "{} MB live ({} entries at {} bytes; {} binds)",
            entries.saturating_mul(Self::bytes_per_entry::<F>()) / 1_000_000,
            entries,
            Self::bytes_per_entry::<F>(),
            if self.bytes_bind_first::<F>() {
                "max_live_bytes"
            } else {
                "max_live_nonzeros"
            }
        )
    }

    /// The error for a live-entry count that crossed whichever budget binds over `F`.
    pub(crate) fn entry_budget_error<F: FiniteField>(&self, nonzeros: usize) -> F4Error {
        if self.bytes_bind_first::<F>() {
            F4Error::TooManyLiveBytes {
                bytes: nonzeros.saturating_mul(Self::bytes_per_entry::<F>()),
                limit: self.limits.max_live_bytes,
            }
        } else {
            F4Error::TooManyNonzeros {
                nonzeros,
                limit: self.limits.max_live_nonzeros,
            }
        }
    }
}

impl Default for F4Options {
    /// The recommended strategies and live budget.
    ///
    /// 187.5 million entries and 3 billion bytes bind together over 16-byte entries. Over
    /// BN254's 40-byte entries, the byte limit admits 75 million. This does not bound process
    /// RSS. [`F4Options::baseline`] retains the earlier budgets and strategies for ablations.
    fn default() -> Self {
        Self::recommended()
    }
}

/// What kind of thing stopped an F4 computation.
///
/// Exists so that a consumer which ranks stops against each other cannot accidentally rank a wall
/// clock against an entry count. A resource stop is a reproducible property of the system and the
/// budget: the same system under the same budget crosses it on any machine, at the same degree,
/// with the same counters. A time stop is a property of **one machine under one load**, so two time
/// stops are not comparable with each other either, and a time stop compared against a resource
/// stop makes a frontier depend on how busy the box was.
///
/// Matched exhaustively by anything that reports a stop, so a new variant of [`F4Error`] forces the
/// question "is this a budget, a clock, or a caller mistake?" to be answered at the point it is
/// added rather than defaulted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StopKind {
    /// A budget on the work the computation holds or does: rows, columns, entries, bytes, batches,
    /// basis elements. Reproducible, and rankable against another resource stop.
    Resource,

    /// [`F4Limits::max_wall_time`] or [`F4Verification::max_certify_time`] elapsed. **Never
    /// rankable against a [`Self::Resource`] stop.**
    Time,

    /// The process's resident size passed what [`F4Limits::memory_ceiling`] leaves a batch to
    /// start at. A fact about one process on one machine, as [`Self::Time`] is: not rankable
    /// against a [`Self::Resource`] stop, and no fallback route is tried after it.
    Memory,

    /// Invalid options or an explicit observer stop, rather than a resource outcome.
    Caller,

    /// The computation finished and its basis failed [`F4Verification::certify`]. Reaching this
    /// would be a defect in this crate, not a resource outcome.
    Certification,
}

/// Why an F4 computation stopped without a basis.
///
/// Most variants mean a limit in [`F4Options`] was crossed. The exceptions are
/// [`F4Error::StoppedByObserver`], an explicit caller stop,
/// [`F4Error::CertificationFailed`], which means the computation finished and its result failed an
/// independent check, and [`F4Error::TimeBudgetExceeded`], which is a clock rather than a budget on
/// the work — see [`StopKind`] for why those two have to be told apart. There is deliberately no
/// variant for "finished but incomplete": a successful return is always a complete reduced Gröbner
/// basis.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum F4Error {
    /// An observer requested a stop after construction and before elimination.
    StoppedByObserver,

    /// Symbolic preprocessing needed more rows than allowed.
    ///
    /// Carries only the limit. The row count is not reported because preprocessing stops as soon
    /// as the limit is crossed, so any number it could report would be the limit plus one rather
    /// than the size the batch would really have reached.
    TooManyRows { limit: usize },

    /// A Macaulay matrix held more distinct monomials than the column budget allowed. Carries only
    /// the limit, for the same reason as `TooManyRows`.
    TooManyColumns { limit: usize },

    /// Construction or elimination needed more live nonzero entries than allowed.
    ///
    /// During construction, `nonzeros` is the exact entry demand of the complete matrix,
    /// counted before allocating its coefficient rows. During elimination it is the live count
    /// at the first crossing, a lower bound on the eventual peak, not a prediction of fill-in.
    TooManyNonzeros { nonzeros: usize, limit: usize },

    /// Construction or elimination needed more bytes of live entries than allowed.
    ///
    /// Reported in place of `TooManyNonzeros` exactly when
    /// [`F4Limits::max_live_bytes`] is the budget that binds for the field in use, so the two are
    /// never both plausible for one failure. `bytes` is the exact construction demand or the
    /// live count at an elimination crossing, times `size_of::<(usize, F)>()` (saturating).
    TooManyLiveBytes { bytes: usize, limit: usize },

    /// A batch was about to start, or final interreduction reached a stop point (#1744), with the
    /// process holding `resident_bytes`, over the `limit` that [`F4Limits::memory_ceiling`] of
    /// `ceiling` leaves it
    /// ([`ResourcePolicy::resident_limit`](crate::grobner::ResourcePolicy::resident_limit)).
    ///
    /// Read between batches, so a batch in progress runs on under the derived caps.
    /// [`Self::stop_kind`] reports [`StopKind::Memory`].
    MemoryCeilingExceeded {
        resident_bytes: usize,
        limit: usize,
        ceiling: usize,
    },

    /// The computation did not finish within the allowed number of batches.
    TooManyBatches { limit: usize },

    /// The computation did not finish within [`F4Limits::max_wall_time`].
    ///
    /// **Not a resource bound.** [`Self::stop_kind`] reports [`StopKind::Time`], which is how a
    /// consumer keeps it out of a comparison against an entry or byte count: those are facts about
    /// a system and reproduce on any machine, and this is a fact about one machine under one load.
    ///
    /// `degree` is the selection degree of the batch the budget was noticed at — the batch had not
    /// been reduced, so it is the degree the computation *reached*, one above the highest it
    /// completed. The group-B counters that describe the work are **not** carried here; they are in
    /// the [`F4Statistics`](super::F4Statistics) that
    /// [`f4_reported`] and
    /// [`f4_observed_reported`] return beside the `Result`,
    /// which is the whole point of a cooperative stop over an abandoned thread: the counters
    /// survive because the function returns.
    ///
    /// `elapsed_millis` is at least `budget_millis`, and may exceed it by most of a batch: the
    /// check is between batches and inside the passes on workers (#872, #1867), so a batch's
    /// serial stages run to completion. Both are reported so the overshoot is visible rather than
    /// inferred.
    ///
    /// [`f4_observed_reported`]: crate::grobner::f4_observed_reported
    /// [`f4_reported`]: crate::grobner::f4_reported
    TimeBudgetExceeded {
        degree: u64,
        elapsed_millis: u64,
        budget_millis: u64,
    },

    /// [`F4Limits::max_wall_time`] elapsed during **final interreduction**, after the batch loop
    /// had finished.
    ///
    /// Separate from [`Self::TimeBudgetExceeded`] because that variant's `degree` is the selection
    /// degree of the batch the budget was noticed at, and this stage has no batch and no selection
    /// degree — reporting one would be a fabrication. The element counts are the honest measure of
    /// how far the stage got.
    ///
    /// **This is not a rare stop.** #349 measured interreduction at **80.4%** of `mq-random-10`,
    /// the instance M25 compared against Singular, so a budget that is honored at every batch can
    /// still be overrun by four fifths of the computation (#395). Before that issue the stage was
    /// not checked at all, and a bounded run could return an order of magnitude late.
    ///
    /// `elapsed_millis` may exceed `budget_millis` by one element's reduction: the check is before
    /// each element, and a single `normal_form` against a large basis is not interruptible.
    InterreductionTimeBudgetExceeded {
        /// Basis elements whose normal form was written back before the stop.
        elements_reduced: usize,
        /// Elements the minimized basis held, which is how many the stage had to do.
        elements: usize,
        elapsed_millis: u64,
        budget_millis: u64,
    },

    /// The basis held, or grew beyond, more elements than allowed.
    ///
    /// Applies to the generators as supplied, not only to what the computation appends: a basis
    /// that starts over the limit is over the limit.
    TooManyBasisElements { elements: usize, limit: usize },

    /// A batch under a graded order needs monomials of total degree `degree`, above `limit`, where an
    /// exponent could pass `u32` (#1505). No option raises it. Other orders are not checked: there a
    /// product whose exponent passes `u32::MAX` panics.
    DegreeTooLarge { degree: u64, limit: u64 },

    /// The options cannot be satisfied by any computation.
    InvalidOptions { reason: &'static str },

    /// The computation finished and the basis failed its independent check.
    ///
    /// Not a crossed limit, and the one variant that is not. It exists so that
    /// [`F4Verification::certify`] has somewhere to report to **without** a code path that returns
    /// a basis which failed: the enum still has no variant meaning "finished but incomplete", and
    /// this one means "finished, checked, and the check said no" — which is a refusal, not a
    /// partial answer.
    ///
    /// Reaching it would be a defect rather than a resource outcome: no strategy in this crate
    /// discards a critical pair on heuristic grounds. It is wired up because a correctness claim
    /// that cannot fail is not a check.
    CertificationFailed { reason: &'static str },

    /// [`F4Verification::max_certify_time`] elapsed before the check reached a verdict.
    ///
    /// **Not a rejection**, and deliberately not [`Self::CertificationFailed`]: the basis was
    /// computed and may well be correct; the check that would establish it ran out of time.
    /// [`Self::stop_kind`] reports [`StopKind::Time`]. `progress` says which check was running and
    /// the prefix of each that was verified. The basis is not returned, because returning it would
    /// claim an established result the check did not establish.
    CertificationTimeBudgetExceeded {
        progress: super::certify::CertificationStopped,
    },
}

impl F4Error {
    /// What kind of stop this is. See [`StopKind`].
    ///
    /// Exhaustive rather than defaulted, so adding a variant to [`F4Error`] stops compiling here
    /// until somebody says which kind it is.
    pub fn stop_kind(&self) -> StopKind {
        match self {
            Self::TooManyRows { .. }
            | Self::TooManyColumns { .. }
            | Self::TooManyNonzeros { .. }
            | Self::TooManyLiveBytes { .. }
            | Self::TooManyBatches { .. }
            | Self::TooManyBasisElements { .. }
            | Self::DegreeTooLarge { .. } => StopKind::Resource,
            Self::MemoryCeilingExceeded { .. } => StopKind::Memory,
            Self::TimeBudgetExceeded { .. }
            | Self::InterreductionTimeBudgetExceeded { .. }
            | Self::CertificationTimeBudgetExceeded { .. } => StopKind::Time,
            Self::InvalidOptions { .. } | Self::StoppedByObserver => StopKind::Caller,
            Self::CertificationFailed { .. } => StopKind::Certification,
        }
    }

    /// A stable name for the limit that bound, for a consumer to key a record on.
    ///
    /// The option's own field name wherever there is one, so a recorded result says which knob to
    /// turn. `invalid_options` and `certification` are not knobs and are named for what they are.
    pub fn limit_name(&self) -> &'static str {
        match self {
            Self::TooManyRows { .. } => "max_matrix_rows",
            Self::TooManyColumns { .. } => "max_matrix_columns",
            Self::TooManyNonzeros { .. } => "max_live_nonzeros",
            Self::TooManyLiveBytes { .. } => "max_live_bytes",
            Self::MemoryCeilingExceeded { .. } => "memory_ceiling",
            Self::TooManyBatches { .. } => "max_batches",
            Self::TooManyBasisElements { .. } => "max_basis_elements",
            Self::DegreeTooLarge { .. } => "monomial_degree",
            Self::TimeBudgetExceeded { .. } | Self::InterreductionTimeBudgetExceeded { .. } => {
                "max_wall_time"
            }
            Self::InvalidOptions { .. } => "invalid_options",
            Self::StoppedByObserver => "observer",
            Self::CertificationFailed { .. } => "certification",
            Self::CertificationTimeBudgetExceeded { .. } => "max_certify_time",
        }
    }

    /// The resource this stop exhausted, or `None` for a stop that is a clock, a caller's
    /// mistake or a failed check.
    pub fn exhausted_resource(&self) -> Option<crate::grobner::ExhaustedResource> {
        use crate::grobner::ExhaustedResource as Resource;
        match self {
            Self::TooManyRows { .. } => Some(Resource::MatrixRows),
            Self::TooManyColumns { .. } => Some(Resource::MatrixColumns),
            Self::TooManyNonzeros { .. } => Some(Resource::LiveEntries),
            Self::TooManyLiveBytes { .. } => Some(Resource::LiveBytes),
            Self::MemoryCeilingExceeded { .. } => Some(Resource::ResidentMemory),
            Self::TooManyBatches { .. } => Some(Resource::Batches),
            Self::TooManyBasisElements { .. } => Some(Resource::BasisElements),
            Self::DegreeTooLarge { .. } => Some(Resource::MonomialDegree),
            Self::StoppedByObserver
            | Self::TimeBudgetExceeded { .. }
            | Self::InterreductionTimeBudgetExceeded { .. }
            | Self::InvalidOptions { .. }
            | Self::CertificationFailed { .. }
            | Self::CertificationTimeBudgetExceeded { .. } => None,
        }
    }
}

impl Display for F4Error {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::StoppedByObserver => write!(f, "observer stopped before batch elimination"),
            Self::TooManyRows { limit } => write!(
                f,
                "symbolic preprocessing needed more than the {} rows allowed",
                limit
            ),
            Self::TooManyColumns { limit } => write!(
                f,
                "a Macaulay matrix needed more than the {} columns allowed",
                limit
            ),
            Self::TooManyNonzeros { nonzeros, limit } => write!(
                f,
                "{} live nonzero entries were needed, over the limit of {}",
                nonzeros, limit
            ),
            Self::TooManyLiveBytes { bytes, limit } => write!(
                f,
                "{} bytes of live entries were needed, over the limit of {}",
                bytes, limit
            ),
            Self::MemoryCeilingExceeded {
                resident_bytes,
                limit,
                ceiling,
            } => write!(
                f,
                "the process held {} resident bytes before a batch, over the {} that a memory \
                 ceiling of {} leaves it",
                resident_bytes, limit, ceiling
            ),
            Self::TooManyBatches { limit } => {
                write!(f, "the computation did not finish within {} batches", limit)
            }
            Self::TimeBudgetExceeded {
                degree,
                elapsed_millis,
                budget_millis,
            } => write!(
                f,
                "the computation did not finish within {} ms, and had reached degree {} after {} ms",
                budget_millis, degree, elapsed_millis
            ),
            Self::InterreductionTimeBudgetExceeded {
                elements_reduced,
                elements,
                elapsed_millis,
                budget_millis,
            } => write!(
                f,
                "the computation did not finish within {} ms: final interreduction had reduced {} \
                 of {} basis elements after {} ms",
                budget_millis, elements_reduced, elements, elapsed_millis
            ),
            Self::TooManyBasisElements { elements, limit } => write!(
                f,
                "the basis held {} elements, over the limit of {}",
                elements, limit
            ),
            Self::DegreeTooLarge { degree, limit } => write!(
                f,
                "a batch reached total degree {}, over the {} that monomial exponents can hold",
                degree, limit
            ),
            Self::InvalidOptions { reason } => {
                write!(f, "the options are unsatisfiable: {}", reason)
            }
            Self::CertificationFailed { reason } => write!(
                f,
                "the computed basis failed its independent check: {}",
                reason
            ),
            Self::CertificationTimeBudgetExceeded { progress } => write!(
                f,
                "certification ran {} ms against its {} ms budget without a verdict, during {:?} \
                 ({} of {} generators, {} of {} S-polynomials verified)",
                progress.elapsed.as_millis(),
                progress.budget.as_millis(),
                progress.stage,
                progress.generators_checked,
                progress.generators,
                progress.s_polynomials_checked,
                progress.s_polynomials
            ),
        }
    }
}

impl std::error::Error for F4Error {}

#[cfg(test)]
mod tests {
    use super::{
        F4Diagnostics, F4Error, F4Limits, F4Options, F4Pairs, F4Reduction, GradedEngine,
        ReducerSelection, ReductionStrategy,
    };
    use crate::{
        fields::{Bls12_381Fr, Bn254Fr, Zp18446744073709551557},
        grobner::{f4::symbolic::CacheMode, pairs::PairCriteria},
        linalg::echelon::Backend,
    };

    /// The width every figure in M16 was measured at, and the width the two budgets agree over.
    type Narrow = Zp18446744073709551557;

    /// `conventional()` is `recommended()` with the graded engine set to conventional F4 and
    /// nothing else changed.
    #[test]
    fn test_conventional_differs_from_recommended_in_the_engine_alone() {
        let conventional = F4Options::conventional();
        assert_eq!(
            conventional.reduction.graded_engine,
            GradedEngine::Conventional
        );
        let mut recommended = F4Options::recommended();
        recommended.reduction.graded_engine = GradedEngine::Conventional;
        assert_eq!(conventional, recommended);
        assert_eq!(conventional.reduction, F4Reduction::conventional());
    }

    /// The defaults leave the batch size and the overall limits unbounded.
    #[test]
    fn test_defaults() {
        let options = F4Options::default();
        assert_eq!(options.pairs.max_pairs_per_batch, None);
        assert_eq!(options.limits.max_batches, None);
        assert_eq!(options.limits.max_basis_elements, None);
        assert!(options.limits.max_matrix_rows > 0);
        assert!(options.limits.max_matrix_columns > 0);
        assert!(options.limits.max_live_nonzeros > 0);
        assert!(options.limits.max_live_bytes > 0);
    }

    // Recommended budgets leave at least 25% room above the measured reduced-row envelope.
    #[test]
    fn test_recommended_live_budget_covers_the_measured_reduced_row_envelope() {
        let options = F4Options::recommended();
        let measured_peak = 24_011_204usize;
        assert!(options.live_entry_allowance::<Narrow>() >= measured_peak * 5 / 4);
        assert_eq!(
            options.limits.max_live_bytes,
            options.limits.max_live_nonzeros * 16
        );
        assert_eq!(F4Options::baseline().limits.max_live_nonzeros, 20_000_000);
        assert_eq!(F4Options::baseline().limits.max_live_bytes, 320_000_000);
    }

    /// #1186: the recommended live budget is 3 GB and 187.5 million entries, at least 20% above the
    /// largest charge among the limit-only rows it admits, and the baseline keeps its own.
    #[test]
    fn test_recommended_live_budget_admits_the_limit_only_rows() {
        let options = F4Options::recommended();
        assert_eq!(options.limits.max_live_bytes, 3_000_000_000);
        assert_eq!(options.limits.max_live_nonzeros, 187_500_000);
        // Dense MQ14 (`mq-full-14-s0`) over a 64-bit field: the largest admitted charge.
        let largest_admitted_charge = 2_318_108_944usize;
        assert!(options.limits.max_live_bytes >= largest_admitted_charge / 5 * 6);
        assert_eq!(F4Options::baseline().limits.max_live_nonzeros, 20_000_000);
        assert_eq!(F4Options::baseline().limits.max_live_bytes, 320_000_000);
    }

    /// The default is the recommended configuration, and the baseline remains reachable.
    ///
    /// Both halves matter. A caller who passes nothing gets what the measurements chose; a caller
    /// reproducing the milestone's numbers can still ask for the configuration they were taken
    /// against, which a default that absorbed the baseline would have made impossible.
    #[test]
    fn test_default_is_the_recommended_configuration() {
        assert_eq!(F4Options::default(), F4Options::recommended());
        assert_ne!(F4Options::default(), F4Options::baseline());
    }

    /// The recommended configuration selects what the ablation chose, and nothing it rejected.
    #[test]
    fn test_recommended_selects_what_was_measured() {
        let options = F4Options::recommended();
        assert_eq!(options.reduction.elimination, Backend::Adaptive);
        assert_eq!(options.reduction.strategy, ReductionStrategy::Structured);
        assert_eq!(options.pairs.criteria, PairCriteria::ALL);
        // Rejected by measurement: a smaller multiplier enlarges the closure, and caching a
        // multiple's terms costs more than rebuilding them even at a 95% repetition rate.
        assert_eq!(
            options.reduction.reducer_selection,
            ReducerSelection::FirstApplicable
        );
        assert_eq!(options.reduction.reducer_cache, CacheMode::Off);
        // The shipping path still contains no timing.
        assert!(!options.diagnostics.measure_stages);
        // The recommended live allowance also covers the measured reduced-row envelope.
        assert_eq!(options.limits.max_live_nonzeros, 187_500_000);
        assert_eq!(
            options.limits.max_matrix_rows,
            F4Options::baseline().limits.max_matrix_rows
        );
    }

    /// Every strategy field starts at the baseline value, and timing starts off.
    #[test]
    fn test_baseline_selects_no_optimization() {
        let options = F4Options::baseline();
        assert_eq!(options.reduction.elimination, Backend::Sparse);
        assert_eq!(options.reduction.strategy, ReductionStrategy::Unstructured);
        assert_eq!(
            options.reduction.reducer_selection,
            ReducerSelection::FirstApplicable
        );
        assert_eq!(options.pairs.criteria, PairCriteria::PRODUCT_ONLY);
        assert_eq!(options.reduction.reducer_cache, CacheMode::Off);
        assert!(
            !options.diagnostics.measure_stages,
            "the shipping path must contain no timing"
        );
    }

    /// Every strategy variant is constructible through the options, which is what makes an
    /// ablation study expressible without touching this file again.
    #[test]
    fn test_every_strategy_is_selectable() {
        for elimination in [Backend::Sparse, Backend::Dense, Backend::Adaptive] {
            for reduction in [
                ReductionStrategy::Unstructured,
                ReductionStrategy::Structured,
            ] {
                for reducer_selection in ReducerSelection::ALL {
                    for criteria in [
                        PairCriteria::NONE,
                        PairCriteria::PRODUCT_ONLY,
                        PairCriteria::ALL,
                    ] {
                        let options = F4Options {
                            reduction: F4Reduction {
                                elimination,
                                strategy: reduction,
                                reducer_selection,
                                reducer_cache: CacheMode::Count,
                                ..F4Reduction::baseline()
                            },
                            pairs: F4Pairs {
                                criteria,
                                ..F4Pairs::baseline()
                            },
                            diagnostics: F4Diagnostics {
                                measure_stages: true,
                                ..F4Diagnostics::baseline()
                            },
                            ..F4Options::baseline()
                        };
                        assert_eq!(options.reduction.elimination, elimination);
                        assert_eq!(options.reduction.strategy, reduction);
                        assert_eq!(options.reduction.reducer_selection, reducer_selection);
                        assert_eq!(options.pairs.criteria, criteria);
                        // The budgets are untouched by a strategy choice.
                        assert_eq!(
                            options.limits.max_live_nonzeros,
                            F4Options::baseline().limits.max_live_nonzeros
                        );
                    }
                }
            }
        }
    }

    /// Overriding one field leaves the rest at their defaults.
    #[test]
    fn test_partial_override() {
        let options = F4Options {
            pairs: F4Pairs {
                max_pairs_per_batch: Some(4),
                ..F4Pairs::default()
            },
            ..F4Options::default()
        };
        assert_eq!(options.pairs.max_pairs_per_batch, Some(4));
        assert_eq!(
            options.limits.max_matrix_rows,
            F4Options::default().limits.max_matrix_rows
        );
    }

    /// Each error names the limit it crossed and the value that crossed it.
    #[test]
    fn test_error_messages_name_the_limit() {
        let cases = [
            F4Error::TooManyRows { limit: 5 },
            F4Error::TooManyColumns { limit: 5 },
            F4Error::TooManyNonzeros {
                nonzeros: 10,
                limit: 5,
            },
            F4Error::TooManyBatches { limit: 5 },
            F4Error::TooManyBasisElements {
                elements: 10,
                limit: 5,
            },
            F4Error::TooManyLiveBytes {
                bytes: 10,
                limit: 5,
            },
        ];
        for error in cases {
            let message = error.to_string();
            assert!(message.contains('5'), "{:?} does not name its limit", error);
        }
    }

    /// An entry's byte cost is the index-and-coefficient pair's, which grows with the field width.
    #[test]
    fn test_bytes_per_entry_follows_the_field_width() {
        assert_eq!(F4Options::bytes_per_entry::<Narrow>(), 16);
        assert_eq!(F4Options::bytes_per_entry::<Bn254Fr>(), 40);
        assert_eq!(F4Options::bytes_per_entry::<Bls12_381Fr>(), 40);
    }

    /// The default's two budgets describe the same memory over the 64-bit field M16 measured at.
    #[test]
    fn test_the_default_budgets_agree_over_a_64_bit_field() {
        let options = F4Options::default();
        assert_eq!(
            options.limits.max_live_bytes,
            options.limits.max_live_nonzeros * F4Options::bytes_per_entry::<Narrow>()
        );
        assert_eq!(options.live_entry_allowance::<Narrow>(), 187_500_000);
        assert!(
            !options.bytes_bind_first::<Narrow>(),
            "with the two budgets equal the older one must be the one reported"
        );
    }

    // Raising only entries leaves the byte allowance binding and names that limit in the error.
    #[test]
    fn test_raising_the_entry_budget_alone_moves_nothing_and_the_error_names_the_byte_budget() {
        let default = F4Options::default();
        let lifted = F4Options {
            limits: F4Limits {
                max_live_nonzeros: 800_000_000,
                ..F4Limits::default()
            },
            ..F4Options::default()
        };
        assert_eq!(
            lifted.live_entry_allowance::<Narrow>(),
            default.live_entry_allowance::<Narrow>(),
            "lifting one knob must not change the effective limit when the other binds"
        );
        assert!(lifted.bytes_bind_first::<Narrow>());
        assert_eq!(
            lifted.entry_budget_error::<Narrow>(default.limits.max_live_nonzeros + 112),
            F4Error::TooManyLiveBytes {
                bytes: (default.limits.max_live_nonzeros + 112) * 16,
                limit: 3_000_000_000
            },
            "the refusal must not name the 800000000 the caller set and the run never met"
        );
    }

    /// `with_live_budget` sets the pair consistently, so the half-done lift cannot be written.
    #[test]
    fn test_one_live_budget_sets_both_knobs_at_every_field_width() {
        for bytes in [320_000_000usize, 3_200_000_000, 1_000] {
            let narrow = F4Options::default().with_live_budget::<Narrow>(bytes);
            assert_eq!(narrow.limits.max_live_bytes, bytes);
            assert_eq!(narrow.live_entry_allowance::<Narrow>(), bytes / 16);
            assert_eq!(narrow.limits.max_live_nonzeros, bytes / 16);
            assert!(
                !narrow.bytes_bind_first::<Narrow>(),
                "the two must describe the same quantity, so neither binds first"
            );

            // The same bytes over a 40-byte entry is a different entry count, which is the whole
            // reason the derivation has to know the field.
            let wide = F4Options::default().with_live_budget::<Bn254Fr>(bytes);
            assert_eq!(wide.limits.max_live_nonzeros, bytes / 40);
            assert_eq!(wide.live_entry_allowance::<Bn254Fr>(), bytes / 40);
        }
    }

    /// `with_live_entries` is the same consistency from the other direction, the victim's own.
    #[test]
    fn test_one_live_budget_in_entries_sets_the_byte_budget_to_match() {
        let lifted = F4Options::default().with_live_entries::<Narrow>(200_000_000);
        assert_eq!(lifted.limits.max_live_nonzeros, 200_000_000);
        assert_eq!(lifted.limits.max_live_bytes, 200_000_000 * 16);
        assert_eq!(lifted.live_entry_allowance::<Narrow>(), 200_000_000);
    }

    /// Over a wide field the same default admits 2.5x fewer entries, which is the same memory.
    #[test]
    fn test_the_byte_budget_binds_first_over_a_wide_field() {
        let options = F4Options::default();
        assert_eq!(options.live_entry_allowance::<Bn254Fr>(), 75_000_000);
        assert!(options.bytes_bind_first::<Bn254Fr>());
        // The byte budget keeps the allowed payload constant across field widths.
        assert_eq!(
            options.live_entry_allowance::<Bn254Fr>() * F4Options::bytes_per_entry::<Bn254Fr>(),
            options.limits.max_live_bytes
        );
    }

    /// The allowance is the smaller of the two budgets, whichever that is.
    #[test]
    fn test_the_allowance_is_the_smaller_budget() {
        let entries_bind = F4Options {
            limits: F4Limits {
                max_live_nonzeros: 100,
                max_live_bytes: 320_000_000,
                ..F4Limits::default()
            },
            ..F4Options::default()
        };
        assert_eq!(entries_bind.live_entry_allowance::<Narrow>(), 100);
        assert!(!entries_bind.bytes_bind_first::<Narrow>());

        let bytes_bind = F4Options {
            limits: F4Limits {
                max_live_nonzeros: usize::MAX,
                max_live_bytes: 1_600,
                ..F4Limits::default()
            },
            ..F4Options::default()
        };
        assert_eq!(bytes_bind.live_entry_allowance::<Narrow>(), 100);
        assert!(bytes_bind.bytes_bind_first::<Narrow>());

        // A budget that does not pay for one whole entry admits none, rather than rounding up to
        // one and allocating memory it did not grant.
        let starved = F4Options {
            limits: F4Limits {
                max_live_bytes: 15,
                ..F4Limits::default()
            },
            ..F4Options::default()
        };
        assert_eq!(starved.live_entry_allowance::<Narrow>(), 0);
    }

    // Policy text quotes the binding allowance for historical narrow and current wide-field limits.
    #[test]
    fn test_the_policy_prose_states_the_budget_that_binds() {
        let scoreboard = F4Options {
            limits: F4Limits {
                max_live_bytes: 400_000_000,
                ..F4Limits::baseline()
            },
            ..F4Options::baseline()
        };
        assert_eq!(F4Options::bytes_per_entry::<Narrow>(), 16);
        assert_eq!(
            scoreboard.live_budget_policy::<Narrow>(),
            "320 MB live (20000000 entries at 16 bytes; max_live_nonzeros binds)"
        );
        assert!(!scoreboard.live_budget_policy::<Narrow>().contains("400"));

        // When the byte budget is the one that binds, the prose says so and quotes what it pays
        // for rather than the entry count that did not apply.
        let wide = F4Options {
            limits: F4Limits {
                max_live_bytes: 400_000_000,
                ..F4Limits::default()
            },
            ..F4Options::default()
        };
        assert!(wide.bytes_bind_first::<Bn254Fr>());
        assert_eq!(
            wide.live_budget_policy::<Bn254Fr>(),
            "400 MB live (10000000 entries at 40 bytes; max_live_bytes binds)"
        );
    }

    /// The prose and the error cannot disagree about which budget bound.
    ///
    /// They are two renderings of one fact, and the failure #469 records is a record whose policy
    /// text names a different budget from the refusal it is supposed to explain.
    #[test]
    fn test_the_policy_prose_and_the_error_name_the_same_budget() {
        for options in [
            F4Options::default(),
            F4Options {
                limits: F4Limits {
                    max_live_bytes: 400_000_000,
                    ..F4Limits::default()
                },
                ..F4Options::default()
            },
            F4Options {
                limits: F4Limits {
                    max_live_nonzeros: usize::MAX,
                    max_live_bytes: 1_600,
                    ..F4Limits::default()
                },
                ..F4Options::default()
            },
        ] {
            let crossed = options.live_entry_allowance::<Narrow>() + 1;
            let name = options.entry_budget_error::<Narrow>(crossed).limit_name();
            assert!(
                options.live_budget_policy::<Narrow>().contains(name),
                "the policy prose {:?} does not name {}",
                options.live_budget_policy::<Narrow>(),
                name
            );
        }
    }

    /// A crossing reports the budget that bound, and converts to bytes only when that was the one.
    #[test]
    fn test_the_error_names_the_budget_that_bound() {
        let entries_bind = F4Options {
            limits: F4Limits {
                max_live_nonzeros: 100,
                max_live_bytes: 320_000_000,
                ..F4Limits::default()
            },
            ..F4Options::default()
        };
        assert_eq!(
            entries_bind.entry_budget_error::<Narrow>(101),
            F4Error::TooManyNonzeros {
                nonzeros: 101,
                limit: 100
            }
        );

        let bytes_bind = F4Options {
            limits: F4Limits {
                max_live_nonzeros: usize::MAX,
                max_live_bytes: 1_600,
                ..F4Limits::default()
            },
            ..F4Options::default()
        };
        assert_eq!(
            bytes_bind.entry_budget_error::<Narrow>(101),
            F4Error::TooManyLiveBytes {
                bytes: 101 * 16,
                limit: 1_600
            }
        );

        // The same options over a wider field: the same entry count is more bytes.
        assert_eq!(
            bytes_bind.entry_budget_error::<Bn254Fr>(101),
            F4Error::TooManyLiveBytes {
                bytes: 101 * 40,
                limit: 1_600
            }
        );
    }

    /// Converting an entry count to bytes saturates rather than wrapping to a small figure.
    #[test]
    fn test_the_byte_error_does_not_wrap() {
        let options = F4Options {
            limits: F4Limits {
                max_live_nonzeros: usize::MAX,
                max_live_bytes: 16,
                ..F4Limits::default()
            },
            ..F4Options::default()
        };
        assert_eq!(
            options.entry_budget_error::<Bn254Fr>(usize::MAX),
            F4Error::TooManyLiveBytes {
                bytes: usize::MAX,
                limit: 16
            }
        );
    }

    /// A nonzero `Auto` cap is clamped to the available CPUs, zero means all of them, and a
    /// reported parallelism of zero still yields one worker (#886).
    #[test]
    fn test_auto_worker_cap_clamps_to_available_parallelism() {
        use super::parallel::clamp_workers;
        assert_eq!(clamp_workers(16, 2), 2);
        assert_eq!(clamp_workers(16, 1), 1);
        assert_eq!(clamp_workers(16, 128), 16);
        assert_eq!(clamp_workers(4, 4), 4);
        assert_eq!(clamp_workers(0, 6), 6);
        assert_eq!(clamp_workers(1, 64), 1);
        assert_eq!(clamp_workers(0, 0), 1);
        assert_eq!(clamp_workers(16, 0), 1);
    }

    /// Both `Auto` policies resolve the default sixteen through the clamp, never above the
    /// process's available parallelism (#886).
    #[test]
    fn test_default_auto_policies_do_not_exceed_available_parallelism() {
        use super::{available_parallelism, ParallelForward, ParallelSymbolic};
        let cpus = available_parallelism();
        let options = F4Options::default();
        assert_eq!(options.parallel.symbolic.workers(), 16.min(cpus));
        assert_eq!(
            options.parallel.forward.workers(1_000_000, usize::MAX / 2),
            16.min(cpus)
        );
        assert_eq!(ParallelSymbolic::Auto { max_workers: 0 }.workers(), cpus);
        assert_eq!(
            ParallelForward::Auto { max_workers: 0 }.workers(1_000_000, usize::MAX / 2),
            cpus
        );
    }
}
