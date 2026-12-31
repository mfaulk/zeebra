use crate::{fields::WordRepresentation, grobner::fglm::BorderBatch, FiniteField};

/// How the multiplication operators' columns are computed.
///
/// Every variant must produce **the same operators**, entry for entry. They differ in how much
/// reduction work is shared, not in what the answer is, and the tests assert that by comparing
/// whole [`QuotientAlgebra`](super::QuotientAlgebra) values across strategies rather than by
/// comparing the lex basis they eventually lead to.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum OperatorConstruction {
    /// One normal form per nonstandard column, as M17 did.
    ///
    /// The reference. A border monomial reached from several columns is reduced several times, and
    /// the repeated answers are provably identical — which is the waste the other variants remove,
    /// and the reason this one is kept as something to compare against rather than deleted.
    PerColumn,

    /// One normal form per *distinct* border monomial, reused by every column that reaches it.
    ///
    /// Strictly fewer reductions than [`Self::PerColumn`] — between a fifth and a third fewer on
    /// the benchmark corpus — at the cost of holding `|∂B|` coordinate vectors at once. That is
    /// not free and is measured rather than waved away: see §5 of
    /// `docs/MILESTONE-FGLM-SCALABILITY.md`.
    DeduplicatedBorder,

    /// Border monomials reduced in batches, sharing a symbolic closure and its reducer multiples.
    ///
    /// Deduplicated too — a batch's targets are the *distinct* border monomials — so this is
    /// [`Self::DeduplicatedBorder`] with F4-style linear algebra where the scalar reductions were.
    /// The closure is built once per batch and the arithmetic runs over integer column indices
    /// rather than through a polynomial's hash map.
    ///
    /// **The targets do not reduce one another.** Each has its own normal form, so the pivots are
    /// fixed before any target is touched and no target becomes one. See
    /// `batch` and [`BorderBatch`](super::BorderBatch) for the limits.
    ///
    /// The default since M18-5, whose ablation measured it at least as fast as [`Self::PerColumn`]
    /// on every system in the corpus at [`BorderBatch::recommended`]'s batch size.
    #[default]
    BatchedBorder,
}

/// How a reduced multiplication-operator column is stored.
///
/// A storage choice and nothing more: every variant must give the same columns, the same
/// applications, and the same nonzero counts. Only the cells and the bytes may differ.
///
/// The crossover is real inside the benchmark corpus rather than hypothetical. A reduced column
/// holds 79% of `D` on katsura-7 and 0.14% on planted-10, and a sparse entry costs an index as well
/// as a coefficient — so neither representation wins everywhere and nor does any whole-operator
/// choice. See §7 of `docs/MILESTONE-FGLM-SCALABILITY.md`.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum OperatorStorage {
    /// Every reduced column as `(index, coefficient)` pairs, as M17 did. The reference.
    Sparse,

    /// Each column in whichever of the two allocates fewer bytes.
    ///
    /// Decided **per column**, not per operator: different columns of one operator have
    /// substantially different densities, so a whole-operator choice would be wrong for some of
    /// them by construction. A column with no entries is always the sparse side, so a zero column
    /// still allocates nothing.
    ///
    /// The default since M18-5. It is never larger than [`Self::Sparse`] — it picks whichever is
    /// smaller a column at a time — and 1.41x smaller on katsura-7, for a few percent of operator
    /// *application*, which is not where a conversion's time goes.
    #[default]
    Adaptive,

    /// Every reduced column as `D` coefficients.
    ///
    /// For measurement: it is the wrong choice on most of the corpus, and exists so that the
    /// adaptive policy can be shown to be better than either extreme rather than just better than
    /// one.
    Dense,
}

/// How to convert after constructing the quotient algebra.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ConversionStrategy {
    /// The classical lex walk with dense incremental dependence tests.
    Classical,
    /// Try certified scalar Wiedemann on sparse quotients of dimension at least 128.
    ///
    /// Other cases, exhausted projections and failed certification use the classical walk.
    #[default]
    Adaptive,
    /// Try up to three scalar projections regardless of size or density, then fall back.
    ///
    /// Useful for ablations and small-field validation; every returned fast basis is certified.
    Wiedemann,
}

/// The test by which [`ConversionStrategy::Adaptive`] declines a last operator as too dense for
/// the Wiedemann route ([`WiedemannFallback::DenseOperator`](super::WiedemannFallback)).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum DenseOperatorRule {
    /// Decline when the operator's stored cells plus unit columns exceed `D^2 / 4`.
    ///
    /// Calibrated when both routes built all `N` operators (#1039).
    #[default]
    QuarterDense,
    /// Decline when the Wiedemann route's counted operations exceed the classical route's (#1233).
    ///
    /// With `c` the operator's stored cells plus unit columns: Wiedemann applies it `2D` times
    /// for the sequence, on a team of [`FglmOptions::wiedemann_workers`], and `D` times to
    /// certify, counted as one thread's work whatever the team; the classical walk does about
    /// `D^2 / 2` row operations of length `D` and first builds the other `N - 1` operators.
    OperationCount,
}

/// Quotient dimension from which [`DependenceTeam::Sized`] puts the classical walk's dependence
/// stage on a team, over a field that is not narrow in [`DEPENDENCE_TEAM_NARROW_DIMENSION`]'s
/// sense (#2374).
///
/// A candidate's reduction at rank `r` touches about `2 r D` cells, so a walk's jobs grow with
/// `D^2` and with what a cell costs, while a job's hand-off to parked threads and the forward
/// substitution the team form adds do not shrink. Development figures from the bench host
/// (`docs/research/2374-dependence-team-rule.md`): at `D = 1,024` over a 64-bit prime a team of
/// sixteen takes a forced walk's call to 0.74 of the serial walk's, and at 2,048 to 0.37.
pub const DEPENDENCE_TEAM_DIMENSION: usize = 1_024;

/// [`DEPENDENCE_TEAM_DIMENSION`] over a narrow field: a prime field whose modulus fits 32 bits
/// (BabyBear, KoalaBear, 2^31 - 1), or a field with no word representation whose element takes
/// fewer than eight bytes (#2374).
///
/// A cell of the serial walk costs about a fifth there of what it costs over a 64-bit prime. The
/// team's call is 1.07–1.09 of one thread's at `D = 729` (the KoalaBear Poseidon2 R_P = 2 rows
/// of #2277) and 1.09 at `D = 1,024` over BabyBear, and 0.90 at 2,048.
pub const DEPENDENCE_TEAM_NARROW_DIMENSION: usize = 2_048;

/// How the classical walk's dependence stage is given its threads.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum DependenceTeam {
    /// [`FglmOptions::dependence_workers`] threads on every walk. The two classical presets,
    /// [`FglmOptions::unbounded`] and [`FglmOptions::baseline`].
    #[default]
    Fixed,
    /// The size rule (#2374): up to `workers` threads on a walk whose quotient dimension is at
    /// least [`DEPENDENCE_TEAM_DIMENSION`], or [`DEPENDENCE_TEAM_NARROW_DIMENSION`] over a narrow
    /// field, and the calling thread alone on a smaller one.
    /// [`FglmOptions::dependence_workers`] is not read.
    Sized {
        /// The team where the rule fires, capped as `dependence_workers` is.
        workers: usize,
    },
}

/// Limits on what an FGLM computation may build, and which strategies to use.
///
/// Separate from [`F4Options`](crate::grobner::F4Options) rather than merged into it: the source
/// basis and the conversion are bounded by different quantities, and a caller that raises one
/// usually does not mean to raise the other.
///
/// Every limit is on the **representation** — monomials enumerated, entries stored. None of them
/// is a process-memory limit, and none accounts for allocator overhead.
///
/// # Source compatibility
/// Every field is public, so a downstream struct literal naming all of them stops compiling when
/// a field is added. Construct from [`FglmOptions::recommended`], [`FglmOptions::unbounded`], or
/// [`Default`] and assign the fields that matter, which is what this crate's own callers do and
/// what survives a new field.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FglmOptions {
    /// Conversion selection; the chosen route and any fallback are recorded in the statistics.
    pub conversion_strategy: ConversionStrategy,

    /// Standard monomials enumerated before the computation is abandoned.
    ///
    /// This is `D`, which controls everything else: the operators hold up to `N * D` columns and
    /// the conversion's dense blocks are `D^2 + D (D + 1)` field elements.
    ///
    /// **It caps the classical walk, not every route** (#1111). Under
    /// [`ConversionStrategy::Adaptive`] or [`ConversionStrategy::Wiedemann`] a conversion
    /// enumerates past it, up to the largest `D` whose `O(D)` Wiedemann workspace fits
    /// [`max_span_entries`](Self::max_span_entries) and [`max_span_bytes`](Self::max_span_bytes),
    /// and converts a quotient above the cap only if Wiedemann does. If that attempt declines or
    /// fails, the conversion returns
    /// [`QuotientDimensionExceeded`](super::FglmError::QuotientDimensionExceeded) with this limit:
    /// the classical fallback is not run above it. That costs the operator construction (bounded by
    /// the operator budgets) and the attempt before the refusal, where it used to cost the
    /// enumeration alone.
    ///
    /// [`QuotientAlgebra::new`](super::QuotientAlgebra::new) and the other direct callers of the
    /// enumeration apply it as written, whatever the strategy.
    pub max_quotient_dimension: usize,

    /// Multiplication-operator entries stored, summed over all `N` operators.
    ///
    /// Counts entries rather than bytes, the same accounting as
    /// [`F4Limits::max_live_nonzeros`]. A column
    /// for a product that is itself a standard monomial stores none, which is the common case.
    ///
    /// [`F4Limits::max_live_nonzeros`]: crate::grobner::F4Limits::max_live_nonzeros
    pub max_operator_entries: usize,

    /// Field-element cells the conversion's dense blocks may hold at full rank.
    ///
    /// `D^2 + D (D + 1)`: the span's two *triangular* blocks — a row leading at `pivot` stores
    /// `D - pivot` coordinates and a row at `r` stores `r + 1` combination coefficients — and the
    /// accepted quotient vectors the walk retains. Checked from `D` before anything
    /// is allocated rather than as it fills, because the space is a function of the dimension
    /// alone, and with checked arithmetic, because a budget computed from a wrapped product would
    /// be no budget at all.
    ///
    /// # This limit's meaning has changed twice
    /// In M17 it was `2 * D^2`, counting the span's two blocks as squares and omitting the accepted
    /// vectors altogether. Two things were wrong with that and they pull in opposite directions:
    /// the combination block is triangular rather than square, and there was a third block. So at
    /// `D = 16` it counted 512 cells where the conversion then allocated 648 — a budget cannot
    /// protect memory it does not know about. M18-4 made it count all three.
    ///
    /// The span's coordinate block then became triangular too, which took `D = 16` from 648 cells
    /// to 528. A budget that priced a block the conversion no longer allocates would be the same
    /// bug in the other direction. [`FglmMemory`](super::FglmMemory) reports each block
    /// separately, so a figure quoted against either older meaning can be recomputed.
    ///
    /// # It counts the quadratic blocks only
    /// The span also holds two `D`-cell working registers, and this does **not** price them: they
    /// are `O(D)` beside the blocks' `O(D^2)` — 2,048 cells against 2,098,176 at `D = 1,024` — and
    /// the per-call vectors they replaced were live during every reduction anyway, so admitting
    /// them would not have changed which conversions this limit refuses. A third change of meaning
    /// for a term that rounds to nothing against the limit's own quantity would cost more in
    /// comparability than it bought in accuracy. §8.7 of
    /// `docs/MILESTONE-FGLM-SCALABILITY.md` states the choice and its arithmetic.
    ///
    /// A Wiedemann attempt instead checks its conservative linear workspace allowance against
    /// this limit before allocating. The fallback still checks the classical quadratic blocks.
    /// Neither route includes the returned polynomial maps or allocator overhead.
    pub max_span_entries: usize,

    /// Bytes those dense blocks may occupy at full rank.
    ///
    /// The byte counterpart of [`max_span_entries`](Self::max_span_entries), standing to it exactly
    /// as [`max_operator_bytes`](Self::max_operator_bytes) stands to
    /// [`max_operator_entries`](Self::max_operator_entries) and as
    /// [`F4Limits::max_live_bytes`] stands to that
    /// struct's entry budget. A cell is one `F`: **8 bytes over a 64-bit prime field and 32 over a
    /// 254-bit one**, so a cell budget alone admits 4x the memory over BN254. Both are enforced,
    /// and the bytes are checked against the same `D^2 + D (D + 1)` figure, from `D`, before
    /// anything is allocated.
    /// Wiedemann checks the byte cost of its linear allowance against this same limit.
    ///
    /// [`F4Limits::max_live_bytes`]: crate::grobner::F4Limits::max_live_bytes
    pub max_span_bytes: usize,

    /// Whether to fill in [`FglmStageTimings`](super::FglmStatistics).
    ///
    /// Off by default, and not merely out of caution: the operator loop runs `N * D` times and
    /// reads the clock several times per column, which on a system where most columns are unit
    /// vectors is a measurable fraction of what the loop does. The same trade-off, and the same
    /// [`StageClock`], as
    /// [`F4Diagnostics::measure_stages`].
    ///
    /// The counters in [`FglmStatistics`](super::FglmStatistics) are collected either way. Only
    /// the durations depend on this.
    ///
    /// [`F4Diagnostics::measure_stages`]: crate::grobner::F4Diagnostics::measure_stages
    /// [`StageClock`]: crate::grobner::f4::StageClock
    pub measure_stages: bool,

    /// How to compute the multiplication operators' columns.
    ///
    /// Does not change the answer. See [`OperatorConstruction`].
    pub operator_construction: OperatorConstruction,

    /// How to store the multiplication operators' columns.
    ///
    /// Does not change the answer. See [`OperatorStorage`].
    pub operator_storage: OperatorStorage,

    /// Bytes the operators' column heaps may occupy, summed over all `N` operators.
    ///
    /// **A second budget rather than a redefinition of
    /// [`max_operator_entries`](Self::max_operator_entries).** Entries are mathematical nonzeros
    /// and bytes are allocations, and under [`OperatorStorage::Dense`] the two diverge by a factor
    /// of `D / entries per column`. Changing what the older limit counted would have made every
    /// figure recorded against it ambiguous, so this is added beside it and both are enforced.
    ///
    /// Counts the column heaps and not the `N * D` column spine, which is a function of the
    /// dimension alone and is therefore already bounded by
    /// [`max_quotient_dimension`](Self::max_quotient_dimension).
    pub max_operator_bytes: usize,

    /// Batch size and limits for [`OperatorConstruction::BatchedBorder`].
    ///
    /// Ignored by every other strategy. See [`BorderBatch`].
    pub border_batch: BorderBatch,

    /// Threads the Wiedemann route shares each operator–vector product across, capped at the
    /// process's available parallelism: the scalar sequence's (#1779) and the certificate's and
    /// closure test's (#1828). Zero and one both mean the calling thread alone. Sixteen in
    /// [`Self::recommended`], the faster of 8 and 16 on the adoption read
    /// (`docs/research/m42-s-adoption.md`); one in the two classical presets, which never take
    /// the route.
    ///
    /// Each thread takes a contiguous block of the operator's columns: a sequence product's
    /// entries for them, or their share of a certificate product, summed afterwards. The
    /// sequence, the verdict, the lex basis and every counter are the same at every count. An operator too small to pay for
    /// the threads keeps the product on the calling thread whatever this says: each thread needs
    /// 50,000 of the operator's cells, so the Poseidon2 R_F = 2, R_P = 2 operator at Goldilocks
    /// (about 570,000 entries) takes eleven and one under 100,000 cells takes none. A field that
    /// cannot prove `Send + Sync` through
    /// [`FiniteField::run_concurrent`](crate::FiniteField::run_concurrent) stays serial.
    pub wiedemann_workers: usize,

    /// The block width `w` of the block Wiedemann route, or zero for the scalar route alone, the
    /// default in every preset (#1964). Experimental opt-in.
    ///
    /// Where the scalar route would be attempted, a width `w` first runs `w` independent
    /// projections of `2 ceil(D / w) + 4` terms each, on `w` shares of
    /// [`Self::wiedemann_workers`], computes their matrix generator, recovers the shape basis from
    /// it (Hyun, Neiger, Rahkooy and Schost, §2.4), and certifies it with the forward certificate.
    /// The lex basis is the scalar route's. Any rejection, recorded in
    /// [`FglmStatistics::block_wiedemann_fallback`](super::FglmStatistics::block_wiedemann_fallback),
    /// hands the conversion to the scalar attempts. A checkpointed conversion stays scalar.
    /// `docs/research/1964-block-wiedemann.md` has the model and the reads.
    pub wiedemann_block_width: usize,

    /// Threads the classical walk's dependence stage shares each candidate's two dense products
    /// across, capped at the process's available parallelism. Zero and one both mean the calling
    /// thread alone (#1779). One in every preset. A team of sixteen takes Katsura-13's forced walk
    /// to 0.36 of the serial walk's call (`docs/research/m45-s-point.md` §5) and costs 7–9% of
    /// the point call on the KoalaBear Poseidon2 R_P = 2 rows, whose walk takes a quarter of a
    /// second (#2277), so it is opt-in:
    /// `with_dependence_workers(16)`.
    ///
    /// A candidate costs one operator application and one reduction against the echelon rows
    /// accepted so far. The reduction's multiples are a forward substitution and stay on the
    /// calling thread; the application, and the update of the residue and of its combination
    /// once the multiples are known, are split into contiguous blocks of their entries. Each
    /// entry accumulates the terms the serial walk accumulates, in its order, so the lex basis
    /// and every counter are the same at every count. A product too small to pay for the threads
    /// stays on the calling thread, by [`Self::wiedemann_workers`]'s rule of 50,000 cells a
    /// thread, as does a field that cannot prove `Send + Sync`.
    ///
    /// The threads are spawned once for the conversion call and parked between products
    /// (#1845); a quotient none of whose products can pass the rule spawns none.
    pub dependence_workers: usize,

    /// Whether [`Self::dependence_workers`] stands on every walk or a size rule decides.
    /// The rule at up to sixteen threads in [`Self::recommended`] since M46's pinned read
    /// (`docs/research/m46-r-rules.md`), [`DependenceTeam::Fixed`] in the two classical presets.
    /// The rule keeps a walk under [`DEPENDENCE_TEAM_DIMENSION`] on the calling thread
    /// ([`DEPENDENCE_TEAM_NARROW_DIMENSION`] over a prime field of 32 bits or fewer);
    /// [`Self::with_dependence_workers`] puts a fixed count back.
    pub dependence_team: DependenceTeam,

    /// How [`ConversionStrategy::Adaptive`] decides that the last operator is too dense for the
    /// Wiedemann route. [`DenseOperatorRule::OperationCount`] in [`Self::recommended`];
    /// [`DenseOperatorRule::QuarterDense`] in the two classical presets, which never read it.
    pub dense_operator_rule: DenseOperatorRule,

    /// The resident size the process may reach, in bytes, or `None` for no ceiling (#1744).
    ///
    /// Set by [`with_memory_ceiling`](Self::with_memory_ceiling), which derives the budgets above
    /// from it. While it is set the conversion reads the process's resident size at its safe
    /// points, at most ten times a second, and stops with
    /// [`FglmError::MemoryCeilingExceeded`](super::FglmError::MemoryCeilingExceeded) above
    /// [`ResourcePolicy::resident_limit`](crate::grobner::ResourcePolicy::resident_limit): the
    /// source basis is resident beside the operators and the dense blocks, and no budget sums
    /// them. With `None` nothing is read.
    pub memory_ceiling: Option<usize>,
}

/// Field-element cells [`FglmOptions::recommended`] lets the conversion's dense blocks hold.
///
/// Named because [`RECOMMENDED_MAX_QUOTIENT_DIMENSION`] is *derived* from it, and a change here
/// without a re-derivation there is the defect this constant exists to make impossible.
pub const RECOMMENDED_MAX_SPAN_ENTRIES: usize = 20_000_000;

/// [`FglmOptions::recommended`]'s quotient-dimension cap.
///
/// **Derived, not chosen.** The next power of two at or above
/// `largest_quotient_dimension_within(RECOMMENDED_MAX_SPAN_ENTRIES)` — 3,162 — which puts it
/// deliberately *above* the largest dimension the span budget can admit. So the dimension cap is
/// not the limit that bounds memory; [`FglmOptions::max_span_entries`] and
/// [`FglmOptions::max_span_bytes`] are, and this is the pre-enumeration tripwire for a walk so far
/// out of envelope that enumerating `N * D` operator columns is itself the waste.
///
/// It is the *classical* walk's envelope. The Wiedemann route needs `O(D)` workspace, so a
/// conversion that may take it enumerates past this cap within the span budgets — at the
/// recommended budgets and 14 variables over a 64-bit field, to `D = 166,665` (#1111). See
/// [`FglmOptions::max_quotient_dimension`].
///
/// # Why it is derived and not read off the corpus
/// It used to be justified as "26x the largest quotient dimension in the benchmark corpus, which
/// is cyclic-6's 156". That was true when written and false by #261, whose cross-library corpus
/// added rungs at 16,384 — **four times the cap**, not a fraction of it (#348). A default whose
/// stated reason is a corpus figure goes stale every time the corpus grows, and nothing checked
/// it. A default derived from the budget beside it goes stale only when that budget changes, which
/// `test_the_dimension_cap_is_derived_from_the_span_budget` fails on.
pub const RECOMMENDED_MAX_QUOTIENT_DIMENSION: usize = 4_096;

/// The largest quotient dimension whose dense blocks fit in `cells` field-element cells.
///
/// The inverse of the cell count [`FglmMemory::dense_blocks_for`](super::FglmMemory::dense_blocks_for)
/// computes from `D`: the span's two triangular blocks are `D (D + 1)` cells and the retained
/// quotient vectors are `D^2`, so this is the largest `D` with `D^2 + D (D + 1) <= cells`.
///
/// Field-independent, which is the half of the budget that is: the byte budget additionally
/// depends on `size_of::<F>()` and binds first over a wide field — 20 million cells is 160 MB over
/// a 64-bit prime field and 640 MB over BN254. So this is an upper bound on what any field admits,
/// which is the right side to derive a *cap* from.
///
/// Binary search with checked arithmetic rather than a closed form: `D^2` overflows for a `cells`
/// near `usize::MAX`, and a cap computed from a wrapped product would be no cap at all — the same
/// reasoning `max_span_entries` is already enforced under.
pub fn largest_quotient_dimension_within(cells: usize) -> usize {
    let fits = |dimension: usize| {
        dimension
            .checked_mul(dimension)
            .zip(dimension.checked_mul(dimension.saturating_add(1)))
            .and_then(|(accepted, span)| accepted.checked_add(span))
            .is_some_and(|total| total <= cells)
    };

    // `fits(0)` holds for every budget, and the answer is at most `cells + 1` because one cell per
    // unit of dimension is already an underestimate of `2 D^2 + D`.
    let (mut low, mut high) = (0usize, cells.saturating_add(1));
    while low < high {
        // The *upper* midpoint, so the loop makes progress when `high == low + 1`. Written as
        // `(high - low) / 2 + 1` rather than `(high - low + 1) / 2` because the latter overflows
        // at `cells == usize::MAX`, which is the one input a search for a memory cap must survive.
        let middle = low + (high - low) / 2 + 1;
        if fits(middle) {
            low = middle;
        } else {
            high = middle - 1;
        }
    }
    low
}

impl FglmOptions {
    /// Limits high enough not to interfere with a conversion that was going to finish, and low
    /// enough to fail before exhausting a workstation.
    ///
    /// `max_quotient_dimension` is [`RECOMMENDED_MAX_QUOTIENT_DIMENSION`], **derived** from the
    /// span budget rather than from the corpus: the next power of two at or above the 3,162 that
    /// `max_span_entries` admits. The enumeration itself is cheap at any such dimension, so this
    /// limit is there to stop a walk that should not have started; the entry budgets below are what
    /// bound memory, and they are the ones that bind first. The cap is the classical walk's: the
    /// adaptive route's Wiedemann attempt may convert a larger quotient, within those budgets.
    ///
    /// **The corpus contains rungs outside this envelope, deliberately.** The planted MQ family's
    /// quotient dimension is `2^N`, so `mq-planted-14` is 16,384 and the conversion refuses it —
    /// correctly, as a limit stop rather than a failure, while the direct lex route solves it. The
    /// refusal is what the budget is for; see `test_the_corpus_reaches_past_the_recommended_cap`
    /// for the relationship written down where a test can break it.
    ///
    /// `max_operator_entries` of 20 million is about 320 MB at 16 bytes per entry, the same figure
    /// and the same accounting as F4's live-nonzero budget. `max_span_entries` is the same number,
    /// which `D^2 + D (D + 1)` reaches at `D = 3,162` — so on a sparse staircase the dense blocks
    /// are the first limit to bind, and on a dense one the operators are.
    ///
    /// `max_operator_bytes` of 320 MB is the same quantity of memory the entry budget describes,
    /// stated in the unit that is actually allocated. The two bind together under
    /// [`OperatorStorage::Sparse`] and the byte budget binds first under
    /// [`OperatorStorage::Dense`], which is the point of having it.
    ///
    /// `max_span_bytes` of 320 MB is the same figure again, and it is the field width rather than a
    /// strategy that decides which of it and `max_span_entries` binds: 20 million cells is 160 MB
    /// over a 64-bit prime field, so the cell budget binds there, and 640 MB over BN254, so the
    /// byte budget binds and caps `D` at 2,235 rather than 3,162.
    ///
    /// # The strategies, and where they were chosen
    /// [`OperatorConstruction::BatchedBorder`] at [`BorderBatch::recommended`]'s batch of 64, and
    /// [`OperatorStorage::Adaptive`]. Both come from M18-5's ablation — §9 of
    /// `docs/MILESTONE-FGLM-SCALABILITY.md` — which measured every combination on one source basis
    /// per system with the lex basis asserted equal throughout. That configuration is **at least
    /// as fast as M17's on every system in the corpus** (1.17x on planted-10, 14.0x on katsura-7)
    /// and never stores more (1.41x less on katsura-7, equal elsewhere). [`Self::baseline`] is the
    /// M17 configuration, kept so that figure stays reproducible.
    pub fn recommended() -> Self {
        Self {
            conversion_strategy: ConversionStrategy::Adaptive,
            max_quotient_dimension: RECOMMENDED_MAX_QUOTIENT_DIMENSION,
            max_operator_entries: 20_000_000,
            max_span_entries: RECOMMENDED_MAX_SPAN_ENTRIES,
            max_span_bytes: 320_000_000,
            max_operator_bytes: 320_000_000,
            measure_stages: false,
            operator_construction: OperatorConstruction::BatchedBorder,
            operator_storage: OperatorStorage::Adaptive,
            border_batch: BorderBatch::recommended(),
            wiedemann_workers: 16,
            wiedemann_block_width: 0,
            dependence_workers: 1,
            dependence_team: DependenceTeam::Sized { workers: 16 },
            dense_operator_rule: DenseOperatorRule::OperationCount,
            memory_ceiling: None,
        }
    }

    /// No limit worth reaching, for a caller that would rather be killed by the allocator.
    ///
    /// Exists for tests and for measurement, where a limit that fires is a failed measurement
    /// rather than a protected one. Not a sensible default, which is why it is not the default.
    ///
    /// Its conversion strategy is classical.
    /// Its **strategies are the reference ones**, not the recommended ones, so that a measurement
    /// which lifts the limits does not silently also change the strategy. A caller who wants the
    /// recommended strategies without the budgets writes
    /// `FglmOptions::unbounded().with_operator_construction(..).with_operator_storage(..)`.
    pub fn unbounded() -> Self {
        Self {
            conversion_strategy: ConversionStrategy::Classical,
            max_quotient_dimension: usize::MAX,
            max_operator_entries: usize::MAX,
            max_span_entries: usize::MAX,
            max_span_bytes: usize::MAX,
            max_operator_bytes: usize::MAX,
            measure_stages: false,
            operator_construction: OperatorConstruction::PerColumn,
            operator_storage: OperatorStorage::Sparse,
            border_batch: BorderBatch::unbounded(),
            wiedemann_workers: 1,
            wiedemann_block_width: 0,
            dependence_workers: 1,
            dependence_team: DependenceTeam::Fixed,
            dense_operator_rule: DenseOperatorRule::QuarterDense,
            memory_ceiling: None,
        }
    }

    /// The M17 configuration, named so that a comparison against it is reproducible.
    ///
    /// Analogous to [`F4Options::baseline`](crate::grobner::F4Options::baseline). Every M18
    /// measurement is quoted against this, and it must keep meaning "what M17 did" even after the
    /// default stops being the same thing — which is why it names every strategy explicitly rather
    /// than deriving from [`Self::recommended`].
    /// The literals are M17's own, **not** [`RECOMMENDED_MAX_QUOTIENT_DIMENSION`], even where the
    /// two currently coincide: this configuration has to keep meaning "what M17 did" after the
    /// recommended cap is re-derived, which is the same reason its strategies are named rather
    /// than inherited.
    pub fn baseline() -> Self {
        Self {
            conversion_strategy: ConversionStrategy::Classical,
            max_quotient_dimension: 4_096,
            max_operator_entries: 20_000_000,
            max_span_entries: 20_000_000,
            max_span_bytes: 320_000_000,
            max_operator_bytes: 320_000_000,
            measure_stages: false,
            operator_construction: OperatorConstruction::PerColumn,
            operator_storage: OperatorStorage::Sparse,
            border_batch: BorderBatch::recommended(),
            wiedemann_workers: 1,
            wiedemann_block_width: 0,
            dependence_workers: 1,
            dependence_team: DependenceTeam::Fixed,
            dense_operator_rule: DenseOperatorRule::QuarterDense,
            memory_ceiling: None,
        }
    }

    /// These options with a different operator-construction strategy.
    ///
    /// For ablations, where the point is that nothing else differs.
    pub fn with_operator_construction(self, operator_construction: OperatorConstruction) -> Self {
        Self {
            operator_construction,
            ..self
        }
    }

    /// These options with a different operator-storage strategy.
    pub fn with_operator_storage(self, operator_storage: OperatorStorage) -> Self {
        Self {
            operator_storage,
            ..self
        }
    }

    /// The quotient-dimension cap and the operator and span budgets derived from the resident
    /// size the process may reach, in bytes, by
    /// [`ResourcePolicy`](crate::grobner::ResourcePolicy) (#1730), and the ceiling recorded in
    /// [`memory_ceiling`](Self::memory_ceiling), which arms the resident check. The strategies
    /// are kept.
    pub fn with_memory_ceiling(self, bytes: usize) -> Self {
        crate::grobner::ResourcePolicy::from_memory_ceiling(bytes).fglm_options(self)
    }

    /// These options with a different dependence-stage worker count. See
    /// [`dependence_workers`](Self::dependence_workers).
    pub fn with_dependence_workers(self, dependence_workers: usize) -> Self {
        Self {
            dependence_workers,
            dependence_team: DependenceTeam::Fixed,
            ..self
        }
    }

    /// These options with the dependence stage's team decided by the size rule,
    /// [`DependenceTeam::Sized`], at up to `workers` threads.
    pub fn with_sized_dependence_team(self, workers: usize) -> Self {
        Self {
            dependence_team: DependenceTeam::Sized { workers },
            ..self
        }
    }

    /// Threads these options ask for on the dependence stage of a classical walk over a
    /// quotient of dimension `dimension` over `F`, before the caps [`Self::dependence_workers`] names.
    pub fn dependence_workers_at<F: FiniteField>(&self, dimension: usize) -> usize {
        match self.dependence_team {
            DependenceTeam::Fixed => self.dependence_workers,
            DependenceTeam::Sized { workers } if dimension >= TeamDimension::get::<F>() => workers,
            DependenceTeam::Sized { .. } => 1,
        }
    }

    /// These options with a different Wiedemann worker count. See
    /// [`wiedemann_workers`](Self::wiedemann_workers).
    pub fn with_wiedemann_workers(self, wiedemann_workers: usize) -> Self {
        Self {
            wiedemann_workers,
            ..self
        }
    }

    /// These options with the block Wiedemann route at width `w`, or the scalar route alone at
    /// zero. See [`Self::wiedemann_block_width`].
    pub fn with_wiedemann_block_width(self, w: usize) -> Self {
        Self {
            wiedemann_block_width: w,
            ..self
        }
    }

    /// [`Self::with_memory_ceiling`], with the border batch's closure limits and live-closure
    /// budget derived from the same ceiling too
    /// ([`ResourcePolicy::border_batch`](crate::grobner::ResourcePolicy::border_batch), #1778).
    ///
    /// Opt-in while M42's baseline is taken; `with_memory_ceiling` alone leaves the border batch
    /// as it is.
    pub fn with_border_ceiling(self, bytes: usize) -> Self {
        let policy = crate::grobner::ResourcePolicy::from_memory_ceiling(bytes);
        let options = policy.fglm_options(self);
        Self {
            border_batch: policy.border_batch(options.border_batch),
            ..options
        }
    }

    /// These options with a different dense-operator rule. See
    /// [`dense_operator_rule`](Self::dense_operator_rule).
    pub fn with_dense_operator_rule(self, dense_operator_rule: DenseOperatorRule) -> Self {
        Self {
            dense_operator_rule,
            ..self
        }
    }

    /// These options with different border-batch limits.
    pub fn with_border_batch(self, border_batch: BorderBatch) -> Self {
        Self {
            border_batch,
            ..self
        }
    }
}

/// The size rule's dimension for elements of type `F`, which a test may replace on its own
/// thread so that a small quotient passes the rule.
pub(super) struct TeamDimension;

impl TeamDimension {
    fn shipped<F: FiniteField>() -> usize {
        let narrow = match F::word_representation() {
            Some(WordRepresentation::U32 { .. }) => true,
            Some(WordRepresentation::U64 { .. }) => false,
            None => std::mem::size_of::<F>() < 8,
        };
        if narrow {
            DEPENDENCE_TEAM_NARROW_DIMENSION
        } else {
            DEPENDENCE_TEAM_DIMENSION
        }
    }
}

#[cfg(not(test))]
impl TeamDimension {
    fn get<F: FiniteField>() -> usize {
        Self::shipped::<F>()
    }
}

#[cfg(test)]
thread_local! {
    static TEAM_DIMENSION_OVERRIDE: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
impl TeamDimension {
    fn get<F: FiniteField>() -> usize {
        TEAM_DIMENSION_OVERRIDE
            .with(std::cell::Cell::get)
            .unwrap_or_else(Self::shipped::<F>)
    }

    /// Sets the dimension for every field on this thread until the guard drops.
    pub(super) fn set(dimension: usize) -> TeamDimensionGuard {
        TeamDimensionGuard(TEAM_DIMENSION_OVERRIDE.with(|cell| cell.replace(Some(dimension))))
    }
}

#[cfg(test)]
pub(super) struct TeamDimensionGuard(Option<usize>);

#[cfg(test)]
impl Drop for TeamDimensionGuard {
    fn drop(&mut self) {
        TEAM_DIMENSION_OVERRIDE.with(|cell| cell.set(self.0));
    }
}

impl Default for FglmOptions {
    /// [`FglmOptions::recommended`].
    fn default() -> Self {
        Self::recommended()
    }
}

#[cfg(test)]
mod tests {
    use super::{
        largest_quotient_dimension_within, DependenceTeam, FglmOptions, OperatorConstruction,
        OperatorStorage, DEPENDENCE_TEAM_DIMENSION, RECOMMENDED_MAX_QUOTIENT_DIMENSION,
        RECOMMENDED_MAX_SPAN_ENTRIES,
    };
    use crate::{
        fields::{
            BabyBear, Bn254Fr, KoalaBear, PrimeFieldElement64, Zp18446744073709551263 as Wide, Zp2,
            Zp2147483647,
        },
        grobner::{fglm::BorderBatchSize, FglmMemory},
    };

    /// The default is the recommended configuration, not a third thing to keep in step.
    #[test]
    fn test_the_default_is_the_recommended_configuration() {
        assert_eq!(FglmOptions::default(), FglmOptions::recommended());
    }

    /// The recommended strategies are the ones M18-5's ablation chose, including the batch size.
    #[test]
    fn test_the_recommended_options_name_the_strategies_the_ablation_chose() {
        let recommended = FglmOptions::recommended();
        assert_eq!(
            recommended.operator_construction,
            OperatorConstruction::BatchedBorder
        );
        assert_eq!(recommended.operator_storage, OperatorStorage::Adaptive);
        assert_eq!(recommended.border_batch.size, BorderBatchSize::Fixed(64));
        assert_eq!(recommended.border_batch.workers, 16);
    }

    /// The recommended options share the Wiedemann route's products across sixteen threads (#1779), and the two classical presets, which never take that route, keep one.
    #[test]
    fn test_the_recommended_options_put_the_wiedemann_products_on_a_team_of_sixteen() {
        assert_eq!(FglmOptions::recommended().wiedemann_workers, 16);
        assert_eq!(FglmOptions::unbounded().wiedemann_workers, 1);
        assert_eq!(FglmOptions::baseline().wiedemann_workers, 1);
    }

    /// Every preset keeps the classical walk's dependence stage on the calling thread (the M45 combined read sent P5 back to opt-in), and `with_dependence_workers` asks for a team.
    #[test]
    fn test_every_preset_keeps_the_dependence_stage_on_one_thread() {
        assert_eq!(FglmOptions::recommended().dependence_workers, 1);
        assert_eq!(FglmOptions::default().dependence_workers, 1);
        assert_eq!(FglmOptions::unbounded().dependence_workers, 1);
        assert_eq!(FglmOptions::baseline().dependence_workers, 1);
        let team = FglmOptions::recommended().with_dependence_workers(16);
        assert_eq!(team.dependence_workers, 16);
    }

    /// The recommended options take the size rule at sixteen threads, and a fixed count replaces it.
    #[test]
    fn test_the_recommended_options_size_the_dependence_team_by_rule() {
        for preset in [FglmOptions::recommended(), FglmOptions::default()] {
            assert_eq!(
                preset.dependence_team,
                DependenceTeam::Sized { workers: 16 }
            );
            assert_eq!(preset, preset.with_sized_dependence_team(16));
            assert_eq!(preset.dependence_workers_at::<Wide>(1_023), 1);
            assert_eq!(preset.dependence_workers_at::<Wide>(1_024), 16);
            assert_eq!(preset.dependence_workers_at::<BabyBear>(2_047), 1);
            assert_eq!(preset.dependence_workers_at::<BabyBear>(2_048), 16);
            let fixed = preset.with_dependence_workers(1);
            assert_eq!(fixed.dependence_team, DependenceTeam::Fixed);
            assert_eq!(fixed.dependence_workers_at::<Wide>(1 << 20), 1);
        }
    }

    /// Neither classical preset takes the size rule, and under neither does the dimension or the field change the team asked for.
    #[test]
    fn test_no_classical_preset_sizes_the_dependence_team_by_rule() {
        for preset in [FglmOptions::unbounded(), FglmOptions::baseline()] {
            assert_eq!(preset.dependence_team, DependenceTeam::Fixed);
            for dimension in [1, DEPENDENCE_TEAM_DIMENSION, 1 << 20] {
                assert_eq!(preset.dependence_workers_at::<Wide>(dimension), 1);
                assert_eq!(preset.dependence_workers_at::<BabyBear>(dimension), 1);
                let fixed = preset.with_dependence_workers(16);
                assert_eq!(fixed.dependence_workers_at::<Wide>(dimension), 16);
                assert_eq!(fixed.dependence_workers_at::<BabyBear>(dimension), 16);
            }
        }
    }

    /// The size rule asks for its team from 1,024 on over a 64-bit or wider prime field and from 2,048 on over a prime field of 32 bits or fewer, however its element is stored, for the calling thread below that whatever `dependence_workers` says, and an explicit worker count replaces the rule.
    #[test]
    fn test_the_size_rule_asks_for_a_team_from_its_dimension_on() {
        let sized = FglmOptions::recommended()
            .with_dependence_workers(8)
            .with_sized_dependence_team(16);
        assert_eq!(sized.dependence_team, DependenceTeam::Sized { workers: 16 });
        for (dimension, wide, narrow) in [
            (512, 1, 1),
            (729, 1, 1),
            (1_023, 1, 1),
            (1_024, 16, 1),
            (1_820, 16, 1),
            (2_047, 16, 1),
            (2_048, 16, 16),
            (4_096, 16, 16),
        ] {
            assert_eq!(sized.dependence_workers_at::<Wide>(dimension), wide);
            assert_eq!(
                sized.dependence_workers_at::<PrimeFieldElement64<18446744069414584321>>(dimension),
                wide
            );
            assert_eq!(sized.dependence_workers_at::<Bn254Fr>(dimension), wide);
            assert_eq!(sized.dependence_workers_at::<BabyBear>(dimension), narrow);
            assert_eq!(sized.dependence_workers_at::<KoalaBear>(dimension), narrow);
            // 2^31 - 1 in a `u64`: the modulus decides, not the eight bytes.
            assert_eq!(
                sized.dependence_workers_at::<Zp2147483647>(dimension),
                narrow
            );
            assert_eq!(sized.dependence_workers_at::<Zp2>(dimension), narrow);
        }

        let explicit = sized.with_dependence_workers(4);
        assert_eq!(explicit.dependence_team, DependenceTeam::Fixed);
        assert_eq!(explicit.dependence_workers_at::<KoalaBear>(729), 4);
    }

    /// The baseline still names M17's strategies, so a figure quoted against it keeps its meaning.
    #[test]
    fn test_the_baseline_names_the_m17_strategies() {
        let baseline = FglmOptions::baseline();
        assert_eq!(
            baseline.operator_construction,
            OperatorConstruction::PerColumn
        );
        assert_eq!(baseline.operator_storage, OperatorStorage::Sparse);
        assert!(!baseline.measure_stages);
        assert_eq!(baseline.max_quotient_dimension, 4_096);
        assert_eq!(baseline.max_operator_entries, 20_000_000);
        assert_eq!(baseline.max_span_entries, 20_000_000);
        assert_eq!(baseline.max_operator_bytes, 320_000_000);
        assert_ne!(baseline, FglmOptions::recommended());
    }

    /// Every limit the recommended configuration sets is also the limit the baseline sets.
    ///
    /// The ablation varied the strategies and nothing else, so the two configurations must differ
    /// in the strategies and nothing else — otherwise a speedup measured against the baseline
    /// could be a budget that fired rather than a strategy that worked.
    #[test]
    fn test_the_baseline_and_the_recommended_options_differ_only_in_their_strategies() {
        let baseline = FglmOptions::baseline();
        let recommended = FglmOptions::recommended();

        assert_eq!(
            baseline.max_quotient_dimension,
            recommended.max_quotient_dimension
        );
        assert_eq!(
            baseline.max_operator_entries,
            recommended.max_operator_entries
        );
        assert_eq!(baseline.max_span_entries, recommended.max_span_entries);
        assert_eq!(baseline.max_operator_bytes, recommended.max_operator_bytes);
        assert_eq!(baseline.border_batch, recommended.border_batch);
        assert_eq!(baseline.measure_stages, recommended.measure_stages);
    }

    /// FGLM carries the same budget pairs as F4, at the same two numbers.
    ///
    /// Half of the check #322's scope note asks for: the configuration that could have the same
    /// trap. The other half — that these do **not** interact, because each is checked against its
    /// own requirement in its own unit with no `min` between them — is
    /// `conversion::tests::test_lifting_one_span_budget_leaves_the_other_binding_in_its_own_unit`.
    #[test]
    fn test_the_span_and_operator_budgets_carry_f4s_two_numbers() {
        let options = FglmOptions::baseline();
        assert_eq!(options.max_span_entries, 20_000_000);
        assert_eq!(options.max_span_bytes, 320_000_000);
        assert_eq!(options.max_operator_entries, 20_000_000);
        assert_eq!(options.max_operator_bytes, 320_000_000);
    }

    // === #348: the cap's derivation, and the corpus it is no longer a claim about ===

    /// `largest_quotient_dimension_within` really is the inverse of the dense-block cell count.
    #[test]
    fn test_the_largest_admissible_dimension_is_the_cell_counts_inverse() {
        type F = Zp2147483647;
        for cells in [0, 1, 2, 6, 7, 100, 20_000, RECOMMENDED_MAX_SPAN_ENTRIES] {
            let dimension = largest_quotient_dimension_within(cells);
            let total = |d: usize| {
                FglmMemory::dense_blocks_for::<F>(d)
                    .map(|(span, accepted, _bytes)| span + accepted)
                    .expect("representable at these sizes")
            };
            assert!(
                total(dimension) <= cells,
                "{dimension} does not fit {cells} cells"
            );
            assert!(
                total(dimension + 1) > cells,
                "{} also fits {cells} cells, so {dimension} is not the largest",
                dimension + 1
            );
        }
    }

    /// A budget near `usize::MAX` is answered without a wrapped product.
    ///
    /// The cap is enforced with checked arithmetic for exactly this reason, and the inverse has to
    /// hold to the same standard: a dimension derived from a wrapped `D^2` would be no cap at all.
    #[test]
    fn test_an_enormous_cell_budget_does_not_wrap() {
        let dimension = largest_quotient_dimension_within(usize::MAX);
        assert!(dimension > 0);
        assert!(
            dimension.checked_mul(dimension).is_some(),
            "{dimension} squared overflows, so it was not actually admissible"
        );
    }

    /// The recommended cap is derived from the span budget beside it, not from the corpus.
    ///
    /// **This is the test that keeps the number from going stale.** The old justification was a
    /// corpus figure and nothing checked it, so #261's expansion falsified it silently. Change
    /// `RECOMMENDED_MAX_SPAN_ENTRIES` and this fails until the cap is re-derived.
    #[test]
    fn test_the_dimension_cap_is_derived_from_the_span_budget() {
        let admissible = largest_quotient_dimension_within(RECOMMENDED_MAX_SPAN_ENTRIES);
        assert_eq!(admissible, 3_162, "the span budget's own dimension limit");

        assert!(
            RECOMMENDED_MAX_QUOTIENT_DIMENSION.is_power_of_two(),
            "the cap is the next power of two above {admissible}"
        );
        assert!(
            RECOMMENDED_MAX_QUOTIENT_DIMENSION >= admissible,
            "a cap below {admissible} would make the dimension limit bind before the memory one"
        );
        assert!(
            RECOMMENDED_MAX_QUOTIENT_DIMENSION / 2 < admissible,
            "{RECOMMENDED_MAX_QUOTIENT_DIMENSION} is not the *next* power of two above {admissible}"
        );
        assert_eq!(
            FglmOptions::recommended().max_quotient_dimension,
            RECOMMENDED_MAX_QUOTIENT_DIMENSION
        );
    }

    /// The span budget binds before the dimension cap does, which is what "not the memory limit"
    /// means.
    ///
    /// Stated as a property of the two numbers rather than as a comment, because the previous
    /// justification's failure was precisely a comment nothing checked.
    #[test]
    fn test_the_span_budget_binds_before_the_dimension_cap() {
        type F = Zp2147483647;
        let options = FglmOptions::recommended();
        for dimension in [3_163, 3_500, 4_096] {
            let (span, accepted, bytes) =
                FglmMemory::dense_blocks_for::<F>(dimension).expect("representable");
            assert!(
                dimension <= options.max_quotient_dimension,
                "{dimension} is past the dimension cap, so it proves nothing"
            );
            assert!(
                span + accepted > options.max_span_entries || bytes > options.max_span_bytes,
                "{dimension} is admitted by every budget, so the dimension cap is the binding one"
            );
        }
    }
}
