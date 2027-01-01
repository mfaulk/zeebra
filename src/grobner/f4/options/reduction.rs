//! `F4Reduction`: how a batch is reduced, and by which engine.

use crate::{
    grobner::f4::symbolic::CacheMode, linalg::echelon::Backend, FiniteField, MonomialOrder,
    MultivariatePolynomial,
};

/// How the rows of a Macaulay matrix are eliminated.
///
/// Symbolic preprocessing produces two kinds of row: the halves of the selected critical pairs,
/// and the reducer multiples added so that the matrix can perform the reductions polynomial
/// division would. The second kind is 27% to 96% of the rows in the instances measured in the
/// preceding milestone, and the two kinds play different roles — one is the work, the other is the
/// machinery that reduces it.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ReductionStrategy {
    /// One echelon pass over every row in the order preprocessing produced them.
    ///
    /// The measured baseline. Reducer rows are reduced against pair rows and against one another
    /// as readily as the other way round, because the elimination knows nothing about which is
    /// which.
    #[default]
    Unstructured,

    /// Reducer rows are established as pivots first, and the pair rows are reduced against them.
    ///
    /// Reducer multiples have distinct leading monomials by construction, so putting them first
    /// and in column order makes them a pivot set that needs no discovering and no reducing
    /// against itself. This performs **more** row operations than the unstructured path, not
    /// fewer, and far less fill-in: on katsura-7 grevlex it takes peak live entries from 1 390 812
    /// to 63 087. See `f4/structured.rs` and `docs/MILESTONE-F4-OPTIMIZATION.md` §7.1.
    ///
    /// Row echelon form depends on the order the rows are taken in, so the two paths produce
    /// different candidate *polynomials*. They cannot produce different leading monomials — pivot
    /// columns are fixed by the columns' ranks — so the reduced basis is identical, which is
    /// asserted. What is **not** comparable across the two paths is the trajectory: different
    /// candidates make different later batches, so `batches` and `pairs_reduced` differ.
    Structured,
}

/// Whether a batch over `GF(2)` is eliminated as packed bits rather than sparse entries (#777).
///
/// The packed path ([`crate::linalg::gf2`]) applies only where its answer is provably the generic
/// path's: [`ReductionStrategy::Structured`] with [`F4Reduction::reduce_batch_rows`], a field of
/// characteristic two, and a matrix whose every coefficient is one. Under that contract the
/// candidates are fully reduced rows of the batch's row space, which are unique, so **the basis is
/// identical** whichever path ran — asserted on every measured instance. Anywhere else a batch
/// takes the generic path whatever this says.
///
/// A packed batch sweeps its pair rows against the reducer block on the residual columns only,
/// the columns no reducer leads (#1092; `docs/research/gf2-residual-packing.md`).
/// [`FullWidth`](Self::FullWidth) and [`AutoFullWidth`](Self::AutoFullWidth) keep the earlier
/// full-width sweep reachable for measurement.
///
/// It also declines, rather than refuses, a batch whose packed working set would not fit in
/// [`F4Limits::max_live_bytes`] beside the sparse matrix: the generic path then runs under its own
/// budget, so selecting packing never refuses a computation the generic path admits.
///
/// [`F4Limits::max_live_bytes`]: crate::grobner::F4Limits::max_live_bytes
/// [`F4Reduction::reduce_batch_rows`]: crate::grobner::F4Reduction::reduce_batch_rows
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Gf2Elimination {
    /// Always the generic sparse elimination.
    Generic,

    /// Packed when the matrix is dense enough to pay for walking every column; generic otherwise.
    ///
    /// The rule is [`Gf2Elimination::prefers_packed`]; its thresholds are measured in
    /// `docs/research/characteristic-two-linear-algebra.md` §7.
    #[default]
    Auto,

    /// Packed whenever the contract allows, regardless of density. For measurement.
    Packed,

    /// For measurement: as [`Packed`](Self::Packed), but with the full-width reducer sweep that
    /// the residual-width kernel replaced (#1092). Same eligibility, budgets and basis.
    FullWidth,

    /// For measurement: [`Auto`](Self::Auto)'s choice of batches, each packed one swept at the
    /// full width. The default dispatch before #1092.
    AutoFullWidth,
}

impl Gf2Elimination {
    /// The least density, in entries per million cells, at which [`Gf2Elimination::Auto`] packs.
    ///
    /// Measured: sparse-MQ-12's largest batches (1.6%) lose at 0.78x-0.98x and cyclic-9's
    /// 1.9% batch wins at 2.2x, as does overdetermined-MQ-16's 6958x3146 batch at 1.9% (7.9x).
    /// The margin between the two sides is narrow, and the research doc says so.
    pub const MIN_DENSITY_PPM: u64 = 18_000;

    /// The fewest columns at which [`Gf2Elimination::Auto`] packs.
    ///
    /// Every measured batch under two words that the packed route lost (0.34x-0.59x) was 66-105
    /// columns wide and cost the generic route under 25 microseconds; there is nothing to win
    /// there.
    pub const MIN_COLUMNS: usize = 128;

    /// The fewest pair rows at which [`Gf2Elimination::Auto`] packs.
    ///
    /// The reducer block is never packed, so a batch of two pair rows against hundreds of reducers
    /// is pure conversion; cyclic-8/9's late batches are exactly that shape and lose 0.85x.
    pub const MIN_PAIR_ROWS: usize = 16;

    /// The fewest entries at which [`Gf2Elimination::Auto`] packs a matrix below
    /// [`MIN_DENSITY_PPM`](Self::MIN_DENSITY_PPM).
    ///
    /// Large batches win at any measured density, because generic fill grows with size and packed
    /// work does not (#794): mq-16's 12840x9622 batch is 1.5% dense and 13.8x faster packed. 4000
    /// keeps sparse-MQ-12's 2239-entry, 0.78x batch generic.
    pub const LARGE_ENTRIES: usize = 4_000;

    /// The least density, in entries per million cells, at which a batch of
    /// [`LARGE_ENTRIES`](Self::LARGE_ENTRIES) or more packs.
    ///
    /// The sparsest large batch measured, mq-16 at 0.75%, won 2.6x. Nothing sparser is measured,
    /// and a packed row operation walks every word however empty, so the rule stops there.
    pub const LARGE_MIN_DENSITY_PPM: u64 = 7_000;

    /// Whether [`Gf2Elimination::Auto`] packs a matrix of this shape and entry count.
    ///
    /// A packed row operation costs one word per 64 columns whatever the row holds, and a sparse
    /// one costs a merge over the nonzeros, so on small batches density is the axis the two cross
    /// on. On large ones the sparse rows fill in as elimination proceeds, which the input density
    /// does not show, so size admits a batch down to a lower density floor (#794).
    pub fn prefers_packed(rows: usize, pair_rows: usize, columns: usize, nonzeros: usize) -> bool {
        let cells = (rows as u128) * (columns as u128);
        let dense_at = |ppm: u64| (nonzeros as u128) * 1_000_000 >= cells * u128::from(ppm);
        columns >= Self::MIN_COLUMNS
            && pair_rows >= Self::MIN_PAIR_ROWS
            && (dense_at(Self::MIN_DENSITY_PPM)
                || (nonzeros >= Self::LARGE_ENTRIES && dense_at(Self::LARGE_MIN_DENSITY_PPM)))
    }

    /// Whether this setting packs a matrix of this shape, before the field and coefficients are
    /// checked.
    pub fn selects_packed(
        self,
        rows: usize,
        pair_rows: usize,
        columns: usize,
        nonzeros: usize,
    ) -> bool {
        match self {
            Self::Generic => false,
            Self::Packed | Self::FullWidth => true,
            Self::Auto | Self::AutoFullWidth => {
                Self::prefers_packed(rows, pair_rows, columns, nonzeros)
            }
        }
    }
}

/// How final interreduction reduces each basis element against the others.
///
/// Both routes return the **same object**: a reduced Gröbner basis is determined by its leading
/// monomials, so the choice is purely a cost one, and
/// `interreduce::tests::test_the_matrix_route_reproduces_the_division_route` asserts exact equality
/// over three orders and two fields.
///
/// # Why a route is worth conditioning on the order
///
/// `docs/research/groebner-jl-gap.md` §3 measured the division route at **13 871x** Groebner.jl's
/// on `mq-random-10`, against 11.6x–97.1x for every other stage, and §4 attributes the outlier to
/// the stage computing the right thing the wrong way. The matrix route is the same computation
/// Groebner.jl's `f4_autoreduce!` performs — and #507 measured it across the whole corpus ladder,
/// where it splits cleanly on the order (`docs/research/interreduction-cost.md` §3e):
///
/// | order | over the rungs above the noise floor | worst rung |
/// |---|---|---|
/// | grevlex | **1.01x–3.78x faster** | katsura-6, a wash at 1.01x |
/// | grlex | **1.15x–1.71x faster** | katsura-5 at 1.15x |
/// | lex | **1.59x–6.25x slower** | katsura-6 at 6.25x |
///
/// "Above the noise floor" is the thirteen rungs taking 0.5 ms or more. The four that run in
/// 25–170 µs are excluded because their ratios cross 1.00x between runs of identical work — see
/// §3e.2, which quotes the case.
///
/// The mechanism is shape position, and the matrix shape shows it: katsura-6 under lex builds a
/// **7 983 × 8 015** matrix for a **six-element** basis, where grevlex builds 217 × 249 for
/// twenty-two, and that shape is exact and reproduces to the digit across trees. A lex basis in
/// shape position — linear elements over one univariate of high degree
/// — is the **best** case for iterated division, because the ascending-order sort leaves every
/// substituted tail already in normal form, and the **worst** case for a matrix, which must carry
/// columns spanning the univariate's whole degree range.
///
/// So the criterion is the order, which is free to read. Shape position is the *explanation* and
/// would be the finer criterion; `fglm::shape` ships a tested detector that is deliberately
/// unwired, and choosing a route from the instance as well as the order is **#273**'s.
///
/// # Why [`InterreductionRoute::ByOrder`] is the default, and only together with
/// [`F4Reduction::reduce_batch_rows`]
///
/// #507 measured the route ahead on every graded rung and declined to move the default, because
/// peak RSS said the matrix route's memory did not scale with its speedup — `katsura-11` went
/// 534.6 MB to **13 148.3 MB** with every budget satisfied, since the refusal tested the matrix as
/// built and the cost is the elimination's fill-in over #477's closure.
///
/// **Two things then landed.** #536 made that working set a budgeted quantity, so the pass is
/// refused rather than taken. And #477's [`F4Reduction::reduce_batch_rows`] removed the closure
/// itself: a candidate leaves a batch already in normal form, so there is almost nothing for the
/// autoreduce matrix to close over.
///
/// #575 measured the 2x2 over both flags as a five-engine board cohort, three reps an arm, peak RSS
/// beside every time (`docs/research/interreduction-cost.md` §3f):
///
/// | arm | `mq-random-10` | RSS | `katsura-11` | RSS |
/// |---|---:|---:|---:|---:|
/// | division + echelon, the old default | 27 536 ms | 162 MB | 241 043 ms | 539 MB |
/// | division + reduced | 5 954 ms | 418 MB | 55 299 ms | 665 MB |
/// | matrix + echelon | 7 437 ms | 603 MB | 233 294 ms *(fell back)* | 1 087 MB |
/// | **ByOrder + reduced** | **4 696 ms** | **419 MB** | **29 769 ms** | **667 MB** |
///
/// Three things that table settles:
///
/// * **The memory objection is gone.** `matrix + reduced` costs *less* than `matrix + echelon`
///   — 419 MB against 603 MB on `mq-random-10`, 667 MB against 1 087 MB on `katsura-11` — because
///   the closure it is not building was the cost. Against the old default it is 2.58x and 1.24x.
/// * **Neither flag is worth much alone at the top.** On `katsura-11` the matrix route by itself
///   now **falls back**, exactly as #536 intends, and buys nothing (233 294 ms against 241 043 ms).
///   It is `reduce_batch_rows` that makes the pass small enough to run, and the route that then
///   makes it fast: **8.10x** together against 1.03x for the route alone.
/// * **Both arms beat Singular**, which M27 set as the target: **1.57x ahead** on `mq-random-10`
///   and **1.80x ahead** on `katsura-11`, where the old default was 3.74x and 4.50x behind.
///
/// And the order criterion is unchanged by the pair. Re-run over the ladder with
/// `reduce_batch_rows` on both arms, the matrix route still wins every graded rung (1.13x–1.93x)
/// and still loses lex — milder than before, because the matrix is smaller, but a regression
/// (katsura-6 lex 2.04x slower). So [`InterreductionRoute::ByOrder`] routes lex to division, and
/// [`InterreductionRoute::Matrix`] stays selectable for measuring that.
///
/// # When the matrix route falls back
///
/// The matrix is subject to the same row, column and entry budgets as any batch's — a stage exempt
/// from them would be a way to exceed the computation's budgets by waiting until the end. If any
/// budget would be crossed, the division route runs instead, and the fallback is recorded in
/// [`F4Statistics::interreduction_matrix`] rather than being silent.
///
/// **The entry budget covers the elimination and not only the construction**, which is #536:
/// back-substitution clears every pivot column out of every row holding one, and on `katsura-11`
/// under grevlex that takes 9.18x the entries the matrix was built with and 5.19x the allowance
/// that admitted the construction. Until the budget looked at that number, the route could take a
/// 533.0 MB computation to 13 144.3 MB with every limit satisfied. So a rung whose interreduction
/// working set exceeds [`live_entry_allowance`](crate::grobner::F4Options::live_entry_allowance)
/// now **falls back by default**, and running it by matrix is a matter of raising the allowance
/// deliberately — see [`with_live_budget`](crate::grobner::F4Options::with_live_budget).
///
/// Note what that does to the ladder table above: it was taken **before** #536, so every rung in it
/// ran the route to completion. Which of them still do is #575's first question.
///
/// [`F4Reduction::reduce_batch_rows`]: crate::grobner::F4Reduction::reduce_batch_rows
/// [`F4Statistics::interreduction_matrix`]: crate::grobner::F4Statistics::interreduction_matrix
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum InterreductionRoute {
    /// One division per basis element, whatever the order.
    ///
    /// The configuration every figure before #575 was taken in, and still
    /// [`F4Options::baseline`]'s. Kept nameable separately from [`F4Options::default`] so that an
    /// ablation against it stays possible now that the default has moved — which is the same
    /// reason `baseline` exists at all. It is also the fallback when a budget refuses the matrix,
    /// and the oracle the matrix route is tested against.
    ///
    /// `#[default]` stays here rather than on [`InterreductionRoute::ByOrder`] so that
    /// `InterreductionRoute::default()` is the conservative route: the shipping default lives in
    /// [`F4Options::recommended`], where every other strategy decision does, and not in this
    /// enum's `Default`.
    ///
    /// [`F4Options::baseline`]: crate::grobner::F4Options::baseline
    /// [`F4Options::default`]: crate::grobner::F4Options::default
    /// [`F4Options::recommended`]: crate::grobner::F4Options::recommended
    #[default]
    Division,

    /// One Macaulay matrix under a graded order, division under lex or block orders.
    ///
    /// Block-order matrix costs are unmeasured, so they retain the conservative division route.
    ///
    /// **The default since #575**, together with [`F4Reduction::reduce_batch_rows`] — measured
    /// ahead on every graded rung and behind on every lex one, which is what the order criterion
    /// exists for. See the two tables above for why it moved and why the pair had to move together.
    ///
    /// [`F4Reduction::reduce_batch_rows`]: crate::grobner::F4Reduction::reduce_batch_rows
    ByOrder,

    /// One Macaulay matrix, whatever the order.
    ///
    /// Needed to measure the lex regression [`InterreductionRoute::ByOrder`] exists to avoid: a
    /// route no option can ask for is a route no A/B can reach.
    Matrix,
}

impl InterreductionRoute {
    /// Whether this route builds a matrix under `order`.
    ///
    /// The one place the order criterion is written down, so the dispatch and anything reporting
    /// which route will run cannot disagree about it.
    pub fn builds_a_matrix(self, order: MonomialOrder) -> bool {
        match self {
            Self::Division => false,
            Self::Matrix => true,
            Self::ByOrder => !matches!(
                order,
                MonomialOrder::Lexicographic | MonomialOrder::Block(_)
            ),
        }
    }
}

/// How symbolic preprocessing chooses which basis element reduces a monomial.
///
/// Any choice gives a correct closure, so this is purely a cost decision — but it is not a local
/// one: a different divisor gives a different multiplier, hence a different row, hence different
/// columns and a different matrix.
///
/// Two axes are offered. [`ReducerSelection::LargestLeadingMonomial`] ranks by **multiplier size**,
/// which every [`PairSchedule`] does too; [`ReducerSelection::FewestTerms`] ranks by **term
/// count**, which is orthogonal to it — the monomial being covered is the row's leading monomial
/// under either, so what the two choices trade is the row's tail against the row's length.
///
/// [`PairSchedule`]: crate::grobner::PairSchedule
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ReducerSelection {
    /// The first basis element, in index order, whose leading monomial divides. The baseline.
    #[default]
    FirstApplicable,

    /// The element whose leading monomial is largest, giving the smallest multiplier.
    ///
    /// **Measured and rejected as a default.** The intuition is that a smaller multiplier gives a
    /// smaller multiple and so a smaller closure; the measurement says the opposite, because the
    /// reducer row leads with the monomial `u` being covered either way, so what the choice
    /// changes is the row's *tail*. A large divisor's tail sits just below `u` and is still
    /// reducible, so each such row spawns more rows. On katsura-7 grevlex this takes the largest
    /// matrix from 6810x6862 to 16750x16812 and the computation from 887 ms to 3045 ms. Only the
    /// lex instances of cyclic gain. Selectable for ablation; see
    /// `docs/MILESTONE-F4-OPTIMIZATION.md` §7.2.
    LargestLeadingMonomial,

    /// The divisor with the fewest terms, which is the sparsest row the closure can be given.
    ///
    /// Singular's measured winner. It keeps its reduction set sorted so the first divisor found is
    /// the preferred one, and `initBuchMoraPos` records that `posInT_EcartpLength` beat the
    /// alternatives in a bake-off; that comparator orders by ecart and then by `pLength`, the term
    /// count, and in a global order the ecart is zero. In F4's symbolic preprocessing the reducer
    /// chosen *is* the row added, so the sparsest reducer is directly the sparsest row. See
    /// `docs/research/singular-engine-notes.md` §4.
    ///
    /// Equal term counts are broken by the smaller basis index, because "fewest" alone is not a
    /// total order on the basis and preprocessing has to be deterministic.
    FewestTerms,

    /// The divisor with the *most* terms. The control for [`ReducerSelection::FewestTerms`], and
    /// not optional.
    ///
    /// If sparse reducer rows narrow the matrix, dense ones should widen it. A policy that beats
    /// the baseline in both directions is measuring run-to-run variation, and without the opposite
    /// direction there is no way to tell — which is the argument
    /// `docs/research/pair-scheduling.md` §4 rests on for the schedules.
    MostTerms,
}

impl ReducerSelection {
    /// Every policy, for an ablation that should not have to be edited when one is added.
    pub const ALL: [Self; 4] = [
        Self::FirstApplicable,
        Self::LargestLeadingMonomial,
        Self::FewestTerms,
        Self::MostTerms,
    ];

    /// A short name, for a table column.
    pub fn name(&self) -> &'static str {
        match self {
            Self::FirstApplicable => "first",
            Self::LargestLeadingMonomial => "largest",
            Self::FewestTerms => "fewest-terms",
            Self::MostTerms => "most-terms",
        }
    }
}

/// The algorithm [`f4_with_options`] and
/// [`f4_reported`], and the solvers built on them, use for a graded
/// order (`GradedReverseLexicographic`, `GradedLexicographic`).
///
/// Lex, `Weighted` and `Block` orders ignore this field and always run conventional F4, as do
/// [`f4_observed`] and
/// [`f4_observed_reported`], whose observer sees
/// conventional F4's batches. Every choice returns the same reduced basis.
///
/// ```
/// use zeebra::{
///     fields::Zp32003,
///     grobner::{benchmark_systems::katsura, f4_with_options, F4Options, F4Reduction, GradedEngine},
///     MonomialOrder,
/// };
///
/// let system = katsura::<7, Zp32003>();
/// let order = MonomialOrder::GradedReverseLexicographic;
/// // The default dispatches, and reports its decision, its features and its cost.
/// let (basis, statistics) = f4_with_options(&system, order, &F4Options::default()).unwrap();
/// assert!(statistics.graded_route.is_some());
/// // Conventional F4 under every order: the same basis, and no dispatch.
/// let conventional = F4Options::default().configured(|options| {
///     options.reduction = F4Reduction { graded_engine: GradedEngine::Conventional, ..F4Reduction::default() };
/// });
/// assert_eq!(conventional, F4Options::conventional());
/// let (same, statistics) = f4_with_options(&system, order, &conventional).unwrap();
/// assert_eq!(basis, same);
/// assert!(statistics.graded_route.is_none());
/// ```
///
/// [`f4_observed`]: crate::grobner::f4_observed
/// [`f4_observed_reported`]: crate::grobner::f4_observed_reported
/// [`f4_reported`]: crate::grobner::f4_reported
/// [`f4_with_options`]: crate::grobner::f4_with_options
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum GradedEngine {
    /// Conventional F4 under every order. [`F4Options::conventional`] selects it; it was the
    /// default through 0.5.
    ///
    /// [`F4Options::conventional`]: crate::grobner::F4Options::conventional
    Conventional,

    /// [`f4_signature`]'s pre-solve dispatch: the signature engine
    /// where its thresholds expect it to win, conventional F4 elsewhere and as the fallback from a
    /// signature-engine size limit. Wall, basis-size and certification budgets keep their meaning;
    /// the signature engine reads the matrix limits scaled by its own default over F4's (10× at the
    /// presets, #1186), since its matrices are not conventional F4's. The team never exceeds the
    /// caller's worker caps. The live budget is charged the same at every
    /// worker count (#1271). A call with `max_batches` or `max_pairs_per_batch` set
    /// stays on conventional F4, whose batches those count, and so does one with a Hilbert-driven
    /// pair mode ([`F4Pairs::hilbert`](crate::grobner::F4Pairs::hilbert)).
    /// [`F4Statistics::graded_route`] records the decision; its `dispatch` clock is read only
    /// under [`F4Diagnostics::measure_stages`](crate::grobner::F4Diagnostics::measure_stages).
    /// On the signature route the statistics carry only batches, matrix extents, elements added,
    /// `signature_band_rows` and `max_live_nonzeros` (the peak charge against the live budget, in
    /// entries), and the rest stay zero: the stage clocks and counters describe conventional F4.
    ///
    /// Under `GradedLexicographic` the dispatch always takes conventional F4 (`Order`, #986): on
    /// non-trivial systems the signature engine there exhausted memory past every budget but wall
    /// time, or ran far slower than conventional F4 (#961). The engine itself refuses graded-lex
    /// unless its research options opt in (#1049).
    ///
    /// The default since #1354 (`docs/research/adaptive-equality-corpus.md`,
    /// `docs/research/default-engine-inventory.md`).
    ///
    /// [`F4Statistics::graded_route`]: crate::grobner::F4Statistics::graded_route
    /// [`f4_signature`]: crate::grobner::f4_signature
    #[default]
    Adaptive,
}

/// The order a structured batch's elimination does its passes in (#816).
///
/// Both orders produce the same candidate rows, coefficient for coefficient, when batch rows are
/// reduced: those are the reduced row echelon form of one row space restricted to the columns no
/// reducer leads, which is unique. They differ in how much work reaching it takes.
///
/// Applies under [`ReductionStrategy::Structured`] only, and only to the generic route: a
/// characteristic-two batch the packed route takes is unaffected (see [`Gf2Elimination`]).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum BatchOrder {
    /// Head-reduce each pair row against reducer and discovered pivots in one forward pass, then
    /// clear pivot columns from the candidates. A pair row that becomes a pivot keeps its entries
    /// in reducer columns right of its lead, and every later row it reduces inherits them.
    #[default]
    Forward,

    /// Sweep every pair row against the whole reducer block first, giving
    /// `D' = D - C A^-1 B` on the columns no reducer leads, then eliminate `D'` alone.
    ///
    /// Pair rows never meet each other until every reducer column is gone, so pair-against-pair
    /// work is confined to the columns of `D'` and the backward pass never touches a reducer
    /// column. Both passes take workers under [`ParallelForward`], behind the forward order's
    /// gate. Opt-in: 1.23-1.28x the 16-worker forward order on `katsura-11` but 0.94-0.98x on
    /// `cyclic-7` (`docs/research/residual-split.md` §8).
    ///
    /// [`ParallelForward`]: crate::grobner::ParallelForward
    FaugereLachartre,
}

impl BatchOrder {
    /// Every order, for tests and measurements that sweep them.
    pub const ALL: [Self; 2] = [Self::Forward, Self::FaugereLachartre];
}

/// How a batch is reduced, and by which engine.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct F4Reduction {
    /// Which representation elimination uses. See [`Backend`].
    pub elimination: Backend,

    /// How the Macaulay matrix's rows are eliminated. See [`ReductionStrategy`].
    pub strategy: ReductionStrategy,

    /// How symbolic preprocessing picks a reducer. See [`ReducerSelection`].
    pub reducer_selection: ReducerSelection,

    /// Whether reducer multiples are tracked between batches. See [`CacheMode`].
    ///
    /// **Nothing is served from this**, and that is the measured conclusion: the repetition rate
    /// is high — 43% to 95% of multiples had been built in an earlier batch — and serving them is
    /// still slower than rebuilding them, because rebuilding is one integer addition per variable
    /// per term. [`CacheMode::Count`] measures the rate without changing what is computed.
    pub reducer_cache: CacheMode,

    /// Fully reduce every extracted candidate against batch pivots, rather than emit echelon tails.
    ///
    /// Enabled by default with `InterreductionRoute::ByOrder`. Candidate leading columns do not
    /// change, but reducing their tails avoids transferring batch reduction debt into the final
    /// interreduction. Unused inherited rows can retain echelon tails: this is a private F4 output
    /// contract, and public matrix RREF still reduces every row.
    ///
    /// Candidate-only substitution reserves whole-pass possible output growth plus a temporary
    /// row before mutation, with a separate 64-MiB dense/index/selection workspace ceiling.
    /// If either bound cannot be met, the original full-RREF pass preserves existing budget
    /// admission and error behavior. Statistics separate mathematical entries, reservations,
    /// sparse capacities, workspace and fallback batches. Forward elimination before it may be
    /// parallel; see [`F4Parallel::forward`].
    /// Still off in [`F4Options::baseline`] for historical ablations.
    ///
    /// [`F4Options::baseline`]: crate::grobner::F4Options::baseline
    /// [`F4Parallel::forward`]: crate::grobner::F4Parallel::forward
    pub reduce_batch_rows: bool,

    /// How final interreduction is performed. See [`InterreductionRoute`].
    pub interreduction: InterreductionRoute,

    /// Whether a characteristic-two batch may be eliminated bit-packed. See [`Gf2Elimination`].
    ///
    /// [`Gf2Elimination::Auto`] at [`recommended`](Self::recommended);
    /// [`Gf2Elimination::Generic`] at [`baseline`](Self::baseline), which is held fixed.
    pub gf2_elimination: Gf2Elimination,

    /// The order a structured batch's elimination runs its passes in. See [`BatchOrder`].
    ///
    /// [`BatchOrder::Forward`] at both [`baseline`](Self::baseline) and
    /// [`recommended`](Self::recommended).
    pub batch_order: BatchOrder,

    /// #1423: under [`BatchOrder::Forward`], move the first pair row at each lead no reducer holds
    /// ahead of the other pair rows, so it becomes a pivot unreduced before a row reduced earlier
    /// can take its lead.
    ///
    /// In arrival order the forward pass already takes such a row as a pivot without a subtraction,
    /// but only when it arrives first; a pivot made by head-reducing an earlier row often holds the
    /// lead by then, and the row is reduced against that longer pivot instead. The candidates are
    /// the same either way, being the reduced echelon form of one row space on the candidate
    /// columns, so only the work changes: 0.61x the elimination products on MQ10 and 0.77x on
    /// Katsura-12 (`docs/research/exact-pass-promotion.md`). A research option, off at every
    /// preset; no effect under [`ReductionStrategy::Unstructured`] or
    /// [`BatchOrder::FaugereLachartre`].
    pub promote_first: bool,

    /// #2459: set [`promote_first`](Self::promote_first) on input
    /// [`admits_quadratic`](Self::admits_quadratic) admits, and on no other. Katsura and dense MQ,
    /// where the pinned read had the promotion at 0.77 to 0.87 of the call, are quadratic; the row
    /// that blocked the unconditioned switch, Poseidon2 R_P = 3, has degree seven
    /// (`docs/research/m46-r-rules.md`). The basis is the same either way. On at
    /// [`recommended`](Self::recommended) and [`conventional`](Self::conventional) since M46's
    /// pinned read, off at [`baseline`](Self::baseline).
    pub promote_first_on_quadratic: bool,

    /// Which algorithm computes a basis under a graded order. See [`GradedEngine`].
    ///
    /// [`GradedEngine::Adaptive`] at [`recommended`](Self::recommended), [`GradedEngine::Conventional`]
    /// at [`baseline`](Self::baseline) and [`conventional`](Self::conventional).
    pub graded_engine: GradedEngine,

    /// #1818: under [`Backend::Adaptive`], a serial forward pass skips the working row's nonzero
    /// count on a pivot application that a bound shows cannot move the live-entry peak, and
    /// recounts the row when the bound stops showing it. Rows, every elimination statistic and
    /// the budget's error are the same either way; only the time differs (1.06 to 1.19x on the
    /// forward pass on a laptop, unpinned; `docs/research/1818-accumulator-bookkeeping.md`).
    ///
    /// On at [`recommended`](Self::recommended) and [`conventional`](Self::conventional) since
    /// M46's pinned read (`docs/research/m46-r-rules.md`), off at [`baseline`](Self::baseline).
    /// No effect on worker passes, lanes, the other backends, or under the `research-work`
    /// feature.
    pub uncounted_forward: bool,

    /// #1937: above 32 variables, symbolic preprocessing's first-applicable reducer search tests
    /// each leading monomial's support mask, folded onto 128 bits, before its exponents. The
    /// divisor chosen is the same, so the basis and every count but the time are unchanged.
    /// On at [`recommended`](Self::recommended), off at [`baseline`](Self::baseline); no effect at
    /// 32 variables or fewer or under another [`ReducerSelection`].
    pub reducer_support_mask: bool,

    /// #2155: under [`ParallelForward`], a batch whose team's dense workspace would cross the
    /// 64 MiB cap runs on as many workers as fit under it, instead of on the calling thread alone.
    ///
    /// The cap charges a dense row per worker, and in the forward order a publication slot per
    /// column too, so it is a width limit: a 64-bit field at 32 workers reaches it at 215,092
    /// columns, which is where Poseidon2 R_P = 4 went serial (`docs/research/2146-pivot-dependencies.md`
    /// §5). Workers only ever change which pivots a batch discovers, never the candidates, so the
    /// basis is the same either way; a batch fitted to one worker stays serial under
    /// [`ParallelForward::Auto`]. Applies to both passes of [`BatchOrder::FaugereLachartre`]. Off at
    /// every preset until a pinned read (#2136).
    ///
    /// [`ParallelForward`]: crate::grobner::ParallelForward
    /// [`ParallelForward::Auto`]: crate::grobner::ParallelForward::Auto
    pub fit_parallel_workers: bool,

    /// #2177: conventional F4 appends each new row to its monic basis as the row's entries, which
    /// are already in descending order, instead of through a hash-map polynomial and a re-sort.
    /// The returned basis's polynomials are built at the end, for the elements interreduction
    /// keeps. Generic-path candidates then arrive in [`BatchOutcome::ordered_candidates`]. The
    /// basis is the same. On at [`recommended`](Self::recommended) since #2244; off at
    /// [`baseline`](Self::baseline).
    ///
    /// [`BatchOutcome::ordered_candidates`]: crate::grobner::f4::BatchOutcome::ordered_candidates
    pub ordered_row_insert: bool,

    /// #1941: conventional F4's setup sorts each generator's terms on a degree summed once per
    /// term, moving `(degree, position)` keys instead of monomials, and finds each generator's
    /// leading coefficient with a scan keyed the same way, under a graded order at four or more
    /// variables. The same order, so the same basis. On at [`recommended`](Self::recommended)
    /// since #2244; off at [`baseline`](Self::baseline). No effect under any other order or in a
    /// narrower ring.
    pub indexed_term_sort: bool,

    /// #2262: at 32 or more variables under a graded order, conventional F4's setup orders each
    /// generator's terms on short keys, a degree and the nonzero exponents as
    /// `(variable, exponent)` words, and writes the full-width terms once, in that order. The
    /// same order, so the same basis. Takes the place of the sort
    /// [`indexed_term_sort`](Self::indexed_term_sort) selects where it serves; no effect under
    /// any other order or in a narrower ring. On at [`recommended`](Self::recommended) since
    /// M45's pinned read (`docs/research/m45-s-conventional.md`); off at
    /// [`baseline`](Self::baseline).
    pub support_term_sort: bool,

    /// #1939: above 32 variables, conventional F4's serial symbolic closure holds row terms,
    /// their products and the interner's keys as support lists of at most eight variables, and
    /// writes full-width monomials only for the columns and rows it returns. A batch with a wider
    /// monomial reruns on the full-width closure. The same rows, columns and counters, so the same
    /// basis. On at [`recommended`](Self::recommended) since #2244; off at
    /// [`baseline`](Self::baseline). Where it
    /// serves, it takes the batch from the parallel closure
    /// ([`F4Parallel::symbolic`](crate::grobner::F4Parallel)), which it outruns.
    pub sparse_symbolic: bool,

    /// #2522: above 32 variables, where [`sparse_symbolic`](Self::sparse_symbolic) and
    /// [`ordered_row_insert`](Self::ordered_row_insert) are on under first-applicable selection,
    /// conventional F4 keeps each basis element's terms as support lists of at most eight
    /// variables and their coefficients, read once from the input and written from each new
    /// row's columns, and writes a full-width monomial only where an element leaves the engine.
    /// An input term that does not fit leaves the whole run at full width; a later one moves the
    /// basis to full width there. The same basis and counters. On at
    /// [`recommended`](Self::recommended); off at [`baseline`](Self::baseline).
    pub sparse_basis_terms: bool,

    /// #2754: where [`sparse_symbolic`](Self::sparse_symbolic) serves under a graded order
    /// (grevlex or graded lex), search for a reducer only
    /// among the elements whose lead no other lead divides (`G_min`), first applicable in index
    /// order among them. Every monomial a lead divides has a `G_min` divisor, so the closure
    /// covers the same monomials; a reducer row can be a different element's, so rows, counters
    /// and the batches that follow can differ, and the reduced basis cannot. On at
    /// [`recommended`](Self::recommended); off at [`baseline`](Self::baseline).
    pub minimal_reducers: bool,

    /// #997: on input [`admits_dense_quadratic`](Self::admits_dense_quadratic) admits, run
    /// [`ReducerSelection::FewestTerms`] with [`BatchOrder::FaugereLachartre`] in place of this
    /// group's reducer selection and batch order. Every other input keeps them. The basis is the
    /// same either way. Off at every preset: the pinned read is outstanding
    /// (`docs/research/997-dense-quadratic-fewest-fl.md`).
    pub dense_quadratic_fewest_fl: bool,
}

impl F4Reduction {
    /// Whether a characteristic-two batch with unit coefficients may take the packed route: the
    /// contract [`Gf2Elimination`] states, short of the per-batch density rule.
    pub(crate) fn packs_characteristic_two(&self) -> bool {
        self.gf2_elimination != Gf2Elimination::Generic
            && self.strategy == ReductionStrategy::Structured
            && self.reduce_batch_rows
    }

    /// This group at [`F4Options::baseline`].
    ///
    /// [`F4Options::baseline`]: crate::grobner::F4Options::baseline
    pub fn baseline() -> Self {
        Self {
            elimination: Backend::Sparse,
            strategy: ReductionStrategy::Unstructured,
            reducer_selection: ReducerSelection::FirstApplicable,
            reducer_cache: CacheMode::Off,
            reduce_batch_rows: false,
            interreduction: InterreductionRoute::Division,
            gf2_elimination: Gf2Elimination::Generic,
            batch_order: BatchOrder::Forward,
            promote_first: false,
            promote_first_on_quadratic: false,
            graded_engine: GradedEngine::Conventional,
            uncounted_forward: false,
            reducer_support_mask: false,
            fit_parallel_workers: false,
            ordered_row_insert: false,
            indexed_term_sort: false,
            support_term_sort: false,
            sparse_symbolic: false,
            sparse_basis_terms: false,
            minimal_reducers: false,
            dense_quadratic_fewest_fl: false,
        }
    }

    /// This group at [`F4Options::recommended`].
    ///
    /// [`F4Options::recommended`]: crate::grobner::F4Options::recommended
    pub fn recommended() -> Self {
        Self {
            elimination: Backend::Adaptive,
            strategy: ReductionStrategy::Structured,
            // #575 moved both of these together, because neither is worth much without the
            // other and the pair is worth more than the sum of their parts suggests. See
            // `InterreductionRoute` and `Self::reduce_batch_rows`.
            reduce_batch_rows: true,
            interreduction: InterreductionRoute::ByOrder,
            gf2_elimination: Gf2Elimination::Auto,
            graded_engine: GradedEngine::Adaptive,
            reducer_support_mask: true,
            ordered_row_insert: true,
            indexed_term_sort: true,
            support_term_sort: true,
            sparse_symbolic: true,
            sparse_basis_terms: true,
            minimal_reducers: true,
            promote_first_on_quadratic: true,
            uncounted_forward: true,
            ..Self::baseline()
        }
    }
}

impl F4Reduction {
    /// #997: the least share (numerator, denominator) of the monomials of degree at most two in
    /// the appearing variables, one set per generator, that the generators' terms must fill for
    /// [`admits_dense_quadratic`](Self::admits_dense_quadratic). MQ10's terms fill 0.147 and planted
    /// MQ's 0.04-0.09 (`docs/research/997-dense-quadratic-fewest-fl.md` §1a).
    pub const DENSE_QUADRATIC_MIN_SHARE: (u64, u64) = (1, 10);

    /// Whether [`dense_quadratic_fewest_fl`](Self::dense_quadratic_fewest_fl) applies: the order
    /// is grevlex, every nonzero generator has total degree exactly two, there are at least as
    /// many nonzero generators as appearing variables, and the terms fill at least
    /// [`DENSE_QUADRATIC_MIN_SHARE`](Self::DENSE_QUADRATIC_MIN_SHARE) of the monomials of degree at
    /// most two. One pass over the terms.
    ///
    /// MQ-shaped input passes. Cyclic, Eco and Noon (degree past two), Katsura (a linear
    /// generator) and planted MQ (sparse) do not.
    pub fn admits_dense_quadratic<const N: usize, F: FiniteField>(
        generators: &[MultivariatePolynomial<N, F>],
        order: MonomialOrder,
    ) -> bool {
        if order != MonomialOrder::GradedReverseLexicographic {
            return false;
        }
        let mut appears = [false; N];
        let (mut nonzero, mut terms) = (0u64, 0u64);
        for generator in generators.iter().filter(|g| !g.is_zero()) {
            nonzero += 1;
            let mut degree = 0;
            for monomial in generator.terms().keys() {
                terms += 1;
                degree = degree.max(monomial.degree());
                for (seen, &exponent) in appears.iter_mut().zip(monomial.exponents()) {
                    *seen |= exponent > 0;
                }
            }
            if degree != 2 {
                return false;
            }
        }
        let variables = appears.iter().filter(|&&seen| seen).count() as u64;
        // C(v + 2, 2): the monomials of degree at most two in `v` variables.
        let capacity = nonzero * ((variables + 2) * (variables + 1) / 2);
        let (numerator, denominator) = Self::DENSE_QUADRATIC_MIN_SHARE;
        nonzero > 0 && nonzero >= variables && terms * denominator >= capacity * numerator
    }

    /// Whether [`promote_first_on_quadratic`](Self::promote_first_on_quadratic) applies (#2459):
    /// some generator has total degree two and none has more. Linear and constant generators are
    /// free, so Katsura passes with dense and planted MQ and the bilinear models; Cyclic, Eco,
    /// Noon and the Poseidon2 models (a generator past degree two) do not. One pass over the
    /// terms, under any order.
    pub fn admits_quadratic<const N: usize, F: FiniteField>(
        generators: &[MultivariatePolynomial<N, F>],
    ) -> bool {
        let mut quadratic = false;
        for generator in generators.iter().filter(|g| !g.is_zero()) {
            match generator.terms().keys().map(|m| m.degree()).max() {
                Some(2) => quadratic = true,
                Some(degree) if degree > 2 => return false,
                _ => {}
            }
        }
        quadratic
    }

    /// Whether an option of this group is a rule on the input, which
    /// [`resolved_for`](Self::resolved_for) settles once a run.
    pub(crate) fn reads_the_input(&self) -> bool {
        self.dense_quadratic_fewest_fl || self.promote_first_on_quadratic
    }

    /// This group with its rules on the input resolved against it:
    /// [`dense_quadratic_fewest_fl`](Self::dense_quadratic_fewest_fl) and
    /// [`promote_first_on_quadratic`](Self::promote_first_on_quadratic).
    pub(crate) fn resolved_for<const N: usize, F: FiniteField>(
        &self,
        generators: &[MultivariatePolynomial<N, F>],
        order: MonomialOrder,
    ) -> Self {
        let mut resolved = *self;
        if self.dense_quadratic_fewest_fl && Self::admits_dense_quadratic(generators, order) {
            resolved.reducer_selection = ReducerSelection::FewestTerms;
            resolved.batch_order = BatchOrder::FaugereLachartre;
        }
        if self.promote_first_on_quadratic && Self::admits_quadratic(generators) {
            resolved.promote_first = true;
        }
        resolved
    }

    /// [`recommended`](Self::recommended) with [`GradedEngine::Conventional`]: conventional F4
    /// under every order, whatever engine `recommended` selects.
    pub fn conventional() -> Self {
        Self {
            graded_engine: GradedEngine::Conventional,
            ..Self::recommended()
        }
    }
}

impl Default for F4Reduction {
    /// [`recommended`](Self::recommended).
    fn default() -> Self {
        Self::recommended()
    }
}
