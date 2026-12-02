//! Budgets bound matrix payload rather than process RSS. A refusal returns no partial basis;
//! changing a strategy must preserve the reduced basis under the same ideal and monomial order.

use std::{
    fmt::{Display, Formatter},
    mem::size_of,
    time::Duration,
};

use crate::{
    grobner::{
        f4::hilbert_driven::HilbertSelection,
        f4::symbolic::CacheMode,
        pairs::{PairCriteria, PairSchedule},
    },
    linalg::echelon::Backend,
    FiniteField, MonomialOrder,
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
    /// to 63 087. See [`super::structured`] and `docs/MILESTONE-F4-OPTIMIZATION.md` §7.1.
    ///
    /// Row echelon form depends on the order the rows are taken in, so the two paths produce
    /// different candidate *polynomials*. They cannot produce different leading monomials — pivot
    /// columns are fixed by the columns' ranks — so the reduced basis is identical, which is
    /// asserted. What is **not** comparable across the two paths is the trajectory: different
    /// candidates make different later batches, so `batches` and `pairs_reduced` differ.
    Structured,
}

/// Whether symbolic preprocessing keeps a repeated pair multiple (#831).
///
/// Two pairs in one batch often share a half: `(i, j)` and `(i, k)` with equal lcms both seed the
/// row `(lcm / lm(g_i)) * g_i`. The two seeds are the same polynomial, so the second adds nothing
/// to the row space the batch reduces, and the batch's candidates — fully reduced rows of that
/// space with new leading monomials — are unchanged. Both pairs' S-polynomials still lie in the
/// span: each is the difference of two retained rows. The test is on the exact
/// `(basis_index, multiplier)` identity, never on the leading monomial alone, so two different
/// elements with an equal lead are both kept.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum PairMultiples {
    /// Seed both halves of every pair, repeats included. The pre-#831 behaviour.
    Every,

    /// Seed each distinct `(basis_index, multiplier)` once. Under benchlock at `9d3e45a7` (#841),
    /// Katsura-11 over 2^31−1 took 0.80x the F4 call serially and 0.91x on 16 workers, and MQ10
    /// 0.89–0.97x, mostly from forward elimination; small controls did not move.
    #[default]
    Distinct,
}

/// Whether a batch over `GF(2)` is eliminated as packed bits rather than sparse entries (#777).
///
/// The packed path ([`crate::linalg::gf2`]) applies only where its answer is provably the generic
/// path's: [`ReductionStrategy::Structured`] with [`F4Options::reduce_batch_rows`], a field of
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
/// [`F4Options::max_live_bytes`] beside the sparse matrix: the generic path then runs under its own
/// budget, so selecting packing never refuses a computation the generic path admits.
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
    /// columns wide and cost the generic route under 25 microseconds; there is nothing to win there.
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

/// Whether a batch's forward elimination runs on worker threads (#752).
///
/// Applies to [`ReductionStrategy::Structured`] with [`Backend::Adaptive`], over a field whose
/// [`FiniteField::concurrent_elimination`] provides a handle; anywhere else a batch is serial
/// whatever this says. Workers discover pivots concurrently against the reducer block and publish
/// each once, immutably, so the echelon rows differ from the serial ones but the pivot columns and
/// every candidate after [`F4Options::reduce_batch_rows`] do not: **the basis is identical**.
///
/// A dispatch that would cross the live-entry budget — workers reserve two full-width rows each —
/// falls back to the serial kernel on the untouched matrix, so selecting parallelism never refuses
/// a computation serial elimination admits.
///
/// A dispatched batch reports that reservation as its peak, so
/// [`F4Statistics::max_live_nonzeros`](super::F4Statistics::max_live_nonzeros) is an upper bound
/// that depends on thread timing and can differ between runs; pin peaks under
/// [`ParallelForward::Serial`]. Process RSS rises with workers — 1.19x serial at sixteen on MQ10,
/// 1.35x at 62 — which is why [`F4Options::recommended`] caps them at sixteen.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ParallelForward {
    /// One thread for every batch.
    #[default]
    Serial,

    /// [`ParallelForward::auto_workers`] picks per batch, never above `max_workers` or the
    /// process's available parallelism; zero means the available parallelism.
    Auto {
        /// Upper bound on threads for one batch.
        max_workers: usize,
    },

    /// Every eligible batch on `workers` threads, or one per lower row if fewer. For measurement;
    /// unconditional dispatch loses on small batches. One worker still runs the concurrent kernel,
    /// on the calling thread's behalf, as the control that separates algorithm from threading.
    Forced {
        /// Threads per batch.
        workers: usize,
    },
}

impl ParallelForward {
    /// The fewest lower-block entries at which [`ParallelForward::Auto`] dispatches.
    ///
    /// Measured per batch in `docs/research/parallel-forward.md`: below about 8000 entries the
    /// serial pass takes well under a millisecond and the 0.2–0.4 ms of spawning and joining
    /// workers is most of what threading could save.
    pub const MIN_LOWER_NONZEROS: usize = 8_000;

    /// Lower-block entries per worker [`ParallelForward::Auto`] asks for before adding another.
    ///
    /// 10 000 entries were fastest at eight workers and 30 000 at sixteen across the training
    /// families; past that the measured batches kept scaling to the 32 measured.
    pub const LOWER_NONZEROS_PER_WORKER: usize = 1_500;

    /// The fewest lower rows each worker gets under [`ParallelForward::Auto`].
    ///
    /// Rows are the unit of dynamic scheduling, so a worker with fewer has nothing to balance.
    pub const MIN_ROWS_PER_WORKER: usize = 8;

    /// Threads [`ParallelForward::Auto`] uses for a batch of this shape; one means serial.
    ///
    /// `lower_rows` and `lower_nonzeros` describe the rows reduced against the reducer block.
    pub fn auto_workers(lower_rows: usize, lower_nonzeros: usize, max_workers: usize) -> usize {
        if lower_nonzeros < Self::MIN_LOWER_NONZEROS {
            return 1;
        }
        (lower_nonzeros / Self::LOWER_NONZEROS_PER_WORKER)
            .min(lower_rows / Self::MIN_ROWS_PER_WORKER)
            .min(max_workers)
            .max(1)
    }

    /// The most threads this setting uses for any batch; one means serial.
    pub fn max_workers(self) -> usize {
        match self {
            Self::Serial => 1,
            Self::Forced { workers } => workers.max(1),
            Self::Auto { max_workers: 0 } => available_parallelism(),
            Self::Auto { max_workers } => max_workers,
        }
    }

    /// Threads this setting uses for a batch of this shape; one means serial.
    pub fn workers(self, lower_rows: usize, lower_nonzeros: usize) -> usize {
        match self {
            Self::Serial => 1,
            Self::Forced { workers } => workers.min(lower_rows).max(1),
            Self::Auto { .. } if lower_nonzeros < Self::MIN_LOWER_NONZEROS => 1,
            Self::Auto { max_workers } => Self::auto_workers(
                lower_rows,
                lower_nonzeros,
                clamp_workers(max_workers, available_parallelism()),
            ),
        }
    }
}

/// Whether symbolic preprocessing may intern a batch's monomials on worker threads (#861).
///
/// The closure runs as breadth-first steps. A step at least
/// [`ParallelSymbolic::min_frontier`] monomials wide is scanned by a worker team in slices and
/// merged on the caller in slice order, which is the serial closure's first-occurrence order, so
/// rows, columns, handles and counters are the serial closure's exactly, at every worker count and
/// under any scheduling. Narrower steps run on the caller alone, and a batch with no wide step
/// never starts a thread. The team's scratch is allocated by the caller, charged to the live-entry
/// budget, and checked against [`F4Options::max_wall_time`] and an observer's stop at every step
/// boundary. Batches under a reducer cache, and fields that cannot be shared across threads, take
/// the serial closure.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ParallelSymbolic {
    /// The serial closure for every batch.
    #[default]
    Serial,

    /// A team of up to `max_workers` threads, the caller included, for each batch with a step at
    /// least [`ParallelSymbolic::min_frontier`] wide; zero means the available parallelism, and a
    /// nonzero cap is clamped to it. One worker is the serial closure.
    Auto {
        /// Threads in one batch's team.
        max_workers: usize,
    },
}

impl ParallelSymbolic {
    /// The narrowest step any team scans; see [`Self::min_frontier`].
    pub const MIN_FRONTIER: usize = 512;

    /// Step width a team needs per worker, above [`Self::MIN_FRONTIER`]; see
    /// [`Self::min_frontier`].
    pub const FRONTIER_PER_WORKER: usize = 48;

    /// The narrowest step a team of `workers` scans: `max(512, 48 * workers)`.
    ///
    /// #860 started teams at 256 (#827's best on the substantial targets). Starting one costs a
    /// spawn and a cold scratch, which grow with the team: one 256-wide Katsura-7 step cost
    /// 1.18x process wall at 16 workers, and a 512-wide Katsura-8 step 1.06x (#861). A team of
    /// 16 therefore starts at 768, smaller teams at 512, which leaves both with no team and costs
    /// Eco-12, MQ10 and Katsura-11 1–3% of the stage's saving against 256
    /// (`docs/research/m30-parallel-interning.md` §11).
    pub fn min_frontier(workers: usize) -> usize {
        Self::MIN_FRONTIER.max(Self::FRONTIER_PER_WORKER.saturating_mul(workers))
    }

    /// Slices per worker in a dispatched step, claimed dynamically (#860).
    pub const SLICES_PER_WORKER: usize = 4;

    /// Threads one batch's team may use; one means the serial closure.
    pub fn workers(self) -> usize {
        match self {
            Self::Serial => 1,
            Self::Auto { max_workers } => clamp_workers(max_workers, available_parallelism()),
        }
    }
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
    FaugereLachartre,
}

impl BatchOrder {
    /// Every order, for tests and measurements that sweep them.
    pub const ALL: [Self; 2] = [Self::Forward, Self::FaugereLachartre];
}

/// The process's available parallelism, read once.
///
/// `std::thread::available_parallelism` reads cgroup files on every call — about a millisecond
/// across a small computation's batches when it was asked per batch (#752) — so later changes to
/// the process's affinity or quota are not seen.
pub(crate) fn available_parallelism() -> usize {
    static CPUS: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *CPUS.get_or_init(|| std::thread::available_parallelism().map_or(1, usize::from))
}

/// The team an `Auto` policy may use given `available` CPUs: zero means all of them, and a nonzero
/// cap never exceeds them (#886), so the default sixteen does not oversubscribe a process that
/// `taskset` or a cgroup quota restricts.
pub(crate) fn clamp_workers(max_workers: usize, available: usize) -> usize {
    let available = available.max(1);
    if max_workers == 0 {
        available
    } else {
        max_workers.min(available)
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
/// [`F4Options::reduce_batch_rows`]
///
/// #507 measured the route ahead on every graded rung and declined to move the default, because
/// peak RSS said the matrix route's memory did not scale with its speedup — `katsura-11` went
/// 534.6 MB to **13 148.3 MB** with every budget satisfied, since the refusal tested the matrix as
/// built and the cost is the elimination's fill-in over #477's closure.
///
/// **Two things then landed.** #536 made that working set a budgeted quantity, so the pass is
/// refused rather than taken. And #477's [`F4Options::reduce_batch_rows`] removed the closure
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
/// [`super::F4Statistics::interreduction_matrix`] rather than being silent.
///
/// **The entry budget covers the elimination and not only the construction**, which is #536:
/// back-substitution clears every pivot column out of every row holding one, and on `katsura-11`
/// under grevlex that takes 9.18x the entries the matrix was built with and 5.19x the allowance
/// that admitted the construction. Until the budget looked at that number, the route could take a
/// 533.0 MB computation to 13 144.3 MB with every limit satisfied. So a rung whose interreduction
/// working set exceeds [`live_entry_allowance`](F4Options::live_entry_allowance) now **falls back by
/// default**, and running it by matrix is a matter of raising the allowance deliberately — see
/// [`with_live_budget`](F4Options::with_live_budget).
///
/// Note what that does to the ladder table above: it was taken **before** #536, so every rung in it
/// ran the route to completion. Which of them still do is #575's first question.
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
    #[default]
    Division,

    /// One Macaulay matrix under a graded order, division under lex or block orders.
    ///
    /// Block-order matrix costs are unmeasured, so they retain the conservative division route.
    ///
    /// **The default since #575**, together with [`F4Options::reduce_batch_rows`] — measured ahead
    /// on every graded rung and behind on every lex one, which is what the order criterion exists
    /// for. See the two tables above for why it moved and why the pair had to move together.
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

/// The algorithm [`f4_with_options`](crate::grobner::f4_with_options) and
/// [`f4_reported`](crate::grobner::f4_reported), and the solvers built on them, use for a graded
/// order (`GradedReverseLexicographic`, `GradedLexicographic`).
///
/// Lex, `Weighted` and `Block` orders ignore this field and always run conventional F4, as do
/// [`f4_observed`](crate::grobner::f4_observed) and
/// [`f4_observed_reported`](crate::grobner::f4_observed_reported), whose observer sees
/// conventional F4's batches. Every choice returns the same reduced basis.
///
/// ```
/// use zeebra::{
///     fields::Zp32003,
///     grobner::{benchmark_systems::katsura, f4_with_options, F4Options, GradedEngine},
///     MonomialOrder,
/// };
///
/// let system = katsura::<7, Zp32003>();
/// let order = MonomialOrder::GradedReverseLexicographic;
/// let adaptive = F4Options { graded_engine: GradedEngine::Adaptive, ..F4Options::default() };
/// let (basis, statistics) = f4_with_options(&system, order, &adaptive).unwrap();
/// assert_eq!(basis, f4_with_options(&system, order, &F4Options::default()).unwrap().0);
/// // The dispatch's decision, its features and its cost.
/// assert!(statistics.graded_route.is_some());
/// ```
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum GradedEngine {
    /// Conventional F4. The default.
    #[default]
    Conventional,

    /// [`f4_signature`](crate::grobner::f4_signature)'s pre-solve dispatch: the signature engine
    /// where its thresholds expect it to win, conventional F4 elsewhere and as the fallback from a
    /// signature-engine size limit. Wall, basis-size and certification budgets keep their meaning;
    /// the signature engine reads the matrix limits scaled by its own default over F4's (10× at the
    /// presets, #1186), since its matrices are not conventional F4's. The team never exceeds the caller's worker caps. The live budget binds on the
    /// signature engine's parallel cascade only; at one worker it is not charged. A call with
    /// `max_batches` or `max_pairs_per_batch` set stays on conventional F4, whose batches those
    /// count.
    /// [`F4Statistics::graded_route`](crate::grobner::F4Statistics::graded_route) records the
    /// decision. On the signature route the statistics carry only batches, matrix extents and
    /// elements added, and the rest stay zero.
    ///
    /// Under `GradedLexicographic` the dispatch always takes conventional F4 (`Order`, #986): on
    /// non-trivial systems the signature engine there exhausted memory past every budget but wall
    /// time, or ran far slower than conventional F4 (#961). The engine itself refuses graded-lex
    /// unless its research options opt in (#1049).
    ///
    /// Measured by #941 (`docs/research/m32-qualification.md`), which did not pass Gate Q; it stays
    /// opt-in, and whether it becomes the default is #937's decision.
    Adaptive,
}

/// Limits on an F4 computation.
///
/// Public fields with a `Default`, so a caller changes what it cares about:
///
/// ```
/// use zeebra::grobner::F4Options;
///
/// let options = F4Options {
///     max_pairs_per_batch: Some(16),
///     ..F4Options::default()
/// };
/// assert_eq!(options.max_pairs_per_batch, Some(16));
/// // Everything else is the recommended configuration, which is what `default()` is.
/// assert_eq!(options.criteria, F4Options::recommended().criteria);
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct F4Options {
    /// The largest batch of critical pairs to reduce at once, or `None` for every pair at the
    /// lowest available degree.
    ///
    /// Capping the batch bounds the matrix, at the cost of the batching that makes F4 worthwhile.
    /// `Some(1)` degenerates to one S-polynomial per matrix, which is useful for testing and is
    /// otherwise a slow way to run Buchberger.
    pub max_pairs_per_batch: Option<usize>,

    /// The largest Macaulay matrix to build, in rows.
    pub max_matrix_rows: usize,

    /// The largest Macaulay matrix to build, in columns.
    pub max_matrix_columns: usize,

    /// The most nonzero entries that may be live at once, in construction and in elimination.
    ///
    /// Counted as the matrix is written and again after every row operation, so neither a dense
    /// batch nor fill-in can quietly exhaust memory. An entry is a column index and a field
    /// element, so the byte cost is roughly this times `size_of::<(usize, F)>()`.
    ///
    /// This is a budget on the entries of **one batch's matrix**, not a ceiling on the process, and
    /// the gap between those is measured at 75x rather than being a rounding note. See
    /// [`max_live_bytes`](Self::max_live_bytes) for the full list of what no budget here bounds —
    /// notably the basis term vectors, pair queue, scratch storage and allocator overhead.
    /// Treat it as a recoverability valve, not as a memory limit.
    ///
    /// **Not the effective limit on its own.** That is
    /// [`live_entry_allowance`](Self::live_entry_allowance), the `min` of this and what
    /// [`max_live_bytes`](Self::max_live_bytes) pays for — and at
    /// [`recommended`](Self::recommended) over a 16-byte entry the two are *equal*, so assigning
    /// this field by itself moves nothing (#322). [`with_live_entries`](Self::with_live_entries)
    /// sets both.
    pub max_live_nonzeros: usize,

    /// The bytes those live entries may occupy at once.
    ///
    /// **A second budget rather than a redefinition of [`max_live_nonzeros`](Self::max_live_nonzeros),**
    /// for the same reason FGLM's
    /// [`max_operator_bytes`](crate::grobner::FglmOptions::max_operator_bytes) is one: changing what
    /// the older limit counted would make every figure recorded against it ambiguous. Both are
    /// enforced, and [`live_entry_allowance`](Self::live_entry_allowance) is the smaller of the two.
    ///
    /// **At [`recommended`](Self::recommended) they are numerically identical over a 16-byte
    /// entry** — `3_000_000_000 / 16` is exactly `187_500_000`. Assigning
    /// either alone therefore leaves the other binding at precisely the old value;
    /// [`with_live_budget`](Self::with_live_budget) sets both from one number (#322).
    ///
    /// An entry is a column index and a field element, so it costs `size_of::<(usize, F)>()`:
    /// **16 bytes over a 64-bit prime field and 40 over a 254-bit one.** An entry budget alone
    /// therefore admits 2.5x the memory over BN254 as over `Zp18446744073709551557` — the budget
    /// means something different at every field width, which is what this limit fixes by being
    /// stated in the unit that is allocated.
    ///
    /// # What it bounds, exactly
    ///
    /// **The `Vec<(usize, F)>` payload of the [`SparseRow`](crate::linalg::sparse::SparseRow)s of
    /// the one batch currently being reduced, at that batch's peak, and nothing else.** That is the
    /// whole scope. In particular it does **not** bound, and nothing in F4 bounds in bytes:
    ///
    /// - **symbolic preprocessing's pending monomial queue**, which is bounded in *monomials* by
    ///   [`Self::max_matrix_columns`] since #305 — it admits only distinct monomials, and a
    ///   batch's distinct monomials are its columns — but by nothing stated in bytes. At twenty
    ///   variables a monomial is 80 bytes against an entry's 16. See
    ///   [`F4Statistics::max_pending_monomials`](super::F4Statistics::max_pending_monomials).
    /// - the `examined` and `covered` monomial sets, and the preprocessed row vector;
    /// - the column vector, the monomial-to-column map, and the two temporaries construction
    ///   builds them from — four copies of the column monomials, three live at once;
    /// - **the pair queue**, which is `O(|G|²)` in the basis size while every budget here bounds a
    ///   function of one batch, plus two lazy-deletion sets that only grow. See
    ///   [`F4Statistics::peak_pair_queue`](super::F4Statistics::peak_pair_queue).
    /// - **the basis**, held twice for the whole computation and three times during the final
    ///   interreduction, at several times an entry's cost per term. See
    ///   [`F4Statistics::peak_basis_terms`](super::F4Statistics::peak_basis_terms).
    /// - the dense buffer a backend reduces through, which is *reported* instead — see
    ///   [`BatchStatistics::dense_buffer_bytes`](super::BatchStatistics::dense_buffer_bytes) —
    ///   because enforcing it here would make the default refuse computations the entry budget
    ///   admits, and under [`Backend::Dense`] it is a function of the shape alone, which the row
    ///   and column budgets already bound;
    /// - the elimination scratch buffer, which grows to its high-water mark and is never shrunk;
    /// - allocator slack: a `HashMap`'s power-of-two capacity and a `Vec`'s doubling, which the
    ///   payload arithmetic above excludes by construction.
    ///
    /// # How much that is
    ///
    /// **Measured, not estimated.** On `fukuoka-mq-III-n20-seed0` at a 20 000 000-entry cap the
    /// accounted peak is 195 MB and the process peaks at 14 075 MB: this budget sees **1.3%**. The
    /// omission does not scale with the budget either, so it cannot be used as a proxy even
    /// roughly. `docs/research/f4-resource-scaling.md` §9 has the per-site attribution and the
    /// method; `examples/f4_memory.rs` reproduces it.
    ///
    /// **So this is not a ceiling on the process and must not be read as one.** It is the knob that
    /// keeps *matrix* growth recoverable — which is what it was added for, and what it does well:
    /// the quantity is reproducible on any machine, where a resident-size limit is not. For the
    /// process figure use [`crate::util::peak_resident_bytes`].
    ///
    /// The name is deliberately unchanged. `max_entry_bytes` would describe the scope better, and
    /// the cost of renaming it is that every figure recorded against the old name becomes
    /// ambiguous — the same objection that made this a second budget rather than a redefinition of
    /// [`max_live_nonzeros`](Self::max_live_nonzeros). The scope is stated here instead.
    pub max_live_bytes: usize,

    /// The most batches to process before giving up, or `None` for no limit.
    pub max_batches: Option<usize>,

    /// How long the computation may run before giving up, or `None` — the default — for no limit.
    ///
    /// **Checked once per batch**, beside [`Self::max_batches`], which is what makes the statistics
    /// a crossing leaves behind describe whole batches rather than a matrix caught halfway through
    /// being built. `None` means no clock is read anywhere, so the shipping path contains no timing
    /// whether or not [`Self::measure_stages`] is set.
    ///
    /// **Not a resource bound, and the distinction is in the type**: a crossing is
    /// [`F4Error::TimeBudgetExceeded`], whose [`stop_kind`](F4Error::stop_kind) is
    /// [`StopKind::Time`] and never [`StopKind::Resource`]. A wall clock is a fact about one
    /// machine under one load, so a run stopped by it must not be compared against a run stopped
    /// by an entry count, which is reproducible anywhere. Ranking the two together would make a
    /// frontier depend on how busy the box was.
    ///
    /// It does not replace an external supervisor. A batch can be arbitrarily long — the elapsed
    /// time at a crossing is the budget *plus* whatever the batch in progress still needed — so a
    /// caller that must bound its own wall clock keeps a `recv_timeout` or equivalent as a hard
    /// backstop. What this adds is that the cooperative stop **returns**, and a return carries the
    /// statistics an abandoned thread cannot.
    pub max_wall_time: Option<Duration>,

    /// The most basis elements to accumulate before giving up, or `None` for no limit.
    ///
    /// Counts elements appended during the computation, before interreduction removes the
    /// redundant ones.
    pub max_basis_elements: Option<usize>,

    /// Which representation elimination uses. See [`Backend`].
    pub elimination: Backend,

    /// How the Macaulay matrix's rows are eliminated. See [`ReductionStrategy`].
    pub reduction: ReductionStrategy,

    /// How symbolic preprocessing picks a reducer. See [`ReducerSelection`].
    pub reducer_selection: ReducerSelection,

    /// Which criteria may discard a critical pair before a matrix is built. See [`PairCriteria`].
    pub criteria: PairCriteria,

    /// Whether a Hilbert prediction may influence how many pairs a degree contributes to one
    /// batch. See [`HilbertSelection`].
    ///
    /// **Not a criterion, and not a completeness risk.** Neither limiting mode discards a pair:
    /// a capped batch leaves the rest pending, and a deferred degree's pairs are promoted back
    /// before the computation can end. A wrong prediction therefore costs batches and never the
    /// answer — which is asserted over the correctness corpus, because the prediction is wrong on
    /// exactly the systems this milestone is about. The exception is the research mode
    /// [`HilbertSelection::CertifiedZeros`], which drops pairs only once a Hilbert count has
    /// certified them as zeros.
    pub hilbert: HilbertSelection,

    /// Check the returned basis independently before returning it.
    ///
    /// Off by default: the algorithm's completeness does not rest on it, and the check is
    /// `|G|²/2` normal forms. On when a caller wants the plan's §8.3 establishment of the result
    /// rather than an inference from the strategy having run — and whenever a measurement needs
    /// §8.5's total-including-the-check figure. A failed check is
    /// [`F4Error::CertificationFailed`], never a returned basis.
    ///
    /// [`Self::max_wall_time`] does not bound the check; [`Self::max_certify_time`] does.
    pub certify: bool,

    /// The most wall time [`Self::certify`]'s check may take, or `None` for no limit.
    ///
    /// The certificate's own budget, separate from [`Self::max_wall_time`]: its clock starts when
    /// the check does, so verification time is never charged to the computation's budget, nor the
    /// computation's to the check's. Checked before every normal form on every worker, so a stop
    /// overshoots by at most one reduction per worker. Running out is
    /// [`F4Error::CertificationTimeBudgetExceeded`], which carries how far the check got and is
    /// never a rejection. Ignored unless [`Self::certify`] is set.
    pub max_certify_time: Option<Duration>,

    /// In what order the pairs of one degree are taken. See [`PairSchedule`].
    ///
    /// A schedule discards nothing, so this cannot change the basis — only which pairs share a
    /// matrix, and then only when [`Self::max_pairs_per_batch`] caps the batch.
    pub schedule: PairSchedule,

    /// Whether reducer multiples are tracked between batches. See [`CacheMode`].
    ///
    /// **Nothing is served from this**, and that is the measured conclusion: the repetition rate
    /// is high — 43% to 95% of multiples had been built in an earlier batch — and serving them is
    /// still slower than rebuilding them, because rebuilding is one integer addition per variable
    /// per term. [`CacheMode::Count`] measures the rate without changing what is computed.
    pub reducer_cache: CacheMode,

    /// Record how long each stage of each batch took, into [`super::F4Statistics::stages`].
    ///
    /// Off by default, and the only reason it is a flag rather than always on: the shipping path
    /// should contain no timing at all. When it is set, the clock is read four times per *batch* —
    /// not per row or per row operation — so it attributes cost at a granularity that does not
    /// distort what it measures.
    pub measure_stages: bool,

    /// Replay every divisibility test in symbolic preprocessing against a 32-bit divisor mask,
    /// and count what the mask would have decided (#331).
    ///
    /// Measurement only: the mask is consulted **after** the answer is known and cannot reach the
    /// return value, so a run with this set returns the same basis bit for bit. What it costs is a
    /// second walk of the basis per divisor lookup, so the durations from such a run are not
    /// quotable — the counters are exact and machine-independent, which is the trade
    /// [`Self::count_interreduction`] already makes.
    ///
    /// Three counters come back on [`super::F4Statistics`]: the tests performed, how many answered
    /// negative, and how many of *those* a mask with input-calibrated thresholds would have settled
    /// without an exponent comparison. The third over the first is the figure that decides whether
    /// a divmask is worth putting on every monomial; see `crate::grobner::f4::divmask`.
    pub measure_divmask: bool,

    /// Count the operations final interreduction's reductions perform, into
    /// [`super::F4Statistics::interreduction`].
    ///
    /// Separate from [`Self::measure_stages`] because the two have incomparable costs. That flag
    /// reads a clock four times a batch; this one increments a counter **once per reducer per term
    /// popped**, which is the innermost loop in F4, and it was measured at **36%** on
    /// `mq-random-10` where `measure_stages` costs 3.8%–11.5%.
    ///
    /// So a run cannot report both a trustworthy stage split and these counters, and the two are
    /// taken by separate runs. The counters are exact and machine-independent, which is what makes
    /// a slower run an acceptable price for them; the durations from such a run are not quotable.
    ///
    /// Setting this implies the split that `measure_stages` records, so it does not need both.
    pub count_interreduction: bool,

    /// How final interreduction is performed. See [`InterreductionRoute`].
    pub interreduction: InterreductionRoute,

    /// When final interreduction builds a matrix, reduce only each element's tail against the
    /// fixed, never-reduced reducer rows instead of taking the whole matrix to reduced row echelon
    /// form (#808).
    ///
    /// The basis is identical either way. The full echelon form also back-substitutes among the
    /// reducer rows and then discards them, which is where the route's fill-in comes from; this
    /// route's live entries never exceed the matrix as built plus one working row. A research option,
    /// off by default and in [`F4Options::baseline`]; no effect when
    /// [`Self::interreduction`] runs the division route.
    pub tail_only_interreduction: bool,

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
    /// parallel; see [`Self::parallel_forward`].
    /// Still off in [`F4Options::baseline`] for historical ablations.
    pub reduce_batch_rows: bool,

    /// Break the work down by the degree it was done at, into
    /// [`super::F4Statistics::degrees`].
    ///
    /// Off by default, and a flag for the same reason [`Self::measure_stages`] is: the shipping
    /// path should contain no profiling. What it costs when on is a map insertion per batch and one
    /// scan of each matrix's column vector — per *batch*, not per row — so it does not distort the
    /// measurement it takes. The rank attribution the profile is built on is free either way, since
    /// it is arithmetic on counters the elimination already returns.
    pub profile_degrees: bool,

    /// Whether a characteristic-two batch may be eliminated bit-packed. See [`Gf2Elimination`].
    ///
    /// [`Gf2Elimination::Auto`] at [`recommended`](Self::recommended);
    /// [`Gf2Elimination::Generic`] at [`baseline`](Self::baseline), which is held fixed.
    pub gf2_elimination: Gf2Elimination,

    /// Whether forward elimination may use worker threads. See [`ParallelForward`].
    ///
    /// `Auto { max_workers: 16 }` at [`recommended`](Self::recommended);
    /// [`ParallelForward::Serial`] at [`baseline`](Self::baseline).
    pub parallel_forward: ParallelForward,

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

    /// Whether symbolic preprocessing seeds a repeated pair multiple once. See [`PairMultiples`].
    ///
    /// [`PairMultiples::Distinct`] at [`recommended`](Self::recommended);
    /// [`PairMultiples::Every`] at [`baseline`](Self::baseline).
    pub pair_multiples: PairMultiples,

    /// Whether symbolic preprocessing interns on worker threads. See [`ParallelSymbolic`].
    ///
    /// `Auto { max_workers: 16 }` at [`recommended`](Self::recommended);
    /// [`ParallelSymbolic::Serial`] at [`baseline`](Self::baseline).
    pub parallel_symbolic: ParallelSymbolic,

    /// Which algorithm computes a basis under a graded order. See [`GradedEngine`].
    ///
    /// [`GradedEngine::Conventional`] at every preset; nothing changes unless a caller opts in.
    pub graded_engine: GradedEngine,

    /// #1183: run a structured batch's serial forward pass in the 31-bit lane
    /// ([`crate::linalg::lane`]) when the field is a prime between
    /// [`crate::linalg::lane::MAX_LANE_PRIME`] and 2^31 and the backend is [`Backend::Adaptive`],
    /// whose echelon form the lane reproduces entry for entry. Worker passes and the
    /// Faugère–Lachartre order are unchanged. The signature engine's lane is
    /// [`signature_prime31_lane`](Self::signature_prime31_lane).
    ///
    /// Off at every preset: forced on, it costs Noon-6 and Noon-8 7–9% at one worker
    /// (`research/1273-lane31-default/`), and this pass has no per-batch rule.
    pub prime31_lane: bool,
    /// #1409: run a structured batch's serial forward pass in the 64-bit lane (`u128` cells, one
    /// reduction per column; see [`crate::linalg::lane`]) when the field offers it, a prime from
    /// 2^32 up such as Goldilocks, and the backend is [`Backend::Adaptive`]. The echelon form is
    /// the same entry for entry. Off at every preset.
    pub prime64_lane: bool,
    /// #1308: with [`prime31_lane`](Self::prime31_lane) or [`prime64_lane`](Self::prime64_lane)
    /// set, a batch's serial forward pass takes the lane only when the batch before it did at
    /// least this many row operations per matrix row. A run's first batch then never does.
    /// Putting pivots in lane form is a pass over them, which only rows that are reduced many
    /// times repay: Noon does a few operations per row, Katsura and dense MQ hundreds. `0` admits
    /// every batch.
    pub forward_lane_min_reuse: usize,
    /// #945, #1123: under [`GradedEngine::Adaptive`], set `SigF4Options::small_prime_lane` on the
    /// signature engine the dispatcher runs: its batches reduce in `u32` delayed-reduction lanes
    /// when the field is a prime at most [`crate::linalg::lane::MAX_LANE_PRIME`]. Conventional F4
    /// does not read it.
    ///
    /// Off at every preset.
    pub small_prime_lane: bool,
    /// #1123: the signature engine uses either lane only on a batch with at least this many matrix
    /// entries, targets and reducers together; smaller batches stay on the field route. `0`
    /// admits every batch. Passed to `SigF4Options::lane_min_entries` under Adaptive.
    pub lane_min_entries: usize,

    /// #1273: under [`GradedEngine::Adaptive`], set `SigF4Options::prime31_lane` on the signature
    /// engine the dispatcher runs, for a prime between [`crate::linalg::lane::MAX_LANE_PRIME`] and
    /// 2^31. Each batch takes the lane or not by the engine's reuse rule
    /// (`SigF4Options::prime31_lane_min_reuse`), and the basis is unchanged. Conventional F4
    /// ignores it.
    ///
    /// On at [`recommended`](Self::recommended); off at [`baseline`](Self::baseline).
    pub signature_prime31_lane: bool,
    /// #1408: under [`GradedEngine::Adaptive`], set `SigF4Options::prime64_lane` on the signature
    /// engine the dispatcher runs, for a prime from 2^32 up whose field offers the 64-bit lane
    /// (`u128` cells; see [`crate::linalg::lane`]). Each batch takes the lane or not by the
    /// engine's reuse rule (`SigF4Options::prime64_lane_min_reuse`), and the basis is unchanged.
    /// Conventional F4 ignores it.
    ///
    /// Off at every preset.
    pub signature_prime64_lane: bool,
    /// #1240: under [`GradedEngine::Adaptive`], set `SigF4Options::id_terms` on the signature
    /// engine the dispatcher runs: each signature-basis term is held as a monomial-table id and a
    /// coefficient. The basis and every batch are unchanged. Conventional F4 ignores it.
    ///
    /// On at every preset; off restores the full terms.
    pub signature_id_terms: bool,
    /// #1415: under [`GradedEngine::Adaptive`], set `SigF4Options::shared_coefficients` on the
    /// signature engine the dispatcher runs: a reducer row is its columns and a reference to its
    /// basis element's coefficients, not a copy of them. The basis and every batch are
    /// unchanged. It needs [`signature_id_terms`](Self::signature_id_terms). Conventional F4
    /// ignores it.
    ///
    /// Off at every preset.
    pub signature_shared_coefficients: bool,

    /// #1184's opt-in Monte Carlo zero skipping on conventional F4. See
    /// [`MonteCarloZeros`](super::monte_carlo::MonteCarloZeros).
    ///
    /// `None` at every preset. Only [`f4_monte_carlo`](super::f4_monte_carlo) accepts `Some`; the
    /// exact entry points refuse it with [`F4Error::InvalidOptions`], so a probabilistic basis is
    /// never returned where an exact one is promised.
    pub monte_carlo: Option<super::monte_carlo::MonteCarloZeros>,
}

impl F4Options {
    /// The configuration the preceding milestone measured: every optimization off.
    ///
    /// Named permanently, and separately from [`F4Options::default`], so that a comparison against
    /// the baseline stays possible after the default moves. An ablation study whose reference is
    /// "the default" measures something that changes underneath it.
    pub fn baseline() -> Self {
        Self {
            max_pairs_per_batch: None,
            max_matrix_rows: 200_000,
            max_matrix_columns: 200_000,
            max_live_nonzeros: 20_000_000,
            max_live_bytes: 320_000_000,
            max_batches: None,
            max_wall_time: None,
            max_basis_elements: None,
            elimination: Backend::Sparse,
            reduction: ReductionStrategy::Unstructured,
            reducer_selection: ReducerSelection::FirstApplicable,
            criteria: PairCriteria::PRODUCT_ONLY,
            schedule: PairSchedule::DegreeThenLcm,
            hilbert: HilbertSelection::Off,
            certify: false,
            max_certify_time: None,
            reducer_cache: CacheMode::Off,
            measure_stages: false,
            measure_divmask: false,
            count_interreduction: false,
            interreduction: InterreductionRoute::Division,
            tail_only_interreduction: false,
            reduce_batch_rows: false,
            profile_degrees: false,
            gf2_elimination: Gf2Elimination::Generic,
            parallel_forward: ParallelForward::Serial,
            batch_order: BatchOrder::Forward,
            promote_first: false,
            pair_multiples: PairMultiples::Every,
            parallel_symbolic: ParallelSymbolic::Serial,
            graded_engine: GradedEngine::Conventional,
            prime31_lane: false,
            prime64_lane: false,
            forward_lane_min_reuse: Self::FORWARD_LANE_MIN_REUSE,
            small_prime_lane: false,
            lane_min_entries: 0,
            signature_prime31_lane: false,
            signature_prime64_lane: false,
            signature_id_terms: true,
            signature_shared_coefficients: false,
            monte_carlo: None,
        }
    }

    /// [`forward_lane_min_reuse`](Self::forward_lane_min_reuse) at every preset (#1308).
    pub const FORWARD_LANE_MIN_REUSE: usize = 40;

    /// The lane a structured batch's serial forward pass runs in, if
    /// [`prime31_lane`](Self::prime31_lane) or [`prime64_lane`](Self::prime64_lane) asks for one,
    /// the field and backend admit it, and `previous`, the last batch's row operations and
    /// matrix rows, meets [`forward_lane_min_reuse`](Self::forward_lane_min_reuse).
    pub(crate) fn forward_lane<F: FiniteField>(
        &self,
        previous: Option<(usize, usize)>,
    ) -> Option<crate::linalg::lane::Lane<F>> {
        let reused = match previous {
            None => self.forward_lane_min_reuse == 0,
            Some((operations, rows)) => {
                operations >= self.forward_lane_min_reuse.saturating_mul(rows)
            }
        };
        if self.elimination != Backend::Adaptive || !reused {
            return None;
        }
        let narrow = self.prime31_lane.then(F::prime31_lane).flatten();
        narrow.or_else(|| self.prime64_lane.then(F::prime64_lane).flatten())
    }

    /// Every strategy the milestone's measurements justified.
    ///
    /// Structured elimination, all pair criteria, and the dense accumulator. This is what
    /// [`F4Options::default`] is, and it is named separately so that a caller can say which
    /// configuration it meant rather than inheriting whatever the default becomes next.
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
            max_live_nonzeros: 187_500_000,
            max_live_bytes: 3_000_000_000,
            elimination: Backend::Adaptive,
            reduction: ReductionStrategy::Structured,
            criteria: PairCriteria::ALL,
            // #575 moved both of these together, because neither is worth much without the
            // other and the pair is worth more than the sum of their parts suggests. See
            // `InterreductionRoute` and `Self::reduce_batch_rows`.
            reduce_batch_rows: true,
            interreduction: InterreductionRoute::ByOrder,
            gf2_elimination: Gf2Elimination::Auto,
            // #752: 3.8-4.0x complete F4 on MQ10 and 1.5-4.3x on held-out families, small
            // controls within 3.5% and RSS within 1.24x of serial. Sixteen, not the machine,
            // because 62 workers cost 1.35x RSS for a further 12%.
            parallel_forward: ParallelForward::Auto { max_workers: 16 },
            pair_multiples: PairMultiples::Distinct,
            // #861: 0.74-0.81x complete F4 at 16 workers on Eco-12, MQ11, MQ10 and Katsura-11,
            // small tasks and one worker within noise, peak RSS within 1.08x, bases identical.
            parallel_symbolic: ParallelSymbolic::Auto { max_workers: 16 },
            // #1273: see `research/1273-lane31-default/`.
            signature_prime31_lane: true,
            ..Self::baseline()
        }
    }

    /// Bytes one live matrix entry over `F` occupies.
    ///
    /// A [`SparseRow`](crate::linalg::sparse::SparseRow) holds `Vec<(usize, F)>`, so this is the
    /// pair's size — including any padding the field's alignment forces, which is why it is
    /// `size_of::<(usize, F)>()` and not `8 + size_of::<F>()`.
    pub fn bytes_per_entry<F: FiniteField>() -> usize {
        size_of::<(usize, F)>()
    }

    /// The live entries this configuration admits over `F`.
    ///
    /// The smaller of [`max_live_nonzeros`](Self::max_live_nonzeros) and what
    /// [`max_live_bytes`](Self::max_live_bytes) pays for. One number, so construction and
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
    /// as one rather than dividing by zero. [`budget_pressure`](super::F4Statistics::budget_pressure)
    /// rejects that case before it gets here.
    pub fn live_entry_allowance_for(&self, bytes_per_entry: usize) -> usize {
        self.max_live_nonzeros
            .min(self.max_live_bytes / bytes_per_entry.max(1))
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
        self.max_live_bytes = bytes;
        self.max_live_nonzeros = bytes / Self::bytes_per_entry::<F>();
        self
    }

    /// Both live budgets set to the same quantity of memory, stated in entries.
    ///
    /// [`with_live_budget`](Self::with_live_budget) from the other direction, which is the
    /// direction the run #322 was filed from came at it: the caller thought in entries, raised
    /// `max_live_nonzeros` alone, and was refused at the old limit.
    pub fn with_live_entries<F: FiniteField>(mut self, entries: usize) -> Self {
        self.max_live_nonzeros = entries;
        self.max_live_bytes = entries.saturating_mul(Self::bytes_per_entry::<F>());
        self
    }

    /// Whether [`max_live_bytes`](Self::max_live_bytes) is the budget that binds over `F`.
    ///
    /// Strictly smaller, so that when the two budgets describe the same quantity the older error
    /// is the one reported and a figure recorded against it keeps its meaning.
    pub fn bytes_bind_first<F: FiniteField>(&self) -> bool {
        self.bytes_bind_first_for(Self::bytes_per_entry::<F>())
    }

    /// [`bytes_bind_first`](Self::bytes_bind_first) for a caller holding the entry width rather
    /// than the field type. See [`live_entry_allowance_for`](Self::live_entry_allowance_for).
    pub fn bytes_bind_first_for(&self, bytes_per_entry: usize) -> bool {
        self.live_entry_allowance_for(bytes_per_entry) < self.max_live_nonzeros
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
                limit: self.max_live_bytes,
            }
        } else {
            F4Error::TooManyNonzeros {
                nonzeros,
                limit: self.max_live_nonzeros,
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

    /// [`F4Options::max_wall_time`] or [`F4Options::max_certify_time`] elapsed. **Never rankable
    /// against a [`Self::Resource`] stop.**
    Time,

    /// Invalid options or an explicit observer stop, rather than a resource outcome.
    Caller,

    /// The computation finished and its basis failed [`F4Options::certify`]. Reaching this would be
    /// a defect in this crate, not a resource outcome.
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
    /// [`F4Options::max_live_bytes`] is the budget that binds for the field in use, so the two are
    /// never both plausible for one failure. `bytes` is the exact construction demand or the
    /// live count at an elimination crossing, times `size_of::<(usize, F)>()` (saturating).
    TooManyLiveBytes { bytes: usize, limit: usize },

    /// The computation did not finish within the allowed number of batches.
    TooManyBatches { limit: usize },

    /// The computation did not finish within [`F4Options::max_wall_time`].
    ///
    /// **Not a resource bound.** [`Self::stop_kind`] reports [`StopKind::Time`], which is how a
    /// consumer keeps it out of a comparison against an entry or byte count: those are facts about
    /// a system and reproduce on any machine, and this is a fact about one machine under one load.
    ///
    /// `degree` is the selection degree of the batch the budget was noticed at — the batch had not
    /// been reduced, so it is the degree the computation *reached*, one above the highest it
    /// completed. The group-B counters that describe the work are **not** carried here; they are in
    /// the [`F4Statistics`](super::F4Statistics) that
    /// [`f4_reported`](crate::grobner::f4_reported) and
    /// [`f4_observed_reported`](crate::grobner::f4_observed_reported) return beside the `Result`,
    /// which is the whole point of a cooperative stop over an abandoned thread: the counters
    /// survive because the function returns.
    ///
    /// `elapsed_millis` is at least `budget_millis`, and may exceed it by a whole batch: the check
    /// is between batches, so a batch already in progress runs to completion. Both are reported so
    /// the overshoot is visible rather than inferred.
    TimeBudgetExceeded {
        degree: u64,
        elapsed_millis: u64,
        budget_millis: u64,
    },

    /// [`F4Options::max_wall_time`] elapsed during **final interreduction**, after the batch loop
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

    /// The options cannot be satisfied by any computation.
    InvalidOptions { reason: &'static str },

    /// The computation finished and the basis failed its independent check.
    ///
    /// Not a crossed limit, and the one variant that is not. It exists so that
    /// [`F4Options::certify`] has somewhere to report to **without** a code path that returns a
    /// basis which failed: the enum still has no variant meaning "finished but incomplete", and
    /// this one means "finished, checked, and the check said no" — which is a refusal, not a
    /// partial answer.
    ///
    /// Reaching it would be a defect rather than a resource outcome: no strategy in this crate
    /// discards a critical pair on heuristic grounds. It is wired up because a correctness claim
    /// that cannot fail is not a check.
    CertificationFailed { reason: &'static str },

    /// [`F4Options::max_certify_time`] elapsed before the check reached a verdict.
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
            | Self::TooManyBasisElements { .. } => StopKind::Resource,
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
            Self::TooManyBatches { .. } => "max_batches",
            Self::TooManyBasisElements { .. } => "max_basis_elements",
            Self::TimeBudgetExceeded { .. } | Self::InterreductionTimeBudgetExceeded { .. } => {
                "max_wall_time"
            }
            Self::InvalidOptions { .. } => "invalid_options",
            Self::StoppedByObserver => "observer",
            Self::CertificationFailed { .. } => "certification",
            Self::CertificationTimeBudgetExceeded { .. } => "max_certify_time",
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
    use super::{F4Error, F4Options, ReducerSelection, ReductionStrategy};
    use crate::{
        fields::{Bls12_381Fr, Bn254Fr, Zp18446744073709551557},
        grobner::{f4::symbolic::CacheMode, pairs::PairCriteria},
        linalg::echelon::Backend,
    };

    /// The width every figure in M16 was measured at, and the width the two budgets agree over.
    type Narrow = Zp18446744073709551557;

    /// The defaults leave the batch size and the overall limits unbounded.
    #[test]
    fn test_defaults() {
        let options = F4Options::default();
        assert_eq!(options.max_pairs_per_batch, None);
        assert_eq!(options.max_batches, None);
        assert_eq!(options.max_basis_elements, None);
        assert!(options.max_matrix_rows > 0);
        assert!(options.max_matrix_columns > 0);
        assert!(options.max_live_nonzeros > 0);
        assert!(options.max_live_bytes > 0);
    }

    // Recommended budgets leave at least 25% room above the measured reduced-row envelope.
    #[test]
    fn test_recommended_live_budget_covers_the_measured_reduced_row_envelope() {
        let options = F4Options::recommended();
        let measured_peak = 24_011_204usize;
        assert!(options.live_entry_allowance::<Narrow>() >= measured_peak * 5 / 4);
        assert_eq!(options.max_live_bytes, options.max_live_nonzeros * 16);
        assert_eq!(F4Options::baseline().max_live_nonzeros, 20_000_000);
        assert_eq!(F4Options::baseline().max_live_bytes, 320_000_000);
    }

    /// #1186: the recommended live budget is 3 GB and 187.5 million entries, at least 20% above the
    /// largest charge among the limit-only rows it admits, and the baseline keeps its own.
    #[test]
    fn test_recommended_live_budget_admits_the_limit_only_rows() {
        let options = F4Options::recommended();
        assert_eq!(options.max_live_bytes, 3_000_000_000);
        assert_eq!(options.max_live_nonzeros, 187_500_000);
        // Dense MQ14 (`mq-full-14-s0`) over a 64-bit field: the largest admitted charge.
        let largest_admitted_charge = 2_318_108_944usize;
        assert!(options.max_live_bytes >= largest_admitted_charge / 5 * 6);
        assert_eq!(F4Options::baseline().max_live_nonzeros, 20_000_000);
        assert_eq!(F4Options::baseline().max_live_bytes, 320_000_000);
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
        assert_eq!(options.elimination, Backend::Adaptive);
        assert_eq!(options.reduction, ReductionStrategy::Structured);
        assert_eq!(options.criteria, PairCriteria::ALL);
        // Rejected by measurement: a smaller multiplier enlarges the closure, and caching a
        // multiple's terms costs more than rebuilding them even at a 95% repetition rate.
        assert_eq!(options.reducer_selection, ReducerSelection::FirstApplicable);
        assert_eq!(options.reducer_cache, CacheMode::Off);
        // The shipping path still contains no timing.
        assert!(!options.measure_stages);
        // The recommended live allowance also covers the measured reduced-row envelope.
        assert_eq!(options.max_live_nonzeros, 187_500_000);
        assert_eq!(
            options.max_matrix_rows,
            F4Options::baseline().max_matrix_rows
        );
    }

    /// Every strategy field starts at the baseline value, and timing starts off.
    #[test]
    fn test_baseline_selects_no_optimization() {
        let options = F4Options::baseline();
        assert_eq!(options.elimination, Backend::Sparse);
        assert_eq!(options.reduction, ReductionStrategy::Unstructured);
        assert_eq!(options.reducer_selection, ReducerSelection::FirstApplicable);
        assert_eq!(options.criteria, PairCriteria::PRODUCT_ONLY);
        assert_eq!(options.reducer_cache, CacheMode::Off);
        assert!(
            !options.measure_stages,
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
                            elimination,
                            reduction,
                            reducer_selection,
                            criteria,
                            reducer_cache: CacheMode::Count,
                            measure_stages: true,
                            ..F4Options::baseline()
                        };
                        assert_eq!(options.elimination, elimination);
                        assert_eq!(options.reduction, reduction);
                        assert_eq!(options.reducer_selection, reducer_selection);
                        assert_eq!(options.criteria, criteria);
                        // The budgets are untouched by a strategy choice.
                        assert_eq!(
                            options.max_live_nonzeros,
                            F4Options::baseline().max_live_nonzeros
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
            max_pairs_per_batch: Some(4),
            ..F4Options::default()
        };
        assert_eq!(options.max_pairs_per_batch, Some(4));
        assert_eq!(
            options.max_matrix_rows,
            F4Options::default().max_matrix_rows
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
            options.max_live_bytes,
            options.max_live_nonzeros * F4Options::bytes_per_entry::<Narrow>()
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
            max_live_nonzeros: 800_000_000,
            ..F4Options::default()
        };
        assert_eq!(
            lifted.live_entry_allowance::<Narrow>(),
            default.live_entry_allowance::<Narrow>(),
            "lifting one knob must not change the effective limit when the other binds"
        );
        assert!(lifted.bytes_bind_first::<Narrow>());
        assert_eq!(
            lifted.entry_budget_error::<Narrow>(default.max_live_nonzeros + 112),
            F4Error::TooManyLiveBytes {
                bytes: (default.max_live_nonzeros + 112) * 16,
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
            assert_eq!(narrow.max_live_bytes, bytes);
            assert_eq!(narrow.live_entry_allowance::<Narrow>(), bytes / 16);
            assert_eq!(narrow.max_live_nonzeros, bytes / 16);
            assert!(
                !narrow.bytes_bind_first::<Narrow>(),
                "the two must describe the same quantity, so neither binds first"
            );

            // The same bytes over a 40-byte entry is a different entry count, which is the whole
            // reason the derivation has to know the field.
            let wide = F4Options::default().with_live_budget::<Bn254Fr>(bytes);
            assert_eq!(wide.max_live_nonzeros, bytes / 40);
            assert_eq!(wide.live_entry_allowance::<Bn254Fr>(), bytes / 40);
        }
    }

    /// `with_live_entries` is the same consistency from the other direction, the victim's own.
    #[test]
    fn test_one_live_budget_in_entries_sets_the_byte_budget_to_match() {
        let lifted = F4Options::default().with_live_entries::<Narrow>(200_000_000);
        assert_eq!(lifted.max_live_nonzeros, 200_000_000);
        assert_eq!(lifted.max_live_bytes, 200_000_000 * 16);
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
            options.max_live_bytes
        );
    }

    /// The allowance is the smaller of the two budgets, whichever that is.
    #[test]
    fn test_the_allowance_is_the_smaller_budget() {
        let entries_bind = F4Options {
            max_live_nonzeros: 100,
            max_live_bytes: 320_000_000,
            ..F4Options::default()
        };
        assert_eq!(entries_bind.live_entry_allowance::<Narrow>(), 100);
        assert!(!entries_bind.bytes_bind_first::<Narrow>());

        let bytes_bind = F4Options {
            max_live_nonzeros: usize::MAX,
            max_live_bytes: 1_600,
            ..F4Options::default()
        };
        assert_eq!(bytes_bind.live_entry_allowance::<Narrow>(), 100);
        assert!(bytes_bind.bytes_bind_first::<Narrow>());

        // A budget that does not pay for one whole entry admits none, rather than rounding up to
        // one and allocating memory it did not grant.
        let starved = F4Options {
            max_live_bytes: 15,
            ..F4Options::default()
        };
        assert_eq!(starved.live_entry_allowance::<Narrow>(), 0);
    }

    // Policy text quotes the binding allowance for historical narrow and current wide-field limits.
    #[test]
    fn test_the_policy_prose_states_the_budget_that_binds() {
        let scoreboard = F4Options {
            max_live_bytes: 400_000_000,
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
            max_live_bytes: 400_000_000,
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
                max_live_bytes: 400_000_000,
                ..F4Options::default()
            },
            F4Options {
                max_live_nonzeros: usize::MAX,
                max_live_bytes: 1_600,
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
            max_live_nonzeros: 100,
            max_live_bytes: 320_000_000,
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
            max_live_nonzeros: usize::MAX,
            max_live_bytes: 1_600,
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
            max_live_nonzeros: usize::MAX,
            max_live_bytes: 16,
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
        use super::clamp_workers;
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
        assert_eq!(options.parallel_symbolic.workers(), 16.min(cpus));
        assert_eq!(
            options.parallel_forward.workers(1_000_000, usize::MAX / 2),
            16.min(cpus)
        );
        assert_eq!(ParallelSymbolic::Auto { max_workers: 0 }.workers(), cpus);
        assert_eq!(
            ParallelForward::Auto { max_workers: 0 }.workers(1_000_000, usize::MAX / 2),
            cpus
        );
    }
}
