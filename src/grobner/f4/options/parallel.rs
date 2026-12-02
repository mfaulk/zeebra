//! `F4Parallel`: which stages may use worker threads.

/// Whether a batch's forward elimination runs on worker threads (#752).
///
/// Applies to [`ReductionStrategy::Structured`] with [`Backend::Adaptive`], over a field whose
/// [`FiniteField::concurrent_elimination`] provides a handle; anywhere else a batch is serial
/// whatever this says. Workers discover pivots concurrently against the reducer block and publish
/// each once, immutably, so the echelon rows differ from the serial ones but the pivot columns and
/// every candidate after [`F4Reduction::reduce_batch_rows`] do not: **the basis is identical**.
///
/// A dispatch that would cross the live-entry budget — workers reserve two full-width rows each —
/// falls back to the serial kernel on the untouched matrix, so selecting parallelism never refuses
/// a computation serial elimination admits.
///
/// A dispatched batch reports that reservation as its peak, so
/// [`F4Statistics::max_live_nonzeros`] is an upper bound that depends on thread timing and can
/// differ between runs; pin peaks under
/// [`ParallelForward::Serial`]. Process RSS rises with workers — 1.19x serial at sixteen on MQ10,
/// 1.35x at 62 — which is why [`F4Options::recommended`] caps them at sixteen.
///
/// [`Backend::Adaptive`]: crate::linalg::echelon::Backend::Adaptive
/// [`F4Options::recommended`]: crate::grobner::F4Options::recommended
/// [`F4Reduction::reduce_batch_rows`]: crate::grobner::F4Reduction::reduce_batch_rows
/// [`F4Statistics::max_live_nonzeros`]: crate::grobner::f4::F4Statistics::max_live_nonzeros
/// [`FiniteField::concurrent_elimination`]: crate::FiniteField::concurrent_elimination
/// [`ReductionStrategy::Structured`]: crate::grobner::ReductionStrategy::Structured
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
/// budget, and checked against [`F4Limits::max_wall_time`] and an observer's stop at every step
/// boundary. Batches under a reducer cache, and fields that cannot be shared across threads, take
/// the serial closure.
///
/// [`F4Limits::max_wall_time`]: crate::grobner::F4Limits::max_wall_time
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

/// Which stages may use worker threads.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct F4Parallel {
    /// Whether forward elimination may use worker threads. See [`ParallelForward`].
    ///
    /// `Auto { max_workers: 16 }` at [`recommended`](Self::recommended);
    /// [`ParallelForward::Serial`] at [`baseline`](Self::baseline).
    pub forward: ParallelForward,

    /// Whether symbolic preprocessing interns on worker threads. See [`ParallelSymbolic`].
    ///
    /// `Auto { max_workers: 16 }` at [`recommended`](Self::recommended);
    /// [`ParallelSymbolic::Serial`] at [`baseline`](Self::baseline).
    pub symbolic: ParallelSymbolic,
}

impl F4Parallel {
    /// This group at [`F4Options::baseline`].
    ///
    /// [`F4Options::baseline`]: crate::grobner::F4Options::baseline
    pub fn baseline() -> Self {
        Self {
            forward: ParallelForward::Serial,
            symbolic: ParallelSymbolic::Serial,
        }
    }

    /// This group at [`F4Options::recommended`].
    ///
    /// [`F4Options::recommended`]: crate::grobner::F4Options::recommended
    pub fn recommended() -> Self {
        Self {
            // #752: 3.8-4.0x complete F4 on MQ10 and 1.5-4.3x on held-out families, small
            // controls within 3.5% and RSS within 1.24x of serial. Sixteen, not the machine,
            // because 62 workers cost 1.35x RSS for a further 12%.
            forward: ParallelForward::Auto { max_workers: 16 },
            // #861: 0.74-0.81x complete F4 at 16 workers on Eco-12, MQ11, MQ10 and Katsura-11,
            // small tasks and one worker within noise, peak RSS within 1.08x, bases identical.
            symbolic: ParallelSymbolic::Auto { max_workers: 16 },
        }
    }
}

impl Default for F4Parallel {
    /// [`recommended`](Self::recommended).
    fn default() -> Self {
        Self::recommended()
    }
}
