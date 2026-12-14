//! Limits derived from one memory ceiling (#1730). Every share and per-unit byte cost is in this
//! file, and `docs/guide/f4.md`, *Limits from a memory ceiling*, states the derivation.
//!
//! The derived caps bound what one batch may add; the basis, the pair queue and allocator slack
//! are bounded by no cap, so [`ResourcePolicy::resident_limit`] is checked against the process's
//! resident size between batches, and by a [`ResidentWatch`] at the stop points of final
//! interreduction and at a conversion's safe points (#1744).

use std::{
    sync::{
        atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering},
        OnceLock,
    },
    time::{Duration, Instant},
};

use super::f4::{F4Error, F4Limits, F4Options};
use super::fglm::{largest_quotient_dimension_within, BorderBatch, ClosureRows, FglmOptions};
use super::sigf4::SigF4Options;

/// Bytes of a monomial the derivation prices: 32 `u32` exponents. A system over more variables
/// holds more per row and per column than the caps assume, and the resident check covers it.
const MONOMIAL_BYTES: usize = 128;

/// A conventional F4 row outside its charged entries: `PreprocessedRow` (a multiplier, a basis
/// index and a kind) held by the preprocessing result and by the matrix, the row's entry in the
/// leading-monomial set, and its `SparseRow` header.
const CONVENTIONAL_ROW_BYTES: usize = 2 * (MONOMIAL_BYTES + 16) + MONOMIAL_BYTES + 24;

/// A conventional F4 column: its monomial in the interned set, the column vector, the
/// monomial-to-column map and one construction temporary, and the map's index.
const CONVENTIONAL_COLUMN_BYTES: usize = 4 * MONOMIAL_BYTES + 8;

/// A signature-engine row outside its charged entries: a signature, a multiplier and a source,
/// and the header of its handle vector.
const SIGNATURE_ROW_BYTES: usize = 2 * MONOMIAL_BYTES + 16 + 24;

/// A signature-engine column: its monomial in the column vector and in the monomial table, the
/// table's hash and identifier, and its column identifier.
const SIGNATURE_COLUMN_BYTES: usize = 2 * MONOMIAL_BYTES + 16 + 4;

/// The smallest live matrix entry, `(usize, F)` over a field of at most eight bytes.
const ENTRY_BYTES: usize = 16;

/// A border batch's closure column outside its reducer entries (#1778): the build map's monomial
/// and reducer multiple, the column vector's monomial, the monomial-to-column map, a row header
/// and a reduction-buffer cell, with each map priced at twice its entries. The figure
/// `fglm::batch::closure_bytes` computes for 32 variables.
const CLOSURE_COLUMN_BYTES: usize = 7 * MONOMIAL_BYTES + 84;

/// The resource a typed stop names.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum ExhaustedResource {
    /// [`F4Limits::max_matrix_rows`], on either engine.
    MatrixRows,
    /// [`F4Limits::max_matrix_columns`], on either engine.
    MatrixColumns,
    /// [`F4Limits::max_live_nonzeros`].
    LiveEntries,
    /// [`F4Limits::max_live_bytes`].
    LiveBytes,
    /// The process's resident size against [`F4Limits::memory_ceiling`] or
    /// [`FglmOptions::memory_ceiling`].
    ResidentMemory,
    /// [`F4Limits::max_batches`].
    Batches,
    /// [`F4Limits::max_basis_elements`].
    BasisElements,
    /// The total degree a monomial exponent can hold.
    MonomialDegree,
    /// [`FglmOptions::max_quotient_dimension`].
    QuotientDimension,
    /// [`FglmOptions::max_operator_entries`] or [`FglmOptions::max_operator_bytes`].
    OperatorStorage,
    /// [`FglmOptions::max_span_entries`] or [`FglmOptions::max_span_bytes`].
    SpanStorage,
    /// A [`BorderBatch`](super::fglm::BorderBatch) limit.
    BorderBatch,
}

impl ExhaustedResource {
    /// A stable name for a record or a message.
    pub fn name(self) -> &'static str {
        match self {
            Self::MatrixRows => "matrix_rows",
            Self::MatrixColumns => "matrix_columns",
            Self::LiveEntries => "live_entries",
            Self::LiveBytes => "live_bytes",
            Self::ResidentMemory => "resident_memory",
            Self::Batches => "batches",
            Self::BasisElements => "basis_elements",
            Self::MonomialDegree => "monomial_degree",
            Self::QuotientDimension => "quotient_dimension",
            Self::OperatorStorage => "operator_storage",
            Self::SpanStorage => "span_storage",
            Self::BorderBatch => "border_batch",
        }
    }
}

impl std::fmt::Display for ExhaustedResource {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

/// The limits a stated memory ceiling pays for.
///
/// One eighth of the ceiling is the live budget, one sixteenth each the per-row and per-column
/// bookkeeping of a batch matrix, and the remaining three quarters are left to what no cap
/// bounds; [`resident_limit`](Self::resident_limit) is that remainder. Conversion runs after
/// the basis, so its operators and dense blocks take an eighth each of the same ceiling; asked
/// for with [`border_batch`](Self::border_batch), the border batches' closures, live while the
/// operators are built, take a quarter.
///
/// ```
/// use zeebra::grobner::{F4Options, ResourcePolicy};
///
/// let policy = ResourcePolicy::from_memory_ceiling(32 << 30);
/// let options = F4Options::default().with_memory_ceiling(32 << 30);
/// assert_eq!(options.limits.max_live_bytes, policy.live_bytes());
/// assert_eq!(options.limits.max_matrix_rows, policy.matrix_rows());
/// assert_eq!(options.limits.memory_ceiling, Some(32 << 30));
/// ```
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ResourcePolicy {
    memory_ceiling: usize,
}

impl ResourcePolicy {
    /// The policy for a process that may hold `bytes` resident.
    pub const fn from_memory_ceiling(bytes: usize) -> Self {
        Self {
            memory_ceiling: bytes,
        }
    }

    /// The ceiling as stated, in bytes.
    pub const fn memory_ceiling(&self) -> usize {
        self.memory_ceiling
    }

    /// [`F4Limits::max_live_bytes`]: an eighth of the ceiling.
    pub const fn live_bytes(&self) -> usize {
        self.memory_ceiling / 8
    }

    /// [`F4Limits::max_live_nonzeros`]: the live bytes over a 16-byte entry, so the bytes bind
    /// at every field width.
    pub const fn live_entries(&self) -> usize {
        self.live_bytes() / ENTRY_BYTES
    }

    /// The bytes one side of a batch matrix may hold outside its entries: a sixteenth.
    const fn matrix_side_bytes(&self) -> usize {
        self.memory_ceiling / 16
    }

    /// [`F4Limits::max_matrix_rows`] for conventional F4.
    pub const fn matrix_rows(&self) -> usize {
        self.matrix_side_bytes() / CONVENTIONAL_ROW_BYTES
    }

    /// [`F4Limits::max_matrix_columns`] for conventional F4.
    pub const fn matrix_columns(&self) -> usize {
        self.matrix_side_bytes() / CONVENTIONAL_COLUMN_BYTES
    }

    /// The signature engine's row cap, from its own row cost.
    pub const fn signature_matrix_rows(&self) -> usize {
        self.matrix_side_bytes() / SIGNATURE_ROW_BYTES
    }

    /// The signature engine's column cap, from its own column cost.
    pub const fn signature_matrix_columns(&self) -> usize {
        self.matrix_side_bytes() / SIGNATURE_COLUMN_BYTES
    }

    /// The resident size a batch may start at: the ceiling less the live budget and both matrix
    /// sides, so that a batch which then fills all three stays under the ceiling.
    pub const fn resident_limit(&self) -> usize {
        self.memory_ceiling - self.live_bytes() - 2 * self.matrix_side_bytes()
    }

    /// Under [`SignatureTuning::resident_live_share`](super::sigf4::SignatureTuning): the
    /// resident size at which the signature engine's elimination stops, read while the batch
    /// runs. A sixteenth of the ceiling is left for what is allocated between two reads.
    pub const fn watched_resident_limit(&self) -> usize {
        self.memory_ceiling - self.memory_ceiling / 16
    }

    /// Under the same switch, the resident size a signature batch may start at: the watched
    /// limit less both matrix sides, which symbolic preprocessing fills between reads.
    pub const fn watched_batch_limit(&self) -> usize {
        self.watched_resident_limit() - 2 * self.matrix_side_bytes()
    }

    /// [`FglmOptions::max_operator_bytes`]: an eighth of the ceiling.
    pub const fn operator_bytes(&self) -> usize {
        self.memory_ceiling / 8
    }

    /// [`FglmOptions::max_operator_entries`]: the operator bytes over a 16-byte entry.
    pub const fn operator_entries(&self) -> usize {
        self.operator_bytes() / ENTRY_BYTES
    }

    /// [`FglmOptions::max_span_bytes`]: an eighth of the ceiling.
    pub const fn span_bytes(&self) -> usize {
        self.memory_ceiling / 8
    }

    /// [`FglmOptions::max_span_entries`]: the span bytes over an 8-byte cell.
    pub const fn span_entries(&self) -> usize {
        self.span_bytes() / 8
    }

    /// [`BorderBatch::max_live_bytes`](super::fglm::BorderBatch::max_live_bytes) under
    /// [`Self::border_batch`]: a quarter of the ceiling, for the closures the border batches hold
    /// at once while the operators are built.
    pub const fn border_bytes(&self) -> usize {
        self.memory_ceiling / 4
    }

    /// [`BorderBatch::max_nonzeros`](super::fglm::BorderBatch::max_nonzeros): half the border
    /// bytes over a 16-byte entry, so one closure at both this and the column cap fits them.
    pub const fn border_entries(&self) -> usize {
        self.border_bytes() / 2 / ENTRY_BYTES
    }

    /// [`BorderBatch::max_columns`](super::fglm::BorderBatch::max_columns) and
    /// [`BorderBatch::max_reducer_rows`](super::fglm::BorderBatch::max_reducer_rows), since a
    /// closure has at most one reducer row a column: the other half of the border bytes over a
    /// closure column's cost.
    pub const fn border_columns(&self) -> usize {
        self.border_bytes() / 2 / CLOSURE_COLUMN_BYTES
    }

    /// [`FglmOptions::max_quotient_dimension`]: the next power of two at or above the largest
    /// dimension whose dense blocks fit [`span_entries`](Self::span_entries), as
    /// [`RECOMMENDED_MAX_QUOTIENT_DIMENSION`](super::fglm::RECOMMENDED_MAX_QUOTIENT_DIMENSION)
    /// is derived from the recommended span budget.
    pub fn quotient_dimension(&self) -> usize {
        largest_quotient_dimension_within(self.span_entries())
            .checked_next_power_of_two()
            .unwrap_or(usize::MAX)
    }

    /// `limits` with the live budget and the matrix caps derived, and the ceiling recorded. The
    /// batch, wall-time and basis-size limits are kept.
    pub fn f4_limits(&self, limits: F4Limits) -> F4Limits {
        F4Limits {
            max_matrix_rows: self.matrix_rows(),
            max_matrix_columns: self.matrix_columns(),
            max_live_nonzeros: self.live_entries(),
            max_live_bytes: self.live_bytes(),
            memory_ceiling: Some(self.memory_ceiling),
            ..limits
        }
    }

    /// `batch` with its closure limits and the live-closure budget derived, and the closures
    /// built as [`ClosureRows::Multipliers`], the build the derivation prices (#1778). The batch
    /// size, the workers, the overflow policy and the target loop are kept.
    ///
    /// Opt-in while M42's baseline is taken: [`Self::fglm_options`] leaves the border batch as it
    /// is, and [`FglmOptions::with_border_ceiling`] is the call that applies both.
    pub fn border_batch(&self, batch: BorderBatch) -> BorderBatch {
        BorderBatch {
            max_reducer_rows: self.border_columns(),
            max_columns: self.border_columns(),
            max_nonzeros: self.border_entries(),
            max_live_bytes: self.border_bytes(),
            closure: ClosureRows::Multipliers,
            ..batch
        }
    }

    /// `options` with the quotient-dimension cap and the operator and span budgets derived, and
    /// the ceiling recorded. The strategies and the border-batch limits are kept; see
    /// [`Self::border_batch`] for those.
    pub fn fglm_options(&self, options: FglmOptions) -> FglmOptions {
        FglmOptions {
            max_quotient_dimension: self.quotient_dimension(),
            max_operator_entries: self.operator_entries(),
            max_operator_bytes: self.operator_bytes(),
            max_span_entries: self.span_entries(),
            max_span_bytes: self.span_bytes(),
            memory_ceiling: Some(self.memory_ceiling),
            ..options
        }
    }

    /// The signature engine's row and column caps for a caller's `limits`.
    ///
    /// The caller's caps are stated in conventional F4's matrices and scaled by the ratio of the
    /// two engines' caps. With a ceiling stated that ratio is the ratio of their byte costs, so
    /// untouched derived caps give exactly the derived signature caps. With none it is the ratio
    /// of the two defaults, ten (#1186).
    pub(crate) fn signature_matrix_caps(limits: &F4Limits) -> (usize, usize) {
        let (rows, columns) = match limits.memory_ceiling {
            Some(ceiling) => {
                let policy = Self::from_memory_ceiling(ceiling);
                (
                    (policy.signature_matrix_rows(), policy.matrix_rows()),
                    (policy.signature_matrix_columns(), policy.matrix_columns()),
                )
            }
            None => {
                let (conventional, signature) = (F4Options::default(), SigF4Options::default());
                (
                    (
                        signature.max_matrix_rows,
                        conventional.limits.max_matrix_rows,
                    ),
                    (
                        signature.max_matrix_columns,
                        conventional.limits.max_matrix_columns,
                    ),
                )
            }
        };
        (
            scaled(limits.max_matrix_rows, rows.0, rows.1),
            scaled(limits.max_matrix_columns, columns.0, columns.1),
        )
    }

    /// The stop for a batch about to start with the process over
    /// [`resident_limit`](Self::resident_limit), or `None` with no ceiling stated or no resident
    /// size to read.
    pub(crate) fn resident_stop(memory_ceiling: Option<usize>) -> Option<F4Error> {
        let over = Self::from_memory_ceiling(memory_ceiling?).over(batch_resident_bytes()?)?;
        Some(over.into())
    }

    /// As [`resident_stop`](Self::resident_stop) for a signature batch under
    /// [`SignatureTuning::resident_live_share`](super::sigf4::SignatureTuning), against
    /// [`watched_batch_limit`](Self::watched_batch_limit).
    pub(crate) fn watched_batch_stop(memory_ceiling: Option<usize>) -> Option<F4Error> {
        let policy = Self::from_memory_ceiling(memory_ceiling?);
        let over = policy.over_limit(batch_resident_bytes()?, policy.watched_batch_limit())?;
        Some(over.into())
    }

    /// `resident_bytes` against [`resident_limit`](Self::resident_limit).
    fn over(&self, resident_bytes: usize) -> Option<ResidentOver> {
        self.over_limit(resident_bytes, self.resident_limit())
    }

    fn over_limit(&self, resident_bytes: usize, limit: usize) -> Option<ResidentOver> {
        (resident_bytes > limit).then_some(ResidentOver {
            resident_bytes,
            limit,
            ceiling: self.memory_ceiling,
        })
    }
}

/// A resident size read over [`ResourcePolicy::resident_limit`]: the fields of
/// [`F4Error::MemoryCeilingExceeded`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ResidentOver {
    pub(crate) resident_bytes: usize,
    pub(crate) limit: usize,
    pub(crate) ceiling: usize,
}

impl From<ResidentOver> for F4Error {
    fn from(over: ResidentOver) -> Self {
        Self::MemoryCeilingExceeded {
            resident_bytes: over.resident_bytes,
            limit: over.limit,
            ceiling: over.ceiling,
        }
    }
}

/// The least time between two resident reads by one [`ResidentWatch`]. A read is one
/// `/proc/self/status`, tens of microseconds; a stop predicate is asked before every element of a
/// division interreduction and every [`SAFE_POINT_STRIDE`](super::fglm::SAFE_POINT_STRIDE)
/// iterations of a conversion loop, which can be nanoseconds apart.
const RESIDENT_READ_INTERVAL: Duration = Duration::from_millis(100);

/// The resident check for a stage that asks a stop predicate at its own granularity (#1744):
/// final interreduction, and a conversion through its [`FglmControl`](super::fglm::FglmControl).
///
/// With no ceiling [`over`](Self::over) is one load and reads nothing. With one it reads the
/// resident size on the first call and then at most once per [`RESIDENT_READ_INTERVAL`], on
/// whichever thread asks, and latches the first read over the limit.
#[derive(Debug, Default)]
pub(crate) struct ResidentWatch {
    armed: AtomicBool,
    ceiling: AtomicUsize,
    /// Reads are held to [`ResourcePolicy::watched_resident_limit`], not the resident limit.
    elimination: bool,
    /// The first resident size read over the limit; zero until then.
    latched: AtomicUsize,
    clock: OnceLock<Instant>,
    /// Milliseconds on `clock` before which no read is made.
    next_read: AtomicU64,
    #[cfg(test)]
    pinned: std::sync::Mutex<Option<std::sync::Arc<Pinned>>>,
    /// A test's time on `clock`, under which a pinned size is throttled as a real read is.
    #[cfg(test)]
    pinned_now: std::sync::Mutex<Option<Duration>>,
}

impl ResidentWatch {
    pub(crate) fn new(memory_ceiling: Option<usize>) -> Self {
        let watch = Self::default();
        watch.arm(memory_ceiling);
        watch
    }

    /// The watch a signature batch's elimination reads once its live share is spent (#1759).
    pub(crate) fn elimination(memory_ceiling: Option<usize>) -> Self {
        let watch = Self {
            elimination: true,
            ..Self::default()
        };
        watch.arm(memory_ceiling);
        watch
    }

    /// Watches `memory_ceiling` from now, forgetting any earlier ceiling and stop.
    pub(crate) fn arm(&self, memory_ceiling: Option<usize>) {
        self.ceiling
            .store(memory_ceiling.unwrap_or(0), Ordering::Relaxed);
        self.latched.store(0, Ordering::Relaxed);
        self.next_read.store(0, Ordering::Relaxed);
        // A test's pinned size is the arming thread's, and a worker's poll reads it too.
        #[cfg(test)]
        {
            *self.pinned.lock().unwrap() = PINNED_RESIDENT.with(|slot| slot.borrow().clone());
        }
        self.armed
            .store(memory_ceiling.is_some(), Ordering::Relaxed);
    }

    /// The process over the resident limit, as of the last read; reads when one is due.
    #[inline]
    pub(crate) fn over(&self) -> Option<ResidentOver> {
        if !self.armed.load(Ordering::Relaxed) {
            return None;
        }
        self.read()
    }

    /// The stop [`over`](Self::over) has already reported, without reading.
    pub(crate) fn stopped(&self) -> Option<ResidentOver> {
        let resident_bytes = self.latched.load(Ordering::Relaxed);
        if !self.armed.load(Ordering::Relaxed) || resident_bytes == 0 {
            return None;
        }
        self.against(resident_bytes)
    }

    fn against(&self, resident_bytes: usize) -> Option<ResidentOver> {
        let policy = self.policy();
        if self.elimination {
            policy.over_limit(resident_bytes, policy.watched_resident_limit())
        } else {
            policy.over(resident_bytes)
        }
    }

    fn policy(&self) -> ResourcePolicy {
        ResourcePolicy::from_memory_ceiling(self.ceiling.load(Ordering::Relaxed))
    }

    #[cold]
    fn read(&self) -> Option<ResidentOver> {
        if let Some(stopped) = self.stopped() {
            return Some(stopped);
        }
        if !self.due() {
            return None;
        }
        let over = self.against(self.resident_bytes()?)?;
        self.latched.store(over.resident_bytes, Ordering::Relaxed);
        Some(over)
    }

    /// Whether this call makes a read: the first does, and then one per interval.
    fn due(&self) -> bool {
        // Under a pinned size and no pinned time every call reads, so a test places its stop by
        // counting them.
        #[cfg(test)]
        if self.pinned.lock().unwrap().is_some() && self.pinned_now.lock().unwrap().is_none() {
            return true;
        }
        let now = millis(self.elapsed());
        let next = self.next_read.load(Ordering::Relaxed);
        now >= next
            && self
                .next_read
                .compare_exchange(
                    next,
                    now.saturating_add(millis(RESIDENT_READ_INTERVAL)),
                    Ordering::Relaxed,
                    Ordering::Relaxed,
                )
                .is_ok()
    }

    /// Time since the watch's first throttled ask.
    fn elapsed(&self) -> Duration {
        #[cfg(test)]
        if let Some(now) = *self.pinned_now.lock().unwrap() {
            return now;
        }
        self.clock.get_or_init(Instant::now).elapsed()
    }

    /// Reads [`elapsed`](Self::elapsed) as `now` from here on.
    #[cfg(test)]
    fn at(&self, now: Duration) {
        *self.pinned_now.lock().unwrap() = Some(now);
    }

    /// How many reads the pin this watch was armed under has served.
    #[cfg(test)]
    fn pinned_reads(&self) -> usize {
        let pinned = self.pinned.lock().unwrap();
        pinned
            .as_deref()
            .map_or(0, |pinned| pinned.reads.load(Ordering::Relaxed))
    }

    fn resident_bytes(&self) -> Option<usize> {
        #[cfg(test)]
        if let Some(pinned) = self.pinned.lock().unwrap().as_deref() {
            return Some(pinned.stage.read(&pinned.reads));
        }
        process_resident_bytes()
    }
}

fn millis(duration: Duration) -> u64 {
    u64::try_from(duration.as_millis()).unwrap_or(u64::MAX)
}

/// `limit * numerator / denominator`, saturating at `usize::MAX`.
fn scaled(limit: usize, numerator: usize, denominator: usize) -> usize {
    let wide = limit as u128 * numerator as u128 / denominator.max(1) as u128;
    usize::try_from(wide).unwrap_or(usize::MAX)
}

/// A memory size as a command line states it: bytes, or a number with a binary suffix `K`, `M`,
/// `G` or `T` (`KiB` to `TiB` also). `None` for anything else, zero and an overflow included.
///
/// ```
/// use zeebra::grobner::parse_memory_size;
///
/// assert_eq!(parse_memory_size("64G"), Some(64 << 30));
/// assert_eq!(parse_memory_size("512MiB"), Some(512 << 20));
/// assert_eq!(parse_memory_size("0"), None);
/// ```
pub fn parse_memory_size(text: &str) -> Option<usize> {
    let digits = text
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(text.len());
    let (number, suffix) = text.split_at(digits);
    let shift = match suffix {
        "" => 0,
        "K" | "KiB" => 10,
        "M" | "MiB" => 20,
        "G" | "GiB" => 30,
        "T" | "TiB" => 40,
        _ => return None,
    };
    let number: usize = number.parse().ok()?;
    number.checked_mul(1 << shift).filter(|&bytes| bytes > 0)
}

/// One kind of read under a test's pinned sizes: zero for the first `clear` reads, then `bytes`.
#[cfg(test)]
#[derive(Debug)]
pub(crate) struct PinnedReads {
    clear: std::sync::Mutex<usize>,
    bytes: usize,
}

#[cfg(test)]
impl PinnedReads {
    pub(crate) fn after(clear: usize, bytes: usize) -> Self {
        Self {
            clear: std::sync::Mutex::new(clear),
            bytes,
        }
    }

    fn read(&self, reads: &AtomicUsize) -> usize {
        reads.fetch_add(1, Ordering::Relaxed);
        let mut clear = self.clear.lock().unwrap();
        match clear.checked_sub(1) {
            Some(left) => {
                *clear = left;
                0
            }
            None => self.bytes,
        }
    }
}

/// The resident sizes a test pins: what the engines' reads before a batch see, and what a
/// [`ResidentWatch`] sees.
#[cfg(test)]
#[derive(Debug)]
pub(crate) struct Pinned {
    batch: PinnedReads,
    stage: PinnedReads,
    reads: AtomicUsize,
}

#[cfg(test)]
thread_local! {
    static PINNED_RESIDENT: std::cell::RefCell<Option<std::sync::Arc<Pinned>>> =
        const { std::cell::RefCell::new(None) };
}

/// Runs `body` with this thread's resident size read as `bytes`, so a test reaches a derived cap
/// at a ceiling far under the test process's own size.
#[cfg(test)]
pub(crate) fn with_resident<T>(bytes: usize, body: impl FnOnce() -> T) -> T {
    let (batch, stage) = (PinnedReads::after(0, bytes), PinnedReads::after(0, bytes));
    with_resident_reads(batch, stage, body).0
}

/// Runs `body` with the reads before a batch pinned to `batch` and every [`ResidentWatch`] armed
/// on this thread pinned to `stage`, and returns how many reads of both kinds it made.
#[cfg(test)]
pub(crate) fn with_resident_reads<T>(
    batch: PinnedReads,
    stage: PinnedReads,
    body: impl FnOnce() -> T,
) -> (T, usize) {
    let pinned = std::sync::Arc::new(Pinned {
        batch,
        stage,
        reads: AtomicUsize::new(0),
    });
    let before = PINNED_RESIDENT.with(|slot| slot.replace(Some(pinned.clone())));
    let result = body();
    PINNED_RESIDENT.with(|slot| slot.replace(before));
    (result, pinned.reads.load(Ordering::Relaxed))
}

/// The resident size a read before a batch sees.
fn batch_resident_bytes() -> Option<usize> {
    #[cfg(test)]
    if let Some(pinned) = PINNED_RESIDENT.with(|slot| slot.borrow().clone()) {
        return Some(pinned.batch.read(&pinned.reads));
    }
    process_resident_bytes()
}

fn process_resident_bytes() -> Option<usize> {
    crate::util::resident_bytes().map(|bytes| usize::try_from(bytes).unwrap_or(usize::MAX))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::{Bn254Fr, Zp32003};
    use crate::grobner::benchmark_systems::katsura;
    use crate::grobner::fglm::{
        fglm_to_lex_with_control, fglm_to_lex_with_options, ConversionStrategy, FglmControl,
        FglmError, FglmStage, RECOMMENDED_MAX_QUOTIENT_DIMENSION,
    };
    use crate::grobner::sigf4::{sig_f4_reported, SigF4Options};
    use crate::grobner::{
        f4_reported, f4_signature_reported, solve_zero_dimensional_with_options,
        InterreductionRoute, ShippingReason, SigF4Error, SignatureRoute, SolveError, SolveOptions,
        SolveStrategy, StopKind,
    };
    use crate::poly::{MonomialOrder, MultivariatePolynomial};
    use rand::{prelude::StdRng, SeedableRng};
    use std::sync::Mutex;

    const GIB: usize = 1 << 30;

    /// Each cap is its share of the ceiling over its byte cost.
    #[test]
    fn test_each_cap_is_its_share_over_its_byte_cost() {
        let policy = ResourcePolicy::from_memory_ceiling(32 * GIB);
        assert_eq!(policy.live_bytes(), 4 * GIB);
        assert_eq!(policy.live_entries(), 4 * GIB / 16);
        assert_eq!(policy.matrix_rows(), 2 * GIB / 440);
        assert_eq!(policy.matrix_columns(), 2 * GIB / 520);
        assert_eq!(policy.signature_matrix_rows(), 2 * GIB / 296);
        assert_eq!(policy.signature_matrix_columns(), 2 * GIB / 276);
        assert_eq!(policy.operator_bytes(), 4 * GIB);
        assert_eq!(policy.operator_entries(), 4 * GIB / 16);
        assert_eq!(policy.span_bytes(), 4 * GIB);
        assert_eq!(policy.span_entries(), 4 * GIB / 8);
        assert_eq!(policy.quotient_dimension(), 16_384);
        assert_eq!(policy.resident_limit(), 24 * GIB);
        assert_eq!(policy.border_bytes(), 8 * GIB);
        assert_eq!(policy.border_entries(), 4 * GIB / 16);
        assert_eq!(policy.border_columns(), 4 * GIB / 980);
    }

    /// The closure column the derivation prices is the one the border batch models, at the 32
    /// variables [`MONOMIAL_BYTES`] assumes and an eight-byte field.
    #[test]
    fn test_the_closure_column_is_the_modelled_one() {
        type F = crate::fields::Zp18446744073709551263;
        let model = crate::grobner::fglm::closure_bytes::<32, F>;
        assert_eq!(model(1, 0), CLOSURE_COLUMN_BYTES);
        assert_eq!(model(0, 1), ENTRY_BYTES);
        // Fewer variables cost less a column, so the derived caps hold more than they admit.
        assert!(crate::grobner::fglm::closure_bytes::<13, F>(1, 0) < CLOSURE_COLUMN_BYTES);
    }

    /// What one batch's caps admit plus the resident limit never passes the ceiling, the
    /// conversion's budgets never pass it, and an entry cap never admits more than its bytes.
    #[test]
    fn test_what_the_caps_admit_fits_under_the_ceiling() {
        for ceiling in [0, 1, 4_096, 65_536, GIB, 3 * GIB + 7, 64 * GIB, 502 * GIB] {
            let policy = ResourcePolicy::from_memory_ceiling(ceiling);
            for (rows, columns, row_bytes, column_bytes) in [
                (
                    policy.matrix_rows(),
                    policy.matrix_columns(),
                    CONVENTIONAL_ROW_BYTES,
                    CONVENTIONAL_COLUMN_BYTES,
                ),
                (
                    policy.signature_matrix_rows(),
                    policy.signature_matrix_columns(),
                    SIGNATURE_ROW_BYTES,
                    SIGNATURE_COLUMN_BYTES,
                ),
            ] {
                let batch = policy.live_bytes() + rows * row_bytes + columns * column_bytes;
                assert!(policy.resident_limit() + batch <= ceiling, "{}", ceiling);
            }
            assert!(policy.live_entries() * ENTRY_BYTES <= policy.live_bytes());
            assert!(policy.operator_entries() * ENTRY_BYTES <= policy.operator_bytes());
            assert!(policy.operator_bytes() + policy.span_bytes() <= ceiling);
            // One closure at every border cap, then the operators beside a budget of them.
            let closure = policy.border_entries() * ENTRY_BYTES
                + policy.border_columns() * CLOSURE_COLUMN_BYTES;
            assert!(closure <= policy.border_bytes(), "{}", ceiling);
            assert!(
                policy.operator_bytes() + policy.border_bytes() <= policy.resident_limit(),
                "{}",
                ceiling
            );
            let dense = largest_quotient_dimension_within(policy.span_entries());
            assert!(dense <= policy.quotient_dimension());
        }
    }

    /// The derived limits carry the ceiling and keep the batch, time and basis limits; the
    /// derived conversion options keep the strategies.
    #[test]
    fn test_derived_options_keep_what_the_ceiling_does_not_set() {
        let policy = ResourcePolicy::from_memory_ceiling(GIB);
        let stated = F4Limits {
            max_batches: Some(7),
            max_basis_elements: Some(9),
            ..F4Limits::recommended()
        };
        let limits = policy.f4_limits(stated);
        assert_eq!(limits.memory_ceiling, Some(GIB));
        assert_eq!(limits.max_live_bytes, GIB / 8);
        assert_eq!(limits.max_live_nonzeros, GIB / 8 / 16);
        assert_eq!(limits.max_matrix_rows, policy.matrix_rows());
        assert_eq!(limits.max_matrix_columns, policy.matrix_columns());
        assert_eq!(
            (limits.max_batches, limits.max_basis_elements),
            (Some(7), Some(9))
        );
        assert_eq!(limits.max_wall_time, None);

        let fglm = policy.fglm_options(FglmOptions::recommended());
        assert_eq!(fglm.max_quotient_dimension, policy.quotient_dimension());
        assert_eq!(fglm.max_operator_bytes, GIB / 8);
        assert_eq!(fglm.max_span_bytes, GIB / 8);
        let recommended = FglmOptions::recommended();
        assert_eq!(fglm.conversion_strategy, recommended.conversion_strategy);
        assert_eq!(fglm.border_batch, recommended.border_batch);
        let border = policy.border_batch(recommended.border_batch);
        assert_eq!(border.closure, ClosureRows::Multipliers);
        assert_eq!(
            (
                border.max_nonzeros,
                border.max_columns,
                border.max_reducer_rows
            ),
            (
                policy.border_entries(),
                policy.border_columns(),
                policy.border_columns()
            )
        );
        assert_eq!(border.max_live_bytes, GIB / 4);
        let kept = recommended.border_batch;
        assert_eq!(
            (
                border.size,
                border.workers,
                border.on_overflow,
                border.reduction
            ),
            (kept.size, kept.workers, kept.on_overflow, kept.reduction)
        );
    }

    /// With no ceiling the options are the constants: 200,000 and 2,000,000 rows and columns, 3 GB
    /// live, a quotient dimension of 4,096 and 320 MB of operators.
    #[test]
    fn test_no_ceiling_leaves_every_constant() {
        let limits = F4Limits::recommended();
        assert_eq!(limits.memory_ceiling, None);
        assert_eq!(
            (limits.max_matrix_rows, limits.max_matrix_columns),
            (200_000, 200_000)
        );
        assert_eq!(limits.max_live_bytes, 3_000_000_000);
        assert_eq!(limits.max_live_nonzeros, 187_500_000);
        assert_eq!(F4Limits::baseline().memory_ceiling, None);
        assert_eq!(
            ResourcePolicy::signature_matrix_caps(&limits),
            (2_000_000, 2_000_000)
        );
        assert_eq!(SigF4Options::default().memory_ceiling, None);
        let fglm = FglmOptions::recommended();
        assert_eq!(
            fglm.max_quotient_dimension,
            RECOMMENDED_MAX_QUOTIENT_DIMENSION
        );
        assert_eq!(fglm.max_operator_bytes, 320_000_000);
        assert!(ResourcePolicy::resident_stop(None).is_none());
    }

    /// With a ceiling the signature caps come from the signature engine's byte costs, not from
    /// ten times conventional F4's, and a caller's tightened cap still scales.
    #[test]
    fn test_signature_caps_are_derived_and_not_ten_times_the_conventional() {
        let policy = ResourcePolicy::from_memory_ceiling(32 * GIB);
        let limits = policy.f4_limits(F4Limits::recommended());
        let caps = ResourcePolicy::signature_matrix_caps(&limits);
        assert_eq!(
            caps,
            (
                policy.signature_matrix_rows(),
                policy.signature_matrix_columns()
            )
        );
        assert!(caps.0 < 2 * limits.max_matrix_rows);

        let halved = F4Limits {
            max_matrix_rows: limits.max_matrix_rows / 2,
            ..limits
        };
        let (rows, columns) = ResourcePolicy::signature_matrix_caps(&halved);
        assert!(rows.abs_diff(caps.0 / 2) <= 1);
        assert_eq!(columns, caps.1);
    }

    /// The resident check stops only above the resident limit, and names the ceiling.
    #[test]
    fn test_the_resident_stop_fires_above_the_resident_limit() {
        let ceiling = 8 * GIB;
        let limit = ResourcePolicy::from_memory_ceiling(ceiling).resident_limit();
        assert_eq!(limit, 6 * GIB);
        let at = with_resident(limit, || ResourcePolicy::resident_stop(Some(ceiling)));
        assert_eq!(at, None);
        let over = with_resident(limit + 1, || ResourcePolicy::resident_stop(Some(ceiling)));
        assert_eq!(
            over,
            Some(F4Error::MemoryCeilingExceeded {
                resident_bytes: limit + 1,
                limit,
                ceiling,
            })
        );
        assert_eq!(
            over.unwrap().exhausted_resource(),
            Some(ExhaustedResource::ResidentMemory)
        );
    }

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    /// Conventional F4 under `ceiling`, with every derived limit but those `keep` names lifted.
    fn conventional(ceiling: usize, keep: &[ExhaustedResource]) -> F4Options {
        let mut options = F4Options::conventional().with_memory_ceiling(ceiling);
        let kept = |resource| keep.contains(&resource);
        if !kept(ExhaustedResource::MatrixRows) {
            options.limits.max_matrix_rows = usize::MAX;
        }
        if !kept(ExhaustedResource::MatrixColumns) {
            options.limits.max_matrix_columns = usize::MAX;
        }
        if !kept(ExhaustedResource::LiveBytes) {
            options.limits.max_live_bytes = usize::MAX;
            options.limits.max_live_nonzeros = usize::MAX;
        }
        options
    }

    /// At a 64 KiB ceiling conventional F4 stops on each derived cap in turn, at the derived
    /// value, and the stop names its resource.
    #[test]
    fn test_conventional_f4_stops_on_each_derived_cap() {
        let ceiling = 64 << 10;
        let policy = ResourcePolicy::from_memory_ceiling(ceiling);
        let system = katsura::<6, Zp32003>();
        let stop = |resource| {
            let options = conventional(ceiling, &[resource]);
            with_resident(0, || f4_reported(&system, GREVLEX, &options).0)
                .expect_err("the cap binds")
        };
        let rows = stop(ExhaustedResource::MatrixRows);
        assert_eq!(
            rows,
            F4Error::TooManyRows {
                limit: policy.matrix_rows()
            }
        );
        assert_eq!(
            rows.exhausted_resource(),
            Some(ExhaustedResource::MatrixRows)
        );
        let columns = stop(ExhaustedResource::MatrixColumns);
        assert_eq!(
            columns,
            F4Error::TooManyColumns {
                limit: policy.matrix_columns()
            }
        );
        assert_eq!(
            columns.exhausted_resource(),
            Some(ExhaustedResource::MatrixColumns)
        );
        let live = stop(ExhaustedResource::LiveBytes);
        assert!(
            matches!(live, F4Error::TooManyNonzeros { limit, .. } if limit == policy.live_entries()),
            "{:?}",
            live
        );
        assert_eq!(
            live.exhausted_resource(),
            Some(ExhaustedResource::LiveEntries)
        );
    }

    /// Over a 40-byte entry the derived live budget binds in bytes, and the stop says so.
    #[test]
    fn test_the_live_budget_binds_in_bytes_over_a_wide_field() {
        let ceiling = 64 << 10;
        let options = conventional(ceiling, &[ExhaustedResource::LiveBytes]);
        let system = katsura::<6, Bn254Fr>();
        let stop = with_resident(0, || f4_reported(&system, GREVLEX, &options).0)
            .expect_err("the live budget binds");
        assert!(
            matches!(stop, F4Error::TooManyLiveBytes { limit, .. } if limit == ceiling / 8),
            "{:?}",
            stop
        );
        assert_eq!(
            stop.exhausted_resource(),
            Some(ExhaustedResource::LiveBytes)
        );
    }

    /// Both engines stop before a batch when the process is over the resident limit, the stop is
    /// a memory stop that names the resident size, and the signature route does not fall back.
    /// The live share is a limit here, not a threshold: `resident_live_share` is cleared.
    #[test]
    fn test_both_engines_stop_on_the_resident_limit() {
        let ceiling = 1 << 30;
        let limit = ResourcePolicy::from_memory_ceiling(ceiling).resident_limit();
        let expected = F4Error::MemoryCeilingExceeded {
            resident_bytes: limit + 1,
            limit,
            ceiling,
        };
        let system = katsura::<6, Zp32003>();
        let options = F4Options::conventional().with_memory_ceiling(ceiling);
        let stop = with_resident(limit + 1, || f4_reported(&system, GREVLEX, &options).0);
        assert_eq!(stop, Err(expected));
        assert_eq!(expected.stop_kind(), StopKind::Memory);
        assert_eq!(expected.limit_name(), "memory_ceiling");

        let mut options = F4Options::default().with_memory_ceiling(ceiling);
        options.signature.resident_live_share = false;
        let (stop, report) = with_resident(limit + 1, || {
            f4_signature_reported(&system, GREVLEX, &options)
        });
        assert!(
            matches!(report.route, SignatureRoute::Signature),
            "{:?}",
            report.route
        );
        assert!(matches!(stop, Err(SigF4Error::Budget(error)) if error == expected));
        let adaptive = with_resident(limit + 1, || f4_reported(&system, GREVLEX, &options).0);
        assert_eq!(adaptive, Err(expected));
    }

    /// The signature route under a ceiling whose live share its batches pass, with the row and
    /// column caps lifted so that only the share binds.
    fn share_bound(ceiling: usize, resident_live_share: bool) -> F4Options {
        let mut options = F4Options::default().with_memory_ceiling(ceiling);
        options.limits.max_matrix_rows = usize::MAX;
        options.limits.max_matrix_columns = usize::MAX;
        options.signature.resident_live_share = resident_live_share;
        options
    }

    /// #1759: without a ceiling, an explicit live budget must still force fallback even
    /// when the resident-share switch is on. Check both sources of the signature byte cap.
    #[test]
    fn test_no_ceiling_keeps_explicit_signature_live_caps_hard() {
        let system = katsura::<6, Zp32003>();
        let budget = 8 << 10;
        for workers in [1, 4] {
            for by_entries in [false, true] {
                let run = |enabled| {
                    let mut options = F4Options::default();
                    options.parallel.forward = crate::grobner::ParallelForward::Forced { workers };
                    options.signature.resident_live_share = enabled;
                    if by_entries {
                        options.limits.max_live_nonzeros =
                            budget / F4Options::bytes_per_entry::<Zp32003>();
                    } else {
                        options.limits.max_live_bytes = budget;
                    }
                    let ((result, report), reads) = with_resident_reads(
                        PinnedReads::after(0, OVER),
                        PinnedReads::after(0, OVER),
                        || f4_signature_reported(&system, GREVLEX, &options),
                    );
                    assert_eq!(reads, 0);
                    assert!(
                        matches!(
                            report.route,
                            SignatureRoute::Shipping(ShippingReason::Fallback(
                                F4Error::TooManyLiveBytes { limit, .. }
                            )) if limit == budget
                        ),
                        "{workers} workers, by_entries={by_entries}, enabled={enabled}: {:?}",
                        report.route
                    );
                    result
                };
                assert_eq!(run(true), run(false));
            }
        }
    }

    /// #1759: with the switch off a spent live share leaves the signature route; with it on the
    /// same input completes there while the resident size is under the watched limit.
    #[test]
    fn test_a_spent_live_share_does_not_stop_a_batch_under_the_watched_limit() {
        let ceiling = 64 << 10;
        let system = katsura::<6, Zp32003>();
        let basis = f4_reported(&system, GREVLEX, &F4Options::default())
            .0
            .expect("completes");
        let (_, off) = with_resident(0, || {
            f4_signature_reported(&system, GREVLEX, &share_bound(ceiling, false))
        });
        assert!(
            matches!(
                off.route,
                SignatureRoute::Shipping(ShippingReason::Fallback(F4Error::TooManyLiveBytes { limit, .. }))
                    if limit == ceiling / 8
            ),
            "{:?}",
            off.route
        );
        for workers in [1, 4] {
            let mut options = share_bound(ceiling, true);
            options.parallel.forward = crate::grobner::ParallelForward::Forced { workers };
            let (on, report) =
                with_resident(0, || f4_signature_reported(&system, GREVLEX, &options));
            assert_eq!(report.route, SignatureRoute::Signature, "{workers}");
            assert_eq!(on.expect("completes"), basis, "{workers}");
        }
    }

    /// #1759: with the switch on, a batch past its live share stops on the watched resident
    /// limit with a memory stop, and the dispatcher leaves the signature route from it.
    #[test]
    fn test_a_spent_live_share_stops_on_the_watched_resident_limit() {
        let ceiling = 64 << 10;
        let policy = ResourcePolicy::from_memory_ceiling(ceiling);
        let expected = F4Error::MemoryCeilingExceeded {
            resident_bytes: OVER,
            limit: policy.watched_resident_limit(),
            ceiling,
        };
        let system = katsura::<6, Zp32003>();
        for workers in [1, 4] {
            let mut options = share_bound(ceiling, true);
            options.parallel.forward = crate::grobner::ParallelForward::Forced { workers };
            let (_, report) = stage_over(0, || f4_signature_reported(&system, GREVLEX, &options));
            assert_eq!(
                report.route,
                SignatureRoute::Shipping(ShippingReason::Fallback(expected)),
                "{workers}"
            );
            let direct = SigF4Options {
                workers,
                parallel_cascade: workers > 1,
                memory_ceiling: Some(ceiling),
                max_live_bytes: Some(policy.live_bytes()),
                tuning: options.signature,
                ..SigF4Options::default()
            };
            let stop = stage_over(0, || sig_f4_reported(&system, GREVLEX, &direct).0);
            assert!(
                matches!(stop, Err(SigF4Error::Budget(error)) if error == expected),
                "{workers}"
            );
        }
    }

    /// #1759: with the switch on a signature batch may start between the resident limit and the
    /// watched batch limit, and not above it; with it off the resident limit stands.
    #[test]
    fn test_the_watched_batch_limit_replaces_the_resident_limit_under_the_switch() {
        let ceiling = 1 << 30;
        let policy = ResourcePolicy::from_memory_ceiling(ceiling);
        assert!(policy.resident_limit() < policy.watched_batch_limit());
        assert!(policy.watched_batch_limit() < policy.watched_resident_limit());
        assert!(policy.watched_resident_limit() < ceiling);
        let system = katsura::<6, Zp32003>();
        let between = policy.resident_limit() + 1;
        let solve = |switch: bool, resident: usize| {
            let mut options = F4Options::default().with_memory_ceiling(ceiling);
            options.signature.resident_live_share = switch;
            with_resident(resident, || {
                f4_signature_reported(&system, GREVLEX, &options)
            })
        };
        assert!(solve(false, between).0.is_err());
        assert!(solve(true, between).0.is_ok());
        // Over the watched batch limit the signature route stops before its first batch, and the
        // conventional leg the dispatcher hands to stops on its own first read.
        let over = policy.watched_batch_limit() + 1;
        let stop = |limit| F4Error::MemoryCeilingExceeded {
            resident_bytes: over,
            limit,
            ceiling,
        };
        let (result, report) = solve(true, over);
        let handed = ShippingReason::Fallback(stop(policy.watched_batch_limit()));
        assert_eq!(report.route, SignatureRoute::Shipping(handed));
        let conventional = stop(policy.resident_limit());
        assert!(matches!(result, Err(SigF4Error::Budget(error)) if error == conventional));
    }

    /// The signature engine is held to its own derived row cap, not to ten times conventional
    /// F4's, and the conventional fallback is held to the conventional one.
    #[test]
    fn test_the_signature_engine_stops_on_its_own_derived_row_cap() {
        let ceiling = 64 << 10;
        let policy = ResourcePolicy::from_memory_ceiling(ceiling);
        let mut options = F4Options::default().with_memory_ceiling(ceiling);
        options.limits.max_matrix_columns = usize::MAX;
        options.limits.max_live_bytes = usize::MAX;
        options.limits.max_live_nonzeros = usize::MAX;
        let system = katsura::<6, Zp32003>();
        let (stop, report) = with_resident(0, || f4_signature_reported(&system, GREVLEX, &options));
        let signature = F4Error::TooManyRows {
            limit: policy.signature_matrix_rows(),
        };
        assert_eq!(
            report.route,
            SignatureRoute::Shipping(ShippingReason::Fallback(signature))
        );
        let conventional = F4Error::TooManyRows {
            limit: policy.matrix_rows(),
        };
        assert!(matches!(stop, Err(SigF4Error::Budget(error)) if error == conventional));
    }

    /// A ceiling nothing reaches returns the basis the constants return, on both routes.
    #[test]
    fn test_a_roomy_ceiling_returns_the_same_basis() {
        let system = katsura::<6, Zp32003>();
        for options in [F4Options::default(), F4Options::conventional()] {
            let plain = f4_reported(&system, GREVLEX, &options)
                .0
                .expect("completes");
            let roomy = options.clone().with_memory_ceiling(1 << 40);
            let stated = with_resident(0, || f4_reported(&system, GREVLEX, &roomy).0);
            assert_eq!(stated, Ok(plain));
        }
    }

    /// At a 4 KiB ceiling the classical conversion stops on the derived quotient-dimension cap,
    /// and with that lifted on the derived operator budget; each stop names its resource.
    #[test]
    fn test_conversion_stops_on_the_derived_dimension_and_operator_caps() {
        let policy = ResourcePolicy::from_memory_ceiling(4 << 10);
        assert_eq!(policy.quotient_dimension(), 8);
        let system = katsura::<5, Zp32003>();
        let basis = f4_reported(&system, GREVLEX, &F4Options::default())
            .0
            .expect("completes");
        let derived = FglmOptions::baseline().with_memory_ceiling(4 << 10);
        let dimension = converted(&basis, &derived).expect_err("D = 16");
        assert_eq!(dimension, FglmError::QuotientDimensionExceeded { limit: 8 });
        assert_eq!(
            dimension.exhausted_resource(),
            Some(ExhaustedResource::QuotientDimension)
        );

        let lifted = FglmOptions {
            max_quotient_dimension: usize::MAX,
            max_span_entries: usize::MAX,
            max_span_bytes: usize::MAX,
            ..derived
        };
        let operators = converted(&basis, &lifted).expect_err("32 entries");
        assert!(
            matches!(
                operators,
                FglmError::OperatorStorageExceeded { limit: 32, .. }
                    | FglmError::OperatorBytesExceeded { limit: 512, .. }
            ),
            "{:?}",
            operators
        );
        assert_eq!(
            operators.exhausted_resource(),
            Some(ExhaustedResource::OperatorStorage)
        );
    }

    /// The derived border caps stop a batched conversion whose closures they cannot hold, as a
    /// border-batch stop, before anything else the ceiling sets (#1778).
    #[test]
    fn test_conversion_stops_on_the_derived_border_caps() {
        let system = katsura::<5, Zp32003>();
        let basis = f4_reported(&system, GREVLEX, &F4Options::default())
            .0
            .expect("completes");
        // Without the opt-in the ceiling leaves the border batch's fixed counts alone.
        let kept = FglmOptions::recommended().with_memory_ceiling(64 << 10);
        assert_eq!(kept.border_batch, BorderBatch::recommended());
        let derived = FglmOptions::recommended().with_border_ceiling(64 << 10);
        let lifted = FglmOptions {
            max_quotient_dimension: usize::MAX,
            max_operator_entries: usize::MAX,
            max_operator_bytes: usize::MAX,
            max_span_entries: usize::MAX,
            max_span_bytes: usize::MAX,
            ..derived
        };
        let stop = converted(&basis, &lifted).expect_err("a 64 KiB ceiling");
        assert!(
            matches!(stop, FglmError::BorderBatchExceeded { .. }),
            "{:?}",
            stop
        );
        assert_eq!(
            stop.exhausted_resource(),
            Some(ExhaustedResource::BorderBatch)
        );
    }

    /// A conversion under a derived border budget returns the lex basis the library defaults return, at
    /// every border-worker count and under a live-closure budget that admits one batch at a time.
    #[test]
    fn test_a_derived_conversion_returns_the_same_lex_basis() {
        use crate::grobner::fglm::BorderBatchSize;
        let system = katsura::<6, Zp32003>();
        let basis = f4_reported(&system, GREVLEX, &F4Options::default())
            .0
            .expect("completes");
        let reference = converted(&basis, &FglmOptions::recommended()).expect("converts");
        for workers in [1, 4] {
            for budget in [None, Some(1)] {
                let mut options = FglmOptions::recommended().with_border_ceiling(GIB);
                options.border_batch.size = BorderBatchSize::Fixed(4);
                options.border_batch.workers = workers;
                if let Some(budget) = budget {
                    options.border_batch.max_live_bytes = budget;
                }
                let lex = converted(&basis, &options).expect("converts");
                assert_eq!(lex, reference, "{workers} workers, budget {budget:?}");
            }
        }
    }

    const OVER: usize = usize::MAX;

    /// `body` with every read before a batch under the limit, a stage's first `clear` reads under
    /// it and its later ones over it.
    fn stage_over<T>(clear: usize, body: impl FnOnce() -> T) -> T {
        let batch = PinnedReads::after(usize::MAX, 0);
        with_resident_reads(batch, PinnedReads::after(clear, OVER), body).0
    }

    fn memory_stop(ceiling: usize) -> F4Error {
        F4Error::MemoryCeilingExceeded {
            resident_bytes: OVER,
            limit: ResourcePolicy::from_memory_ceiling(ceiling).resident_limit(),
            ceiling,
        }
    }

    /// A conversion with every resident read under the limit.
    fn converted<const N: usize>(
        basis: &[MultivariatePolynomial<N, Zp32003>],
        options: &FglmOptions,
    ) -> Result<Vec<MultivariatePolynomial<N, Zp32003>>, FglmError> {
        with_resident(0, || fglm_to_lex_with_options(basis, GREVLEX, options)).map(|(lex, _)| lex)
    }

    /// What `run` returns as a stage's reads go over the limit one read later each time, up to
    /// the first run that no read stops.
    fn stops_at_each_stage_read<T, E>(run: impl Fn() -> Result<T, E>) -> Vec<E> {
        let mut stops = Vec::new();
        loop {
            match stage_over(stops.len(), &run) {
                Err(stop) => stops.push(stop),
                Ok(_) => return stops,
            }
            assert!(stops.len() < 10_000, "a stage read stops every run");
        }
    }

    /// Conventional F4 stops at every stop point of final interreduction, on the division route
    /// and the matrix route, after the loop has run all its batches.
    #[test]
    fn test_conventional_f4_stops_in_final_interreduction() {
        let ceiling = 1 << 30;
        let system = katsura::<6, Zp32003>();
        for route in [InterreductionRoute::Division, InterreductionRoute::Matrix] {
            let mut options = F4Options::conventional().with_memory_ceiling(ceiling);
            options.reduction.interreduction = route;
            let (clean, statistics) = with_resident(0, || f4_reported(&system, GREVLEX, &options));
            clean.expect("completes");
            let stops = stops_at_each_stage_read(|| {
                let (stop, stopped) = f4_reported(&system, GREVLEX, &options);
                stop.map_err(|stop| (stop, stopped.batches))
            });
            assert!(stops.len() >= 2, "{:?}: {:?}", route, stops);
            for stop in stops {
                assert_eq!(stop, (memory_stop(ceiling), statistics.batches));
            }
        }
    }

    /// The signature engine stops at every stop point of final interreduction, in its column
    /// space and in the polynomial fallback a refused column space takes, and the adaptive route
    /// returns the same stop without falling back. `resident_live_share` is cleared, so the
    /// stage stops on the resident limit and not on the watched one.
    #[test]
    fn test_the_signature_engine_stops_in_final_interreduction() {
        let ceiling = 1 << 30;
        let budget = SigF4Error::Budget(memory_stop(ceiling));
        let system = katsura::<6, Zp32003>();
        let in_columns = SigF4Options {
            memory_ceiling: Some(ceiling),
            tuning: crate::grobner::sigf4::SignatureTuning {
                resident_live_share: false,
                ..Default::default()
            },
            ..SigF4Options::default()
        };
        let refused = SigF4Options {
            research: crate::grobner::sigf4::SignatureResearch {
                interreduction_live_entries: Some(0),
                ..(in_columns.clone()).research
            },
            ..in_columns.clone()
        };
        for (options, columns) in [(in_columns, true), (refused, false)] {
            let (clean, statistics) =
                with_resident(0, || sig_f4_reported(&system, GREVLEX, &options));
            clean.expect("completes");
            assert_eq!(statistics.interreduction_in_columns, columns);
            let stops = stops_at_each_stage_read(|| sig_f4_reported(&system, GREVLEX, &options).0);
            assert!(stops.len() >= 2, "{:?}", stops);
            assert!(stops.iter().all(|stop| *stop == budget), "{:?}", stops);
        }

        let mut options = F4Options::default().with_memory_ceiling(ceiling);
        options.signature.resident_live_share = false;
        let (stop, report) = stage_over(0, || f4_signature_reported(&system, GREVLEX, &options));
        assert_eq!(stop, Err(budget));
        assert_eq!(report.route, SignatureRoute::Signature);
        let adaptive = stage_over(0, || f4_reported(&system, GREVLEX, &options).0);
        assert_eq!(adaptive, Err(memory_stop(ceiling)));
    }

    /// The stages a conversion polls, in order, with the resident size under the limit.
    fn polled_stages(
        basis: &[MultivariatePolynomial<5, Zp32003>],
        options: &FglmOptions,
    ) -> Vec<FglmStage> {
        let seen = Mutex::new(Vec::new());
        let hook = |stage| {
            seen.lock().unwrap().push(stage);
            None
        };
        let control = FglmControl::unlimited().with_hook(&hook);
        with_resident(0, || {
            fglm_to_lex_with_control(basis, GREVLEX, options, &control)
        })
        .0
        .expect("converts");
        seen.into_inner().unwrap()
    }

    /// A conversion stops at the first safe point of each stage it runs, with a refusal that
    /// names the stage and the resident size, and latches it on its control.
    #[test]
    fn test_a_conversion_stops_at_the_first_safe_point_of_each_stage() {
        let ceiling = 1 << 30;
        let limit = ResourcePolicy::from_memory_ceiling(ceiling).resident_limit();
        let basis = f4_reported(&katsura::<5, Zp32003>(), GREVLEX, &F4Options::default())
            .0
            .expect("completes");
        // Scalar operator construction, so the safe points come in one order on one thread.
        let classical = FglmOptions::baseline().with_memory_ceiling(ceiling);
        let wiedemann = FglmOptions {
            conversion_strategy: ConversionStrategy::Wiedemann,
            ..classical
        };
        let mut stopped_in = Vec::new();
        for options in [classical, wiedemann] {
            let stages = polled_stages(&basis, &options);
            for (index, &stage) in stages.iter().enumerate() {
                if stages[..index].contains(&stage) {
                    continue;
                }
                let control = FglmControl::unlimited();
                let (stop, statistics) = stage_over(index, || {
                    fglm_to_lex_with_control(&basis, GREVLEX, &options, &control)
                });
                let stop = stop.expect_err("the read is over the limit");
                assert_eq!(
                    stop,
                    FglmError::MemoryCeilingExceeded {
                        stage,
                        resident_bytes: OVER,
                        limit,
                        ceiling,
                    }
                );
                assert_eq!(
                    stop.exhausted_resource(),
                    Some(ExhaustedResource::ResidentMemory)
                );
                assert!(!stop.is_stop());
                assert_eq!(statistics.stopped_at, Some(stage));
                assert_eq!(control.stopped(), Some(stop));
                stopped_in.push(stage);
            }
        }
        for stage in [
            FglmStage::QuotientEnumeration,
            FglmStage::BorderClassification,
            FglmStage::OperatorConstruction,
            FglmStage::Wiedemann,
            FglmStage::ClassicalWalk,
        ] {
            assert!(stopped_in.contains(&stage), "{:?}", stage);
        }
    }

    /// The recommended conversion, whose operator construction polls on workers, stops in
    /// operator construction when the first read there is over the limit, and at its first safe
    /// point when the process arrives over it.
    #[test]
    fn test_the_recommended_conversion_stops_on_its_workers_safe_points() {
        let ceiling = 1 << 30;
        let basis = f4_reported(&katsura::<5, Zp32003>(), GREVLEX, &F4Options::default())
            .0
            .expect("completes");
        let options = FglmOptions::recommended().with_memory_ceiling(ceiling);
        let stages = polled_stages(&basis, &options);
        let construction = stages
            .iter()
            .position(|&stage| stage == FglmStage::OperatorConstruction)
            .expect("operators are built");
        for (clear, stage) in [
            (0, FglmStage::QuotientEnumeration),
            (construction, FglmStage::OperatorConstruction),
        ] {
            let stop = stage_over(clear, || {
                fglm_to_lex_with_options(&basis, GREVLEX, &options)
            });
            assert!(
                matches!(stop, Err(FglmError::MemoryCeilingExceeded { stage: at, .. }) if at == stage),
                "{:?}",
                stop
            );
        }
    }

    /// Solving under one ceiling stops in whichever leg is running when the resident size goes
    /// over the limit: the basis's interreduction first, and the conversion it hands to after.
    #[test]
    fn test_solving_stops_in_the_basis_and_in_the_conversion_it_hands_to() {
        let ceiling = 1 << 30;
        let options = SolveOptions::with_strategy(SolveStrategy::GrevlexF4ThenFglm)
            .with_memory_ceiling(ceiling);
        let system = katsura::<4, Zp32003>();
        let stops = stops_at_each_stage_read(|| {
            let mut rng = StdRng::seed_from_u64(1744);
            solve_zero_dimensional_with_options(&system, &mut rng, &options)
        });
        assert_eq!(stops[0], SolveError::Grobner(memory_stop(ceiling)));
        let conversion = stops
            .iter()
            .position(|stop| !matches!(stop, SolveError::Grobner(_)))
            .expect("the conversion's safe points are reached");
        for stop in &stops[..conversion] {
            assert_eq!(*stop, SolveError::Grobner(memory_stop(ceiling)));
        }
        for stop in &stops[conversion..] {
            assert!(
                matches!(
                    stop,
                    SolveError::Fglm(FglmError::MemoryCeilingExceeded { .. })
                ),
                "{:?}",
                stop
            );
        }
    }

    /// When the signature route stops on a size limit and the dispatcher hands the system to
    /// conventional F4, the conventional leg's first read stops it on the resident limit.
    #[test]
    fn test_the_dispatchers_conventional_leg_stops_on_the_resident_limit() {
        let ceiling = 64 << 10;
        let policy = ResourcePolicy::from_memory_ceiling(ceiling);
        let mut options = F4Options::default().with_memory_ceiling(ceiling);
        options.limits.max_matrix_columns = usize::MAX;
        options.limits.max_live_bytes = usize::MAX;
        options.limits.max_live_nonzeros = usize::MAX;
        let system = katsura::<6, Zp32003>();
        let signature_rows = F4Error::TooManyRows {
            limit: policy.signature_matrix_rows(),
        };
        let handed = SignatureRoute::Shipping(ShippingReason::Fallback(signature_rows));
        // One more batch read under the limit each time, until a run is stopped by no read.
        let mut in_the_leg = 0;
        for clear in 0.. {
            let batch = PinnedReads::after(clear, OVER);
            let ((stop, report), _) = with_resident_reads(batch, PinnedReads::after(0, 0), || {
                f4_signature_reported(&system, GREVLEX, &options)
            });
            let Err(SigF4Error::Budget(stop)) = stop else {
                panic!("the conventional row cap stops the run: {:?}", stop);
            };
            if stop != memory_stop(ceiling) {
                assert_eq!(report.route, handed);
                break;
            }
            in_the_leg += usize::from(report.route == handed);
        }
        assert!(in_the_leg >= 1);
    }

    /// With no ceiling no stage reads a resident size, whatever it is, and every result is the
    /// one an unpinned run returns.
    #[test]
    fn test_no_ceiling_reads_nothing_in_any_stage() {
        let system = katsura::<5, Zp32003>();
        let run = || {
            let adaptive = f4_reported(&system, GREVLEX, &F4Options::default()).0;
            let conventional = f4_reported(&system, GREVLEX, &F4Options::conventional()).0;
            let basis = adaptive.clone().expect("completes");
            let lex = fglm_to_lex_with_options(&basis, GREVLEX, &FglmOptions::recommended())
                .map(|(lex, _)| lex);
            let mut rng = StdRng::seed_from_u64(1744);
            let points =
                solve_zero_dimensional_with_options(&system, &mut rng, &SolveOptions::default())
                    .map(|(points, _)| points);
            (adaptive, conventional, lex, points)
        };
        let plain = run();
        let (pinned, reads) = with_resident_reads(
            PinnedReads::after(0, OVER),
            PinnedReads::after(0, OVER),
            run,
        );
        assert_eq!(reads, 0);
        assert_eq!(pinned, plain);
        assert!(plain.2.is_ok() && plain.3.is_ok());
        assert_eq!(FglmOptions::recommended().memory_ceiling, None);
        assert_eq!(FglmOptions::baseline().memory_ceiling, None);
        assert_eq!(FglmOptions::unbounded().memory_ceiling, None);
    }

    /// On a pinned clock a watch reads on its first ask, not again inside the interval however
    /// often it is asked, and exactly once more at each interval's end.
    #[test]
    fn test_a_watch_reads_exactly_once_per_interval() {
        let interval = RESIDENT_READ_INTERVAL;
        let last = interval - Duration::from_millis(1);
        let under = PinnedReads::after(0, 0);
        let watch = with_resident_reads(PinnedReads::after(0, 0), under, || {
            ResidentWatch::new(Some(GIB))
        })
        .0;
        let asked = |now: Duration, asks: usize| {
            watch.at(now);
            for _ in 0..asks {
                assert_eq!(watch.over(), None);
            }
            watch.pinned_reads()
        };
        assert_eq!(asked(Duration::ZERO, 1), 1);
        assert_eq!(asked(Duration::ZERO, 1_000), 1);
        assert_eq!(asked(last, 1_000), 1);
        assert_eq!(asked(interval, 1), 2);
        assert_eq!(asked(interval, 1_000), 2);
        assert_eq!(asked(interval + last, 1_000), 2);
        assert_eq!(asked(2 * interval, 1_000), 3);
        // A long gap is one read, not one per interval missed.
        assert_eq!(asked(10 * interval, 1_000), 4);
    }

    /// A watch with no ceiling reports nothing; with one it latches the first read over the
    /// limit, and forgets it when armed again.
    #[test]
    fn test_a_watch_latches_the_first_read_over_the_limit() {
        let unarmed = with_resident(OVER, || ResidentWatch::new(None));
        assert_eq!((unarmed.over(), unarmed.stopped()), (None, None));

        let ceiling = 8 * GIB;
        let limit = ResourcePolicy::from_memory_ceiling(ceiling).resident_limit();
        let over = ResidentOver {
            resident_bytes: limit + 1,
            limit,
            ceiling,
        };
        let (batch, stage) = (PinnedReads::after(0, 0), PinnedReads::after(2, limit + 1));
        let watch = with_resident_reads(batch, stage, || ResidentWatch::new(Some(ceiling))).0;
        assert_eq!((watch.over(), watch.stopped()), (None, None));
        assert_eq!(watch.over(), None);
        assert_eq!(watch.over(), Some(over));
        assert_eq!((watch.over(), watch.stopped()), (Some(over), Some(over)));
        watch.arm(Some(ceiling));
        assert_eq!(watch.stopped(), None);
    }

    /// `SolveOptions::with_memory_ceiling` derives both stages' limits from the one ceiling.
    #[test]
    fn test_solve_options_derive_both_stages_from_one_ceiling() {
        let policy = ResourcePolicy::from_memory_ceiling(GIB);
        let options = SolveOptions::default().with_memory_ceiling(GIB);
        assert_eq!(options.f4.limits, policy.f4_limits(F4Limits::recommended()));
        assert_eq!(
            options.fglm,
            policy.fglm_options(FglmOptions::recommended())
        );
    }

    /// A size is bytes or a number with a binary suffix; zero, an overflow and anything else are
    /// refused.
    #[test]
    fn test_memory_sizes_parse_with_binary_suffixes() {
        assert_eq!(parse_memory_size("4096"), Some(4096));
        assert_eq!(parse_memory_size("8K"), Some(8 << 10));
        assert_eq!(parse_memory_size("512M"), Some(512 << 20));
        assert_eq!(parse_memory_size("64GiB"), Some(64 << 30));
        assert_eq!(parse_memory_size("1T"), Some(1 << 40));
        for bad in [
            "",
            "G",
            "0",
            "0G",
            "-1G",
            "1.5G",
            "64GB",
            "64 G",
            "99999999999999999999T",
        ] {
            assert_eq!(parse_memory_size(bad), None, "{:?}", bad);
        }
    }
}
