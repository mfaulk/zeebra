//! Advisory forecast of one elimination batch's memory, and opt-in recording of live heap by
//! phase (#2153).
//!
//! A forecast counts payload bytes from a batch's shape. It is **an estimate, not RSS**: it omits
//! allocator slack, page granularity, fragmentation and every structure the caller does not pass
//! in, and #1759 measured resident sizes up to 9.4x the charged live bytes. Nothing on a solving
//! path reads it; the resident checks in `resource_policy.rs` remain the stop. A [`PhaseRecorder`]
//! measures what a forecast predicts, through a caller-supplied [`LiveHeap`] (a counting global
//! allocator), and records the kernel's resident size beside it so the three figures stay apart.

use std::mem::size_of;

use crate::{
    grobner::{
        f4::{macaulay::MacaulayMatrix, symbolic::MonicBasis, BatchObserver},
        pairs::CriticalPair,
        sigf4::{SignatureBatch, SignatureBatchObserver},
    },
    FiniteField, Monomial,
};

/// The bytes of a `Vec` header, which every sparse row carries.
const VEC_HEADER_BYTES: usize = 3 * size_of::<usize>();

/// How a batch's matrix holds its entries.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Storage {
    /// `(column, coefficient)` pairs per row; fill-in grows the rows.
    Sparse,
    /// `rows * columns` coefficient cells; fill-in costs nothing extra.
    Dense,
}

/// What a forecast is computed from. Every count is the caller's: from a batch's statistics, a
/// matrix in hand, or a plan for a batch not yet built.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub struct BatchShape {
    pub storage: Storage,
    pub rows: usize,
    pub columns: usize,
    /// Entries when the matrix is built.
    pub nonzeros: usize,
    /// Entries live at elimination's peak; at least `nonzeros` once fill-in is known.
    pub peak_nonzeros: usize,
    /// Entry capacity the rows hold at that peak, which a row grown by pushing leaves above its
    /// length; at least `peak_nonzeros`.
    pub peak_capacity: usize,
    /// `size_of::<F>()`.
    pub coefficient_bytes: usize,
    /// Bytes of a stored column index: 8 for `usize`, 4 for a `u32` identifier.
    pub index_bytes: usize,
    /// `size_of::<Monomial<N>>()`; prices row origins and column monomials.
    pub monomial_bytes: usize,
    pub workers: usize,
    /// One worker's elimination scratch; a dense accumulator row by default.
    pub scratch_bytes_per_worker: usize,
    /// Live across batches and untouched by elimination: the basis, the pair queue, caches.
    pub retained_live_bytes: usize,
    /// Capacity kept across batches for reuse (worker workspaces, grown buffers), live or not.
    pub retained_capacity_bytes: usize,
    /// Terms of the new basis elements the batch extracts.
    pub extracted_terms: usize,
}

impl BatchShape {
    /// A sparse batch over eight-byte coefficients and `usize` indices, one worker, nothing
    /// retained, and no fill-in until [`Self::with_fill`] says otherwise.
    pub fn sparse(rows: usize, columns: usize, nonzeros: usize) -> Self {
        Self {
            storage: Storage::Sparse,
            rows,
            columns,
            nonzeros,
            peak_nonzeros: nonzeros,
            peak_capacity: nonzeros,
            coefficient_bytes: 8,
            index_bytes: size_of::<usize>(),
            monomial_bytes: 128,
            workers: 1,
            scratch_bytes_per_worker: columns.saturating_mul(8),
            retained_live_bytes: 0,
            retained_capacity_bytes: 0,
            extracted_terms: 0,
        }
    }

    /// A dense batch: every cell is stored, so `nonzeros` is `rows * columns`, saturating.
    pub fn dense(rows: usize, columns: usize) -> Self {
        let cells = rows.saturating_mul(columns);
        Self {
            storage: Storage::Dense,
            ..Self::sparse(rows, columns, cells)
        }
    }

    /// The shape of a built conventional F4 matrix, before elimination.
    pub fn of_matrix<const N: usize, F: FiniteField>(matrix: &MacaulayMatrix<N, F>) -> Self {
        Self::sparse(matrix.num_rows(), matrix.num_columns(), matrix.nonzeros())
            .with_widths(size_of::<F>(), size_of::<usize>())
            .with_monomial_bytes(size_of::<Monomial<N>>())
    }

    /// Entries live at elimination's peak, never below the built count.
    /// Capacity is reset to the peak: rows built at their exact length.
    pub fn with_fill(mut self, peak_nonzeros: usize) -> Self {
        self.peak_nonzeros = peak_nonzeros.max(self.nonzeros);
        self.peak_capacity = self.peak_nonzeros;
        self
    }

    /// Price the peak's rows at twice their length, the bound a `Vec` grown by doubling stays
    /// under. Use it for an elimination that rewrites rows in place by pushing.
    pub fn with_doubling_slack(mut self) -> Self {
        self.peak_capacity = self.peak_nonzeros.saturating_mul(2);
        self
    }

    /// Coefficient and index widths; the default scratch is re-priced at the new coefficient.
    pub fn with_widths(mut self, coefficient_bytes: usize, index_bytes: usize) -> Self {
        self.coefficient_bytes = coefficient_bytes;
        self.index_bytes = index_bytes;
        self.scratch_bytes_per_worker = self.columns.saturating_mul(coefficient_bytes);
        self
    }

    pub fn with_monomial_bytes(mut self, monomial_bytes: usize) -> Self {
        self.monomial_bytes = monomial_bytes;
        self
    }

    pub fn with_workers(mut self, workers: usize, scratch_bytes_per_worker: usize) -> Self {
        self.workers = workers;
        self.scratch_bytes_per_worker = scratch_bytes_per_worker;
        self
    }

    pub fn with_retained(mut self, live_bytes: usize, capacity_bytes: usize) -> Self {
        self.retained_live_bytes = live_bytes;
        self.retained_capacity_bytes = capacity_bytes;
        self
    }

    pub fn with_extracted_terms(mut self, terms: usize) -> Self {
        self.extracted_terms = terms;
        self
    }

    /// Built entries over cells, or zero for an empty matrix.
    pub fn density(&self) -> f64 {
        let cells = self.rows as f64 * self.columns as f64;
        if cells == 0.0 {
            0.0
        } else {
            self.nonzeros as f64 / cells
        }
    }

    /// One stored entry: a coefficient cell when dense, an aligned `(index, coefficient)` pair
    /// when sparse.
    pub fn entry_bytes(&self) -> usize {
        match self.storage {
            Storage::Dense => self.coefficient_bytes,
            Storage::Sparse => {
                let align = self.index_bytes.max(self.coefficient_bytes).max(1);
                (self.index_bytes + self.coefficient_bytes).div_ceil(align) * align
            }
        }
    }

    /// Forecast this batch, or name the component whose bytes overflow `usize`.
    pub fn forecast(&self) -> Result<MemoryForecast, ForecastOverflow> {
        MemoryForecast::new(*self)
    }
}

/// One priced structure of a batch.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Component {
    /// The entries the matrix is built with.
    InputEntries,
    /// Entry capacity fill-in adds by elimination's peak, slack included.
    FillEntries,
    /// Per row: its `Vec` header, its multiplier and basis index held twice, and its leading
    /// monomial, as `resource_policy.rs` prices a conventional row.
    RowHeaders,
    /// Per column: its monomial in the interned set, the column vector, the column map and one
    /// construction temporary, as `resource_policy.rs` prices a conventional column.
    ColumnMetadata,
    /// Every worker's elimination scratch.
    WorkerScratch,
    /// The new basis elements, as monomial and coefficient per term.
    ExtractedRows,
    RetainedLive,
    RetainedCapacity,
}

impl Component {
    pub const ALL: [Component; 8] = [
        Component::InputEntries,
        Component::FillEntries,
        Component::RowHeaders,
        Component::ColumnMetadata,
        Component::WorkerScratch,
        Component::ExtractedRows,
        Component::RetainedLive,
        Component::RetainedCapacity,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Component::InputEntries => "input-entries",
            Component::FillEntries => "fill-entries",
            Component::RowHeaders => "row-headers",
            Component::ColumnMetadata => "column-metadata",
            Component::WorkerScratch => "worker-scratch",
            Component::ExtractedRows => "extracted-rows",
            Component::RetainedLive => "retained-live",
            Component::RetainedCapacity => "retained-capacity",
        }
    }

    /// Whether the component is live during `phase`; overlapping lifetimes are summed.
    pub fn live_in(self, phase: Phase) -> bool {
        use Component::*;
        match self {
            InputEntries | RowHeaders | ColumnMetadata | RetainedLive | RetainedCapacity => true,
            FillEntries => phase != Phase::Construction,
            WorkerScratch => phase == Phase::Elimination,
            ExtractedRows => phase == Phase::Extraction,
        }
    }

    /// Whether `phase` reads or writes the component. Live and untouched is a spill candidate.
    pub fn touched_in(self, phase: Phase) -> bool {
        use Component::*;
        match (self, phase) {
            (RetainedCapacity, _) => false,
            (_, Phase::Construction) => matches!(
                self,
                InputEntries | RowHeaders | ColumnMetadata | RetainedLive
            ),
            (_, Phase::Elimination) => {
                matches!(
                    self,
                    InputEntries | FillEntries | RowHeaders | WorkerScratch
                )
            }
            (_, Phase::Extraction) => self != RetainedCapacity,
        }
    }
}

/// A stage of one batch, in order.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Phase {
    /// Symbolic preprocessing and matrix construction.
    Construction,
    Elimination,
    /// Reading new basis elements off the reduced rows, and the pair update.
    Extraction,
}

impl Phase {
    pub const ALL: [Phase; 3] = [Phase::Construction, Phase::Elimination, Phase::Extraction];

    pub fn name(self) -> &'static str {
        match self {
            Phase::Construction => "construction",
            Phase::Elimination => "elimination",
            Phase::Extraction => "extraction",
        }
    }
}

/// A component's bytes do not fit in `usize`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ForecastOverflow {
    pub component: Component,
}

impl std::fmt::Display for ForecastOverflow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "forecast of {} overflows usize", self.component.name())
    }
}

impl std::error::Error for ForecastOverflow {}

/// The forecast against a byte limit. Advisory: nothing stops on it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LimitVerdict {
    Fits { headroom: usize },
    Exceeds { by: usize },
}

/// A structure live at the forecast's peak that the peak phase does not touch, so writing it out
/// for that phase would lower the peak. Named only: nothing here spills.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SpillCandidate {
    pub component: Component,
    pub bytes: usize,
    pub idle_in: Phase,
}

/// Estimated payload bytes of one batch, by component and by phase. Not a resident size.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MemoryForecast {
    shape: BatchShape,
    components: [usize; 8],
    phases: [usize; 3],
}

impl MemoryForecast {
    fn new(shape: BatchShape) -> Result<Self, ForecastOverflow> {
        let mut components = [0; 8];
        for (slot, component) in components.iter_mut().zip(Component::ALL) {
            *slot = price(&shape, component).ok_or(ForecastOverflow { component })?;
        }
        let mut phases = [0; 3];
        for (slot, phase) in phases.iter_mut().zip(Phase::ALL) {
            let mut sum = 0usize;
            for (bytes, component) in components.iter().zip(Component::ALL) {
                if component.live_in(phase) {
                    sum = sum
                        .checked_add(*bytes)
                        .ok_or(ForecastOverflow { component })?;
                }
            }
            *slot = sum;
        }
        Ok(Self {
            shape,
            components,
            phases,
        })
    }

    pub fn shape(&self) -> &BatchShape {
        &self.shape
    }

    pub fn bytes(&self, component: Component) -> usize {
        self.components[component as usize]
    }

    /// Everything live during `phase`, summed.
    pub fn phase_bytes(&self, phase: Phase) -> usize {
        self.phases[phase as usize]
    }

    /// The phase with the most live bytes; the earliest on a tie.
    pub fn peak_phase(&self) -> Phase {
        Phase::ALL
            .into_iter()
            .rev()
            .max_by_key(|phase| self.phase_bytes(*phase))
            .unwrap_or(Phase::Construction)
    }

    pub fn peak_bytes(&self) -> usize {
        self.phase_bytes(self.peak_phase())
    }

    /// What the peak phase adds to what was live before the batch.
    pub fn peak_growth(&self) -> usize {
        self.peak_bytes()
            - self.bytes(Component::RetainedLive)
            - self.bytes(Component::RetainedCapacity)
    }

    /// The forecast peak against `limit`, inclusive: a peak equal to the limit fits.
    pub fn verdict(&self, limit: usize) -> LimitVerdict {
        let peak = self.peak_bytes();
        match limit.checked_sub(peak) {
            Some(headroom) => LimitVerdict::Fits { headroom },
            None => LimitVerdict::Exceeds { by: peak - limit },
        }
    }

    /// Nonzero components live but untouched at the peak phase, largest first.
    pub fn spill_candidates(&self) -> Vec<SpillCandidate> {
        let phase = self.peak_phase();
        let mut candidates: Vec<_> = Component::ALL
            .into_iter()
            .filter(|component| component.live_in(phase) && !component.touched_in(phase))
            .map(|component| SpillCandidate {
                component,
                bytes: self.bytes(component),
                idle_in: phase,
            })
            .filter(|candidate| candidate.bytes > 0)
            .collect();
        candidates.sort_by_key(|candidate| std::cmp::Reverse(candidate.bytes));
        candidates
    }
}

fn price(shape: &BatchShape, component: Component) -> Option<usize> {
    let monomial = shape.monomial_bytes;
    match component {
        Component::InputEntries => match shape.storage {
            Storage::Sparse => shape.nonzeros.checked_mul(shape.entry_bytes()),
            Storage::Dense => shape
                .rows
                .checked_mul(shape.columns)?
                .checked_mul(shape.coefficient_bytes),
        },
        Component::FillEntries => match shape.storage {
            Storage::Sparse => shape
                .peak_nonzeros
                .max(shape.peak_capacity)
                .saturating_sub(shape.nonzeros)
                .checked_mul(shape.entry_bytes()),
            Storage::Dense => Some(0),
        },
        Component::RowHeaders => {
            let origin = monomial.checked_add(16)?.checked_mul(2)?;
            let row = origin
                .checked_add(monomial)?
                .checked_add(VEC_HEADER_BYTES)?;
            shape.rows.checked_mul(row)
        }
        Component::ColumnMetadata => shape
            .columns
            .checked_mul(monomial.checked_mul(4)?.checked_add(8)?),
        Component::WorkerScratch => shape.workers.checked_mul(shape.scratch_bytes_per_worker),
        Component::ExtractedRows => shape
            .extracted_terms
            .checked_mul(monomial.checked_add(shape.coefficient_bytes)?),
        Component::RetainedLive => Some(shape.retained_live_bytes),
        Component::RetainedCapacity => Some(shape.retained_capacity_bytes),
    }
}

/// A process-wide live-heap counter, normally a counting `#[global_allocator]`. The library
/// cannot install one, so recording is opt-in by construction.
pub trait LiveHeap {
    fn live_bytes(&self) -> usize;

    /// The highest live figure since the previous call, after which the mark restarts at the
    /// current live figure.
    fn take_peak(&self) -> usize;
}

/// One phase window, measured three ways apart from any forecast.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PhaseRecord {
    pub batch: usize,
    /// The batch's largest pair degree.
    pub degree: u64,
    /// [`Phase::Construction`] or, for elimination through the pair update, [`Phase::Elimination`].
    pub phase: Phase,
    pub live_at_start: usize,
    pub peak_live: usize,
    pub live_at_end: usize,
    /// The kernel's resident size at the window's end, where the platform reports it.
    pub resident_at_end: Option<u64>,
    /// The built matrix's shape, on the construction window and the elimination window after it.
    pub shape: Option<BatchShape>,
}

impl PhaseRecord {
    /// The window's peak over what was live when it opened.
    pub fn peak_growth(&self) -> usize {
        self.peak_live.saturating_sub(self.live_at_start)
    }

    /// What the window left live, net of what it freed.
    pub fn net_growth(&self) -> isize {
        self.live_at_end as isize - self.live_at_start as isize
    }
}

/// Records live heap by phase for conventional F4, as a [`BatchObserver`] passed to
/// [`f4_observed_reported`](crate::grobner::f4_observed_reported). Each batch gives two windows:
/// construction, from the batch's selection to its built matrix, and elimination, from the
/// matrix to the next batch or [`Self::finish`], which also covers extraction and the pair
/// update. The counter is process-wide, so worker scratch is included and anything else the
/// process does at the same time is too.
pub struct PhaseRecorder<'h, H: LiveHeap> {
    heap: &'h H,
    records: Vec<PhaseRecord>,
    open: Option<PhaseRecord>,
    batches: usize,
}

impl<'h, H: LiveHeap> PhaseRecorder<'h, H> {
    pub fn new(heap: &'h H) -> Self {
        Self {
            heap,
            records: Vec::new(),
            open: None,
            batches: 0,
        }
    }

    fn open(&mut self, phase: Phase, degree: u64, shape: Option<BatchShape>) {
        self.close();
        self.heap.take_peak();
        let live = self.heap.live_bytes();
        self.open = Some(PhaseRecord {
            batch: self.batches.saturating_sub(1),
            degree,
            phase,
            live_at_start: live,
            peak_live: live,
            live_at_end: live,
            resident_at_end: None,
            shape,
        });
    }

    fn close(&mut self) {
        if let Some(mut record) = self.open.take() {
            record.live_at_end = self.heap.live_bytes();
            record.peak_live = self.heap.take_peak().max(record.live_at_end);
            record.resident_at_end = crate::util::resident_bytes();
            self.records.push(record);
        }
    }

    /// Run `work` as one window of `phase`, outside any F4 run.
    pub fn span<T>(
        &mut self,
        phase: Phase,
        shape: Option<BatchShape>,
        work: impl FnOnce() -> T,
    ) -> T {
        self.batches += 1;
        self.open(phase, 0, shape);
        let value = work();
        self.close();
        value
    }

    /// Open the first window of a signature-engine run, before passing the recorder to
    /// [`sig_f4_observed`](crate::grobner::sig_f4_observed).
    pub fn begin(&mut self) {
        self.batches += 1;
        self.open(Phase::Elimination, 0, None);
    }

    /// Close the open window and return every record in order.
    pub fn finish(mut self) -> Vec<PhaseRecord> {
        self.close();
        self.records
    }
}

impl<const N: usize, F: FiniteField, H: LiveHeap> BatchObserver<N, F> for PhaseRecorder<'_, H> {
    fn batch(&mut self, _basis: &MonicBasis<N, F>, pairs: &[CriticalPair<N>]) {
        self.batches += 1;
        let degree = pairs.iter().map(|pair| pair.degree).max().unwrap_or(0);
        self.open(Phase::Construction, degree, None);
    }

    fn matrix(&mut self, matrix: &MacaulayMatrix<N, F>) {
        let shape = BatchShape::of_matrix(matrix);
        let degree = self.open.map_or(0, |record| record.degree);
        if let Some(record) = self.open.as_mut() {
            record.shape = Some(shape);
        }
        self.open(Phase::Elimination, degree, Some(shape));
    }
}

/// The signature engine reports once per completed round, so each window is a whole round
/// (bookkeeping, symbolic work and elimination) and is recorded as [`Phase::Elimination`]. Its
/// shape takes the engine's rows, columns and entries at the default widths; set the widths
/// before forecasting from it.
impl<H: LiveHeap> SignatureBatchObserver for PhaseRecorder<'_, H> {
    fn should_stop(&mut self, batch: &SignatureBatch) -> bool {
        let entries = usize::try_from(batch.matrix_entries).unwrap_or(usize::MAX);
        if let Some(record) = self.open.as_mut() {
            record.degree = batch.degree;
            record.shape = Some(BatchShape::sparse(batch.rows, batch.columns, entries));
        }
        self.batches += 1;
        self.open(Phase::Elimination, 0, None);
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Overflow and limit cases; the measured fixtures are in `tests/memory_forecast.rs`.

    /// A sparse entry is the aligned pair, so a four-byte index beside an eight-byte coefficient
    /// costs sixteen bytes and beside a four-byte coefficient eight.
    #[test]
    fn test_entry_bytes_follow_index_width_and_alignment() {
        let shape = BatchShape::sparse(1, 1, 1);
        assert_eq!(shape.with_widths(8, 8).entry_bytes(), 16);
        assert_eq!(shape.with_widths(8, 4).entry_bytes(), 16);
        assert_eq!(shape.with_widths(4, 4).entry_bytes(), 8);
        assert_eq!(BatchShape::dense(1, 1).with_widths(4, 4).entry_bytes(), 4);
    }

    /// Fill-in is live in elimination and extraction but not construction, and worker scratch
    /// only in elimination, so a fill-heavy batch peaks in elimination.
    #[test]
    fn test_overlapping_lifetimes_put_the_peak_in_elimination() {
        let forecast = BatchShape::sparse(100, 200, 1_000)
            .with_fill(3_000)
            .with_workers(4, 1_600)
            .with_monomial_bytes(0)
            .forecast()
            .unwrap();
        assert_eq!(forecast.bytes(Component::InputEntries), 16_000);
        assert_eq!(forecast.bytes(Component::FillEntries), 32_000);
        assert_eq!(forecast.bytes(Component::WorkerScratch), 6_400);
        let rows = 100 * (2 * 16 + VEC_HEADER_BYTES);
        let columns = 200 * 8;
        assert_eq!(
            forecast.phase_bytes(Phase::Construction),
            16_000 + rows + columns
        );
        assert_eq!(
            forecast.phase_bytes(Phase::Elimination),
            16_000 + 32_000 + 6_400 + rows + columns
        );
        assert_eq!(forecast.peak_phase(), Phase::Elimination);
        assert_eq!(forecast.peak_growth(), forecast.peak_bytes());
    }

    /// Doubling slack prices the peak's rows at twice their length, and a later fill resets it.
    #[test]
    fn test_doubling_slack_prices_grown_capacity() {
        let shape = BatchShape::sparse(10, 10, 20)
            .with_fill(50)
            .with_doubling_slack();
        let forecast = shape.forecast().unwrap();
        assert_eq!(forecast.bytes(Component::FillEntries), (100 - 20) * 16);
        let reset = shape.with_fill(60).forecast().unwrap();
        assert_eq!(reset.bytes(Component::FillEntries), (60 - 20) * 16);
    }

    /// A dense matrix costs `rows * columns` cells whatever its fill.
    #[test]
    fn test_dense_storage_prices_every_cell_and_no_fill() {
        let forecast = BatchShape::dense(30, 40)
            .with_widths(4, 4)
            .with_fill(usize::MAX)
            .forecast()
            .unwrap();
        assert_eq!(forecast.bytes(Component::InputEntries), 30 * 40 * 4);
        assert_eq!(forecast.bytes(Component::FillEntries), 0);
    }

    /// A shape whose entries overflow `usize` is an error naming the component, not a wrap.
    #[test]
    fn test_overflowing_entries_are_an_error() {
        let error = BatchShape::sparse(1, 1, usize::MAX / 8)
            .forecast()
            .unwrap_err();
        assert_eq!(error.component, Component::InputEntries);
        let dense = BatchShape::dense(usize::MAX / 2, 4).forecast().unwrap_err();
        assert_eq!(dense.component, Component::InputEntries);
    }

    /// Components that fit alone but not summed overflow in the phase sum.
    #[test]
    fn test_overflowing_phase_sum_is_an_error() {
        let error = BatchShape::sparse(0, 0, 0)
            .with_retained(usize::MAX, 1)
            .forecast()
            .unwrap_err();
        assert_eq!(error.component, Component::RetainedCapacity);
    }

    /// Workers times scratch that overflows names worker scratch.
    #[test]
    fn test_overflowing_worker_scratch_is_an_error() {
        let error = BatchShape::sparse(0, 0, 0)
            .with_workers(usize::MAX, 2)
            .forecast()
            .unwrap_err();
        assert_eq!(error.component, Component::WorkerScratch);
    }

    /// The verdict is inclusive at the limit and reports the overshoot one byte below it.
    #[test]
    fn test_verdict_at_and_around_the_limit() {
        let forecast = BatchShape::sparse(0, 0, 0)
            .with_retained(1_000, 0)
            .forecast()
            .unwrap();
        assert_eq!(forecast.peak_bytes(), 1_000);
        assert_eq!(forecast.verdict(1_000), LimitVerdict::Fits { headroom: 0 });
        assert_eq!(
            forecast.verdict(1_500),
            LimitVerdict::Fits { headroom: 500 }
        );
        assert_eq!(forecast.verdict(999), LimitVerdict::Exceeds { by: 1 });
        assert_eq!(forecast.verdict(0), LimitVerdict::Exceeds { by: 1_000 });
    }

    /// At an elimination peak the retained basis, idle capacity and column monomials are named,
    /// largest first, and the entries elimination works on are not.
    #[test]
    fn test_spill_candidates_are_live_and_idle_at_the_peak() {
        let forecast = BatchShape::sparse(10, 10, 50)
            .with_fill(500)
            .with_retained(9_000, 7_000)
            .forecast()
            .unwrap();
        assert_eq!(forecast.peak_phase(), Phase::Elimination);
        let names: Vec<_> = forecast
            .spill_candidates()
            .iter()
            .map(|candidate| candidate.component)
            .collect();
        assert_eq!(
            names,
            [
                Component::RetainedLive,
                Component::RetainedCapacity,
                Component::ColumnMetadata
            ]
        );
        assert!(forecast
            .spill_candidates()
            .iter()
            .all(|candidate| candidate.idle_in == Phase::Elimination));
    }

    /// An empty shape forecasts nothing and names no candidate.
    #[test]
    fn test_empty_shape_forecasts_zero() {
        let forecast = BatchShape::sparse(0, 0, 0).forecast().unwrap();
        assert_eq!(forecast.peak_bytes(), 0);
        assert!(forecast.spill_candidates().is_empty());
        assert_eq!(BatchShape::sparse(0, 0, 0).density(), 0.0);
    }
}
