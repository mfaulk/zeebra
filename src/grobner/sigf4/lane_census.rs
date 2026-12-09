//! #1414's count: what the serial signature cascade converts into and out of lane form, which
//! batches the reuse rule (#1273) keeps on field rows, and the lane kernel's work by arm.
//!
//! The counters are per thread and off until [`start`]: only the one-worker serial cascade is
//! counted, and a run on another thread leaves them empty. Clocks are in [`ticks`] (the TSC on
//! x86-64), so a figure is a share of a span measured in the same run and never a duration.
//! [`Detail::Arms`] stamps every pivot consultation, which costs time; read the conversion
//! shares from a [`Detail::Batches`] run. [`Detail::Runs`] (#1438) splits every sparse-arm
//! application into runs of consecutive columns, and every field-row pivot's likewise, which
//! costs a second pass over the pivot; it is a count, and its clocks are not read.

use std::cell::RefCell;

use super::engine::PivotRow;
use crate::linalg::lane::LaneRow;

/// How finely the kernel is clocked.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Detail {
    /// Per batch and per target row.
    #[default]
    Batches,
    /// Also per pivot consultation, attributing the kernel's time to its arms.
    Arms,
    /// Per batch, and the run lengths of sparse-arm and field-row pivots
    /// ([`LaneCensus::sparse_runs`], [`LaneCensus::field_runs`]).
    Runs,
}

/// The shortest run each [`RunCount`] bucket holds; a bucket ends where the next begins.
pub const RUN_BUCKETS: [u32; 8] = [1, 2, 3, 4, 8, 16, 32, 64];

/// Sparse-arm applications split into maximal runs of consecutive columns, by run length.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RunCount {
    /// Runs whose length falls in each [`RUN_BUCKETS`] bucket.
    pub runs: [u64; RUN_BUCKETS.len()],
    /// Products in those runs: one per column, so the buckets sum to the sparse arm's products.
    pub products: [u64; RUN_BUCKETS.len()],
}

/// Calls `run` with the length of each maximal run of consecutive columns, in order.
fn for_each_run(columns: impl IntoIterator<Item = u32>, mut run: impl FnMut(u32)) {
    let mut open: Option<(u32, u32)> = None;
    for column in columns {
        open = match open {
            Some((last, length)) if column == last + 1 => Some((column, length + 1)),
            Some((_, length)) => {
                run(length);
                Some((column, 1))
            }
            None => Some((column, 1)),
        };
    }
    if let Some((_, length)) = open {
        run(length);
    }
}

impl RunCount {
    /// Adds one application of a pivot whose columns right of the lead are `columns`, ascending.
    pub fn add(&mut self, columns: impl IntoIterator<Item = u32>) {
        for_each_run(columns, |length| {
            let bucket = RUN_BUCKETS.iter().rposition(|&b| length >= b).unwrap_or(0);
            self.runs[bucket] += 1;
            self.products[bucket] += u64::from(length);
        });
    }
}

/// The shortest run #1584's segmented pivot stores as a dense segment.
pub const SEGMENT_MIN: u32 = 4;

/// #1584: sparse pivots split as a segmented layout would store them. Runs of [`SEGMENT_MIN`]
/// columns or more become segments, each applied as four-column steps and a scalar tail; the
/// other entries stay a scalar remainder.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SegmentCount {
    pub pivots: u64,
    /// Pivots with at least one segment.
    pub segmented: u64,
    pub entries: u64,
    /// Runs of exactly 4, 5, 6 and 7 columns.
    pub short_runs: [u64; 4],
    /// Runs of 8 columns or more, and their entries.
    pub long_runs: u64,
    pub long_entries: u64,
    /// Over every segment: four-column steps, and the entries left to its scalar tail.
    pub vector_steps: u64,
    pub tail_entries: u64,
}

impl SegmentCount {
    /// Adds a pivot whose columns right of the lead are `columns`, ascending.
    pub fn add(&mut self, columns: &[u32]) {
        let mut segments = 0;
        for_each_run(columns.iter().copied(), |length| {
            if length < SEGMENT_MIN {
                return;
            }
            segments += 1;
            match length {
                4..=7 => self.short_runs[length as usize - 4] += 1,
                _ => {
                    self.long_runs += 1;
                    self.long_entries += u64::from(length);
                }
            }
            self.vector_steps += u64::from(length / 4);
            self.tail_entries += u64::from(length % 4);
        });
        self.pivots += 1;
        self.segmented += u64::from(segments > 0);
        self.entries += columns.len() as u64;
    }

    /// Entries in runs of 4 to 7.
    pub fn short_entries(&self) -> u64 {
        (4..).zip(self.short_runs).map(|(l, n)| l * n).sum()
    }

    /// Segments: runs of 4 or more.
    pub fn segments(&self) -> u64 {
        self.short_runs.iter().sum::<u64>() + self.long_runs
    }

    /// Entries left in the scalar remainder: runs of 1 to 3.
    pub fn remainder(&self) -> u64 {
        self.entries - self.short_entries() - self.long_entries
    }
}

/// What follows a pivot consultation inside the kernel, until the next one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Arm {
    /// A lane pivot stored dense: the AVX2 arm.
    Dense = 0,
    /// A lane pivot stored as columns and values: the scalar arm.
    Sparse = 1,
    /// A field-row pivot, on a batch off the lane.
    Field = 2,
    /// No pivot: the entry leaves in the output row.
    Unpivoted = 3,
}

/// One arm's applications and the time from each consultation to the next.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ArmCount {
    pub applications: u64,
    /// Nonzeros right of the lead, summed over applications: the engine's product count.
    pub products: u64,
    /// Cells the application visits: the stored span for a dense pivot, else `products`.
    pub cells: u64,
    /// Under [`Detail::Arms`]: the application, then the scan to the next nonzero column.
    pub ticks: u64,
}

/// The batches reduced in one representation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PathCount {
    pub batches: u64,
    /// Rows reduced as targets, promoted reducers included.
    pub targets: u64,
    pub reducer_rows: u64,
    pub reducer_entries: u64,
    /// Entries loaded into the working row.
    pub target_entries: u64,
    /// Entries the kernel returned at unpivoted columns.
    pub out_entries: u64,
    pub products: u64,
    /// Inside the kernel call, load and output included.
    pub kernel_ticks: u64,
    /// Of `kernel_ticks`, from entry to the first pivot consultation: loading the target row.
    pub load_ticks: u64,
}

/// A run's counts. `lane` and `field` partition its batches.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LaneCensus {
    pub lane: PathCount,
    pub field: PathCount,
    /// Reducer rows by the storage `LaneKernel::default()` gave them, and the dense ones' spans.
    pub dense_reducer_rows: u64,
    pub dense_reducer_entries: u64,
    pub dense_reducer_cells: u64,
    /// Field rows to lane rows for the reducer block.
    pub reducer_in_ticks: u64,
    /// New elements' rows, normalized as field rows, put back in lane form as cascade pivots.
    pub element_rows_in: u64,
    pub element_entries_in: u64,
    pub element_in_ticks: u64,
    /// Lane rows back to field rows: elements at settlement and promoted reducers.
    pub rows_back: u64,
    pub entries_back: u64,
    pub back_ticks: u64,
    pub dense: ArmCount,
    pub sparse: ArmCount,
    pub field_pivots: ArmCount,
    /// Consultations that found no pivot; `ticks` is the scan to the next nonzero column.
    pub unpivoted: ArmCount,
    /// Under [`Detail::Runs`]: the sparse arm's applications by consecutive-column run.
    pub sparse_runs: RunCount,
    /// Under [`Detail::Runs`]: the same split of field-row pivots, the contrast at a field with
    /// no lane.
    pub field_runs: RunCount,
    /// Under [`Detail::Runs`]: every sparse-arm application, segmented.
    pub segments_applied: SegmentCount,
    /// Under [`Detail::Runs`]: each sparse pivot applied in a batch, once a batch, segmented.
    pub segments_stored: SegmentCount,
}

impl LaneCensus {
    fn arm(&mut self, arm: Arm) -> &mut ArmCount {
        match arm {
            Arm::Dense => &mut self.dense,
            Arm::Sparse => &mut self.sparse,
            Arm::Field => &mut self.field_pivots,
            Arm::Unpivoted => &mut self.unpivoted,
        }
    }

    /// Every counter by name, for a report.
    pub fn fields(&self) -> Vec<(String, u64)> {
        let mut out = Vec::new();
        for (name, p) in [("lane", &self.lane), ("field", &self.field)] {
            out.extend([
                (format!("{name}_batches"), p.batches),
                (format!("{name}_targets"), p.targets),
                (format!("{name}_reducer_rows"), p.reducer_rows),
                (format!("{name}_reducer_entries"), p.reducer_entries),
                (format!("{name}_target_entries"), p.target_entries),
                (format!("{name}_out_entries"), p.out_entries),
                (format!("{name}_products"), p.products),
                (format!("{name}_kernel_ticks"), p.kernel_ticks),
                (format!("{name}_load_ticks"), p.load_ticks),
            ]);
        }
        out.extend([
            ("dense_reducer_rows".to_string(), self.dense_reducer_rows),
            (
                "dense_reducer_entries".to_string(),
                self.dense_reducer_entries,
            ),
            ("dense_reducer_cells".to_string(), self.dense_reducer_cells),
            ("reducer_in_ticks".to_string(), self.reducer_in_ticks),
            ("element_rows_in".to_string(), self.element_rows_in),
            ("element_entries_in".to_string(), self.element_entries_in),
            ("element_in_ticks".to_string(), self.element_in_ticks),
            ("rows_back".to_string(), self.rows_back),
            ("entries_back".to_string(), self.entries_back),
            ("back_ticks".to_string(), self.back_ticks),
        ]);
        for (name, a) in [
            ("dense", &self.dense),
            ("sparse", &self.sparse),
            ("field_pivot", &self.field_pivots),
            ("unpivoted", &self.unpivoted),
        ] {
            out.extend([
                (format!("{name}_applications"), a.applications),
                (format!("{name}_products"), a.products),
                (format!("{name}_cells"), a.cells),
                (format!("{name}_ticks"), a.ticks),
            ]);
        }
        for (name, count) in [("sparse", &self.sparse_runs), ("field", &self.field_runs)] {
            for (k, from) in RUN_BUCKETS.iter().enumerate() {
                out.extend([
                    (format!("{name}_runs_from_{from}"), count.runs[k]),
                    (
                        format!("{name}_run_products_from_{from}"),
                        count.products[k],
                    ),
                ]);
            }
        }
        for (name, count) in [
            ("segments_applied", &self.segments_applied),
            ("segments_stored", &self.segments_stored),
        ] {
            out.extend([
                (format!("{name}_pivots"), count.pivots),
                (format!("{name}_segmented"), count.segmented),
                (format!("{name}_entries"), count.entries),
            ]);
            for (length, runs) in (4..).zip(count.short_runs) {
                out.push((format!("{name}_runs_of_{length}"), runs));
            }
            out.extend([
                (format!("{name}_runs_from_8"), count.long_runs),
                (format!("{name}_entries_from_8"), count.long_entries),
                (format!("{name}_vector_steps"), count.vector_steps),
                (format!("{name}_tail_entries"), count.tail_entries),
            ]);
        }
        out
    }
}

/// #1572's pivot sample: windows of the 31-bit lane's sparse-arm applications, for the
/// standalone screen of `examples/sparse_arm_screen`. Pivots are numbered within the sample, a
/// pivot applied twice in one batch is stored once, and nothing is timed.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SparseSample {
    /// Each sampled pivot's columns right of the lead, ascending, and its raw values.
    pub pivots: Vec<(Vec<u32>, Vec<u32>)>,
    /// Runs of consecutive sampled applications within one target row, in order, as
    /// `(pivot, ordinal)`. The ordinal counts the row's pivot applications before this one, on
    /// every arm, so it is at least the products any cell of the row has taken.
    pub rows: Vec<Vec<(u32, u32)>>,
}

impl SparseSample {
    /// Products the sampled applications cost.
    pub fn products(&self) -> u64 {
        self.rows
            .iter()
            .flatten()
            .map(|&(p, _)| self.pivots[p as usize].0.len() as u64)
            .sum()
    }
}

/// What [`sample`] keeps: of every `every` sparse-arm applications, counted across the run, the
/// first `window`, while the sample holds fewer than `max_products` products. Applications are
/// kept in proportion to where the run makes them, in runs that keep their order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sampling {
    pub every: u64,
    pub window: u64,
    pub max_products: u64,
}

#[derive(Default)]
struct Sampler {
    sampling: Option<Sampling>,
    sample: SparseSample,
    products: u64,
    /// Sparse-arm applications so far.
    applications: u64,
    /// Whether the last application of the current target row was kept.
    open: bool,
    ordinal: u32,
    /// The current batch's pivots by heap address, each with its sample indices.
    seen: std::collections::HashMap<usize, Vec<u32>>,
}

impl Sampler {
    fn batch(&mut self) {
        self.seen.clear();
    }

    fn row_begin(&mut self) {
        self.ordinal = 0;
        self.open = false;
    }

    fn pivot<F>(&mut self, row: Option<&LaneRow<F>>, applied: bool) {
        let Some(sampling) = self.sampling else {
            return;
        };
        if let Some((columns, values)) =
            row.and_then(|r| Some((r.census_sparse_columns()?, r.census_sparse_values_31()?)))
        {
            let k = self.applications;
            self.applications += 1;
            let keep = k % sampling.every.max(1) < sampling.window
                && self.products < sampling.max_products;
            if keep {
                let index = self.index(columns, values);
                self.products += columns.len() as u64;
                if !self.open {
                    self.sample.rows.push(Vec::new());
                }
                if let Some(run) = self.sample.rows.last_mut() {
                    run.push((index, self.ordinal));
                }
            }
            self.open = keep;
        }
        if applied {
            self.ordinal += 1;
        }
    }

    /// The pivot's index in the sample. A pivot lives as long as its batch, so its heap address
    /// names it within the batch; contents are compared too, so a reused address cannot alias.
    fn index(&mut self, columns: &[u32], values: &[u32]) -> u32 {
        let pivots = &mut self.sample.pivots;
        let known = self.seen.entry(columns.as_ptr() as usize).or_default();
        if let Some(&k) = known.iter().find(|&&k| {
            let (c, v) = &pivots[k as usize];
            c.as_slice() == columns && v.as_slice() == values
        }) {
            return k;
        }
        let k = pivots.len() as u32;
        pivots.push((columns.to_vec(), values.to_vec()));
        known.push(k);
        k
    }
}

#[derive(Default)]
struct State {
    on: bool,
    detail: Detail,
    census: LaneCensus,
    sampler: Sampler,
    /// The current batch's sparse pivots already in `segments_stored`, by heap address, length
    /// and last column.
    stored: std::collections::HashSet<(usize, usize, u32)>,
    /// Whether the batch being eliminated reduces in a lane.
    lane_batch: bool,
    row_start: u64,
    last: u64,
    /// What the time since `last` is charged to; `None` before a row's first consultation.
    after: Option<Arm>,
}

impl State {
    fn path(&mut self) -> &mut PathCount {
        if self.lane_batch {
            &mut self.census.lane
        } else {
            &mut self.census.field
        }
    }
}

thread_local! {
    static STATE: RefCell<State> = RefCell::new(State::default());
}

/// The clock every `*_ticks` counter is read from: the TSC on x86-64, nanoseconds elsewhere.
pub fn ticks() -> u64 {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: `rdtsc` is unprivileged and present on every x86-64 CPU.
    unsafe {
        core::arch::x86_64::_rdtsc()
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        static EPOCH: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
        EPOCH
            .get_or_init(std::time::Instant::now)
            .elapsed()
            .as_nanos() as u64
    }
}

/// Clears this thread's counters and starts counting.
pub fn start(detail: Detail) {
    STATE.with_borrow_mut(|s| {
        *s = State {
            on: true,
            detail,
            ..State::default()
        };
    });
}

/// Stops counting and returns this thread's counters.
pub fn finish() -> LaneCensus {
    STATE.with_borrow_mut(|s| std::mem::take(s).census)
}

/// After [`start`]: also keep #1572's [`SparseSample`] under `sampling`, until [`finish_sampled`].
pub fn sample(sampling: Sampling) {
    STATE.with_borrow_mut(|s| {
        s.sampler = Sampler {
            sampling: Some(sampling),
            ..Sampler::default()
        };
    });
}

/// [`finish`], and the sample [`sample`] asked for, empty if it did not.
pub fn finish_sampled() -> (LaneCensus, SparseSample) {
    STATE.with_borrow_mut(|s| {
        let state = std::mem::take(s);
        (state.census, state.sampler.sample)
    })
}

/// A batch whose reducer block was put in lane form from `started` on, or left as field rows
/// when `lane_rows` is `None`.
pub(super) fn batch<F>(
    started: u64,
    lane_rows: Option<&[LaneRow<F>]>,
    reducer_rows: usize,
    entries: usize,
    target_entries: usize,
) {
    let now = ticks();
    STATE.with_borrow_mut(|s| {
        if !s.on {
            return;
        }
        s.lane_batch = lane_rows.is_some();
        s.sampler.batch();
        s.stored.clear();
        let path = s.path();
        path.batches += 1;
        path.reducer_rows += reducer_rows as u64;
        path.reducer_entries += (entries - target_entries) as u64;
        let Some(rows) = lane_rows else { return };
        s.census.reducer_in_ticks += now - started;
        for row in rows {
            if let Some(cells) = row.census_dense_cells() {
                s.census.dense_reducer_rows += 1;
                s.census.dense_reducer_entries += row.nonzeros() + 1;
                s.census.dense_reducer_cells += cells;
            }
        }
    });
}

/// The kernel is about to reduce a target row of `entries` entries.
pub(super) fn row_begin(entries: usize) {
    STATE.with_borrow_mut(|s| {
        if !s.on {
            return;
        }
        let path = s.path();
        path.targets += 1;
        path.target_entries += entries as u64;
        s.after = None;
        s.sampler.row_begin();
        s.row_start = ticks();
        s.last = s.row_start;
    });
}

/// The kernel consulted the engine at a nonzero column and got `pivot`.
pub(super) fn pivot<F>(pivot: Option<&PivotRow<'_, F>>) {
    STATE.with_borrow_mut(|s| {
        if !s.on {
            return;
        }
        let (arm, products, cells) = match pivot {
            None => (Arm::Unpivoted, 0, 0),
            Some(PivotRow::Field(row)) => (Arm::Field, row.len() as u64 - 1, row.len() as u64 - 1),
            Some(shared @ (PivotRow::Shared(..) | PivotRow::Narrow(..))) => {
                (Arm::Field, shared.products(), shared.products())
            }
            Some(PivotRow::Lane(row)) => match row.census_dense_cells() {
                Some(cells) => (Arm::Dense, row.nonzeros(), cells),
                None => (Arm::Sparse, row.nonzeros(), row.nonzeros()),
            },
        };
        if s.detail == Detail::Runs {
            match pivot {
                Some(PivotRow::Lane(row)) => {
                    if let Some(columns) = row.census_sparse_columns() {
                        s.census.sparse_runs.add(columns.iter().copied());
                        s.census.segments_applied.add(columns);
                        let key = (
                            columns.as_ptr() as usize,
                            columns.len(),
                            columns.last().copied().unwrap_or(0),
                        );
                        if s.stored.insert(key) {
                            s.census.segments_stored.add(columns);
                        }
                    }
                }
                Some(PivotRow::Field(row)) => {
                    s.census
                        .field_runs
                        .add(row[1..].iter().map(|entry| entry.0));
                }
                Some(PivotRow::Shared(columns, _)) => {
                    s.census.field_runs.add(columns[1..].iter().copied());
                }
                Some(PivotRow::Narrow(columns, _)) => {
                    s.census
                        .field_runs
                        .add(columns[1..].iter().map(|&c| u32::from(c)));
                }
                None => {}
            }
        }
        let lane_row = match pivot {
            Some(PivotRow::Lane(row)) => Some(*row),
            _ => None,
        };
        s.sampler.pivot(lane_row, pivot.is_some());
        let count = s.census.arm(arm);
        count.applications += 1;
        count.products += products;
        count.cells += cells;
        match s.after {
            None => {
                let now = ticks();
                let load = now - s.last;
                s.path().load_ticks += load;
                s.last = now;
            }
            Some(before) if s.detail == Detail::Arms => {
                let now = ticks();
                s.census.arm(before).ticks += now - s.last;
                s.last = now;
            }
            Some(_) => {}
        }
        s.after = Some(arm);
    });
}

/// The kernel returned `out_entries` entries after `products` products.
pub(super) fn row_end(out_entries: usize, products: u64) {
    let now = ticks();
    STATE.with_borrow_mut(|s| {
        if !s.on {
            return;
        }
        match s.after {
            Some(before) if s.detail == Detail::Arms => s.census.arm(before).ticks += now - s.last,
            // A row that consulted nothing was all load.
            None => s.path().load_ticks += now - s.last,
            Some(_) => {}
        }
        let kernel = now - s.row_start;
        let path = s.path();
        path.kernel_ticks += kernel;
        path.out_entries += out_entries as u64;
        path.products += products;
    });
}

/// A new element's `entries`-entry field row was put in lane form from `started` on.
pub(super) fn element_in(started: u64, entries: usize) {
    let now = ticks();
    STATE.with_borrow_mut(|s| {
        if s.on {
            s.census.element_rows_in += 1;
            s.census.element_entries_in += entries as u64;
            s.census.element_in_ticks += now - started;
        }
    });
}

/// A lane row was converted back to an `entries`-entry field row from `started` on.
pub(super) fn back(started: u64, entries: usize) {
    let now = ticks();
    STATE.with_borrow_mut(|s| {
        if s.on {
            s.census.rows_back += 1;
            s.census.entries_back += entries as u64;
            s.census.back_ticks += now - started;
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::{FiniteField, Zp2147483647, Zp32003},
        grobner::{
            benchmark_systems::{eco, katsura},
            sigf4::{sig_f4_reported, SigF4Options},
        },
        poly::{MonomialOrder, MultivariatePolynomial},
    };

    /// One serial run's census and the engine's own batch, lane-batch and product counts.
    fn counted<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        min_reuse: u32,
        detail: Detail,
    ) -> (LaneCensus, u64, u64, u64) {
        let options = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                prime31_lane_min_reuse: min_reuse,
                ..(SigF4Options::default()).tuning
            },
            ..SigF4Options::default()
        };
        start(detail);
        let (result, stats) =
            sig_f4_reported(system, MonomialOrder::GradedReverseLexicographic, &options);
        let census = finish();
        result.expect("the run completes");
        (
            census,
            stats.batches as u64,
            stats.lane_batches as u64,
            stats.coefficient_products,
        )
    }

    // The census partitions the engine's batches and products between the lane and field rows.
    #[test]
    fn test_census_partitions_the_engines_batches_and_products() {
        let (census, batches, lane_batches, products) =
            counted(&katsura::<6, Zp2147483647>(), 4, Detail::Batches);
        assert_eq!(census.lane.batches, lane_batches);
        assert_eq!(census.lane.batches + census.field.batches, batches);
        assert!(census.lane.batches > 0 && census.field.batches > 0);
        assert_eq!(census.lane.products + census.field.products, products);
        assert_eq!(
            census.dense.products + census.sparse.products,
            census.lane.products
        );
        assert_eq!(census.field_pivots.products, census.field.products);
    }

    // Forcing the lane on every batch leaves nothing on field rows, and every element's row is
    // converted in once and back once.
    #[test]
    fn test_forced_lane_converts_every_element_in_and_back() {
        let (census, batches, lane_batches, _) =
            counted(&eco::<6, Zp2147483647>(), 0, Detail::Batches);
        assert_eq!(lane_batches, batches);
        assert_eq!(census.field, PathCount::default());
        assert_eq!(census.field_pivots, ArmCount::default());
        assert!(census.element_rows_in > 0);
        assert!(census.rows_back >= census.element_rows_in);
        assert!(census.entries_back >= census.element_entries_in);
        assert!(
            census.dense_reducer_cells >= census.dense_reducer_entries - census.dense_reducer_rows
        );
    }

    // A field with no 31-bit lane is counted entirely on field rows, with no conversion.
    #[test]
    fn test_a_field_without_the_lane_converts_nothing() {
        let (census, batches, lane_batches, products) =
            counted(&katsura::<5, Zp32003>(), 4, Detail::Batches);
        assert_eq!(lane_batches, 0);
        assert_eq!(census.lane, PathCount::default());
        assert_eq!(census.field.batches, batches);
        assert_eq!(census.field.products, products);
        assert_eq!(census.reducer_in_ticks + census.back_ticks, 0);
        assert_eq!(census.rows_back + census.element_rows_in, 0);
    }

    // Clocking the arms changes no count, and charges every arm it saw applied.
    #[test]
    fn test_arm_detail_changes_no_count() {
        let system = katsura::<6, Zp2147483647>();
        let (coarse, ..) = counted(&system, 4, Detail::Batches);
        let (fine, ..) = counted(&system, 4, Detail::Arms);
        for (a, b) in coarse.fields().iter().zip(fine.fields()) {
            assert_eq!(a.0, b.0);
            if !a.0.ends_with("_ticks") {
                assert_eq!(a.1, b.1, "{}", a.0);
            }
        }
        assert_eq!(coarse.dense.ticks + coarse.sparse.ticks, 0);
        for arm in [fine.dense, fine.sparse, fine.field_pivots] {
            assert_eq!(arm.applications > 0, arm.ticks > 0);
        }
    }

    // A pivot's columns split into maximal consecutive runs, bucketed by length.
    #[test]
    fn test_run_count_splits_maximal_runs() {
        let mut runs = RunCount::default();
        runs.add([]);
        assert_eq!(runs, RunCount::default());
        // Runs of 1, 3, 8 and 2.
        let mut columns = vec![2, 5, 6, 7];
        columns.extend(20..28);
        columns.extend([40, 41]);
        runs.add(columns);
        assert_eq!(runs.runs, [1, 1, 1, 0, 1, 0, 0, 0]);
        assert_eq!(runs.products, [1, 2, 3, 0, 8, 0, 0, 0]);
        runs.add(100..300);
        assert_eq!(runs.runs[7], 1);
        assert_eq!(runs.products.iter().sum::<u64>(), 14 + 200);
    }

    // A segmented pivot keeps runs of four or more as segments of four-column steps and a tail.
    #[test]
    fn test_segment_count_splits_runs_at_four() {
        let mut count = SegmentCount::default();
        count.add(&[]);
        assert_eq!(count.pivots, 1);
        assert_eq!(count.segmented, 0);
        // Runs of 1, 3, 9, 4, 6 and 2.
        let mut columns = vec![2, 5, 6, 7];
        columns.extend(20..29);
        columns.extend(40..44);
        columns.extend(50..56);
        columns.extend([60, 61]);
        count.add(&columns);
        assert_eq!(count.pivots, 2);
        assert_eq!(count.segmented, 1);
        assert_eq!(count.entries, 25);
        assert_eq!(count.short_runs, [1, 0, 1, 0]);
        assert_eq!((count.long_runs, count.long_entries), (1, 9));
        assert_eq!(count.short_entries(), 10);
        assert_eq!(count.remainder(), 6);
        // 9 = 2 steps + 1, 4 = 1 + 0, 6 = 1 + 2.
        assert_eq!((count.vector_steps, count.tail_entries), (4, 3));
        assert_eq!(count.segments(), 3);
    }

    // Under `Runs`, the segmented split covers every sparse-arm application and product, agrees
    // with the run buckets, and counts each stored pivot once a batch.
    #[test]
    fn test_segments_agree_with_the_run_buckets() {
        let system = eco::<7, Zp2147483647>();
        let (coarse, ..) = counted(&system, 0, Detail::Batches);
        assert_eq!(coarse.segments_applied, SegmentCount::default());
        assert_eq!(coarse.segments_stored, SegmentCount::default());
        let (census, ..) = counted(&system, 0, Detail::Runs);
        let (applied, stored, runs) = (
            census.segments_applied,
            census.segments_stored,
            census.sparse_runs,
        );
        assert!(census.sparse.products > 0);
        assert_eq!(applied.pivots, census.sparse.applications);
        assert_eq!(applied.entries, census.sparse.products);
        assert_eq!(applied.short_runs.iter().sum::<u64>(), runs.runs[3]);
        assert_eq!(applied.short_entries(), runs.products[3]);
        assert_eq!(applied.long_runs, runs.runs[4..].iter().sum::<u64>());
        assert_eq!(applied.long_entries, runs.products[4..].iter().sum::<u64>());
        assert_eq!(applied.remainder(), runs.products[..3].iter().sum::<u64>());
        assert_eq!(
            4 * applied.vector_steps + applied.tail_entries,
            applied.short_entries() + applied.long_entries
        );
        assert!(stored.pivots > 0 && stored.pivots < applied.pivots);
        assert!(stored.entries < applied.entries);
        assert!(stored.segmented <= stored.pivots);
    }

    // Counting runs changes no other count, and the runs hold every sparse-arm product.
    #[test]
    fn test_runs_partition_the_sparse_arms_products() {
        let system = eco::<7, Zp2147483647>();
        let (coarse, ..) = counted(&system, 0, Detail::Batches);
        let (runs, ..) = counted(&system, 0, Detail::Runs);
        for (a, b) in coarse.fields().iter().zip(runs.fields()) {
            if !a.0.ends_with("_ticks") && !a.0.contains("_run") && !a.0.starts_with("segments_") {
                assert_eq!(a.1, b.1, "{}", a.0);
            }
        }
        assert_eq!(coarse.sparse_runs, RunCount::default());
        assert!(runs.sparse.products > 0);
        assert_eq!(
            runs.sparse_runs.products.iter().sum::<u64>(),
            runs.sparse.products
        );
        let runs_total: u64 = runs.sparse_runs.runs.iter().sum();
        assert!(runs_total > 0 && runs_total <= runs.sparse.products);
    }

    // Under `Runs`, a field with no lane has every product in a field-pivot run and no sparse run.
    #[test]
    fn test_runs_cover_field_pivots_on_a_field_without_the_lane() {
        let (census, ..) = counted(&katsura::<5, Zp32003>(), 4, Detail::Runs);
        assert_eq!(census.sparse_runs, RunCount::default());
        assert!(census.field_pivots.products > 0);
        assert_eq!(
            census.field_runs.products.iter().sum::<u64>(),
            census.field_pivots.products
        );
    }

    // Two runs of the same system report the same counts: only the clocks differ.
    #[test]
    fn test_run_counts_are_deterministic() {
        let system = katsura::<6, Zp2147483647>();
        let (first, ..) = counted(&system, 4, Detail::Runs);
        let (second, ..) = counted(&system, 4, Detail::Runs);
        assert!(first.sparse_runs.products.iter().sum::<u64>() > 0);
        assert!(first.field_runs.products.iter().sum::<u64>() > 0);
        for (a, b) in first.fields().iter().zip(second.fields()) {
            if !a.0.ends_with("_ticks") {
                assert_eq!(a, &b);
            }
        }
    }

    // A run counted under `Runs` returns the basis and work counters of an uncounted run.
    #[test]
    fn test_counting_runs_leaves_the_basis_and_work_unchanged() {
        let system = katsura::<6, Zp2147483647>();
        let options = SigF4Options::default();
        let order = MonomialOrder::GradedReverseLexicographic;
        let _ = finish();
        let (plain, plain_stats) = sig_f4_reported(&system, order, &options);
        start(Detail::Runs);
        let (counted, counted_stats) = sig_f4_reported(&system, order, &options);
        assert!(finish().sparse.products > 0);
        assert_eq!(plain.expect("completes"), counted.expect("completes"));
        assert_eq!(
            plain_stats.coefficient_products,
            counted_stats.coefficient_products
        );
        assert_eq!(plain_stats.batches, counted_stats.batches);
    }

    // Sampling every row of every batch keeps every sparse-arm product and changes no count; a
    // narrower sample keeps a subset, and every row's ordinals increase.
    #[test]
    fn test_sample_holds_the_sparse_arms_applications() {
        let system = eco::<7, Zp2147483647>();
        let order = MonomialOrder::GradedReverseLexicographic;
        let options = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                prime31_lane_min_reuse: 0,
                ..(SigF4Options::default()).tuning
            },
            ..SigF4Options::default()
        };
        let (plain, ..) = counted(&system, 0, Detail::Batches);
        let run = |sampling| {
            start(Detail::Batches);
            sample(sampling);
            let (result, _) = sig_f4_reported(&system, order, &options);
            result.expect("the run completes");
            finish_sampled()
        };
        let (census, all) = run(Sampling {
            every: 1,
            window: 1,
            max_products: u64::MAX,
        });
        for (a, b) in plain.fields().iter().zip(census.fields()) {
            if !a.0.ends_with("_ticks") {
                assert_eq!(a, &b);
            }
        }
        assert!(census.sparse.products > 0);
        assert_eq!(all.products(), census.sparse.products);
        for (columns, values) in &all.pivots {
            assert_eq!(columns.len(), values.len());
            assert!(columns.windows(2).all(|w| w[0] < w[1]));
            assert!(values.iter().all(|&v| v < (1 << 31) - 1));
        }
        for row in &all.rows {
            assert!(row.windows(2).all(|w| w[0].1 < w[1].1));
        }
        let applications: usize = all.rows.iter().map(Vec::len).sum();
        assert_eq!(applications as u64, census.sparse.applications);
        let (_, some) = run(Sampling {
            every: 10,
            window: 3,
            max_products: 1000,
        });
        assert!(some.products() > 0 && some.products() < all.products());
        // Runs of at most three, from every tenth application on.
        assert!(some.rows.iter().all(|run| (1..=3).contains(&run.len())));
    }

    // Nothing is counted before `start` or after `finish`.
    #[test]
    fn test_census_is_off_unless_started() {
        let options = SigF4Options::default();
        let order = MonomialOrder::GradedReverseLexicographic;
        let _ = finish();
        let _ = sig_f4_reported(&katsura::<5, Zp2147483647>(), order, &options);
        assert_eq!(finish(), LaneCensus::default());
    }
}
