//! #1606's count: how many of the signature engine's pivot applications four adjacent targets
//! would share, and what a reducer-block pass first costs at one worker.
//!
//! Per thread and off until [`start`], as `lane_census` is. Under [`Pass::Serial`] the engine
//! runs as shipped and its serial pass is banded: a batch's targets are grouped [`BAND`] at a
//! time in signature order, and each reducer-block pivot is counted once per band with the lanes
//! that applied it. A promoted reducer row (#961) is no target of the batch as built, so it joins
//! no band and its reads are counted apart. Under [`Pass::BlockFirst`] the engine
//! reduces every target against the reducer block alone first, on the calling thread, as more
//! than one worker does (design 2's pass), and that pass is banded instead; the serial finish
//! is counted by source and arm and not banded.
//!
//! A lane's multiplier at a pivot column is its cell there once every pivot left of the column
//! has been applied, so the counts are taken on the real elimination and not on the rows as
//! loaded. In the block pass a target's cells depend on no other target, so the lanes of a read
//! are exactly the rows a four-row band over the reducer block would subtract that pivot from.
//!
//! A row's **prefix** is its reducer-block applications before the first earlier target it
//! applies. Up to there the serial pass has done exactly what a block pass would, so a band that
//! stops each lane where an earlier target leads shares the prefix reads and adds no product.
//! Only the serial pass has prefixes to count: the block pass applies no target, so every read
//! of it is in one.

use std::{cell::RefCell, collections::HashMap};

use super::engine::PivotRow;

/// Rows a band holds.
pub const BAND: usize = 4;

/// Which pass is banded, and whether the engine is made to run the block pass.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Pass {
    /// The engine's own one-worker pass: each target against reducers and earlier targets.
    #[default]
    Serial,
    /// Every target against the reducer block first, then the serial finish.
    BlockFirst,
}

/// The pass a row is being reduced in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Phase {
    /// Against the reducer block alone.
    Block,
    /// In signature order, against reducers and earlier targets.
    Finish,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Count {
    pub applications: u64,
    /// Nonzeros right of the lead, summed over applications.
    pub products: u64,
}

impl Count {
    fn add(&mut self, products: u64) {
        self.applications += 1;
        self.products += products;
    }
}

/// Applications by the pivot's storage: the lane's two arms, or a field row off the lane.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ArmCounts {
    pub sparse: Count,
    pub dense: Count,
    pub field: Count,
}

impl ArmCounts {
    fn arm(&mut self, arm: Arm) -> &mut Count {
        match arm {
            Arm::Sparse => &mut self.sparse,
            Arm::Dense => &mut self.dense,
            Arm::Field => &mut self.field,
        }
    }

    pub fn products(&self) -> u64 {
        self.sparse.products + self.dense.products + self.field.products
    }
}

/// One pass's applications by where the pivot came from.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PhaseCount {
    pub rows: u64,
    /// Pivots of the reducer block.
    pub block: ArmCounts,
    /// Earlier targets of the batch.
    pub targets: ArmCounts,
    /// Nonzero cells at a reducer's column that the signature rule kept the reducer from.
    pub refused: u64,
}

/// Reducer-block reads of the banded pass by the lanes that shared them: index `k - 1` holds the
/// reads `k` lanes applied and the products those applications cost.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Shared {
    pub reads: [u64; BAND],
    pub products: [u64; BAND],
}

impl Shared {
    /// Products in reads at least `lanes` lanes shared.
    pub fn products_from(&self, lanes: usize) -> u64 {
        self.products[lanes - 1..].iter().sum()
    }

    pub fn reads(&self) -> u64 {
        self.reads.iter().sum()
    }

    pub fn applications(&self) -> u64 {
        (1u64..).zip(self.reads).map(|(k, n)| k * n).sum()
    }
}

/// A run's counts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BandCensus {
    pub lane_batches: u64,
    pub field_batches: u64,
    /// The reducer-block pass; empty under [`Pass::Serial`].
    pub block_pass: PhaseCount,
    /// The serial pass, which is the whole elimination under [`Pass::Serial`].
    pub finish: PhaseCount,
    /// Bands of the banded pass, the last of a batch possibly short, and their rows.
    pub bands: u64,
    pub band_rows: u64,
    pub sparse: Shared,
    pub dense: Shared,
    pub field: Shared,
    /// Of `sparse` and `dense`, the applications before their rows' first earlier-target
    /// application, by the lanes whose prefix holds the read.
    pub prefix_sparse: Shared,
    pub prefix_dense: Shared,
    /// Reducer-block applications of promoted rows in the banded pass, which are in no band.
    pub promoted: ArmCounts,
}

impl BandCensus {
    /// Every counter by name, for a report.
    pub fn fields(&self) -> Vec<(String, u64)> {
        let mut out = vec![
            ("lane_batches".to_string(), self.lane_batches),
            ("field_batches".to_string(), self.field_batches),
            ("bands".to_string(), self.bands),
            ("band_rows".to_string(), self.band_rows),
        ];
        for (phase, count) in [("block_pass", &self.block_pass), ("finish", &self.finish)] {
            out.push((format!("{phase}_rows"), count.rows));
            out.push((format!("{phase}_refused"), count.refused));
            for (source, arms) in [("block", &count.block), ("target", &count.targets)] {
                for (arm, c) in [
                    ("sparse", arms.sparse),
                    ("dense", arms.dense),
                    ("field", arms.field),
                ] {
                    out.push((
                        format!("{phase}_{source}_{arm}_applications"),
                        c.applications,
                    ));
                    out.push((format!("{phase}_{source}_{arm}_products"), c.products));
                }
            }
        }
        for (arm, c) in [
            ("sparse", self.promoted.sparse),
            ("dense", self.promoted.dense),
            ("field", self.promoted.field),
        ] {
            out.push((format!("promoted_{arm}_applications"), c.applications));
            out.push((format!("promoted_{arm}_products"), c.products));
        }
        for (arm, shared) in [
            ("sparse", &self.sparse),
            ("dense", &self.dense),
            ("field", &self.field),
            ("prefix_sparse", &self.prefix_sparse),
            ("prefix_dense", &self.prefix_dense),
        ] {
            for k in 0..BAND {
                out.push((format!("band_{arm}_reads_{}", k + 1), shared.reads[k]));
                out.push((format!("band_{arm}_products_{}", k + 1), shared.products[k]));
            }
        }
        out
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Arm {
    #[default]
    Sparse,
    Dense,
    Field,
}

/// What a trace keeps: of every `every` sparse-arm reducer reads of the banded pass, counted as
/// a band first makes each, the first `window`, while the bands closed so far hold fewer than
/// `max_products` products. A band's first row makes its reads in ascending column, so a window
/// is mostly a run of adjacent reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TraceSampling {
    pub every: u64,
    pub window: u64,
    pub max_products: u64,
}

/// A sparse pivot of the 31-bit lane: its lead column, then the columns right of it, ascending,
/// with their raw values.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TracePivot {
    pub lead: u32,
    pub columns: Vec<u32>,
    pub values: Vec<u32>,
}

/// One band's sampled sparse-arm reducer reads, in ascending lead column: the order a band
/// swept once over its columns makes them in.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TraceBand {
    /// Rows in the band: [`BAND`], or fewer at the end of a batch.
    pub rows: u8,
    /// `(pivot, lanes, prefix)`: an index into [`BandTrace::pivots`]; bit `k` of `lanes` set
    /// when the band's row `k` applied it; and of those lanes, the ones that did so in their
    /// prefix.
    pub reads: Vec<(u32, u8, u8)>,
}

/// The sampled bands of a run, for a standalone four-row kernel to replay (#1607). A pivot read
/// by several bands of one batch is stored once.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BandTrace {
    pub pivots: Vec<TracePivot>,
    pub bands: Vec<TraceBand>,
}

const MAGIC: &[u8; 8] = b"ZB1606B1";

impl BandTrace {
    /// Products the traced applications cost: each read's length once per lane.
    pub fn products(&self) -> u64 {
        self.bands
            .iter()
            .flat_map(|band| &band.reads)
            .map(|&(p, lanes, _)| {
                u64::from(lanes.count_ones()) * self.pivots[p as usize].columns.len() as u64
            })
            .sum()
    }

    /// One more than the largest column any pivot reaches: the cells a replay needs.
    pub fn width(&self) -> u32 {
        self.pivots
            .iter()
            .map(|p| p.columns.last().copied().unwrap_or(p.lead) + 1)
            .max()
            .unwrap_or(0)
    }

    /// The trace at prime `p`, little-endian:
    ///
    /// ```text
    /// "ZB1606B1" p:u32  pivots:u32  { lead:u32  n:u32  n x varint column gap  n x u32 value }
    ///                   bands:u32   { rows:u8   n:u32  n x (varint pivot, u8 lanes) }
    /// ```
    ///
    /// A column gap is the column less the one before it, the lead before the first. A read's
    /// byte holds its lanes in the low four bits and its prefix lanes in the high four.
    pub fn to_bytes(&self, p: u32) -> Vec<u8> {
        let mut out = MAGIC.to_vec();
        let put = |out: &mut Vec<u8>, v: u32| out.extend_from_slice(&v.to_le_bytes());
        put(&mut out, p);
        put(&mut out, self.pivots.len() as u32);
        for pivot in &self.pivots {
            put(&mut out, pivot.lead);
            put(&mut out, pivot.columns.len() as u32);
            let mut last = pivot.lead;
            for &c in &pivot.columns {
                put_varint(&mut out, c - last);
                last = c;
            }
            for &v in &pivot.values {
                put(&mut out, v);
            }
        }
        put(&mut out, self.bands.len() as u32);
        for band in &self.bands {
            out.push(band.rows);
            put(&mut out, band.reads.len() as u32);
            for &(pivot, lanes, prefix) in &band.reads {
                put_varint(&mut out, pivot);
                out.push(lanes | prefix << 4);
            }
        }
        out
    }

    /// The prime and the trace [`Self::to_bytes`] wrote.
    ///
    /// # Errors
    /// On another magic, a short file, a pivot whose columns do not ascend from its lead, or a
    /// read that names no pivot, no lane, or a lane past the band's rows.
    pub fn from_bytes(bytes: &[u8]) -> Result<(u32, Self), String> {
        let mut r = Reader { bytes, at: 0 };
        if r.take(8)? != MAGIC {
            return Err("not a #1606 band trace".into());
        }
        let p = r.u32()?;
        let mut trace = BandTrace::default();
        for _ in 0..r.u32()? {
            let lead = r.u32()?;
            let n = r.u32()? as usize;
            let mut columns = Vec::with_capacity(n.min(1 << 20));
            let mut last = lead;
            for _ in 0..n {
                let gap = r.varint()?;
                if gap == 0 {
                    return Err("a pivot's columns must ascend from its lead".into());
                }
                last = last.checked_add(gap).ok_or("a column past u32")?;
                columns.push(last);
            }
            let values = (0..n).map(|_| r.u32()).collect::<Result<_, _>>()?;
            trace.pivots.push(TracePivot {
                lead,
                columns,
                values,
            });
        }
        for _ in 0..r.u32()? {
            let rows = r.take(1)?[0];
            if rows == 0 || usize::from(rows) > BAND {
                return Err(format!("a band of {rows} rows"));
            }
            let n = r.u32()? as usize;
            let mut reads = Vec::with_capacity(n.min(1 << 20));
            for _ in 0..n {
                let pivot = r.varint()?;
                let byte = r.take(1)?[0];
                let (lanes, prefix) = (byte & 0xf, byte >> 4);
                if pivot as usize >= trace.pivots.len() {
                    return Err("a read names no pivot".into());
                }
                if lanes == 0 || lanes >> rows != 0 || prefix & !lanes != 0 {
                    return Err("a read's lanes are not rows of its band".into());
                }
                reads.push((pivot, lanes, prefix));
            }
            trace.bands.push(TraceBand { rows, reads });
        }
        if r.at != bytes.len() {
            return Err("bytes after the trace".into());
        }
        Ok((p, trace))
    }
}

fn put_varint(out: &mut Vec<u8>, mut v: u32) {
    while v >= 0x80 {
        out.push(v as u8 | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self.at.checked_add(n).filter(|&e| e <= self.bytes.len());
        let end = end.ok_or("the trace ends early")?;
        let out = &self.bytes[self.at..end];
        self.at = end;
        Ok(out)
    }

    fn u32(&mut self) -> Result<u32, String> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn varint(&mut self) -> Result<u32, String> {
        let mut v = 0u32;
        for shift in (0..35).step_by(7) {
            let b = self.take(1)?[0];
            v |= u32::from(b & 0x7f)
                .checked_shl(shift)
                .ok_or("a varint past u32")?;
            if b & 0x80 == 0 {
                return Ok(v);
            }
        }
        Err("a varint past u32".into())
    }
}

/// A column's read in the open band.
#[derive(Clone, Copy, Default)]
struct Slot {
    lanes: u8,
    /// Of `lanes`, those that read the pivot in their prefix.
    prefix: u8,
    arm: Arm,
    products: u32,
    /// The pivot's index in the trace, when the band is kept and the pivot is a 31-bit sparse one.
    traced: Option<u32>,
}

/// The open band: which of its rows applied each reducer-block pivot.
#[derive(Default)]
struct Band {
    rows: u8,
    slots: Vec<Slot>,
    touched: Vec<u32>,
}

impl Band {
    fn read(&mut self, lane: u8, prefix: bool, column: usize, arm: Arm, products: u64) -> bool {
        if self.slots.len() <= column {
            self.slots.resize(column + 1, Slot::default());
        }
        let slot = &mut self.slots[column];
        let first = slot.lanes == 0;
        if first {
            self.touched.push(column as u32);
            slot.arm = arm;
            slot.products = products as u32;
            slot.traced = None;
            slot.prefix = 0;
        }
        slot.lanes |= 1 << lane;
        slot.prefix |= u8::from(prefix) << lane;
        first
    }
}

#[derive(Default)]
struct State {
    on: bool,
    pass: Pass,
    census: BandCensus,
    phase: Option<Phase>,
    /// Whether the current row is a lane of the open band, and still in its prefix.
    in_band: bool,
    prefix: bool,
    band: Band,
    sampling: Option<TraceSampling>,
    trace: BandTrace,
    traced_products: u64,
    /// Sparse-arm reads of the banded pass so far, each counted when its band first makes it.
    sparse_reads: u64,
    /// The batch's traced pivots by heap address, each with its trace indices.
    seen: HashMap<usize, Vec<u32>>,
}

impl State {
    fn banded(&self) -> Phase {
        match self.pass {
            Pass::Serial => Phase::Finish,
            Pass::BlockFirst => Phase::Block,
        }
    }

    /// Closes the open band into the histograms and, when kept, the trace.
    fn flush(&mut self) {
        let band = &mut self.band;
        if band.rows == 0 {
            return;
        }
        self.census.bands += 1;
        self.census.band_rows += u64::from(band.rows);
        band.touched.sort_unstable();
        let mut reads = Vec::new();
        for &c in &band.touched {
            let slot = std::mem::take(&mut band.slots[c as usize]);
            let k = slot.lanes.count_ones() as usize;
            let shared = match slot.arm {
                Arm::Sparse => &mut self.census.sparse,
                Arm::Dense => &mut self.census.dense,
                Arm::Field => &mut self.census.field,
            };
            shared.reads[k - 1] += 1;
            shared.products[k - 1] += k as u64 * u64::from(slot.products);
            let prefix = match slot.arm {
                Arm::Sparse => Some(&mut self.census.prefix_sparse),
                Arm::Dense => Some(&mut self.census.prefix_dense),
                Arm::Field => None,
            };
            let k_prefix = slot.prefix.count_ones() as usize;
            if let (Some(prefix), true) = (prefix, k_prefix > 0) {
                prefix.reads[k_prefix - 1] += 1;
                prefix.products[k_prefix - 1] += k_prefix as u64 * u64::from(slot.products);
            }
            if let Some(pivot) = slot.traced {
                reads.push((pivot, slot.lanes, slot.prefix));
                self.traced_products += k as u64 * u64::from(slot.products);
            }
        }
        if !reads.is_empty() {
            self.trace.bands.push(TraceBand {
                rows: band.rows,
                reads,
            });
        }
        band.touched.clear();
        band.rows = 0;
    }

    fn open_row(&mut self) {
        if usize::from(self.band.rows) == BAND {
            self.flush();
        }
        self.band.rows += 1;
    }

    /// The pivot's index in the trace. A pivot lives as long as its batch, so its heap address
    /// names it within the batch; contents are compared too, so a reused address cannot alias.
    fn traced(&mut self, lead: u32, columns: &[u32], values: &[u32]) -> u32 {
        let pivots = &mut self.trace.pivots;
        let known = self.seen.entry(columns.as_ptr() as usize).or_default();
        if let Some(&k) = known.iter().find(|&&k| {
            let pivot = &pivots[k as usize];
            pivot.lead == lead && pivot.columns == columns && pivot.values == values
        }) {
            return k;
        }
        let k = pivots.len() as u32;
        pivots.push(TracePivot {
            lead,
            columns: columns.to_vec(),
            values: values.to_vec(),
        });
        known.push(k);
        k
    }
}

thread_local! {
    static STATE: RefCell<State> = RefCell::new(State::default());
}

/// Clears this thread's counters and starts counting `pass`, keeping a trace under `sampling`.
pub fn start(pass: Pass, sampling: Option<TraceSampling>) {
    STATE.with_borrow_mut(|s| {
        *s = State {
            on: true,
            pass,
            sampling,
            ..State::default()
        };
    });
}

/// Stops counting and returns this thread's counters and trace.
pub fn finish() -> (BandCensus, BandTrace) {
    STATE.with_borrow_mut(|s| {
        s.flush();
        let state = std::mem::take(s);
        (state.census, state.trace)
    })
}

/// Whether this thread's batches are to run the reducer-block pass first, on this thread.
pub(super) fn block_first() -> bool {
    STATE.with_borrow(|s| s.on && s.pass == Pass::BlockFirst)
}

/// A batch begins, on the lane or on field rows. Bands do not cross batches.
pub(super) fn batch(lane: bool) {
    STATE.with_borrow_mut(|s| {
        if !s.on {
            return;
        }
        s.flush();
        s.seen.clear();
        s.phase = None;
        if lane {
            s.census.lane_batches += 1;
        } else {
            s.census.field_batches += 1;
        }
    });
}

/// A row is about to be reduced in `phase`; `target` says it is a target of the batch as built,
/// and not a promoted reducer row.
pub(super) fn row_begin(phase: Phase, target: bool) {
    STATE.with_borrow_mut(|s| {
        if !s.on {
            return;
        }
        // The block pass of a batch ends where its finish begins.
        if s.phase != Some(phase) && s.phase == Some(s.banded()) {
            s.flush();
        }
        s.phase = Some(phase);
        match phase {
            Phase::Block => s.census.block_pass.rows += 1,
            Phase::Finish => s.census.finish.rows += 1,
        }
        s.prefix = true;
        s.in_band = target && phase == s.banded();
        if s.in_band {
            s.open_row();
        }
    });
}

/// The row's cell at `column` is nonzero and the engine offered `pivot`. `from_block` says the
/// pivot is the reducer block's; `reducer` that the block has a row leading at the column, which
/// the signature rule may have refused.
pub(super) fn pivot<F>(
    column: usize,
    pivot: Option<&PivotRow<'_, F>>,
    from_block: bool,
    reducer: bool,
) {
    STATE.with_borrow_mut(|s| {
        if !s.on {
            return;
        }
        let Some(phase) = s.phase else { return };
        let banded = phase == s.banded();
        let count = match phase {
            Phase::Block => &mut s.census.block_pass,
            Phase::Finish => &mut s.census.finish,
        };
        if reducer && !from_block {
            count.refused += 1;
        }
        // The prefix ends at the first earlier target applied; an unpivoted column changes nothing.
        let prefix = s.prefix && (from_block || pivot.is_none());
        s.prefix = prefix;
        let Some(pivot) = pivot else { return };
        let (arm, sparse) = match pivot {
            PivotRow::Lane(row) => match row.census_sparse_columns() {
                Some(columns) => (
                    Arm::Sparse,
                    row.census_sparse_values_31()
                        .map(|values| (columns, values)),
                ),
                None => (Arm::Dense, None),
            },
            PivotRow::Field(_) | PivotRow::Shared(..) | PivotRow::Narrow(..) => (Arm::Field, None),
        };
        let products = pivot.products();
        let source = if from_block {
            &mut count.block
        } else {
            &mut count.targets
        };
        source.arm(arm).add(products);
        if !(banded && from_block) {
            return;
        }
        if !s.in_band {
            s.census.promoted.arm(arm).add(products);
            return;
        }
        let lane = s.band.rows - 1;
        let first = s.band.read(lane, prefix, column, arm, products);
        if let (true, Some((columns, values))) = (first, sparse) {
            let k = s.sparse_reads;
            s.sparse_reads += 1;
            let keep = s.sampling.is_some_and(|x| {
                k % x.every.max(1) < x.window && s.traced_products < x.max_products
            });
            if keep {
                let index = s.traced(column as u32, columns, values);
                s.band.slots[column].traced = Some(index);
            }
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
            sigf4::{lane_census, sig_f4_reported, SigF4Options, SigF4Statistics},
        },
        poly::{MonomialOrder, MultivariatePolynomial},
    };

    const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    fn options(workers: usize) -> SigF4Options {
        SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                prime31_lane_min_reuse: 0,
                ..(SigF4Options::default()).tuning
            },
            workers,
            ..SigF4Options::default()
        }
    }

    /// One one-worker run under `pass`: its counts, its trace, its basis and the engine's own
    /// statistics.
    #[allow(clippy::type_complexity)]
    fn counted<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        pass: Pass,
        sampling: Option<TraceSampling>,
    ) -> (
        BandCensus,
        BandTrace,
        Vec<MultivariatePolynomial<N, F>>,
        SigF4Statistics,
    ) {
        start(pass, sampling);
        let (result, stats) = sig_f4_reported(system, ORDER, &options(1));
        let (census, trace) = finish();
        (census, trace, result.expect("the run completes"), stats)
    }

    const ALL: Option<TraceSampling> = Some(TraceSampling {
        every: 1,
        window: 1,
        max_products: u64::MAX,
    });

    // A band's reads are counted once a column with the rows that applied them, by arm.
    #[test]
    fn test_a_band_counts_each_read_with_its_lanes() {
        let mut s = State {
            on: true,
            ..State::default()
        };
        for (row, columns) in [vec![3usize, 5], vec![5], vec![5, 9], vec![3, 5]]
            .iter()
            .enumerate()
        {
            s.open_row();
            for &c in columns {
                let arm = if c == 9 { Arm::Dense } else { Arm::Sparse };
                // Only row 0's read of column 3 is in a prefix.
                s.band.read(row as u8, row == 0 && c == 3, c, arm, 10);
            }
        }
        // A fifth row opens a second band.
        s.open_row();
        s.band.read(0, true, 5, Arm::Sparse, 10);
        s.flush();
        assert_eq!((s.census.bands, s.census.band_rows), (2, 5));
        assert_eq!(s.census.sparse.reads, [1, 1, 0, 1]);
        assert_eq!(s.census.sparse.products, [10, 20, 0, 40]);
        assert_eq!(s.census.dense.reads, [1, 0, 0, 0]);
        assert_eq!(s.census.sparse.products_from(2), 60);
        assert_eq!(s.census.sparse.applications(), 7);
        assert_eq!(s.census.prefix_sparse.reads, [2, 0, 0, 0]);
        assert_eq!(s.census.prefix_dense, Shared::default());
    }

    // The serial count splits the engine's products by source and arm, and its bands hold every
    // reducer-block application once.
    #[test]
    fn test_serial_counts_partition_the_engines_products() {
        let system = katsura::<6, Zp2147483647>();
        lane_census::start(lane_census::Detail::Batches);
        let (census, _, _, stats) = counted(&system, Pass::Serial, None);
        let lane = lane_census::finish();
        assert_eq!(census.block_pass, PhaseCount::default());
        let finish = census.finish;
        assert_eq!(
            finish.block.products() + finish.targets.products(),
            stats.coefficient_products
        );
        assert_eq!(
            finish.block.sparse.products + finish.targets.sparse.products,
            lane.sparse.products
        );
        assert_eq!(
            finish.block.dense.products + finish.targets.dense.products,
            lane.dense.products
        );
        assert!(finish.block.sparse.products > 0 && finish.targets.products() > 0);
        assert_eq!(census.lane_batches, stats.lane_batches as u64);
        assert!(census.band_rows <= finish.rows);
        assert!(census.prefix_sparse.products_from(1) <= census.sparse.products_from(1));
        assert!(census.prefix_sparse.products_from(1) > 0);
        for (shared, promoted, arm) in [
            (census.sparse, census.promoted.sparse, finish.block.sparse),
            (census.dense, census.promoted.dense, finish.block.dense),
            (census.field, census.promoted.field, finish.block.field),
        ] {
            assert_eq!(shared.products_from(1) + promoted.products, arm.products);
            assert_eq!(
                shared.applications() + promoted.applications,
                arm.applications
            );
        }
    }

    // Counting changes neither the basis nor the engine's product count, and is deterministic.
    #[test]
    fn test_counting_leaves_the_basis_and_products_unchanged() {
        let system = eco::<7, Zp2147483647>();
        let (plain, plain_stats) = sig_f4_reported(&system, ORDER, &options(1));
        let (census, _, basis, stats) = counted(&system, Pass::Serial, None);
        let (again, ..) = counted(&system, Pass::Serial, None);
        assert_eq!(basis, plain.expect("the run completes"));
        assert_eq!(stats.coefficient_products, plain_stats.coefficient_products);
        assert_eq!(census, again);
    }

    // The block-first pass at one worker returns the serial basis and makes the products a
    // two-worker run reports, with the block pass applying reducers only.
    #[test]
    fn test_block_first_keeps_the_basis_and_makes_the_team_products() {
        let system = katsura::<6, Zp2147483647>();
        let (_, _, serial, serial_stats) = counted(&system, Pass::Serial, None);
        let (census, _, basis, stats) = counted(&system, Pass::BlockFirst, None);
        let (_, team) = sig_f4_reported(&system, ORDER, &options(2));
        assert_eq!(basis, serial);
        assert_eq!(stats.coefficient_products, team.coefficient_products);
        assert!(stats.coefficient_products >= serial_stats.coefficient_products);
        assert_eq!(census.block_pass.targets, ArmCounts::default());
        assert!(census.block_pass.block.sparse.products > 0);
        assert_eq!(
            census.block_pass.block.products()
                + census.finish.block.products()
                + census.finish.targets.products(),
            stats.coefficient_products
        );
        // Only the block pass is banded.
        assert_eq!(census.band_rows, census.block_pass.rows);
        // The block pass applies no target, so all of it is prefix; the serial pass's prefixes
        // are part of that work, and less once a target cascades.
        assert_eq!(census.prefix_sparse, census.sparse);
        assert_eq!(census.prefix_dense, census.dense);
        let system = eco::<7, Zp2147483647>();
        let (serial_census, ..) = counted(&system, Pass::Serial, None);
        let (block_census, ..) = counted(&system, Pass::BlockFirst, None);
        assert!(serial_census.finish.targets.products() > 0);
        assert_eq!(block_census.promoted, ArmCounts::default());
        let (prefix, block) = (serial_census.prefix_sparse, block_census.sparse);
        assert!(prefix.products_from(1) > 0);
        assert!(prefix.products_from(1) < serial_census.sparse.products_from(1));
        assert!(prefix.products_from(1) <= block.products_from(1));
        assert!(prefix.applications() <= block.applications());
        assert_eq!(
            census.sparse.products.iter().sum::<u64>(),
            census.block_pass.block.sparse.products
        );
    }

    // A field with no lane is counted on field rows, and banded there.
    #[test]
    fn test_a_field_without_the_lane_counts_field_pivots() {
        let (census, trace, _, stats) = counted(&katsura::<5, Zp32003>(), Pass::Serial, ALL);
        assert_eq!(census.lane_batches, 0);
        assert_eq!(
            census.finish.block.field.products + census.finish.targets.field.products,
            stats.coefficient_products
        );
        assert_eq!(
            census.field.products_from(1) + census.promoted.field.products,
            census.finish.block.field.products
        );
        assert_eq!(trace, BandTrace::default());
    }

    // A trace of every band holds the banded pass's sparse-arm reads, lanes and all, changes no
    // count, and survives its file format.
    #[test]
    fn test_a_full_trace_holds_every_sparse_read_and_round_trips() {
        let system = eco::<7, Zp2147483647>();
        for pass in [Pass::Serial, Pass::BlockFirst] {
            let (plain, ..) = counted(&system, pass, None);
            let (census, trace, ..) = counted(&system, pass, ALL);
            assert_eq!(census, plain);
            assert!(trace.products() > 0);
            assert_eq!(trace.products(), census.sparse.products.iter().sum::<u64>());
            let (mut reads, mut in_prefix) = ([0u64; BAND], [0u64; BAND]);
            for band in &trace.bands {
                let leads: Vec<u32> = band
                    .reads
                    .iter()
                    .map(|r| trace.pivots[r.0 as usize].lead)
                    .collect();
                assert!(leads.windows(2).all(|w| w[0] < w[1]));
                for &(_, lanes, prefix) in &band.reads {
                    assert!(lanes != 0 && lanes >> band.rows == 0 && prefix & !lanes == 0);
                    reads[lanes.count_ones() as usize - 1] += 1;
                    if prefix != 0 {
                        in_prefix[prefix.count_ones() as usize - 1] += 1;
                    }
                }
            }
            assert_eq!(reads, census.sparse.reads);
            assert_eq!(in_prefix, census.prefix_sparse.reads);
            for pivot in &trace.pivots {
                assert_eq!(pivot.columns.len(), pivot.values.len());
                assert!(pivot.columns.first().is_none_or(|&c| c > pivot.lead));
                assert!(pivot.columns.windows(2).all(|w| w[0] < w[1]));
            }
            let p = (1u32 << 31) - 1;
            let bytes = trace.to_bytes(p);
            assert_eq!(BandTrace::from_bytes(&bytes), Ok((p, trace.clone())));
            assert!(BandTrace::from_bytes(&bytes[..bytes.len() - 1]).is_err());
            let (_, sampled, ..) = counted(
                &system,
                pass,
                Some(TraceSampling {
                    every: 5,
                    window: 2,
                    max_products: u64::MAX,
                }),
            );
            assert!(sampled.products() > 0 && sampled.products() < trace.products());
        }
    }

    // The format refuses a file that is not a trace, and a read outside its band.
    #[test]
    fn test_the_trace_format_refuses_malformed_files() {
        let trace = BandTrace {
            pivots: vec![TracePivot {
                lead: 2,
                columns: vec![4, 300],
                values: vec![7, 9],
            }],
            bands: vec![TraceBand {
                rows: 2,
                reads: vec![(0, 0b11, 0b01)],
            }],
        };
        assert_eq!((trace.products(), trace.width()), (4, 301));
        let bytes = trace.to_bytes(101);
        assert_eq!(BandTrace::from_bytes(&bytes), Ok((101, trace.clone())));
        assert!(BandTrace::from_bytes(b"ZB1572S1").is_err());
        let mut wide = trace.clone();
        wide.bands[0].reads[0].1 = 0b100;
        assert!(BandTrace::from_bytes(&wide.to_bytes(101)).is_err());
        let mut stray = trace.clone();
        stray.bands[0].reads[0] = (0, 0b01, 0b10);
        assert!(BandTrace::from_bytes(&stray.to_bytes(101)).is_err());
        let mut lost = trace;
        lost.bands[0].reads[0].0 = 1;
        assert!(BandTrace::from_bytes(&lost.to_bytes(101)).is_err());
    }

    // Nothing is counted, and no block pass is forced, before `start` or after `finish`.
    #[test]
    fn test_census_is_off_unless_started() {
        let system = katsura::<5, Zp2147483647>();
        assert!(!block_first());
        let (_, before) = sig_f4_reported(&system, ORDER, &options(1));
        assert_eq!(finish(), (BandCensus::default(), BandTrace::default()));
        start(Pass::BlockFirst, None);
        assert!(block_first());
        finish();
        assert!(!block_first());
        let (_, after) = sig_f4_reported(&system, ORDER, &options(1));
        assert_eq!(before.coefficient_products, after.coefficient_products);
    }
}
