//! Four or eight working rows of the 31-bit lane reduced in one sweep (#1607, #2250).
//!
//! A band holds its rows a column to a cell of 32 bytes (four rows) or 64 (eight), lane `k` of a
//! cell being row `k`'s cell there, so one read of a pivot row updates every row that applies it:
//! one 256-bit multiply-add per four rows and pivot entry where the CPU has AVX2, two 128-bit ones
//! with NEON on aarch64 (#1640), and the one-row step on each lane elsewhere. A lane that does not
//! apply the pivot takes multiplier zero. The cells start on 32-byte boundaries, so no 256-bit
//! move crosses a cache line (`docs/research/m39-band-census.md` §6); an eight-row cell is a line.
//!
//! Each row takes exactly the operations [`super::LaneWorkspace::reduce`] would give it alone, in
//! the same column order, when the rows are reduced in turn and each finished row is a pivot for
//! the rows after it. A row of the band that needs an earlier row of the same band at that row's
//! lead cannot have it: the earlier row is not finished. It records the multiplier instead (a
//! *relation*). From there the later row's true cell at a column is its stored cell plus, for
//! each relation, the multiplier times the earlier row's finished entry at that column. That
//! entry is zero wherever the earlier row took a pivot, and is otherwise the residue the sweep
//! has just left it with at this very column, so the sum is exact and costs one product per
//! entry of the earlier row's result, which is what applying that row would have cost.

use super::{Body, Lane, LaneRow, Pivot, Shared31, Wide, Word};
use crate::FiniteField;

#[cfg(feature = "research-band-trace")]
pub mod trace;
#[cfg(feature = "research-band-trace")]
use trace::Probe;

/// The probe of a build without #2280's instrument: nothing.
#[cfg(not(feature = "research-band-trace"))]
struct Probe<'p, F>(std::marker::PhantomData<&'p F>);

#[cfg(not(feature = "research-band-trace"))]
impl<'p, F> Probe<'p, F> {
    #[inline(always)]
    fn begin(_columns: usize) -> Self {
        Self(std::marker::PhantomData)
    }
    #[inline(always)]
    fn pivot(&mut self, _k: usize, _c: usize, _offered: Option<&'p LaneRow<F>>) {}
    #[inline(always)]
    fn lead(&mut self, _k: usize, _c: usize, _found: &BandLead) {}
    #[inline(always)]
    fn apply(&mut self, _row: &'p LaneRow<F>, _negated: &[u32; MAX_BAND_ROWS]) {}
    #[inline(always)]
    fn finish(
        self,
        _lane: &Lane<F>,
        _width: usize,
        _columns: usize,
        _rows: &[&[(u32, F)]],
        _done: &[BandRow<F>],
    ) {
    }
}

/// Rows a [`LaneBand`] reduces together unless it is built wider.
pub(crate) const BAND_ROWS: usize = 4;

/// The widest band: one 64-byte cell per column (#2250).
pub(crate) const MAX_BAND_ROWS: usize = 8;

/// One cache line of a band's cells: two columns of a four-row band, one of an eight-row band.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C, align(64))]
struct Line([u64; MAX_BAND_ROWS]);

/// A band's cells as one slice, column `c`'s lane `k` at `c * rows + k`.
fn flat(lines: &mut [Line]) -> &mut [u64] {
    // SAFETY: `Line` is `repr(C)` over `[u64; MAX_BAND_ROWS]`, so it has no padding, and the
    // lines are `lines.len() * MAX_BAND_ROWS` initialized `u64`s, borrowed for as long as `lines`.
    unsafe {
        std::slice::from_raw_parts_mut(
            lines.as_mut_ptr().cast::<u64>(),
            lines.len() * MAX_BAND_ROWS,
        )
    }
}

/// What the caller makes of the column a band row leads at.
#[derive(Clone, Copy, Debug)]
pub(crate) struct BandLead {
    /// Whether the row, once finished and made monic, is a pivot at this column for the band's
    /// later rows.
    pub(crate) pivot: bool,
    /// How many of the band's rows stay in the sweep past this column. The rest are frozen there:
    /// something the sweep cannot see must happen before they go on.
    pub(crate) keep: usize,
}

/// One band row's outcome.
#[derive(Clone, Debug)]
pub(crate) struct BandRow<F> {
    /// The entries left at unpivoted columns, unnormalized, ascending.
    pub(crate) out: Vec<(u32, F)>,
    /// Products spent on the pivots the caller offered.
    pub(crate) products: u64,
    /// Bit `j` is set when this row applied the band's row `j` at that row's lead. Each costs
    /// row `j`'s finished nonzeros right of its lead, which `products` leaves out.
    pub(crate) applied: u8,
    /// The first column the sweep did not reduce this row at, when it was frozen:
    /// [`LaneBand::resume`] gives the row's entries from there.
    pub(crate) frozen: Option<u32>,
}

/// Which instructions a band's step takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kernel {
    Portable,
    #[cfg(target_arch = "x86_64")]
    Avx2,
    #[cfg(target_arch = "aarch64")]
    Neon,
}

impl Kernel {
    fn detect() -> Self {
        #[cfg(test)]
        if FORCE_PORTABLE.with(std::cell::Cell::get) {
            return Kernel::Portable;
        }
        #[cfg(target_arch = "x86_64")]
        if is_x86_feature_detected!("avx2") {
            return Kernel::Avx2;
        }
        #[cfg(target_arch = "aarch64")]
        if std::arch::is_aarch64_feature_detected!("neon") {
            return Kernel::Neon;
        }
        Kernel::Portable
    }
}

#[cfg(test)]
thread_local! {
    /// Selects the portable step on this thread and workers it starts through the team launcher.
    pub(crate) static FORCE_PORTABLE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(test)]
thread_local! {
    /// Builds this thread's bands with the blocked sweep at this many columns to a block.
    static FORCE_BLOCK: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Four or eight working rows of a 31-bit lane.
#[derive(Clone, Debug)]
pub(crate) struct LaneBand<F> {
    lane: Lane<F>,
    lines: Vec<Line>,
    /// [`BAND_ROWS`] or [`MAX_BAND_ROWS`].
    rows: usize,
    kernel: Kernel,
    /// `relations[k][j]`: the negated multiplier row `k` applied row `j` with in the last sweep,
    /// or zero.
    relations: [[u32; MAX_BAND_ROWS]; MAX_BAND_ROWS],
    /// One past the last column the last sweep reached.
    tail: usize,
    /// The columns the band was built over.
    columns: usize,
    /// #2280: columns to a block of the blocked sweep, or zero for the shipped scatter.
    pub(crate) block: usize,
}

impl<F: FiniteField> LaneBand<F> {
    /// A zero band of [`BAND_ROWS`] rows over `columns` columns, or `None` outside the 31-bit
    /// lane.
    pub(crate) fn new(lane: Lane<F>, columns: usize) -> Option<Self> {
        Self::with_rows(lane, columns, BAND_ROWS)
    }

    /// A zero band of `rows` rows, [`BAND_ROWS`] or [`MAX_BAND_ROWS`], over `columns` columns,
    /// or `None` outside the 31-bit lane.
    pub(crate) fn with_rows(lane: Lane<F>, columns: usize, rows: usize) -> Option<Self> {
        assert!(
            rows == BAND_ROWS || rows == MAX_BAND_ROWS,
            "a band of {rows} rows: {BAND_ROWS} or {MAX_BAND_ROWS}"
        );
        lane.bands().then(|| Self {
            lane,
            lines: vec![Line::default(); (columns * rows).div_ceil(MAX_BAND_ROWS)],
            rows,
            kernel: Kernel::detect(),
            relations: [[0; MAX_BAND_ROWS]; MAX_BAND_ROWS],
            tail: 0,
            columns,
            block: block_override(),
        })
    }

    /// The most rows a sweep takes.
    pub(crate) fn rows(&self) -> usize {
        self.rows
    }

    /// Bytes the cells of a band of `rows` rows over `columns` columns take.
    pub(crate) fn bytes(columns: usize, rows: usize) -> usize {
        columns * rows * size_of::<u64>()
    }

    /// Reduces `rows`, at most [`Self::rows`] of them and each in ascending columns, column by
    /// column.
    ///
    /// `pivot(k, c)` is consulted once for each row `k` that is nonzero at column `c` when the
    /// sweep reaches it, rows in turn within a column; it offers the pivot row `k` takes there.
    /// With none on offer, the row applies an earlier row of the band that leads at `c` as a
    /// pivot, or else keeps the entry. `lead(k, c)` is told the column of each row's first kept
    /// entry.
    pub(crate) fn sweep<'p>(
        &mut self,
        rows: &[&[(u32, F)]],
        mut pivot: impl FnMut(usize, usize) -> Option<&'p LaneRow<F>>,
        mut lead: impl FnMut(usize, usize) -> BandLead,
    ) -> Vec<BandRow<F>>
    where
        F: 'p,
    {
        let width = self.rows;
        assert!(
            rows.len() <= width,
            "{} rows in a band of {width}",
            rows.len()
        );
        let lane = self.lane;
        let bound = lane.bound;
        // The blocked sweep defers every pivot, or with the flag only the dense ones.
        let dense_only = self.block & DENSE_ONLY != 0;
        let block = self.block & !DENSE_ONLY;
        let mut probe = Probe::begin(self.columns);
        let cells = flat(&mut self.lines);
        let mut deferred: Vec<Deferred<'p>> = Vec::new();
        let mut done: Vec<BandRow<F>> = rows
            .iter()
            .map(|_| BandRow {
                out: Vec::new(),
                products: 0,
                applied: 0,
                frozen: None,
            })
            .collect();
        self.relations = [[0; MAX_BAND_ROWS]; MAX_BAND_ROWS];
        let (mut column, mut tail) = (usize::MAX, 0usize);
        for (k, entries) in rows.iter().enumerate() {
            for (c, v) in entries.iter() {
                cells[*c as usize * width + k] = Wide::cell(Wide::raw(&lane, v));
            }
            if let (Some(first), Some(last)) = (entries.first(), entries.last()) {
                column = column.min(first.0 as usize);
                tail = tail.max(last.0 as usize + 1);
            }
        }
        // Rows still in the sweep: a prefix of the band.
        let mut active = rows.len();
        // A row's lead column and the canonical inverse of its entry there, once it is a pivot.
        let mut leads: [Option<(usize, u32)>; MAX_BAND_ROWS] = [None; MAX_BAND_ROWS];
        let mut led = [false; MAX_BAND_ROWS];
        // The blocked sweep's cells are complete below this column and owe the deferred pivots'
        // entries from it on.
        let mut block_end = match block {
            0 => usize::MAX,
            _ => (column / block).saturating_add(1).saturating_mul(block),
        };
        while column < tail {
            let c = column;
            column += 1;
            if c >= block_end {
                block_end += block;
                settle(self.kernel, width, cells, &mut deferred, block_end, bound);
            }
            let at = c * width;
            let mut cell = [0u64; MAX_BAND_ROWS];
            cell[..active].copy_from_slice(&cells[at..at + active]);
            if cell[..active].iter().all(|&x| x == 0) {
                continue;
            }
            // The residues rows keep at this column, for the relations of the rows after them.
            let mut kept = [0u32; MAX_BAND_ROWS];
            let mut reads: [(Option<&'p LaneRow<F>>, [u32; MAX_BAND_ROWS]); 2] =
                [(None, [0; MAX_BAND_ROWS]); 2];
            let mut keep = active;
            for k in 0..active {
                cells[at + k] = 0;
                let mut r = match cell[k] {
                    0 => 0,
                    x => Wide::reduce(&lane, x),
                };
                for j in 0..k {
                    let multiplier = self.relations[k][j];
                    if multiplier != 0 && kept[j] != 0 {
                        let (_, inverse) = leads[j].expect("a relation is with a pivot row");
                        let entry = Wide::product(&lane, kept[j], inverse);
                        r = Wide::reduce(
                            &lane,
                            u64::from(r) + u64::from(entry) * u64::from(multiplier),
                        );
                    }
                }
                if r == 0 {
                    continue;
                }
                let offered = pivot(k, c);
                probe.pivot(k, c, offered);
                if let Some(row) = offered {
                    let slot = match reads[0].0 {
                        Some(first) if !std::ptr::eq(first, row) => 1,
                        _ => 0,
                    };
                    debug_assert!(
                        slot == 0 || reads[1].0.is_none_or(|second| std::ptr::eq(second, row)),
                        "at most two pivots lead at one column"
                    );
                    reads[slot].0 = Some(row);
                    reads[slot].1[k] = Wide::negated(&lane, r);
                    done[k].products += row.nonzeros;
                } else if let Some(j) = (0..k).find(|&j| leads[j].is_some_and(|(at, _)| at == c)) {
                    self.relations[k][j] = Wide::negated(&lane, r);
                    done[k].applied |= 1 << j;
                } else {
                    let element: F = Wide::element(&lane, r);
                    kept[k] = r;
                    if !led[k] {
                        led[k] = true;
                        let found = lead(k, c);
                        probe.lead(k, c, &found);
                        if found.pivot {
                            leads[k] = Some((c, Wide::canonical(&lane, &element.inverse())));
                        }
                        keep = keep.min(found.keep.max(k + 1));
                    }
                    done[k].out.push((c as u32, element));
                }
            }
            for (row, negated) in reads {
                if let Some(row) = row {
                    probe.apply(row, &negated);
                    let pivot_tail = if let Body::Shared31(shared) = &row.body {
                        apply_shared_band(self.kernel, &lane, width, cells, shared, negated);
                        shared.columns.tail()
                    } else {
                        let body = Wide::unwrap(&row.body);
                        if block == 0 || (dense_only && matches!(body, Pivot::Sparse { .. })) {
                            apply_band(self.kernel, width, cells, body, negated, bound);
                        } else {
                            let cursor = apply_until(
                                self.kernel,
                                width,
                                cells,
                                body,
                                0,
                                block_end,
                                negated,
                                bound,
                            );
                            if cursor < body.len() {
                                deferred.push(Deferred {
                                    pivot: body,
                                    negated,
                                    cursor,
                                });
                            }
                        }
                        body.tail()
                    };
                    tail = tail.max(pivot_tail);
                }
            }
            for row in &mut done[keep..active] {
                row.frozen = Some(column as u32);
            }
            if keep < active {
                // A frozen row is read back from the cells, which must owe it nothing.
                settle(self.kernel, width, cells, &mut deferred, usize::MAX, bound);
            }
            active = keep;
        }
        debug_assert!(
            deferred.is_empty(),
            "every deferred entry lies left of the tail"
        );
        self.tail = tail;
        probe.finish(&lane, width, self.columns, rows, &done);
        done
    }

    /// The entries of frozen row `k` from column `from` on, with the band's cells for it cleared.
    /// `applied` is the row's [`BandRow::applied`], and `row(j)` is the finished, monic row `j`
    /// of the band for each bit set there.
    pub(crate) fn resume<'p>(
        &mut self,
        k: usize,
        from: u32,
        applied: u8,
        mut row: impl FnMut(usize) -> &'p LaneRow<F>,
    ) -> Vec<(u32, F)>
    where
        F: 'p,
    {
        let lane = self.lane;
        let (from, width) = (from as usize, self.rows);
        let cells = flat(&mut self.lines);
        let mut tail = self.tail;
        for j in (0..k).filter(|j| applied >> j & 1 == 1) {
            let body = Wide::unwrap(&row(j).body);
            let negated = self.relations[k][j];
            apply_lane(cells, width, k, body, negated, lane.bound, from);
            tail = tail.max(body.tail());
        }
        let mut entries = Vec::new();
        for c in from..tail {
            let x = std::mem::take(&mut cells[c * width + k]);
            if x != 0 {
                let r = Wide::reduce(&lane, x);
                if r != 0 {
                    entries.push((c as u32, Wide::element(&lane, r)));
                }
            }
        }
        entries
    }
}

/// Set in [`LaneBand::block`]: the blocked sweep defers dense pivots and applies sparse ones
/// whole, as the shipped sweep does.
pub(crate) const DENSE_ONLY: usize = 1 << 62;

/// The blocked sweep's default: none, or under #2280's instrument what `ZEEBRA_BAND_BLOCK` says.
fn block_override() -> usize {
    #[cfg(test)]
    if FORCE_BLOCK.with(std::cell::Cell::get) != 0 {
        return FORCE_BLOCK.with(std::cell::Cell::get);
    }
    #[cfg(feature = "research-band-trace")]
    {
        static BLOCK: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
        *BLOCK.get_or_init(|| {
            std::env::var("ZEEBRA_BAND_BLOCK")
                .ok()
                .and_then(|v| match v.strip_prefix('d') {
                    Some(columns) => columns.parse::<usize>().ok().map(|c| c | DENSE_ONLY),
                    None => v.parse().ok(),
                })
                .unwrap_or(0)
        })
    }
    #[cfg(not(feature = "research-band-trace"))]
    0
}

/// A pivot the blocked sweep has applied up to its block's end.
struct Deferred<'p> {
    pivot: &'p Pivot<u32>,
    negated: [u32; MAX_BAND_ROWS],
    /// The first stored entry not yet applied.
    cursor: usize,
}

/// Applies every deferred pivot's entries at columns below `limit` and drops the finished ones.
fn settle(
    kernel: Kernel,
    width: usize,
    cells: &mut [u64],
    deferred: &mut Vec<Deferred<'_>>,
    limit: usize,
    bound: u64,
) {
    let mut kept = 0;
    for i in 0..deferred.len() {
        #[cfg(target_arch = "x86_64")]
        if let Some(ahead) = deferred.get(i + 4) {
            if let Pivot::Sparse { columns, values } = ahead.pivot {
                // SAFETY: a prefetch reads nothing, and both addresses are inside the slices.
                unsafe {
                    use core::arch::x86_64::{_mm_prefetch, _MM_HINT_T0};
                    _mm_prefetch(columns.as_ptr().add(ahead.cursor).cast::<i8>(), _MM_HINT_T0);
                    _mm_prefetch(values.as_ptr().add(ahead.cursor).cast::<i8>(), _MM_HINT_T0);
                }
            }
        }
        let d = &mut deferred[i];
        d.cursor = apply_until(
            kernel, width, cells, d.pivot, d.cursor, limit, d.negated, bound,
        );
        if d.cursor < d.pivot.len() {
            deferred.swap(kept, i);
            kept += 1;
        }
    }
    deferred.truncate(kept);
}

/// [`apply_band`] for `pivot`'s stored entries from `cursor` on at columns below `limit`; returns
/// the first entry it left.
#[allow(clippy::too_many_arguments)]
fn apply_until(
    kernel: Kernel,
    width: usize,
    cells: &mut [u64],
    pivot: &Pivot<u32>,
    cursor: usize,
    limit: usize,
    negated: [u32; MAX_BAND_ROWS],
    bound: u64,
) -> usize {
    if width == MAX_BAND_ROWS {
        rows_until::<MAX_BAND_ROWS>(kernel, cells, pivot, cursor, limit, negated, bound)
    } else {
        rows_until::<BAND_ROWS>(kernel, cells, pivot, cursor, limit, negated, bound)
    }
}

/// [`apply_until`] on a band `W` rows wide.
fn rows_until<const W: usize>(
    kernel: Kernel,
    cells: &mut [u64],
    pivot: &Pivot<u32>,
    cursor: usize,
    limit: usize,
    negated: [u32; MAX_BAND_ROWS],
    bound: u64,
) -> usize {
    match pivot {
        Pivot::Sparse { columns, values } => {
            let limit = u32::try_from(limit).unwrap_or(u32::MAX);
            match kernel {
                #[cfg(target_arch = "x86_64")]
                Kernel::Avx2 => {
                    // SAFETY: `Kernel::Avx2` is only built where the CPU reports AVX2.
                    unsafe {
                        sparse_avx2_until::<W>(
                            cells, columns, values, cursor, limit, negated, bound,
                        )
                    }
                }
                _ => {
                    let mut i = cursor;
                    while i < columns.len() && columns[i] < limit {
                        let at = columns[i] as usize * W;
                        step_portable(&mut cells[at..at + W], values[i], &negated, bound);
                        i += 1;
                    }
                    i
                }
            }
        }
        Pivot::Dense { start, values } => {
            let end = values.len().min(limit.saturating_sub(*start as usize));
            if end <= cursor {
                return cursor;
            }
            let target = dense_target::<W>(cells, *start + cursor as u32, end - cursor);
            let values = &values[cursor..end];
            match kernel {
                #[cfg(target_arch = "x86_64")]
                Kernel::Avx2 => {
                    // SAFETY: as above.
                    unsafe { dense_avx2::<W>(target, values, negated, bound) }
                }
                _ => {
                    for (cell, &value) in target.as_chunks_mut::<W>().0.iter_mut().zip(values) {
                        step_portable(cell, value, &negated, bound);
                    }
                }
            }
            end
        }
    }
}

/// [`sparse_avx2`] from entry `cursor` while the column is below `limit`; returns the first
/// entry it left.
///
/// # Safety
/// The CPU runs AVX2.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn sparse_avx2_until<const W: usize>(
    cells: &mut [u64],
    columns: &[u32],
    values: &[u32],
    cursor: usize,
    limit: u32,
    negated: [u32; MAX_BAND_ROWS],
    bound: u64,
) -> usize {
    let Some(&last) = columns.last() else {
        return 0;
    };
    assert!(
        (last as usize + 1) * W <= cells.len() && values.len() == columns.len(),
        "pivot column {last} outside a band of {} columns",
        cells.len() / W
    );
    let k = constants(negated, bound);
    let base = cells.as_mut_ptr();
    let mut i = cursor;
    while i < columns.len() {
        // SAFETY: `i` is inside both slices, and `c <= last` keeps the cell inside `cells`.
        let c = *columns.get_unchecked(i);
        if c >= limit {
            break;
        }
        step_avx2::<W>(base.add(c as usize * W), *values.get_unchecked(i), &k);
        i += 1;
    }
    i
}

/// #2280's controls: `pivot`'s entries stepped into cells folded onto `window` columns (a power
/// of two), and with `resident` below the pivot's length only its first `resident` entries, read
/// again and again for as many steps. Returns the steps.
#[cfg(feature = "research-band-trace")]
#[allow(clippy::too_many_arguments)]
fn sparse_window(
    kernel: Kernel,
    width: usize,
    cells: &mut [u64],
    pivot: &Pivot<u32>,
    negated: [u32; MAX_BAND_ROWS],
    bound: u64,
    window: usize,
    resident: usize,
) -> u64 {
    assert!(window.is_power_of_two() && window * width <= cells.len());
    let (columns, values): (Option<&[u32]>, &[u32]) = match pivot {
        Pivot::Sparse { columns, values } => (Some(columns), values),
        Pivot::Dense { values, .. } => (None, values),
    };
    let steps = values.len();
    let period = resident.min(steps).max(1);
    let mask = window - 1;
    match kernel {
        #[cfg(target_arch = "x86_64")]
        Kernel::Avx2 => {
            // SAFETY: `Kernel::Avx2` is only built where the CPU reports AVX2; every cell is
            // inside the window.
            unsafe { window_avx2(width, cells, columns, values, negated, bound, mask, period) }
        }
        _ => {
            for i in 0..steps {
                let j = if period < steps { i % period } else { i };
                let c = columns.map_or(i, |c| c[j] as usize) & mask;
                step_portable(
                    &mut cells[c * width..(c + 1) * width],
                    values[j],
                    &negated,
                    bound,
                );
            }
        }
    }
    steps as u64
}

/// # Safety
/// The CPU runs AVX2, and `cells` holds `mask + 1` columns of `width` rows.
#[cfg(all(feature = "research-band-trace", target_arch = "x86_64"))]
#[target_feature(enable = "avx2")]
#[allow(clippy::too_many_arguments)]
unsafe fn window_avx2(
    width: usize,
    cells: &mut [u64],
    columns: Option<&[u32]>,
    values: &[u32],
    negated: [u32; MAX_BAND_ROWS],
    bound: u64,
    mask: usize,
    period: usize,
) {
    let k = constants(negated, bound);
    let base = cells.as_mut_ptr();
    let steps = values.len();
    let mut done = 0;
    while done < steps {
        let run = period.min(steps - done);
        for j in 0..run {
            let c = match columns {
                Some(columns) => *columns.get_unchecked(j) as usize,
                None => done + j,
            } & mask;
            let value = *values.get_unchecked(j);
            if width == MAX_BAND_ROWS {
                step_avx2::<MAX_BAND_ROWS>(base.add(c * width), value, &k);
            } else {
                step_avx2::<BAND_ROWS>(base.add(c * width), value, &k);
            }
        }
        if period == steps {
            break;
        }
        done += run;
    }
}

/// `cells += negated[k] * pivot` on each lane `k` of a band `width` rows wide, every cell kept
/// below `bound`.
fn apply_band(
    kernel: Kernel,
    width: usize,
    cells: &mut [u64],
    pivot: &Pivot<u32>,
    negated: [u32; MAX_BAND_ROWS],
    bound: u64,
) {
    if width == MAX_BAND_ROWS {
        apply_rows::<MAX_BAND_ROWS>(kernel, cells, pivot, negated, bound);
    } else {
        apply_rows::<BAND_ROWS>(kernel, cells, pivot, negated, bound);
    }
}

/// [`apply_band`] on a band `W` rows wide.
fn apply_rows<const W: usize>(
    kernel: Kernel,
    cells: &mut [u64],
    pivot: &Pivot<u32>,
    negated: [u32; MAX_BAND_ROWS],
    bound: u64,
) {
    match (pivot, kernel) {
        #[cfg(target_arch = "x86_64")]
        (Pivot::Sparse { columns, values }, Kernel::Avx2) => {
            // SAFETY: `Kernel::Avx2` is only built where the CPU reports AVX2.
            unsafe { sparse_avx2::<W>(cells, columns, values, negated, bound) }
        }
        #[cfg(target_arch = "x86_64")]
        (Pivot::Dense { start, values }, Kernel::Avx2) => {
            let target = dense_target::<W>(cells, *start, values.len());
            // SAFETY: as above.
            unsafe { dense_avx2::<W>(target, values, negated, bound) }
        }
        #[cfg(target_arch = "aarch64")]
        (Pivot::Sparse { columns, values }, Kernel::Neon) => {
            // SAFETY: `Kernel::Neon` is only built where the CPU reports NEON.
            unsafe { sparse_neon::<W>(cells, columns, values, negated, bound) }
        }
        #[cfg(target_arch = "aarch64")]
        (Pivot::Dense { start, values }, Kernel::Neon) => {
            let target = dense_target::<W>(cells, *start, values.len());
            // SAFETY: as above.
            unsafe { dense_neon::<W>(target, values, negated, bound) }
        }
        (Pivot::Sparse { columns, values }, Kernel::Portable) => {
            for (&c, &value) in columns.iter().zip(values) {
                let at = c as usize * W;
                step_portable(&mut cells[at..at + W], value, &negated, bound);
            }
        }
        (Pivot::Dense { start, values }, Kernel::Portable) => {
            let target = dense_target::<W>(cells, *start, values.len());
            for (cell, &value) in target.as_chunks_mut::<W>().0.iter_mut().zip(values) {
                step_portable(cell, value, &negated, bound);
            }
        }
    }
}

/// The cells of `len` columns from `start` in a band `W` rows wide.
fn dense_target<const W: usize>(cells: &mut [u64], start: u32, len: usize) -> &mut [u64] {
    let start = start as usize;
    &mut cells[start * W..(start + len) * W]
}

/// Apply a shared reducer with the same band kernel as an owned sparse reducer.
fn apply_shared_band<F: FiniteField>(
    kernel: Kernel,
    lane: &Lane<F>,
    width: usize,
    cells: &mut [u64],
    pivot: &Shared31<F>,
    negated: [u32; MAX_BAND_ROWS],
) {
    if width == MAX_BAND_ROWS {
        apply_shared_rows::<MAX_BAND_ROWS, F>(kernel, lane, cells, pivot, negated);
    } else {
        apply_shared_rows::<BAND_ROWS, F>(kernel, lane, cells, pivot, negated);
    }
}

/// [`apply_shared_band`] on a band `W` rows wide.
fn apply_shared_rows<const W: usize, F: FiniteField>(
    kernel: Kernel,
    lane: &Lane<F>,
    cells: &mut [u64],
    pivot: &Shared31<F>,
    negated: [u32; MAX_BAND_ROWS],
) {
    match kernel {
        #[cfg(target_arch = "x86_64")]
        Kernel::Avx2 => {
            // SAFETY: this kernel is selected only where AVX2 is available.
            unsafe { shared_avx2::<W, F>(lane, cells, pivot, negated) }
        }
        #[cfg(target_arch = "aarch64")]
        Kernel::Neon => {
            // SAFETY: this kernel is selected only where NEON is available.
            unsafe { shared_neon::<W, F>(lane, cells, pivot, negated) }
        }
        Kernel::Portable => {
            pivot.for_each_raw(lane, |c, raw| {
                let at = c * W;
                step_portable(&mut cells[at..at + W], raw, &negated, lane.bound);
            });
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn shared_avx2<const W: usize, F: FiniteField>(
    lane: &Lane<F>,
    cells: &mut [u64],
    pivot: &Shared31<F>,
    negated: [u32; MAX_BAND_ROWS],
) {
    let k = constants(negated, lane.bound);
    pivot.for_each_raw(lane, |c, raw| {
        let at = c * W;
        // SAFETY: the slice is `W` cells, and the 64-byte lines keep it 32-byte aligned.
        step_avx2::<W>(cells[at..at + W].as_mut_ptr(), raw, &k);
    });
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn shared_neon<const W: usize, F: FiniteField>(
    lane: &Lane<F>,
    cells: &mut [u64],
    pivot: &Shared31<F>,
    negated: [u32; MAX_BAND_ROWS],
) {
    let k = neon_constants(negated, lane.bound);
    pivot.for_each_raw(lane, |c, raw| {
        let at = c * W;
        // SAFETY: the slice is `W` cells.
        step_neon::<W>(cells[at..at + W].as_mut_ptr(), raw, &k);
    });
}

/// The lane's corrected step on each of a cell's rows.
#[inline(always)]
fn step_portable(cell: &mut [u64], value: u32, negated: &[u32; MAX_BAND_ROWS], bound: u64) {
    for (lane, &n) in cell.iter_mut().zip(negated) {
        Wide::step::<true>(lane, value, n, bound);
    }
}

/// The multipliers of rows 0–3 and 4–7, the bound, and the sign bit and sign-flipped
/// `bound - 1` an unsigned compare needs.
#[cfg(target_arch = "x86_64")]
struct Avx2Constants {
    multipliers: [core::arch::x86_64::__m256i; 2],
    bound: core::arch::x86_64::__m256i,
    sign: core::arch::x86_64::__m256i,
    top: core::arch::x86_64::__m256i,
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn constants(negated: [u32; MAX_BAND_ROWS], bound: u64) -> Avx2Constants {
    use core::arch::x86_64::*;
    let sign = _mm256_set1_epi64x(i64::MIN);
    let n = |k: usize| i64::from(negated[k]);
    Avx2Constants {
        multipliers: [
            _mm256_setr_epi64x(n(0), n(1), n(2), n(3)),
            _mm256_setr_epi64x(n(4), n(5), n(6), n(7)),
        ],
        bound: _mm256_set1_epi64x(bound as i64),
        sign,
        top: _mm256_xor_si256(_mm256_set1_epi64x(bound.wrapping_sub(1) as i64), sign),
    }
}

/// One cell's step, four rows to a 256-bit half: `sum = cell + value * multipliers`, less
/// `bound` on each lane where the sum reached it. AVX2 has no unsigned 64-bit compare, so both
/// sides have their sign bits flipped.
///
/// # Safety
/// The CPU runs AVX2, and `at` is `W` writable cells on a 32-byte boundary.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
#[inline]
unsafe fn step_avx2<const W: usize>(at: *mut u64, value: u32, k: &Avx2Constants) {
    use core::arch::x86_64::*;
    // The low half of each lane is the value: vpmuludq reads no more.
    let value = _mm256_set1_epi32(value as i32);
    for half in 0..W / 4 {
        let at = at.add(4 * half).cast::<__m256i>();
        let sum = _mm256_add_epi64(
            _mm256_load_si256(at),
            _mm256_mul_epu32(value, k.multipliers[half]),
        );
        let over = _mm256_cmpgt_epi64(_mm256_xor_si256(sum, k.sign), k.top);
        _mm256_store_si256(
            at,
            _mm256_blendv_epi8(sum, _mm256_sub_epi64(sum, k.bound), over),
        );
    }
}

/// The step over a sparse pivot. #2250: the pivot's columns ascend, so one check of the last
/// bounds every cell the loop touches, and the loop indexes without one.
///
/// # Safety
/// The CPU runs AVX2.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn sparse_avx2<const W: usize>(
    cells: &mut [u64],
    columns: &[u32],
    values: &[u32],
    negated: [u32; MAX_BAND_ROWS],
    bound: u64,
) {
    let Some(&last) = columns.last() else {
        return;
    };
    assert!(
        (last as usize + 1) * W <= cells.len(),
        "pivot column {last} outside a band of {} columns",
        cells.len() / W
    );
    debug_assert!(columns.windows(2).all(|w| w[0] < w[1]), "columns ascend");
    let k = constants(negated, bound);
    let base = cells.as_mut_ptr();
    for (&c, &value) in columns.iter().zip(values) {
        // SAFETY: `c <= last`, as `Lane::pivot` stores sparse columns ascending, so the cell is
        // inside `cells`; it starts `c * W * 8` bytes into 64-byte aligned lines.
        step_avx2::<W>(base.add(c as usize * W), value, &k);
    }
}

/// # Safety
/// The CPU runs AVX2.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn dense_avx2<const W: usize>(
    cells: &mut [u64],
    values: &[u32],
    negated: [u32; MAX_BAND_ROWS],
    bound: u64,
) {
    let k = constants(negated, bound);
    for (cell, &value) in cells.as_chunks_mut::<W>().0.iter_mut().zip(values) {
        // SAFETY: the chunk is `W` cells at a multiple of `W` from aligned lines.
        step_avx2::<W>(cell.as_mut_ptr(), value, &k);
    }
}

/// The multipliers of rows 0–1, 2–3, 4–5 and 6–7, and the bound.
#[cfg(target_arch = "aarch64")]
type NeonConstants = (
    [core::arch::aarch64::uint32x2_t; 4],
    core::arch::aarch64::uint64x2_t,
);

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn neon_constants(negated: [u32; MAX_BAND_ROWS], bound: u64) -> NeonConstants {
    use core::arch::aarch64::*;
    let at = negated.as_ptr();
    (
        [
            vld1_u32(at),
            vld1_u32(at.add(2)),
            vld1_u32(at.add(4)),
            vld1_u32(at.add(6)),
        ],
        vdupq_n_u64(bound),
    )
}

/// One cell's step in 128-bit pairs of rows: `sum = cell + value * multipliers` by a widening
/// multiply-add, less `bound` on each lane where the sum reached it.
///
/// # Safety
/// The CPU runs NEON, and `at` is `W` writable cells.
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
#[inline]
unsafe fn step_neon<const W: usize>(at: *mut u64, value: u32, k: &NeonConstants) {
    use core::arch::aarch64::*;
    let value = vdup_n_u32(value);
    for pair in 0..W / 2 {
        let at = at.add(2 * pair);
        let sum = vmlal_u32(vld1q_u64(at), value, k.0[pair]);
        vst1q_u64(at, vsubq_u64(sum, vandq_u64(vcgeq_u64(sum, k.1), k.1)));
    }
}

/// # Safety
/// The CPU runs NEON.
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn sparse_neon<const W: usize>(
    cells: &mut [u64],
    columns: &[u32],
    values: &[u32],
    negated: [u32; MAX_BAND_ROWS],
    bound: u64,
) {
    let k = neon_constants(negated, bound);
    for (&c, &value) in columns.iter().zip(values) {
        let at = c as usize * W;
        step_neon::<W>(cells[at..at + W].as_mut_ptr(), value, &k);
    }
}

/// # Safety
/// The CPU runs NEON.
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn dense_neon<const W: usize>(
    cells: &mut [u64],
    values: &[u32],
    negated: [u32; MAX_BAND_ROWS],
    bound: u64,
) {
    let k = neon_constants(negated, bound);
    for (cell, &value) in cells.as_chunks_mut::<W>().0.iter_mut().zip(values) {
        step_neon::<W>(cell.as_mut_ptr(), value, &k);
    }
}

/// `cells += negated * pivot` on lane `k` alone of a band `width` rows wide, at columns from
/// `from` on.
fn apply_lane(
    cells: &mut [u64],
    width: usize,
    k: usize,
    pivot: &Pivot<u32>,
    negated: u32,
    bound: u64,
    from: usize,
) {
    match pivot {
        Pivot::Sparse { columns, values } => {
            let skip = columns.partition_point(|&c| (c as usize) < from);
            for (&c, &value) in columns[skip..].iter().zip(&values[skip..]) {
                Wide::step::<true>(&mut cells[c as usize * width + k], value, negated, bound);
            }
        }
        Pivot::Dense { start, values } => {
            let start = *start as usize;
            let skip = from.saturating_sub(start).min(values.len());
            for (c, &value) in (start + skip..).zip(&values[skip..]) {
                Wide::step::<true>(&mut cells[c * width + k], value, negated, bound);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        apply_band, flat, BandLead, Kernel, LaneBand, Line, BAND_ROWS, DENSE_ONLY, FORCE_BLOCK,
        FORCE_PORTABLE, MAX_BAND_ROWS,
    };
    use crate::linalg::dispatch::LaneOptions;
    use crate::{
        fields::{BabyBear, KoalaBear, Mersenne31, Zp18446744069414584321, Zp2147483647, Zp31},
        linalg::lane::{Lane, LaneKernel, LaneRow, LaneWorkspace, Pivot},
        FiniteField,
    };
    use rand::{rngs::StdRng, Rng, SeedableRng};

    const NONE: u32 = u32::MAX;

    /// One row's entries and the products it cost.
    type Reduced<F> = (Vec<(u32, F)>, u64);

    /// A reducer block and target rows, with the rule that says which reducers a target may
    /// take: reducer `r` is admitted to target `i` when its rank is below `2 i + 1`, as a
    /// signature order would have it.
    struct Batch<F> {
        lane: Lane<F>,
        columns: usize,
        reducers: Vec<LaneRow<F>>,
        /// The reducer leading at each column, or `NONE`.
        at: Vec<u32>,
        ranks: Vec<usize>,
        targets: Vec<Vec<(u32, F)>>,
    }

    impl<F: FiniteField> Batch<F> {
        fn new(seed: u64, dense_percent: u32, targets: usize, refusals: bool) -> Self {
            let mut rng = StdRng::seed_from_u64(seed);
            let lane = LaneOptions::PRIME31
                .select::<F>()
                .expect("a 31-bit lane prime");
            let columns = 140;
            let nonzero = |rng: &mut StdRng| F::new(rng.gen_range(1..u64::MAX));
            let (mut reducers, mut at, mut ranks) = (Vec::new(), vec![NONE; columns], Vec::new());
            for lead in 0..columns - 20 {
                if !rng.gen_bool(0.45) {
                    continue;
                }
                let mut row = vec![(lead as u32, F::one())];
                for c in lead + 1..columns {
                    if rng.gen_bool(0.3) {
                        let value = nonzero(&mut rng);
                        if value != F::zero() {
                            row.push((c as u32, value));
                        }
                    }
                }
                at[lead] = reducers.len() as u32;
                reducers.push(LaneRow::from_monic(
                    &lane,
                    LaneKernel { dense_percent },
                    &row,
                ));
                // With refusals, a reducer's rank falls anywhere among the targets'.
                ranks.push(if refusals {
                    rng.gen_range(0..2 * targets)
                } else {
                    0
                });
            }
            let targets = (0..targets)
                .map(|_| {
                    let first = rng.gen_range(0..columns / 3);
                    let mut row = Vec::new();
                    for c in first..columns {
                        if rng.gen_bool(0.4) {
                            let value = nonzero(&mut rng);
                            if value != F::zero() {
                                row.push((c as u32, value));
                            }
                        }
                    }
                    row
                })
                .collect();
            Self {
                lane,
                columns,
                reducers,
                at,
                ranks,
                targets,
            }
        }

        /// The reducer target `i` may take at column `c`.
        fn reducer(&self, i: usize, c: usize) -> Option<&LaneRow<F>> {
            let r = self.at[c];
            (r != NONE && self.ranks[r as usize] < 2 * i + 1).then(|| &self.reducers[r as usize])
        }

        /// `out` made monic, as the finished row a later target takes as a pivot.
        fn finished(&self, out: &[(u32, F)]) -> Option<LaneRow<F>> {
            let inverse = out.first()?.1.inverse();
            let monic: Vec<(u32, F)> = out.iter().map(|&(c, v)| (c, v * inverse)).collect();
            Some(LaneRow::from_monic(&self.lane, self.lane.kernel(), &monic))
        }

        /// Every target against the reducers it may take, alone: what one row at a time gives.
        fn block_pass(&self) -> Vec<Reduced<F>> {
            let mut workspace = LaneWorkspace::new(self.lane, self.columns);
            (0..self.targets.len())
                .map(|i| workspace.reduce(&self.targets[i], |c| self.reducer(i, c)))
                .collect()
        }

        /// The same through bands of `width` rows.
        fn banded_block_pass(&self, width: usize) -> Vec<Reduced<F>> {
            let mut band =
                LaneBand::with_rows(self.lane, self.columns, width).expect("a 31-bit lane");
            let mut done = Vec::new();
            for first in (0..self.targets.len()).step_by(width) {
                let last = self.targets.len().min(first + width);
                let rows: Vec<&[(u32, F)]> = self.targets[first..last]
                    .iter()
                    .map(Vec::as_slice)
                    .collect();
                let swept = band.sweep(
                    &rows,
                    |k, c| self.reducer(first + k, c),
                    |_, _| BandLead {
                        pivot: false,
                        keep: rows.len(),
                    },
                );
                done.extend(swept.into_iter().map(|row| {
                    assert_eq!((row.applied, row.frozen), (0, None));
                    (row.out, row.products)
                }));
            }
            done
        }

        /// The pivot target `i` takes at column `c` in the cascade: a reducer it may take, or
        /// the finished earlier target that leads there.
        fn cascade_pivot<'p>(
            &'p self,
            finals: &'p [Option<LaneRow<F>>],
            target_at: &[u32],
            i: usize,
            c: usize,
        ) -> Option<&'p LaneRow<F>> {
            self.reducer(i, c).or_else(|| match target_at[c] {
                NONE => None,
                at => finals[at as usize].as_ref(),
            })
        }

        /// The serial cascade: each target in turn against the reducers it may take and every
        /// earlier target's finished row.
        fn cascade(&self) -> Vec<Reduced<F>> {
            let mut workspace = LaneWorkspace::new(self.lane, self.columns);
            let mut finals: Vec<Option<LaneRow<F>>> = Vec::new();
            let mut target_at = vec![NONE; self.columns];
            let mut done = Vec::new();
            for (i, target) in self.targets.iter().enumerate() {
                let (out, products) =
                    workspace.reduce(target, |c| self.cascade_pivot(&finals, &target_at, i, c));
                if let Some(&(lead, _)) = out.first() {
                    target_at[lead as usize] = i as u32;
                }
                finals.push(self.finished(&out));
                done.push((out, products));
            }
            done
        }

        /// The cascade through bands of `width` rows. `keep(i)` is how many rows of its band stay in
        /// the sweep once target `i` has found its lead; the rest are frozen and resumed.
        fn banded_cascade(
            &self,
            width: usize,
            keep: impl Fn(usize) -> Option<usize>,
        ) -> Vec<Reduced<F>> {
            let mut band =
                LaneBand::with_rows(self.lane, self.columns, width).expect("a 31-bit lane");
            let mut workspace = LaneWorkspace::new(self.lane, self.columns);
            let mut finals: Vec<Option<LaneRow<F>>> = Vec::new();
            let mut target_at = vec![NONE; self.columns];
            let mut done = Vec::new();
            for first in (0..self.targets.len()).step_by(width) {
                let last = self.targets.len().min(first + width);
                let rows: Vec<&[(u32, F)]> = self.targets[first..last]
                    .iter()
                    .map(Vec::as_slice)
                    .collect();
                let swept = band.sweep(
                    &rows,
                    |k, c| self.cascade_pivot(&finals, &target_at, first + k, c),
                    |k, _| BandLead {
                        pivot: true,
                        keep: keep(first + k).unwrap_or(rows.len()),
                    },
                );
                for (k, row) in swept.into_iter().enumerate() {
                    let i = first + k;
                    let own: u64 = (0..k)
                        .filter(|j| row.applied >> j & 1 == 1)
                        .map(|j| finals[first + j].as_ref().expect("applied").nonzeros())
                        .sum();
                    let (mut out, mut products) = (row.out, row.products + own);
                    if let Some(from) = row.frozen {
                        let rest = band.resume(k, from, row.applied, |j| {
                            finals[first + j].as_ref().expect("applied")
                        });
                        let (more, later) = workspace
                            .reduce(&rest, |c| self.cascade_pivot(&finals, &target_at, i, c));
                        out.extend(more);
                        products += later;
                    }
                    if let Some(&(lead, _)) = out.first() {
                        target_at[lead as usize] = i as u32;
                    }
                    finals.push(self.finished(&out));
                    done.push((out, products));
                }
            }
            done
        }
    }

    /// Runs `check` with the AVX2 or NEON step where the CPU has one, then with the portable step.
    fn on_both_kernels(check: impl Fn()) {
        check();
        FORCE_PORTABLE.with(|f| f.set(true));
        check();
        FORCE_PORTABLE.with(|f| f.set(false));
    }

    fn block_pass_agrees<F: FiniteField>() {
        for seed in 0..6 {
            for dense_percent in [0, 25, 101] {
                for targets in [1, 2, 3, 4, 7, 8, 13, 17] {
                    let batch = Batch::<F>::new(seed, dense_percent, targets, seed % 2 == 0);
                    let one_at_a_time = batch.block_pass();
                    for width in [BAND_ROWS, MAX_BAND_ROWS] {
                        assert_eq!(
                            batch.banded_block_pass(width),
                            one_at_a_time,
                            "seed {seed}, dense from {dense_percent}%, {targets} targets, \
                             {width} rows"
                        );
                    }
                }
            }
        }
    }

    /// A band of four or eight rows against a reducer block gives each row the entries and the
    /// product count that row gets alone, with sparse and dense pivots, with and without refused
    /// reducers, at every band size, on the AVX2 step and on the portable one.
    #[test]
    fn test_a_band_against_the_block_equals_one_row_at_a_time() {
        on_both_kernels(|| {
            block_pass_agrees::<Mersenne31>();
            block_pass_agrees::<BabyBear>();
            block_pass_agrees::<KoalaBear>();
            block_pass_agrees::<Zp2147483647>();
        });
    }

    fn cascade_agrees<F: FiniteField>(keep: impl Fn(usize) -> Option<usize> + Copy) {
        for seed in 0..8 {
            for dense_percent in [0, 25, 101] {
                for refusals in [false, true] {
                    let batch = Batch::<F>::new(100 + seed, dense_percent, 14, refusals);
                    let one_at_a_time = batch.cascade();
                    for width in [BAND_ROWS, MAX_BAND_ROWS] {
                        assert_eq!(
                            batch.banded_cascade(width, keep),
                            one_at_a_time,
                            "seed {seed}, dense from {dense_percent}%, refusals {refusals}, \
                             {width} rows"
                        );
                    }
                }
            }
        }
    }

    /// Bands of the serial cascade, where a row needs unfinished rows of its own band, give
    /// each row the entries and the product count of the cascade one row at a time, also
    /// where reducers are refused to earlier rows and refill later ones.
    #[test]
    fn test_a_band_of_the_cascade_equals_one_row_at_a_time() {
        on_both_kernels(|| {
            cascade_agrees::<Mersenne31>(|_| None);
            cascade_agrees::<BabyBear>(|_| None);
            cascade_agrees::<KoalaBear>(|_| None);
        });
    }

    /// Rows frozen when an earlier row of their band finds its lead resume to the cascade's
    /// rows and product counts, whichever row freezes them and however many it freezes.
    #[test]
    fn test_frozen_rows_resume_to_the_cascades_rows() {
        on_both_kernels(|| {
            // Every row freezes all rows after it; then only the band's first row sweeps on.
            cascade_agrees::<Mersenne31>(|_| Some(0));
            // Each band's second row freezes the last two; its third freezes the fourth.
            cascade_agrees::<Mersenne31>(|i| (i % 4 == 1).then_some(2));
            cascade_agrees::<BabyBear>(|i| (i % 4 == 2).then_some(3));
            cascade_agrees::<KoalaBear>(|i| (i % 3 == 0).then_some(i % 4 + 1));
            // In an eight-row band, the sixth row freezes the last two.
            cascade_agrees::<BabyBear>(|i| (i % 8 == 5).then_some(6));
        });
    }

    /// The blocked sweep (#2280), at blocks of one column, a few, and more than the batch has,
    /// returns the rows and product counts of one row at a time: against the block, in the
    /// cascade, and where rows freeze.
    #[test]
    fn test_the_blocked_sweep_equals_one_row_at_a_time() {
        for block in [
            1,
            5,
            32,
            1000,
            1 | DENSE_ONLY,
            7 | DENSE_ONLY,
            64 | DENSE_ONLY,
        ] {
            FORCE_BLOCK.with(|b| b.set(block));
            on_both_kernels(|| {
                block_pass_agrees::<BabyBear>();
                cascade_agrees::<Mersenne31>(|_| None);
                cascade_agrees::<BabyBear>(|i| (i % 4 == 2).then_some(3));
                cascade_agrees::<KoalaBear>(|i| (i % 3 == 0).then_some(i % 4 + 1));
                cascade_agrees::<BabyBear>(|i| (i % 8 == 5).then_some(6));
            });
            FORCE_BLOCK.with(|b| b.set(0));
        }
    }

    #[test]
    fn test_team_workers_inherit_the_portable_band_override() {
        let native = Kernel::detect();
        FORCE_PORTABLE.with(|forced| {
            forced.set(true);
            std::thread::scope(|scope| {
                let worker = crate::util::team::spawn(scope, || {
                    let lane = LaneOptions::PRIME31.select::<Mersenne31>().unwrap();
                    let band = LaneBand::new(lane, 8).unwrap();
                    (FORCE_PORTABLE.with(std::cell::Cell::get), band.kernel)
                });
                let unrelated = scope.spawn(Kernel::detect);
                assert_eq!(crate::util::team::join(worker), (true, Kernel::Portable));
                assert_eq!(unrelated.join().unwrap(), native);
            });
            forced.set(false);
        });
    }

    /// A band takes NEON's step on aarch64, where the portable one is the slower (#1640).
    #[test]
    #[cfg(target_arch = "aarch64")]
    fn test_a_band_takes_the_neon_step_on_aarch64() {
        assert_eq!(Kernel::detect(), Kernel::Neon);
    }

    /// The step a band detects leaves every cell as the portable step leaves it, on sparse and
    /// dense pivots and in bands of four and eight rows: cells at both ends of the lane's range,
    /// zero multipliers, and sums that land on the bound itself.
    #[test]
    fn test_the_detected_step_equals_the_portable_step_cell_for_cell() {
        let lane = LaneOptions::PRIME31
            .select::<Mersenne31>()
            .expect("a 31-bit lane prime");
        let (bound, p) = (lane.bound, lane.modulus as u32);
        let mut rng = StdRng::seed_from_u64(1640);
        let edge = |rng: &mut StdRng, top: u64| match rng.gen_range(0..4) {
            0 => 0,
            1 => top - 1,
            _ => rng.gen_range(0..top),
        };
        for round in 0..400 {
            let width = if round % 4 < 2 {
                BAND_ROWS
            } else {
                MAX_BAND_ROWS
            };
            let mut lines: Vec<Line> = (0..(67 * width).div_ceil(MAX_BAND_ROWS))
                .map(|_| Line(std::array::from_fn(|_| edge(&mut rng, bound))))
                .collect();
            let negated: [u32; MAX_BAND_ROWS] =
                std::array::from_fn(|_| edge(&mut rng, u64::from(p)) as u32);
            let pivot = if round % 2 == 0 {
                let columns: Vec<u32> = (0..67).filter(|_| rng.gen_bool(0.5)).collect();
                let values = columns
                    .iter()
                    .map(|_| edge(&mut rng, u64::from(p)) as u32)
                    .collect();
                Pivot::Sparse { columns, values }
            } else {
                let values = (0..40)
                    .map(|_| edge(&mut rng, u64::from(p)) as u32)
                    .collect();
                Pivot::Dense { start: 9, values }
            };
            let cells = flat(&mut lines);
            // A sum exactly on the bound, on the last row: the step must take the bound off it.
            if let Pivot::Dense { values, .. } = &pivot {
                let k = width - 1;
                cells[9 * width + k] = bound - u64::from(values[0]) * u64::from(negated[k]);
            }
            let mut portable = cells.to_vec();
            apply_band(Kernel::detect(), width, cells, &pivot, negated, bound);
            apply_band(
                Kernel::Portable,
                width,
                &mut portable,
                &pivot,
                negated,
                bound,
            );
            assert_eq!(cells, portable, "round {round}, {width} rows");
            assert!(cells.iter().all(|&x| x < bound));
        }
    }

    /// #2250: a sparse pivot with a column past the band panics on every kernel and writes no
    /// cell out of bounds, now that the AVX2 loop checks only the last column.
    #[test]
    #[should_panic]
    fn test_a_sparse_pivot_past_the_band_panics() {
        let mut lines = vec![Line::default(); 4];
        let pivot = Pivot::Sparse {
            columns: vec![1, 8],
            values: vec![1, 1],
        };
        let negated = [1; MAX_BAND_ROWS];
        apply_band(
            Kernel::detect(),
            BAND_ROWS,
            flat(&mut lines),
            &pivot,
            negated,
            1 << 40,
        );
    }

    /// A zero row, an empty band and a row with no pivot on offer come back as given.
    #[test]
    fn test_rows_with_nothing_to_take_come_back_as_given() {
        let lane = LaneOptions::PRIME31
            .select::<Mersenne31>()
            .expect("a 31-bit lane prime");
        let mut band = LaneBand::<Mersenne31>::new(lane, 16).expect("a 31-bit lane");
        let keep = |_, _| BandLead {
            pivot: false,
            keep: BAND_ROWS,
        };
        assert!(band.sweep(&[], |_, _| None, keep).is_empty());
        let row = vec![(3, Mersenne31::new(5)), (9, Mersenne31::new(7))];
        let empty: &[(u32, Mersenne31)] = &[];
        let swept = band.sweep(&[empty, row.as_slice(), empty], |_, _| None, keep);
        assert_eq!(swept.len(), 3);
        assert!(swept[0].out.is_empty() && swept[2].out.is_empty());
        assert_eq!((swept[1].out.clone(), swept[1].products), (row, 0));
    }

    /// Only the 31-bit lane has a band: the small lane and the 64-bit lane have none.
    #[test]
    fn test_only_the_31_bit_lane_has_a_band() {
        assert!(LaneBand::new(LaneOptions::PRIME31.select::<Mersenne31>().unwrap(), 8).is_some());
        assert!(LaneBand::new(LaneOptions::SMALL.select::<Zp31>().unwrap(), 8).is_none());
        assert!(LaneBand::new(
            LaneOptions::PRIME64
                .select::<Zp18446744069414584321>()
                .unwrap(),
            8
        )
        .is_none());
    }
}
