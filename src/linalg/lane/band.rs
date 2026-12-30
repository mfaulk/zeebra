//! Four or eight working rows of the 31-bit lane reduced in one sweep (#1607, #2250).
//!
//! A band holds its rows a column to a cell of 16 bytes (four rows) or 32 (eight), lane `k` of a
//! cell being row `k`'s residue there, so one read of a pivot row updates every row that applies
//! it. #2626: a lane is a `u32` kept in `[0, p)` by Shoup's method, the row's multiplier `n`
//! carrying the precomputed quotient `floor(n 2^32 / p)`: `value * n - q p` is in `[0, 2p)`
//! for any `u32` value, and `2p < 2^32` for every prime of the lane. With AVX2 one 256-bit step
//! serves eight products: one column of an eight-row band, or two pivot entries of a four-row
//! one. NEON takes four products a step (#1640), and the one-row step serves each lane
//! elsewhere. A lane that does not apply the pivot takes multiplier zero.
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

/// Rows a [`LaneBand`] reduces together unless it is built wider.
pub(crate) const BAND_ROWS: usize = 4;

/// The widest band: one 64-byte cell per column (#2250).
pub(crate) const MAX_BAND_ROWS: usize = 8;

/// Lanes in one cache line of a band's cells.
const LINE: usize = 16;

/// One cache line of a band's cells: four columns of a four-row band, two of an eight-row band.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C, align(64))]
struct Line([u32; LINE]);

/// A band's cells as one slice, column `c`'s lane `k` at `c * rows + k`.
fn flat(lines: &mut [Line]) -> &mut [u32] {
    // SAFETY: `Line` is `repr(C)` over `[u32; LINE]`, so it has no padding, and the lines are
    // `lines.len() * LINE` initialized `u32`s, borrowed for as long as `lines`.
    unsafe { std::slice::from_raw_parts_mut(lines.as_mut_ptr().cast::<u32>(), lines.len() * LINE) }
}

// Shoup's remainder is below `2p`, which must fit the lane.
const _: () = assert!(2 * (super::MAX_LANE31_PRIME as u64) < 1 << 32);

/// The multipliers a band applies one pivot with, each with Shoup's quotient
/// `floor(n 2^32 / p)`, and the prime.
#[derive(Clone, Copy, Debug)]
struct Multipliers {
    n: [u32; MAX_BAND_ROWS],
    quotients: [u32; MAX_BAND_ROWS],
    p: u32,
}

impl Multipliers {
    /// `negated` are below the lane's prime.
    fn new<F>(lane: &Lane<F>, negated: [u32; MAX_BAND_ROWS]) -> Self {
        Self {
            n: negated,
            quotients: negated.map(|n| shoup_quotient(lane, n)),
            p: lane.modulus as u32,
        }
    }
}

/// `floor(n 2^32 / p)` for `n < p`, by the lane's Barrett constant: the estimate is at most one
/// short (see [`Lane::reduce_wide`]).
#[inline(always)]
fn shoup_quotient<F>(lane: &Lane<F>, n: u32) -> u32 {
    let (x, p) = (u64::from(n) << 32, lane.modulus);
    let q = ((u128::from(x) * u128::from(lane.magic)) >> 64) as u64;
    (q + u64::from(x - q * p >= p)) as u32
}

/// `cell = (cell + value * n) mod p` for `cell, n < p`, `quotient` being `n`'s.
#[inline(always)]
fn shoup_step(cell: &mut u32, value: u32, n: u32, quotient: u32, p: u32) {
    let q = ((u64::from(value) * u64::from(quotient)) >> 32) as u32;
    let r = value.wrapping_mul(n).wrapping_sub(q.wrapping_mul(p));
    let r = r.min(r.wrapping_sub(p));
    let sum = *cell + r;
    *cell = sum.min(sum.wrapping_sub(p));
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
            lines: vec![Line::default(); (columns * rows).div_ceil(LINE)],
            rows,
            kernel: Kernel::detect(),
            relations: [[0; MAX_BAND_ROWS]; MAX_BAND_ROWS],
            tail: 0,
        })
    }

    /// The most rows a sweep takes.
    pub(crate) fn rows(&self) -> usize {
        self.rows
    }

    /// Bytes the cells of a band of `rows` rows over `columns` columns take.
    pub(crate) fn bytes(columns: usize, rows: usize) -> usize {
        columns * rows * size_of::<u32>()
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
        let cells = flat(&mut self.lines);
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
                cells[*c as usize * width + k] = Wide::raw(&lane, v);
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
        while column < tail {
            let c = column;
            column += 1;
            let at = c * width;
            let mut cell = [0u32; MAX_BAND_ROWS];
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
                let mut r = cell[k];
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
                if let Some(row) = pivot(k, c) {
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
                    let k = Multipliers::new(&lane, negated);
                    let pivot_tail = if let Body::Shared31(shared) = &row.body {
                        apply_shared_band(self.kernel, &lane, width, cells, shared, &k);
                        shared.columns.tail()
                    } else {
                        let body = Wide::unwrap(&row.body);
                        apply_band(self.kernel, width, cells, body, &k);
                        body.tail()
                    };
                    tail = tail.max(pivot_tail);
                }
            }
            for row in &mut done[keep..active] {
                row.frozen = Some(column as u32);
            }
            active = keep;
        }
        self.tail = tail;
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
            apply_lane(&lane, cells, width, k, body, negated, from);
            tail = tail.max(body.tail());
        }
        let mut entries = Vec::new();
        for c in from..tail {
            let r = std::mem::take(&mut cells[c * width + k]);
            if r != 0 {
                entries.push((c as u32, Wide::element(&lane, r)));
            }
        }
        entries
    }
}

/// `cells += k.n[r] * pivot` modulo the prime on each lane `r` of a band `width` rows wide.
fn apply_band(
    kernel: Kernel,
    width: usize,
    cells: &mut [u32],
    pivot: &Pivot<u32>,
    k: &Multipliers,
) {
    if width == MAX_BAND_ROWS {
        apply_rows::<MAX_BAND_ROWS>(kernel, cells, pivot, k);
    } else {
        apply_rows::<BAND_ROWS>(kernel, cells, pivot, k);
    }
}

/// [`apply_band`] on a band `W` rows wide.
fn apply_rows<const W: usize>(
    kernel: Kernel,
    cells: &mut [u32],
    pivot: &Pivot<u32>,
    k: &Multipliers,
) {
    match (pivot, kernel) {
        #[cfg(target_arch = "x86_64")]
        (Pivot::Sparse { columns, values }, Kernel::Avx2) => {
            // SAFETY: `Kernel::Avx2` is only built where the CPU reports AVX2.
            unsafe { sparse_avx2::<W>(cells, columns, values, k) }
        }
        #[cfg(target_arch = "x86_64")]
        (Pivot::Dense { start, values }, Kernel::Avx2) => {
            let target = dense_target::<W>(cells, *start, values.len());
            // SAFETY: as above.
            unsafe { dense_avx2::<W>(target, values, k) }
        }
        #[cfg(target_arch = "aarch64")]
        (Pivot::Sparse { columns, values }, Kernel::Neon) => {
            // SAFETY: `Kernel::Neon` is only built where the CPU reports NEON.
            unsafe { sparse_neon::<W>(cells, columns, values, k) }
        }
        #[cfg(target_arch = "aarch64")]
        (Pivot::Dense { start, values }, Kernel::Neon) => {
            let target = dense_target::<W>(cells, *start, values.len());
            // SAFETY: as above.
            unsafe { dense_neon::<W>(target, values, k) }
        }
        (Pivot::Sparse { columns, values }, Kernel::Portable) => {
            for (&c, &value) in columns.iter().zip(values) {
                let at = c as usize * W;
                step_portable(&mut cells[at..at + W], value, k);
            }
        }
        (Pivot::Dense { start, values }, Kernel::Portable) => {
            let target = dense_target::<W>(cells, *start, values.len());
            for (cell, &value) in target.as_chunks_mut::<W>().0.iter_mut().zip(values) {
                step_portable(cell, value, k);
            }
        }
    }
}

/// The cells of `len` columns from `start` in a band `W` rows wide.
fn dense_target<const W: usize>(cells: &mut [u32], start: u32, len: usize) -> &mut [u32] {
    let start = start as usize;
    &mut cells[start * W..(start + len) * W]
}

/// Apply a shared reducer with the same band kernel as an owned sparse reducer.
fn apply_shared_band<F: FiniteField>(
    kernel: Kernel,
    lane: &Lane<F>,
    width: usize,
    cells: &mut [u32],
    pivot: &Shared31<F>,
    k: &Multipliers,
) {
    if width == MAX_BAND_ROWS {
        apply_shared_rows::<MAX_BAND_ROWS, F>(kernel, lane, cells, pivot, k);
    } else {
        apply_shared_rows::<BAND_ROWS, F>(kernel, lane, cells, pivot, k);
    }
}

/// [`apply_shared_band`] on a band `W` rows wide.
fn apply_shared_rows<const W: usize, F: FiniteField>(
    kernel: Kernel,
    lane: &Lane<F>,
    cells: &mut [u32],
    pivot: &Shared31<F>,
    k: &Multipliers,
) {
    match kernel {
        #[cfg(target_arch = "x86_64")]
        Kernel::Avx2 => {
            // SAFETY: this kernel is selected only where AVX2 is available.
            unsafe { shared_avx2::<W, F>(lane, cells, pivot, k) }
        }
        #[cfg(target_arch = "aarch64")]
        Kernel::Neon => {
            // SAFETY: this kernel is selected only where NEON is available.
            unsafe { shared_neon::<W, F>(lane, cells, pivot, k) }
        }
        Kernel::Portable => {
            pivot.for_each_raw(lane, |c, raw| {
                let at = c * W;
                step_portable(&mut cells[at..at + W], raw, k);
            });
        }
    }
}

/// The one-row step on each of a cell's rows.
#[inline(always)]
fn step_portable(cell: &mut [u32], value: u32, k: &Multipliers) {
    for ((lane, &n), &q) in cell.iter_mut().zip(&k.n).zip(&k.quotients) {
        shoup_step(lane, value, n, q, k.p);
    }
}

/// The multipliers, their quotients (even lanes as stored, odd lanes shifted down for
/// `vpmuludq`) and the prime, over eight lanes: rows 0–7 of an eight-row band, rows 0–3 twice of
/// a four-row one.
#[cfg(target_arch = "x86_64")]
struct Avx2Constants {
    n: core::arch::x86_64::__m256i,
    even: core::arch::x86_64::__m256i,
    odd: core::arch::x86_64::__m256i,
    p: core::arch::x86_64::__m256i,
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn constants<const W: usize>(k: &Multipliers) -> Avx2Constants {
    use core::arch::x86_64::*;
    let (n, q): ([u32; 8], [u32; 8]) = (
        std::array::from_fn(|i| k.n[i % W]),
        std::array::from_fn(|i| k.quotients[i % W]),
    );
    let quotients = _mm256_loadu_si256(q.as_ptr().cast());
    Avx2Constants {
        n: _mm256_loadu_si256(n.as_ptr().cast()),
        even: quotients,
        odd: _mm256_srli_epi64::<32>(quotients),
        p: _mm256_set1_epi32(k.p as i32),
    }
}

/// `(cells + values * n) mod p` on eight lanes, `cells` below `p` and each 64-bit half of
/// `values` holding one value twice.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
#[inline]
unsafe fn shoup_avx2(
    cells: core::arch::x86_64::__m256i,
    values: core::arch::x86_64::__m256i,
    k: &Avx2Constants,
) -> core::arch::x86_64::__m256i {
    use core::arch::x86_64::*;
    let low = _mm256_mullo_epi32(values, k.n);
    // vpmuludq reads the low half of each 64-bit lane, which is the value of both halves.
    let even = _mm256_srli_epi64::<32>(_mm256_mul_epu32(values, k.even));
    let odd = _mm256_mul_epu32(values, k.odd);
    let q = _mm256_blend_epi32::<0b1010_1010>(even, odd);
    let r = _mm256_sub_epi32(low, _mm256_mullo_epi32(q, k.p));
    let r = _mm256_min_epu32(r, _mm256_sub_epi32(r, k.p));
    let sum = _mm256_add_epi32(cells, r);
    _mm256_min_epu32(sum, _mm256_sub_epi32(sum, k.p))
}

/// One column of an eight-row band.
///
/// # Safety
/// The CPU runs AVX2, and `at` is eight writable lanes on a 32-byte boundary.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
#[inline]
unsafe fn step8_avx2(at: *mut u32, value: u32, k: &Avx2Constants) {
    use core::arch::x86_64::*;
    let at = at.cast::<__m256i>();
    let cells = _mm256_load_si256(at);
    _mm256_store_si256(at, shoup_avx2(cells, _mm256_set1_epi32(value as i32), k));
}

/// Two columns of a four-row band, `a` with `first` and `b` with `second`.
///
/// # Safety
/// The CPU runs AVX2; `a` and `b` are four writable lanes each and do not overlap.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
#[inline]
unsafe fn step4x2_avx2(a: *mut u32, b: *mut u32, first: u32, second: u32, k: &Avx2Constants) {
    use core::arch::x86_64::*;
    let (a, b) = (a.cast::<__m128i>(), b.cast::<__m128i>());
    let cells = _mm256_loadu2_m128i(b, a);
    let values = _mm256_set_m128i(_mm_set1_epi32(second as i32), _mm_set1_epi32(first as i32));
    _mm256_storeu2_m128i(b, a, shoup_avx2(cells, values, k));
}

/// The step over a sparse pivot. #2250: the pivot's columns ascend, so one check of the last
/// bounds every cell the loop touches, and the loop indexes without one.
///
/// # Safety
/// The CPU runs AVX2.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn sparse_avx2<const W: usize>(
    cells: &mut [u32],
    columns: &[u32],
    values: &[u32],
    k: &Multipliers,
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
    let k = constants::<W>(k);
    let base = cells.as_mut_ptr();
    // SAFETY (each step): every column is at most `last`, as `Lane::pivot` stores sparse columns
    // ascending, so its cell is inside `cells`; distinct columns' cells do not overlap, and an
    // eight-row cell starts `32 c` bytes into 64-byte aligned lines.
    if W == MAX_BAND_ROWS {
        for (&c, &value) in columns.iter().zip(values) {
            step8_avx2(base.add(c as usize * W), value, &k);
        }
        return;
    }
    let (pairs, rest) = columns.as_chunks::<2>();
    let (value_pairs, _) = values.as_chunks::<2>();
    for (&[a, b], &[first, second]) in pairs.iter().zip(value_pairs) {
        step4x2_avx2(
            base.add(a as usize * W),
            base.add(b as usize * W),
            first,
            second,
            &k,
        );
    }
    if let [c] = rest {
        let mut spare = [0u32; BAND_ROWS];
        let value = values[columns.len() - 1];
        step4x2_avx2(base.add(*c as usize * W), spare.as_mut_ptr(), value, 0, &k);
    }
}

/// # Safety
/// The CPU runs AVX2.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn dense_avx2<const W: usize>(cells: &mut [u32], values: &[u32], k: &Multipliers) {
    let k = constants::<W>(k);
    if W == MAX_BAND_ROWS {
        for (cell, &value) in cells.as_chunks_mut::<W>().0.iter_mut().zip(values) {
            // SAFETY: the chunk is eight lanes at a multiple of 32 bytes from aligned lines.
            step8_avx2(cell.as_mut_ptr(), value, &k);
        }
        return;
    }
    let mut spare = [0u32; BAND_ROWS];
    // A pair of columns is one 256-bit move when the first is even; an odd start goes alone, so
    // that no move splits a cache line.
    let (cells, values) = if cells.as_ptr().align_offset(32) != 0 && !values.is_empty() {
        // SAFETY: the first column's four lanes; `spare` is four lanes of its own.
        step4x2_avx2(cells.as_mut_ptr(), spare.as_mut_ptr(), values[0], 0, &k);
        (&mut cells[BAND_ROWS..], &values[1..])
    } else {
        (cells, values)
    };
    let (pairs, rest) = cells.as_chunks_mut::<{ 2 * BAND_ROWS }>();
    let (value_pairs, _) = values.as_chunks::<2>();
    for (pair, &[first, second]) in pairs.iter_mut().zip(value_pairs) {
        // SAFETY: two adjacent columns from an even one, 32-byte aligned in the lines.
        pair4_avx2(pair.as_mut_ptr(), first, second, &k);
    }
    if !rest.is_empty() {
        let value = values[values.len() - 1];
        // SAFETY: `rest` is the last column's four lanes.
        step4x2_avx2(rest.as_mut_ptr(), spare.as_mut_ptr(), value, 0, &k);
    }
}

/// Two adjacent columns of a four-row band, `first` the even one's value.
///
/// # Safety
/// The CPU runs AVX2, and `at` is eight writable lanes on a 32-byte boundary.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
#[inline]
unsafe fn pair4_avx2(at: *mut u32, first: u32, second: u32, k: &Avx2Constants) {
    use core::arch::x86_64::*;
    let at = at.cast::<__m256i>();
    let values = _mm256_set_m128i(_mm_set1_epi32(second as i32), _mm_set1_epi32(first as i32));
    _mm256_store_si256(at, shoup_avx2(_mm256_load_si256(at), values, k));
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn shared_avx2<const W: usize, F: FiniteField>(
    lane: &Lane<F>,
    cells: &mut [u32],
    pivot: &Shared31<F>,
    k: &Multipliers,
) {
    let k = constants::<W>(k);
    let base = cells.as_mut_ptr();
    let len = cells.len();
    if W == MAX_BAND_ROWS {
        pivot.for_each_raw(lane, |c, raw| {
            assert!((c + 1) * W <= len, "pivot column {c} outside the band");
            // SAFETY: the cell is inside `cells`, eight lanes at a multiple of 32 bytes.
            step8_avx2(base.add(c * W), raw, &k);
        });
        return;
    }
    // A four-row band steps two entries at once: the earlier waits for the next.
    let mut waiting: Option<(usize, u32)> = None;
    pivot.for_each_raw(lane, |c, raw| {
        assert!((c + 1) * W <= len, "pivot column {c} outside the band");
        match waiting.take() {
            None => waiting = Some((c, raw)),
            // SAFETY: both cells are inside `cells`, at distinct columns.
            Some((a, first)) => step4x2_avx2(base.add(a * W), base.add(c * W), first, raw, &k),
        }
    });
    if let Some((c, value)) = waiting {
        let mut spare = [0u32; BAND_ROWS];
        // SAFETY: the cell is inside `cells`; `spare` is four lanes of its own.
        step4x2_avx2(base.add(c * W), spare.as_mut_ptr(), value, 0, &k);
    }
}

/// The multipliers of rows 0–3 and 4–7, their quotients, and the prime.
#[cfg(target_arch = "aarch64")]
struct NeonConstants {
    n: [core::arch::aarch64::uint32x4_t; 2],
    quotients: [core::arch::aarch64::uint32x4_t; 2],
    p: core::arch::aarch64::uint32x4_t,
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn neon_constants(k: &Multipliers) -> NeonConstants {
    use core::arch::aarch64::*;
    let (n, q) = (k.n.as_ptr(), k.quotients.as_ptr());
    NeonConstants {
        n: [vld1q_u32(n), vld1q_u32(n.add(4))],
        quotients: [vld1q_u32(q), vld1q_u32(q.add(4))],
        p: vdupq_n_u32(k.p),
    }
}

/// One cell's step, four rows to a 128-bit quarter, by Shoup's method as on AVX2.
///
/// # Safety
/// The CPU runs NEON, and `at` is `W` writable lanes.
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
#[inline]
unsafe fn step_neon<const W: usize>(at: *mut u32, value: u32, k: &NeonConstants) {
    use core::arch::aarch64::*;
    let value = vdupq_n_u32(value);
    for quarter in 0..W / 4 {
        let at = at.add(4 * quarter);
        let low = vmulq_u32(value, k.n[quarter]);
        let quotients = k.quotients[quarter];
        let below = vmull_u32(vget_low_u32(value), vget_low_u32(quotients));
        let above = vmull_high_u32(value, quotients);
        let q = vuzp2q_u32(vreinterpretq_u32_u64(below), vreinterpretq_u32_u64(above));
        let r = vmlsq_u32(low, q, k.p);
        let r = vminq_u32(r, vsubq_u32(r, k.p));
        let sum = vaddq_u32(vld1q_u32(at), r);
        vst1q_u32(at, vminq_u32(sum, vsubq_u32(sum, k.p)));
    }
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn shared_neon<const W: usize, F: FiniteField>(
    lane: &Lane<F>,
    cells: &mut [u32],
    pivot: &Shared31<F>,
    k: &Multipliers,
) {
    let k = neon_constants(k);
    pivot.for_each_raw(lane, |c, raw| {
        let at = c * W;
        // SAFETY: the slice is `W` lanes.
        step_neon::<W>(cells[at..at + W].as_mut_ptr(), raw, &k);
    });
}

/// # Safety
/// The CPU runs NEON.
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn sparse_neon<const W: usize>(
    cells: &mut [u32],
    columns: &[u32],
    values: &[u32],
    k: &Multipliers,
) {
    let k = neon_constants(k);
    for (&c, &value) in columns.iter().zip(values) {
        let at = c as usize * W;
        step_neon::<W>(cells[at..at + W].as_mut_ptr(), value, &k);
    }
}

/// # Safety
/// The CPU runs NEON.
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn dense_neon<const W: usize>(cells: &mut [u32], values: &[u32], k: &Multipliers) {
    let k = neon_constants(k);
    for (cell, &value) in cells.as_chunks_mut::<W>().0.iter_mut().zip(values) {
        step_neon::<W>(cell.as_mut_ptr(), value, &k);
    }
}

/// `cells += negated * pivot` modulo the prime on lane `k` alone of a band `width` rows wide,
/// at columns from `from` on.
fn apply_lane<F>(
    lane: &Lane<F>,
    cells: &mut [u32],
    width: usize,
    k: usize,
    pivot: &Pivot<u32>,
    negated: u32,
    from: usize,
) {
    let (quotient, p) = (shoup_quotient(lane, negated), lane.modulus as u32);
    match pivot {
        Pivot::Sparse { columns, values } => {
            let skip = columns.partition_point(|&c| (c as usize) < from);
            for (&c, &value) in columns[skip..].iter().zip(&values[skip..]) {
                shoup_step(
                    &mut cells[c as usize * width + k],
                    value,
                    negated,
                    quotient,
                    p,
                );
            }
        }
        Pivot::Dense { start, values } => {
            let start = *start as usize;
            let skip = from.saturating_sub(start).min(values.len());
            for (c, &value) in (start + skip..).zip(&values[skip..]) {
                shoup_step(&mut cells[c * width + k], value, negated, quotient, p);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        apply_band, flat, shoup_quotient, shoup_step, BandLead, Kernel, LaneBand, Line,
        Multipliers, BAND_ROWS, FORCE_PORTABLE, LINE, MAX_BAND_ROWS,
    };
    use crate::linalg::dispatch::LaneOptions;
    use crate::{
        fields::{
            BabyBear, KoalaBear, Mersenne31, WordRepresentation, Zp18446744069414584321,
            Zp2147483647, Zp31, Zp32003,
        },
        linalg::lane::{Lane, LaneKernel, LaneRow, LaneWorkspace, Pivot, Wide, Word},
        FiniteField,
    };
    use rand::{rngs::StdRng, Rng, SeedableRng};

    const NONE: u32 = u32::MAX;

    /// The 31-bit lane of `F`, also for a prime the dispatcher gives the small lane.
    fn lane31<F: FiniteField>() -> Lane<F> {
        let Some(WordRepresentation::U32 {
            modulus,
            raw,
            element,
            canonical,
            ..
        }) = F::word_representation()
        else {
            panic!("a field with a 32-bit word")
        };
        Lane::new_31(modulus, raw, element, canonical).expect("a 31-bit lane prime")
    }

    /// A 31-bit lane for the prime `p` alone, for the steps, which read no element.
    fn lane_for(p: u32) -> Lane<Mersenne31> {
        Lane::new_31(p, |_| 0, |_| Mersenne31::new(0), |_| 0).expect("a 31-bit lane prime")
    }

    /// The primes the steps are checked at: 2^31 - 1, KoalaBear, BabyBear, two below the small
    /// lane's ceiling and the smallest.
    const PRIMES: [u32; 7] = [
        2_147_483_647,
        2_130_706_433,
        2_013_265_921,
        32_003,
        31,
        3,
        2,
    ];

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
            let lane = lane31::<F>();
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
            block_pass_agrees::<Zp32003>();
            block_pass_agrees::<Zp31>();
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
            cascade_agrees::<Zp32003>(|_| None);
            cascade_agrees::<Zp31>(|_| None);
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

    /// The old kernel's step (#1183): `u64` cells kept below the lane's bound, read by
    /// Barrett's reduction.
    fn wide_apply(
        lane: &Lane<Mersenne31>,
        width: usize,
        cells: &mut [u64],
        pivot: &Pivot<u32>,
        n: &[u32],
    ) {
        for (c, value) in pivot.entries() {
            for (r, &n) in n.iter().enumerate().take(width) {
                Wide::step::<true>(&mut cells[c * width + r], value, n, lane.bound);
            }
        }
    }

    /// A value below `top`, at either end of the range half the time.
    fn edge(rng: &mut StdRng, top: u64) -> u64 {
        match rng.gen_range(0..4) {
            0 => 0,
            1 => top - 1,
            _ => rng.gen_range(0..top),
        }
    }

    /// Shoup's quotient from the lane's Barrett constant is `floor(n 2^32 / p)` exactly, at
    /// both ends of the multiplier's range and at every checked prime.
    #[test]
    fn test_the_shoup_quotient_is_exact() {
        let mut rng = StdRng::seed_from_u64(2626);
        for p in PRIMES {
            let lane = lane_for(p);
            for _ in 0..20_000 {
                let n = edge(&mut rng, u64::from(p)) as u32;
                assert_eq!(
                    u64::from(shoup_quotient(&lane, n)),
                    (u64::from(n) << 32) / u64::from(p),
                    "n {n}, p {p}"
                );
            }
        }
    }

    /// One Shoup step leaves the residue the old `u64` step leaves once reduced, for cells,
    /// values and multipliers at both ends of `[0, p)` and at every checked prime.
    #[test]
    fn test_the_shoup_step_equals_the_wide_step_reduced() {
        let mut rng = StdRng::seed_from_u64(1183);
        for p in PRIMES {
            let lane = lane_for(p);
            for _ in 0..50_000 {
                let top = u64::from(p);
                let (cell, value, n) = (
                    edge(&mut rng, top),
                    edge(&mut rng, top),
                    edge(&mut rng, top),
                );
                let (value, n) = (value as u32, n as u32);
                let mut wide = cell;
                Wide::step::<true>(&mut wide, value, n, lane.bound);
                let mut narrow = cell as u32;
                shoup_step(&mut narrow, value, n, shoup_quotient(&lane, n), p);
                assert_eq!(
                    narrow,
                    Wide::reduce(&lane, wide),
                    "cell {cell}, value {value}, n {n}, p {p}"
                );
            }
        }
    }

    /// The step a band detects, and the portable one, leave every cell at the residue the old
    /// `u64` kernel leaves it at, on sparse and dense pivots of even and odd length and start, in bands of
    /// four and eight rows, at every checked prime: cells, values and multipliers at both ends
    /// of `[0, p)`, and zero multipliers.
    #[test]
    fn test_the_band_steps_equal_the_wide_kernel_reduced() {
        let mut rng = StdRng::seed_from_u64(1640);
        for p in PRIMES {
            let lane = lane_for(p);
            for round in 0..200 {
                let width = if round % 4 < 2 {
                    BAND_ROWS
                } else {
                    MAX_BAND_ROWS
                };
                let mut lines: Vec<Line> = (0..(67 * width).div_ceil(LINE))
                    .map(|_| Line(std::array::from_fn(|_| edge(&mut rng, u64::from(p)) as u32)))
                    .collect();
                let negated: [u32; MAX_BAND_ROWS] = std::array::from_fn(|_| {
                    if rng.gen_bool(0.2) {
                        0
                    } else {
                        edge(&mut rng, u64::from(p)) as u32
                    }
                });
                let pivot = if round % 2 == 0 {
                    let columns: Vec<u32> = (0..67).filter(|_| rng.gen_bool(0.5)).collect();
                    let values = columns
                        .iter()
                        .map(|_| edge(&mut rng, u64::from(p)) as u32)
                        .collect();
                    Pivot::Sparse { columns, values }
                } else {
                    let len = rng.gen_range(1..=40);
                    let values = (0..len)
                        .map(|_| edge(&mut rng, u64::from(p)) as u32)
                        .collect();
                    Pivot::Dense {
                        start: 8 + (round / 4 % 2) as u32,
                        values,
                    }
                };
                let cells = flat(&mut lines);
                let mut wide: Vec<u64> = cells.iter().map(|&x| u64::from(x)).collect();
                wide_apply(&lane, width, &mut wide, &pivot, &negated);
                let expected: Vec<u32> = wide.iter().map(|&x| Wide::reduce(&lane, x)).collect();
                let k = Multipliers::new(&lane, negated);
                let mut portable = cells.to_vec();
                apply_band(Kernel::detect(), width, cells, &pivot, &k);
                apply_band(Kernel::Portable, width, &mut portable, &pivot, &k);
                assert_eq!(
                    cells,
                    expected.as_slice(),
                    "detected, round {round}, {width} rows, p {p}"
                );
                assert_eq!(
                    portable, expected,
                    "portable, round {round}, {width} rows, p {p}"
                );
            }
        }
    }

    /// #2250: a sparse pivot with a column past the band panics on every kernel and writes no
    /// cell out of bounds, now that the AVX2 loop checks only the last column.
    #[test]
    #[should_panic]
    fn test_a_sparse_pivot_past_the_band_panics() {
        let mut lines = vec![Line::default(); 2];
        let pivot = Pivot::Sparse {
            columns: vec![1, 8],
            values: vec![1, 1],
        };
        let lane = lane_for(2_147_483_647);
        let k = Multipliers::new(&lane, [1; MAX_BAND_ROWS]);
        apply_band(Kernel::detect(), BAND_ROWS, flat(&mut lines), &pivot, &k);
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
