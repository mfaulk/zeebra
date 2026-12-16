//! Four working rows of the 31-bit lane reduced in one sweep (#1607).
//!
//! A band holds its rows a column to a 32-byte cell, lane `k` of a cell being row `k`'s cell
//! there, so one read of a pivot row updates every row that applies it: one 256-bit multiply-add
//! per pivot entry where the CPU has AVX2, two 128-bit ones with NEON on aarch64 (#1640), and
//! the one-row step on each lane elsewhere. A lane that does not apply the pivot takes multiplier
//! zero. The cells start on 32-byte boundaries, so no 256-bit move crosses a cache line
//! (`docs/research/m39-band-census.md` §6).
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

/// Rows a [`LaneBand`] reduces together.
pub(crate) const BAND_ROWS: usize = 4;

/// Four rows' cells at one column.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C, align(32))]
struct BandCell([u64; BAND_ROWS]);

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

/// Four working rows of a 31-bit lane.
#[derive(Clone, Debug)]
pub(crate) struct LaneBand<F> {
    lane: Lane<F>,
    cells: Vec<BandCell>,
    kernel: Kernel,
    /// `relations[k][j]`: the negated multiplier row `k` applied row `j` with in the last sweep,
    /// or zero.
    relations: [[u32; BAND_ROWS]; BAND_ROWS],
    /// One past the last column the last sweep reached.
    tail: usize,
}

impl<F: FiniteField> LaneBand<F> {
    /// A zero band over `columns` columns, or `None` outside the 31-bit lane.
    pub(crate) fn new(lane: Lane<F>, columns: usize) -> Option<Self> {
        lane.bands().then(|| Self {
            lane,
            cells: vec![BandCell::default(); columns],
            kernel: Kernel::detect(),
            relations: [[0; BAND_ROWS]; BAND_ROWS],
            tail: 0,
        })
    }

    /// Bytes the band's cells take.
    pub(crate) fn bytes(columns: usize) -> usize {
        columns * size_of::<BandCell>()
    }

    /// Reduces `rows`, at most [`BAND_ROWS`] of them and each in ascending columns, column by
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
        assert!(rows.len() <= BAND_ROWS, "a band of {} rows", rows.len());
        let lane = self.lane;
        let bound = lane.bound;
        let mut done: Vec<BandRow<F>> = rows
            .iter()
            .map(|_| BandRow {
                out: Vec::new(),
                products: 0,
                applied: 0,
                frozen: None,
            })
            .collect();
        self.relations = [[0; BAND_ROWS]; BAND_ROWS];
        let (mut column, mut tail) = (usize::MAX, 0usize);
        for (k, entries) in rows.iter().enumerate() {
            for (c, v) in entries.iter() {
                self.cells[*c as usize].0[k] = Wide::cell(Wide::raw(&lane, v));
            }
            if let (Some(first), Some(last)) = (entries.first(), entries.last()) {
                column = column.min(first.0 as usize);
                tail = tail.max(last.0 as usize + 1);
            }
        }
        // Rows still in the sweep: a prefix of the band.
        let mut active = rows.len();
        // A row's lead column and the canonical inverse of its entry there, once it is a pivot.
        let mut leads: [Option<(usize, u32)>; BAND_ROWS] = [None; BAND_ROWS];
        let mut led = [false; BAND_ROWS];
        while column < tail {
            let c = column;
            column += 1;
            let cell = self.cells[c];
            if cell.0[..active] == [0; BAND_ROWS][..active] {
                continue;
            }
            // The residues rows keep at this column, for the relations of the rows after them.
            let mut kept = [0u32; BAND_ROWS];
            let mut reads: [(Option<&'p LaneRow<F>>, [u32; BAND_ROWS]); 2] =
                [(None, [0; BAND_ROWS]); 2];
            let mut keep = active;
            for k in 0..active {
                self.cells[c].0[k] = 0;
                let mut r = match cell.0[k] {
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
                    let pivot_tail = if let Body::Shared31(shared) = &row.body {
                        apply_shared_band(self.kernel, &lane, &mut self.cells, shared, negated);
                        shared.columns.tail()
                    } else {
                        let body = Wide::unwrap(&row.body);
                        apply_band(self.kernel, &mut self.cells, body, negated, bound);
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
        let from = from as usize;
        let mut tail = self.tail;
        for j in (0..k).filter(|j| applied >> j & 1 == 1) {
            let body = Wide::unwrap(&row(j).body);
            apply_lane(
                &mut self.cells,
                k,
                body,
                self.relations[k][j],
                lane.bound,
                from,
            );
            tail = tail.max(body.tail());
        }
        let mut entries = Vec::new();
        for (c, cell) in self.cells.iter_mut().enumerate().take(tail).skip(from) {
            let x = std::mem::take(&mut cell.0[k]);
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

/// `cells += negated[k] * pivot` on each lane `k`, every cell kept below `bound`.
fn apply_band(
    kernel: Kernel,
    cells: &mut [BandCell],
    pivot: &Pivot<u32>,
    negated: [u32; BAND_ROWS],
    bound: u64,
) {
    match (pivot, kernel) {
        #[cfg(target_arch = "x86_64")]
        (Pivot::Sparse { columns, values }, Kernel::Avx2) => {
            // SAFETY: `Kernel::Avx2` is only built where the CPU reports AVX2.
            unsafe { sparse_avx2(cells, columns, values, negated, bound) }
        }
        #[cfg(target_arch = "x86_64")]
        (Pivot::Dense { start, values }, Kernel::Avx2) => {
            let start = *start as usize;
            let target = &mut cells[start..start + values.len()];
            // SAFETY: as above.
            unsafe { dense_avx2(target, values, negated, bound) }
        }
        #[cfg(target_arch = "aarch64")]
        (Pivot::Sparse { columns, values }, Kernel::Neon) => {
            // SAFETY: `Kernel::Neon` is only built where the CPU reports NEON.
            unsafe { sparse_neon(cells, columns, values, negated, bound) }
        }
        #[cfg(target_arch = "aarch64")]
        (Pivot::Dense { start, values }, Kernel::Neon) => {
            let start = *start as usize;
            let target = &mut cells[start..start + values.len()];
            // SAFETY: as above.
            unsafe { dense_neon(target, values, negated, bound) }
        }
        (Pivot::Sparse { columns, values }, Kernel::Portable) => {
            for (&c, &value) in columns.iter().zip(values) {
                step_portable(&mut cells[c as usize], value, negated, bound);
            }
        }
        (Pivot::Dense { start, values }, Kernel::Portable) => {
            let start = *start as usize;
            let target = &mut cells[start..start + values.len()];
            for (cell, &value) in target.iter_mut().zip(values) {
                step_portable(cell, value, negated, bound);
            }
        }
    }
}

/// Apply a shared reducer with the same band kernel as an owned sparse reducer.
fn apply_shared_band<F: FiniteField>(
    kernel: Kernel,
    lane: &Lane<F>,
    cells: &mut [BandCell],
    pivot: &Shared31<F>,
    negated: [u32; BAND_ROWS],
) {
    match kernel {
        #[cfg(target_arch = "x86_64")]
        Kernel::Avx2 => {
            // SAFETY: this kernel is selected only where AVX2 is available.
            unsafe { shared_avx2(lane, cells, pivot, negated) }
        }
        #[cfg(target_arch = "aarch64")]
        Kernel::Neon => {
            // SAFETY: this kernel is selected only where NEON is available.
            unsafe { shared_neon(lane, cells, pivot, negated) }
        }
        Kernel::Portable => {
            pivot.for_each_raw(lane, |c, raw| {
                step_portable(&mut cells[c], raw, negated, lane.bound);
            });
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn shared_avx2<F: FiniteField>(
    lane: &Lane<F>,
    cells: &mut [BandCell],
    pivot: &Shared31<F>,
    negated: [u32; BAND_ROWS],
) {
    let k = constants(negated, lane.bound);
    pivot.for_each_raw(lane, |c, raw| step_avx2(&mut cells[c], raw, &k));
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn shared_neon<F: FiniteField>(
    lane: &Lane<F>,
    cells: &mut [BandCell],
    pivot: &Shared31<F>,
    negated: [u32; BAND_ROWS],
) {
    let k = neon_constants(negated, lane.bound);
    pivot.for_each_raw(lane, |c, raw| step_neon(&mut cells[c], raw, &k));
}

/// The lane's corrected step on each of a cell's four rows.
#[inline(always)]
fn step_portable(cell: &mut BandCell, value: u32, negated: [u32; BAND_ROWS], bound: u64) {
    for (lane, &n) in cell.0.iter_mut().zip(&negated) {
        Wide::step::<true>(lane, value, n, bound);
    }
}

/// The multipliers, the bound, and the sign-flipped `bound - 1` an unsigned compare needs.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn constants(negated: [u32; BAND_ROWS], bound: u64) -> [core::arch::x86_64::__m256i; 4] {
    use core::arch::x86_64::*;
    let sign = _mm256_set1_epi64x(i64::MIN);
    [
        _mm256_setr_epi64x(
            i64::from(negated[0]),
            i64::from(negated[1]),
            i64::from(negated[2]),
            i64::from(negated[3]),
        ),
        _mm256_set1_epi64x(bound as i64),
        sign,
        _mm256_xor_si256(_mm256_set1_epi64x(bound.wrapping_sub(1) as i64), sign),
    ]
}

/// One cell's step: `sum = cell + value * multipliers`, less `bound` on each lane where the
/// sum reached it. AVX2 has no unsigned 64-bit compare, so both sides have their sign bits
/// flipped.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
#[inline]
unsafe fn step_avx2(cell: &mut BandCell, value: u32, k: &[core::arch::x86_64::__m256i; 4]) {
    use core::arch::x86_64::*;
    let at = std::ptr::from_mut(cell).cast::<__m256i>();
    // The low half of each lane is the value: vpmuludq reads no more.
    let value = _mm256_set1_epi32(value as i32);
    let sum = _mm256_add_epi64(_mm256_load_si256(at), _mm256_mul_epu32(value, k[0]));
    let over = _mm256_cmpgt_epi64(_mm256_xor_si256(sum, k[2]), k[3]);
    _mm256_store_si256(
        at,
        _mm256_blendv_epi8(sum, _mm256_sub_epi64(sum, k[1]), over),
    );
}

/// # Safety
/// The CPU runs AVX2.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn sparse_avx2(
    cells: &mut [BandCell],
    columns: &[u32],
    values: &[u32],
    negated: [u32; BAND_ROWS],
    bound: u64,
) {
    let k = constants(negated, bound);
    for (&c, &value) in columns.iter().zip(values) {
        step_avx2(&mut cells[c as usize], value, &k);
    }
}

/// # Safety
/// The CPU runs AVX2.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn dense_avx2(
    cells: &mut [BandCell],
    values: &[u32],
    negated: [u32; BAND_ROWS],
    bound: u64,
) {
    let k = constants(negated, bound);
    for (cell, &value) in cells.iter_mut().zip(values) {
        step_avx2(cell, value, &k);
    }
}

/// The multipliers of rows 0–1 and of rows 2–3, and the bound.
#[cfg(target_arch = "aarch64")]
type NeonConstants = (
    core::arch::aarch64::uint32x2_t,
    core::arch::aarch64::uint32x2_t,
    core::arch::aarch64::uint64x2_t,
);

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn neon_constants(negated: [u32; BAND_ROWS], bound: u64) -> NeonConstants {
    use core::arch::aarch64::*;
    (
        vld1_u32(negated.as_ptr()),
        vld1_u32(negated.as_ptr().add(2)),
        vdupq_n_u64(bound),
    )
}

/// One cell's step in two 128-bit halves: `sum = cell + value * multipliers` by a widening
/// multiply-add, less `bound` on each lane where the sum reached it.
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
#[inline]
unsafe fn step_neon(cell: &mut BandCell, value: u32, k: &NeonConstants) {
    use core::arch::aarch64::*;
    let at = cell.0.as_mut_ptr();
    let value = vdup_n_u32(value);
    let low = vmlal_u32(vld1q_u64(at), value, k.0);
    let high = vmlal_u32(vld1q_u64(at.add(2)), value, k.1);
    vst1q_u64(at, vsubq_u64(low, vandq_u64(vcgeq_u64(low, k.2), k.2)));
    vst1q_u64(
        at.add(2),
        vsubq_u64(high, vandq_u64(vcgeq_u64(high, k.2), k.2)),
    );
}

/// # Safety
/// The CPU runs NEON.
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn sparse_neon(
    cells: &mut [BandCell],
    columns: &[u32],
    values: &[u32],
    negated: [u32; BAND_ROWS],
    bound: u64,
) {
    let k = neon_constants(negated, bound);
    for (&c, &value) in columns.iter().zip(values) {
        step_neon(&mut cells[c as usize], value, &k);
    }
}

/// # Safety
/// The CPU runs NEON.
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn dense_neon(
    cells: &mut [BandCell],
    values: &[u32],
    negated: [u32; BAND_ROWS],
    bound: u64,
) {
    let k = neon_constants(negated, bound);
    for (cell, &value) in cells.iter_mut().zip(values) {
        step_neon(cell, value, &k);
    }
}

/// `cells += negated * pivot` on lane `k` alone, at columns from `from` on.
fn apply_lane(
    cells: &mut [BandCell],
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
                Wide::step::<true>(&mut cells[c as usize].0[k], value, negated, bound);
            }
        }
        Pivot::Dense { start, values } => {
            let start = *start as usize;
            let skip = from.saturating_sub(start).min(values.len());
            let target = &mut cells[start + skip..start + values.len()];
            for (cell, &value) in target.iter_mut().zip(&values[skip..]) {
                Wide::step::<true>(&mut cell.0[k], value, negated, bound);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{apply_band, BandCell, BandLead, Kernel, LaneBand, BAND_ROWS, FORCE_PORTABLE};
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

        /// The same through bands of four.
        fn banded_block_pass(&self) -> Vec<Reduced<F>> {
            let mut band = LaneBand::new(self.lane, self.columns).expect("a 31-bit lane");
            let mut done = Vec::new();
            for first in (0..self.targets.len()).step_by(BAND_ROWS) {
                let last = self.targets.len().min(first + BAND_ROWS);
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

        /// The cascade through bands of four. `keep(i)` is how many rows of its band stay in
        /// the sweep once target `i` has found its lead; the rest are frozen and resumed.
        fn banded_cascade(&self, keep: impl Fn(usize) -> Option<usize>) -> Vec<Reduced<F>> {
            let mut band = LaneBand::new(self.lane, self.columns).expect("a 31-bit lane");
            let mut workspace = LaneWorkspace::new(self.lane, self.columns);
            let mut finals: Vec<Option<LaneRow<F>>> = Vec::new();
            let mut target_at = vec![NONE; self.columns];
            let mut done = Vec::new();
            for first in (0..self.targets.len()).step_by(BAND_ROWS) {
                let last = self.targets.len().min(first + BAND_ROWS);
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
                for targets in [1, 2, 3, 4, 13] {
                    let batch = Batch::<F>::new(seed, dense_percent, targets, seed % 2 == 0);
                    assert_eq!(
                        batch.banded_block_pass(),
                        batch.block_pass(),
                        "seed {seed}, dense from {dense_percent}%, {targets} targets"
                    );
                }
            }
        }
    }

    /// A band against a reducer block gives each row the entries and the product count that
    /// row gets alone, with sparse and dense pivots, with and without refused reducers, at
    /// every band size, on the AVX2 step and on the portable one.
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
                    assert_eq!(
                        batch.banded_cascade(keep),
                        batch.cascade(),
                        "seed {seed}, dense from {dense_percent}%, refusals {refusals}"
                    );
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

    /// The step a band detects leaves every cell as the portable step leaves it, on sparse and
    /// dense pivots: cells at both ends of the lane's range, zero multipliers, and sums that
    /// land on the bound itself.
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
        for round in 0..200 {
            let mut cells: Vec<BandCell> = (0..67)
                .map(|_| BandCell(std::array::from_fn(|_| edge(&mut rng, bound))))
                .collect();
            let negated: [u32; BAND_ROWS] =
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
            // A sum exactly on the bound: the step must take the bound off it.
            if let Pivot::Dense { values, .. } = &pivot {
                cells[9].0[1] = bound - u64::from(values[0]) * u64::from(negated[1]);
            }
            let mut portable = cells.clone();
            apply_band(Kernel::detect(), &mut cells, &pivot, negated, bound);
            apply_band(Kernel::Portable, &mut portable, &pivot, negated, bound);
            assert_eq!(cells, portable, "round {round}");
            assert!(cells.iter().all(|cell| cell.0.iter().all(|&x| x < bound)));
        }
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
