//! The variants of the 31-bit lane's sparse-arm step (#1572), each over one pivot application.
//!
//! The shipped step is `sum = cell + value * negated; cell = min(sum, sum - bound)` per entry,
//! with a bounds check per entry (`src/linalg/lane.rs`, `apply`). Every variant here computes
//! `cells[c] += value * negated` modulo `p` for each `(c, value)` of a pivot and differs only in
//! the instruction sequence and in which representative a cell holds:
//!
//! | Variant | Cell holds | Equal to the shipped loop |
//! |---|---|---|
//! | `shipped` | below `bound` | is it: `SparsePivot31::apply` |
//! | `control` | below `bound` | bit for bit, the same source rebuilt here |
//! | `tight` | below `bound` | bit for bit |
//! | `uncorrected` | below `bound` | bit for bit ([`Field31::window`]) |
//! | `gather` | below `bound` | bit for bit (AVX2, x86-64 only) |
//! | `fold` | below 2^64, never corrected | residue for residue (2^31 - 1 only) |
//! | `grobx` | `[0, p^2)` | residue for residue |
//!
//! The bounds each relies on are proved on [`Field31::new`], [`Field31::window`] and
//! [`fold_product`], and in `docs/research/m38-sparse-arm-screen.md` §3.

use zeebra::linalg::lane::{Lane, SparsePivot31};

/// 2^31 - 1, the one prime [`fold`] applies to.
pub const M31: u32 = (1 << 31) - 1;

/// The largest folded product: see [`fold_product`].
pub const FOLD_MAX: u64 = (1 << 32) - 5;

/// One 31-bit prime's constants for the variants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Field31 {
    pub p: u32,
    /// The shipped lane's cell bound, `Lane::cell_bound`: the largest multiple of `p` at most
    /// `2^64 - 1 - (p - 1)^2`, so `bound + (p - 1)^2` fits a `u64` and `bound >= (p - 1)^2`.
    pub bound: u64,
    /// `p^2`, the `grobx` variant's cell bound.
    pub p2: i64,
    /// The applications a target row may take uncorrected, from its first ([`Self::window`]).
    pub window: u32,
}

impl Field31 {
    /// The constants for the prime `p`, `2 <= p <= 2^31 - 1`, with the shipped lane's own bound.
    ///
    /// # Panics
    /// Outside that range, or if a bound below does not hold.
    pub fn new(p: u32) -> Self {
        let lane = Lane::<()>::new_31(p, |_| 0, |_| (), |_| 0).expect("a 31-bit prime");
        let bound = lane.cell_bound();
        let (p64, square) = (u128::from(p), u128::from(p - 1).pow(2));
        // The shipped invariant (lane.rs, docs/research/31-bit-lane.md).
        assert_eq!(u128::from(bound) % p64, 0);
        assert!(u128::from(bound) >= square);
        assert!(u128::from(bound) + square <= u128::from(u64::MAX));
        // grobx: a cell in [0, p^2) minus a product at most (p - 1)^2 stays above -p^2, and
        // p^2 < 2^62, so the difference and the corrected cell are exact in an i64.
        assert!(p64 * p64 < 1 << 62);
        let window = Self::window(p, bound);
        Self {
            p,
            bound,
            p2: (p64 * p64) as i64,
            window,
        }
    }

    /// `K`, the applications a target row may take with the uncorrected step before its first
    /// corrected one: the largest `K` with `(p - 1) + K (p - 1)^2 < bound`, capped at `u32::MAX`.
    ///
    /// The proof: a row's cells start at a raw residue, below `p`, or at zero (`reduce_rows` and
    /// `reduce_in` load the target row into cleared cells). One pivot application adds at most one
    /// product to a cell, a raw value at most `p - 1` times a negated multiplier in `[1, p - 1]`,
    /// so after `j` applications every cell is at most `(p - 1) + j (p - 1)^2`. For `j <= K` that
    /// is below `bound`. So the uncorrected sum of each of the first `K` applications neither
    /// overflows nor reaches `bound`, which makes it equal to the shipped `min(sum, sum - bound)`
    /// (`sum - bound` wraps above `sum`), bit for bit, and leaves the shipped invariant
    /// `cell < bound` standing for the corrected steps after. `K = 3` at BabyBear, KoalaBear and
    /// 2^31 - 1, where `(p - 1)^2` is about 2^62 and `bound` about `2^64 - 2^62`; it is 3 from
    /// about `2^32 / sqrt(5)` up, and 14 at the first prime above 2^30.
    pub fn window(p: u32, bound: u64) -> u32 {
        let square = u128::from(p - 1).pow(2);
        let room = u128::from(bound) - u128::from(p - 1) - 1;
        let k = room / square.max(1);
        assert!(u128::from(p - 1) + k * square < u128::from(bound));
        k.min(u128::from(u32::MAX)) as u32
    }
}

/// The shipped loop, through the engine's own `apply`.
#[inline(always)]
pub fn shipped(cells: &mut [u64], pivot: &SparsePivot31, negated: u32, f: &Field31) {
    pivot.apply(cells, negated, f.bound);
}

/// The control: the shipped loop's source rebuilt in this template, bounds check and all.
#[inline(always)]
pub fn control(cells: &mut [u64], pivot: &SparsePivot31, negated: u32, f: &Field31) {
    let bound = f.bound;
    for (&c, &value) in pivot.columns().iter().zip(pivot.values()) {
        let cell = &mut cells[c as usize];
        let sum = *cell + u64::from(value) * u64::from(negated);
        *cell = sum.min(sum.wrapping_sub(bound));
    }
}

/// Takes `step` at each `(column, value)` of `pivot` with the column bound proven once: the
/// columns ascend strictly (`SparsePivot31::new` asserts it), so the last is the largest, and one
/// comparison against `cells.len()` covers every entry. Four entries per turn, then the rest.
#[inline(always)]
fn each(cells: &mut [u64], pivot: &SparsePivot31, mut step: impl FnMut(&mut u64, u32)) {
    let (columns, values) = (pivot.columns(), pivot.values());
    let Some(&last) = columns.last() else {
        return;
    };
    assert!((last as usize) < cells.len(), "a column past the row");
    let base = cells.as_mut_ptr();
    // SAFETY: every column is at most `last`, which is below `cells.len()`.
    let mut at = |c: u32, v: u32| step(unsafe { &mut *base.add(c as usize) }, v);
    let (cc, ct) = columns.as_chunks::<4>();
    let (vc, vt) = values[..columns.len()].as_chunks::<4>();
    for (k, w) in cc.iter().zip(vc) {
        at(k[0], w[0]);
        at(k[1], w[1]);
        at(k[2], w[2]);
        at(k[3], w[3]);
    }
    for (&c, &v) in ct.iter().zip(vt) {
        at(c, v);
    }
}

/// Variant 1: the shipped arithmetic, `bound` and the multiplier in registers, the column bound
/// proven once per pivot, unrolled by four. The add is written wrapping, the instruction a
/// release build emits for `+` anyway, so that [`windowed`]'s timing replay, which does not clear
/// cells between rows, cannot abort a debug build; on cells below `bound` it never wraps.
#[inline(always)]
pub fn tight(cells: &mut [u64], pivot: &SparsePivot31, negated: u32, f: &Field31) {
    let (negated, bound) = (u64::from(negated), f.bound);
    each(cells, pivot, |cell, v| {
        let sum = cell.wrapping_add(u64::from(v) * negated);
        *cell = sum.min(sum.wrapping_sub(bound));
    });
}

/// Variant 2's uncorrected half: `tight` with no correction, for the first [`Field31::window`]
/// applications of a row. The add wraps rather than panics so a timing replay, which does not
/// clear cells between rows, cannot abort; inside the window it never wraps.
#[inline(always)]
pub fn uncorrected(cells: &mut [u64], pivot: &SparsePivot31, negated: u32) {
    let negated = u64::from(negated);
    each(cells, pivot, |cell, v| {
        *cell = cell.wrapping_add(u64::from(v) * negated);
    });
}

/// Variant 2: [`uncorrected`] for an application whose `ordinal` (the row's applications before
/// it) is inside the window, else [`tight`]. Bit for bit the shipped loop on a row whose cells
/// started below `p`.
#[inline(always)]
pub fn windowed(cells: &mut [u64], pivot: &SparsePivot31, negated: u32, ordinal: u32, f: &Field31) {
    if ordinal < f.window {
        uncorrected(cells, pivot, negated);
    } else {
        tight(cells, pivot, negated, f);
    }
}

/// `t mod 2^31 + floor(t / 2^31)`, congruent to `t` modulo 2^31 - 1 because 2^31 is 1 there.
///
/// For `t = value * negated <= (p - 1)^2 = 2^62 - 2^33 + 4`, the low half is at most 2^31 - 1 and
/// the high half at most `floor((2^62 - 2^33 + 4) / 2^31) = 2^31 - 4`, so the fold is at most
/// [`FOLD_MAX`] `= 2^32 - 5`.
#[inline(always)]
pub fn fold_product(t: u64) -> u64 {
    (t & u64::from(M31)) + (t >> 31)
}

/// Variant 3, at 2^31 - 1 only: `cell += fold(value * negated)`, never corrected.
///
/// The bound: a row's cells start below `p` and take at most one product per application, and a
/// row takes fewer applications than it has columns, which is below 2^32 (`reduce_rows` asserts
/// a `u32` column index). So a cell is at most `(p - 1) + (2^32 - 2) FOLD_MAX < 2^64`, which
/// [`fold_cannot_overflow`] checks exactly. A read reduces any `u64` (Barrett, `reduce_wide`).
/// In the engine the dense arm writes the same cells, so it would have to fold too: a folded cell
/// can exceed `bound`, and the shipped dense step needs `cell < bound`.
#[inline(always)]
pub fn fold(cells: &mut [u64], pivot: &SparsePivot31, negated: u32) {
    let negated = u64::from(negated);
    each(cells, pivot, |cell, v| {
        *cell = cell.wrapping_add(fold_product(u64::from(v) * negated));
    });
}

/// Whether `products` folded products on a cell that started below 2^31 - 1 always fit a `u64`.
pub const fn fold_cannot_overflow(products: u64) -> bool {
    (M31 - 1) as u128 + products as u128 * FOLD_MAX as u128 <= u64::MAX as u128
}

// The fold's proof, at compile time: a row's at most 2^32 - 2 products per cell fit.
const _: () = assert!(fold_cannot_overflow((1 << 32) - 2));

/// Variant 5, `grobx`: grobx 0.202.1's one-row step at primes from 2^16, as #1567 records it
/// (`m38-31bit-counts.md` §8.2 and §8.6; GPL, so described and reimplemented, not copied). Its
/// accumulator holds `i64` cells in `[0, p^2)`. It subtracts `c * value`, `c = p - negated` the
/// canonical multiplier, and adds `p^2` back by the sign mask when the difference is negative,
/// branchless. Four entries per turn, no bounds check, and at one thread no prefetch. The cell is
/// the `i64`'s bits. The bound: `p^2 < 2^62`, and a cell in `[0, p^2)` less a product at most
/// `(p - 1)^2` lies in `(-p^2, p^2)`, so nothing overflows and one add restores `[0, p^2)`.
#[inline(always)]
pub fn grobx(cells: &mut [u64], pivot: &SparsePivot31, negated: u32, f: &Field31) {
    let (c, p2) = (i64::from(f.p - negated), f.p2);
    each(cells, pivot, |cell, v| {
        let e = *cell as i64 - c * i64::from(v);
        *cell = (e + (p2 & (e >> 63))) as u64;
    });
}

/// Variant 6, `grobx-band`: grobx's band step (§8.5 of the same note), a **different traversal
/// order**, not a replacement for `apply`. Four target rows share one read of the pivot: the
/// cells are `[i64; 4]` per column, the four rows' cells adjacent, and each pivot entry takes
/// four products, one per row, each the [`grobx`] step with that row's multiplier. grobx runs
/// it in SSE2, two rows to a register; here it is written as four lanes and left to the
/// compiler. Its cost is read per product; whether Zeebra's cascade, which reduces targets one
/// at a time in signature order, could find four rows to share an application is not something
/// a standalone read can say.
#[inline(always)]
pub fn grobx_band(band: &mut [[i64; 4]], pivot: &SparsePivot31, negated: [u32; 4], f: &Field31) {
    let (columns, values) = (pivot.columns(), pivot.values());
    let Some(&last) = columns.last() else {
        return;
    };
    assert!((last as usize) < band.len(), "a column past the band");
    let c = negated.map(|n| i64::from(f.p - n));
    let p2 = f.p2;
    let base = band.as_mut_ptr();
    for (&col, &v) in columns.iter().zip(&values[..columns.len()]) {
        // SAFETY: every column is at most `last`, below `band.len()`.
        let cells = unsafe { &mut *base.add(col as usize) };
        let v = i64::from(v);
        for k in 0..4 {
            let e = cells[k] - c[k] * v;
            cells[k] = e + (p2 & (e >> 63));
        }
    }
}

/// Proof that the CPU runs AVX2, so [`gather`] may be called.
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Avx2(());

#[cfg(target_arch = "x86_64")]
impl Avx2 {
    /// `Some` where the CPU runs AVX2.
    pub fn detect() -> Option<Self> {
        is_x86_feature_detected!("avx2").then_some(Self(()))
    }
}

/// Variant 4: four cells gathered at once (`vpgatherdq`), the shipped step on all four in one
/// `ymm` (`vpmuludq`, `vpaddq`, `vpsubq`, an unsigned compare by sign flip, `vpblendvb`), and four
/// scalar stores, since AVX2 has no scatter. A pivot's columns are distinct, so the stores never
/// collide. Bit for bit the shipped loop: each lane is the scalar step exactly.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub fn gather(cells: &mut [u64], pivot: &SparsePivot31, negated: u32, f: &Field31, _: Avx2) {
    let (columns, values) = (pivot.columns(), pivot.values());
    let Some(&last) = columns.last() else {
        return;
    };
    assert!((last as usize) < cells.len(), "a column past the row");
    // vpgatherdq takes signed 32-bit indices.
    assert!(last <= i32::MAX as u32, "a column past i32::MAX");
    // SAFETY: AVX2 is present (the `Avx2` token), and every column is below `cells.len()`.
    unsafe { gather_avx2(cells, columns, &values[..columns.len()], negated, f.bound) }
}

/// # Safety
/// AVX2 is present, `columns` are distinct, each below `cells.len()` and `i32::MAX`, and
/// `values` is as long as `columns`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn gather_avx2(
    cells: &mut [u64],
    columns: &[u32],
    values: &[u32],
    negated: u32,
    bound: u64,
) {
    use std::arch::x86_64::*;
    let base = cells.as_mut_ptr();
    let multiplier = _mm256_set1_epi64x(i64::from(negated));
    let bounds = _mm256_set1_epi64x(bound as i64);
    let sign = _mm256_set1_epi64x(i64::MIN);
    let flipped_bound = _mm256_xor_si256(bounds, sign);
    let (cc, ct) = columns.as_chunks::<4>();
    let (vc, vt) = values.as_chunks::<4>();
    for (k, w) in cc.iter().zip(vc) {
        let index = _mm_loadu_si128(k.as_ptr().cast());
        let old = _mm256_i32gather_epi64::<8>(base.cast::<i64>().cast_const(), index);
        let wide = _mm256_cvtepu32_epi64(_mm_loadu_si128(w.as_ptr().cast()));
        let sum = _mm256_add_epi64(old, _mm256_mul_epu32(wide, multiplier));
        // sum < bound, unsigned, as a signed compare with both sign bits flipped.
        let below = _mm256_cmpgt_epi64(flipped_bound, _mm256_xor_si256(sum, sign));
        let out = _mm256_blendv_epi8(_mm256_sub_epi64(sum, bounds), sum, below);
        let mut lanes = [0u64; 4];
        _mm256_storeu_si256(lanes.as_mut_ptr().cast(), out);
        *base.add(k[0] as usize) = lanes[0];
        *base.add(k[1] as usize) = lanes[1];
        *base.add(k[2] as usize) = lanes[2];
        *base.add(k[3] as usize) = lanes[3];
    }
    let negated = u64::from(negated);
    for (&c, &v) in ct.iter().zip(vt) {
        let cell = &mut *base.add(c as usize);
        let sum = *cell + u64::from(v) * negated;
        *cell = sum.min(sum.wrapping_sub(bound));
    }
}
