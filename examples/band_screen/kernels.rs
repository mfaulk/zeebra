//! The four-lane step of #1607's screen, and the one-row steps it is read against.
//!
//! A band holds four target rows as one 32-byte cell per column, lane `k` of a cell being row
//! `k`'s cell there. One read of a pivot takes the step on all four lanes with one multiplier a
//! lane, zero for a lane that does not apply the pivot: `cell += value * 0` leaves it as it was.
//!
//! | Kernel | Cell holds | Against the shipped loop, lane by lane |
//! |---|---|---|
//! | `shipped` | below `bound` | is it: `SparsePivot31::apply` |
//! | `control` | below `bound` | bit for bit, the same source rebuilt here |
//! | `band` | below `bound` | bit for bit |
//! | `band-sign` | below 2^63 | residue for residue |
//! | `band-hybrid` | below `bound` | bit for bit; a read of one lane takes the one-row step |
//! | `band-checked` | below `bound` | bit for bit; every column bounds-checked, as `apply` does |
//! | `band-portable` | below `bound` | bit for bit; no intrinsics |
//!
//! `band-sign`'s bound: a cell below 2^63 plus a product at most `(p - 1)^2 < 2^62` is below
//! 2^64 and has its top bit set exactly when it is 2^63 or more. Then `M`, the largest multiple
//! of `p` at most 2^63, is subtracted: `M >= 2^63 - p >= (p - 1)^2`, so the difference is below
//! 2^63 again and not negative.

use zeebra::linalg::lane::{Lane, SparsePivot31};

/// A band's cell: four rows' cells at one column, on a 32-byte boundary so that one 256-bit
/// move never crosses a cache line (`docs/research/m39-band-census.md` §6).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C, align(32))]
pub struct Cell(pub [u64; 4]);

/// One 31-bit prime's constants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Field31 {
    pub p: u32,
    /// The shipped lane's cell bound, `Lane::cell_bound`.
    pub bound: u64,
    /// `band-sign`'s correction: the largest multiple of `p` at most 2^63.
    pub sign_multiple: u64,
}

impl Field31 {
    /// The constants for the prime `p`, `2 <= p <= 2^31 - 1`.
    ///
    /// # Panics
    /// Outside that range, or if a bound the kernels rely on does not hold.
    pub fn new(p: u32) -> Self {
        let lane = Lane::<()>::new_31(p, |_| 0, |_| (), |_| 0).expect("a 31-bit prime");
        let bound = lane.cell_bound();
        let (p64, square) = (u128::from(p), u128::from(p - 1).pow(2));
        assert_eq!(u128::from(bound) % p64, 0);
        assert!(u128::from(bound) >= square);
        assert!(u128::from(bound) + square <= u128::from(u64::MAX));
        let sign_multiple = (1u64 << 63) / u64::from(p) * u64::from(p);
        assert!(u128::from(sign_multiple) >= square);
        Self {
            p,
            bound,
            sign_multiple,
        }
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

/// Proof that the CPU runs AVX2.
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

/// The pivot's columns and values once its last column, the largest, is known to be in `cells`.
#[inline(always)]
fn checked<'a>(cells: &[Cell], pivot: &'a SparsePivot31) -> Option<(&'a [u32], &'a [u32])> {
    let (columns, values) = (pivot.columns(), pivot.values());
    let &last = columns.last()?;
    assert!((last as usize) < cells.len(), "a column past the band");
    assert_eq!(columns.len(), values.len(), "a value per column");
    Some((columns, values))
}

/// `band`: the shipped step on four lanes in one 256-bit register.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub fn band(cells: &mut [Cell], pivot: &SparsePivot31, negated: [u32; 4], f: &Field31, _: Avx2) {
    if let Some((columns, values)) = checked(cells, pivot) {
        // SAFETY: AVX2 is present (the token); the columns ascend strictly, so each is at most
        // the last, which is below `cells.len()`; and there is a value per column.
        unsafe { band_avx2(cells, columns, values, negated, f.bound) }
    }
}

/// # Safety
/// AVX2 is present, every column is below `cells.len()`, and `values` is as long as `columns`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn band_avx2(
    cells: &mut [Cell],
    columns: &[u32],
    values: &[u32],
    negated: [u32; 4],
    bound: u64,
) {
    use std::arch::x86_64::*;
    let base = cells.as_mut_ptr().cast::<__m256i>();
    let multipliers = _mm256_setr_epi64x(
        i64::from(negated[0]),
        i64::from(negated[1]),
        i64::from(negated[2]),
        i64::from(negated[3]),
    );
    let bounds = _mm256_set1_epi64x(bound as i64);
    let sign = _mm256_set1_epi64x(i64::MIN);
    // sum >= bound, unsigned, is sum > bound - 1 as a signed compare with the sign bits flipped.
    let limit = _mm256_xor_si256(_mm256_set1_epi64x(bound.wrapping_sub(1) as i64), sign);
    for k in 0..columns.len() {
        let at = base.add(*columns.get_unchecked(k) as usize);
        // The low half of each lane is the value: vpmuludq reads no more.
        let value = _mm256_set1_epi32(*values.get_unchecked(k) as i32);
        let sum = _mm256_add_epi64(_mm256_load_si256(at), _mm256_mul_epu32(value, multipliers));
        let over = _mm256_cmpgt_epi64(_mm256_xor_si256(sum, sign), limit);
        let out = _mm256_blendv_epi8(sum, _mm256_sub_epi64(sum, bounds), over);
        _mm256_store_si256(at, out);
    }
}

/// `band-sign`: four lanes kept below 2^63, corrected by the top bit.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub fn band_sign(
    cells: &mut [Cell],
    pivot: &SparsePivot31,
    negated: [u32; 4],
    f: &Field31,
    _: Avx2,
) {
    if let Some((columns, values)) = checked(cells, pivot) {
        // SAFETY: as for `band`.
        unsafe { band_sign_avx2(cells, columns, values, negated, f.sign_multiple) }
    }
}

/// # Safety
/// As for [`band_avx2`].
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn band_sign_avx2(
    cells: &mut [Cell],
    columns: &[u32],
    values: &[u32],
    negated: [u32; 4],
    multiple: u64,
) {
    use std::arch::x86_64::*;
    let base = cells.as_mut_ptr().cast::<__m256i>();
    let multipliers = _mm256_setr_epi64x(
        i64::from(negated[0]),
        i64::from(negated[1]),
        i64::from(negated[2]),
        i64::from(negated[3]),
    );
    let multiples = _mm256_set1_epi64x(multiple as i64);
    let zero = _mm256_setzero_si256();
    for k in 0..columns.len() {
        let at = base.add(*columns.get_unchecked(k) as usize);
        let value = _mm256_set1_epi32(*values.get_unchecked(k) as i32);
        let sum = _mm256_add_epi64(_mm256_load_si256(at), _mm256_mul_epu32(value, multipliers));
        let over = _mm256_cmpgt_epi64(zero, sum);
        let out = _mm256_sub_epi64(sum, _mm256_and_si256(over, multiples));
        _mm256_store_si256(at, out);
    }
}

/// `band-checked`: [`band`] with each column checked against the cells, the form a library
/// kernel takes when it cannot assume a pivot's columns ascend.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub fn band_checked(
    cells: &mut [Cell],
    pivot: &SparsePivot31,
    negated: [u32; 4],
    f: &Field31,
    _: Avx2,
) {
    // SAFETY: AVX2 is present (the token).
    unsafe { band_checked_avx2(cells, pivot.columns(), pivot.values(), negated, f.bound) }
}

/// # Safety
/// AVX2 is present.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn band_checked_avx2(
    cells: &mut [Cell],
    columns: &[u32],
    values: &[u32],
    negated: [u32; 4],
    bound: u64,
) {
    use std::arch::x86_64::*;
    let multipliers = _mm256_setr_epi64x(
        i64::from(negated[0]),
        i64::from(negated[1]),
        i64::from(negated[2]),
        i64::from(negated[3]),
    );
    let bounds = _mm256_set1_epi64x(bound as i64);
    let sign = _mm256_set1_epi64x(i64::MIN);
    let limit = _mm256_xor_si256(_mm256_set1_epi64x(bound.wrapping_sub(1) as i64), sign);
    for (&c, &v) in columns.iter().zip(values) {
        let at = std::ptr::from_mut(&mut cells[c as usize]).cast::<__m256i>();
        let value = _mm256_set1_epi32(v as i32);
        let sum = _mm256_add_epi64(_mm256_load_si256(at), _mm256_mul_epu32(value, multipliers));
        let over = _mm256_cmpgt_epi64(_mm256_xor_si256(sum, sign), limit);
        let out = _mm256_blendv_epi8(sum, _mm256_sub_epi64(sum, bounds), over);
        _mm256_store_si256(at, out);
    }
}

/// `band-hybrid`: [`band`], but a read only one lane applies takes the one-row step on that
/// lane's cells, which is the shipped arithmetic at a stride of four.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub fn band_hybrid(
    cells: &mut [Cell],
    pivot: &SparsePivot31,
    lanes: u8,
    negated: [u32; 4],
    f: &Field31,
    token: Avx2,
) {
    if lanes.count_ones() != 1 {
        return band(cells, pivot, negated, f, token);
    }
    let lane = lanes.trailing_zeros() as usize;
    let Some((columns, values)) = checked(cells, pivot) else {
        return;
    };
    let (bound, negated) = (f.bound, u64::from(negated[lane]));
    for (&c, &value) in columns.iter().zip(values) {
        // SAFETY: `checked` proved every column inside `cells`.
        let cell = unsafe { &mut cells.get_unchecked_mut(c as usize).0[lane] };
        let sum = *cell + u64::from(value) * negated;
        *cell = sum.min(sum.wrapping_sub(bound));
    }
}

/// `band-portable`: the four lanes written without intrinsics, as a target without AVX2 runs
/// them. Compiled at this build's own target CPU, so its time says nothing of such a target.
#[inline(always)]
pub fn band_portable(cells: &mut [Cell], pivot: &SparsePivot31, negated: [u32; 4], f: &Field31) {
    let Some((columns, values)) = checked(cells, pivot) else {
        return;
    };
    let (bound, negated) = (f.bound, negated.map(u64::from));
    for (&c, &value) in columns.iter().zip(values) {
        // SAFETY: `checked` proved every column inside `cells`.
        let cell = unsafe { cells.get_unchecked_mut(c as usize) };
        let value = u64::from(value);
        for (lane, &n) in cell.0.iter_mut().zip(&negated) {
            let sum = *lane + value * n;
            *lane = sum.min(sum.wrapping_sub(bound));
        }
    }
}
