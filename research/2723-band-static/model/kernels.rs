#![allow(clippy::all)]
use core::arch::x86_64::*;

/// #2724 model A: eight rows of u32 cells in [0, p), k = 2 pivots fused a column, products summed
/// in u64 lanes, one Montgomery reduction (R = 2^32) per column; multipliers pre-scaled by R.
#[target_feature(enable = "avx2")]
#[no_mangle]
pub unsafe fn fused2_mont(cells: *mut u32, a: *const u32, b: *const u32, len: usize,
    na: &[__m256i; 2], nb: &[__m256i; 2], p: __m256i, pinv: __m256i) {
    for c in 0..len {
        let at = cells.add(8 * c);
        let lo = _mm256_cvtepu32_epi64(_mm_load_si128(at.cast()));
        let hi = _mm256_cvtepu32_epi64(_mm_load_si128(at.add(4).cast()));
        let va = _mm256_set1_epi32(*a.add(c) as i32);
        let vb = _mm256_set1_epi32(*b.add(c) as i32);
        let mut s = [lo, hi];
        for h in 0..2 {
            s[h] = _mm256_add_epi64(s[h], _mm256_mul_epu32(va, na[h]));
            s[h] = _mm256_add_epi64(s[h], _mm256_mul_epu32(vb, nb[h]));
            // REDC: m = (s mod 2^32) * (-p^-1) mod 2^32; t = (s + m p) >> 32 in [0, 2p)
            let m = _mm256_mul_epu32(s[h], pinv);
            let t = _mm256_srli_epi64::<32>(_mm256_add_epi64(s[h], _mm256_mul_epu32(m, p)));
            s[h] = t;
        }
        // narrow the two halves' low dwords into one vector, then [0, 2p) -> [0, p)
        let packed = _mm256_permute4x64_epi64::<0b11_01_10_00>(_mm256_castps_si256(
            _mm256_shuffle_ps::<0b10_00_10_00>(_mm256_castsi256_ps(s[0]), _mm256_castsi256_ps(s[1]))));
        let r = _mm256_min_epu32(packed, _mm256_sub_epi32(packed, p));
        _mm256_store_si256(at.cast(), r);
    }
}

/// #2724 model B: as A with k = 4 pivots a column and Mersenne folding (2^31 - 1 only), the
/// cheapest reduction any 31-bit prime admits: a lower bound for the delayed-reduction form.
#[target_feature(enable = "avx2")]
#[no_mangle]
pub unsafe fn fused4_m31(cells: *mut u32, v: [*const u32; 4], len: usize,
    n: &[[__m256i; 2]; 4], p: __m256i) {
    for c in 0..len {
        let at = cells.add(8 * c);
        let mut s = [_mm256_cvtepu32_epi64(_mm_load_si128(at.cast())),
                     _mm256_cvtepu32_epi64(_mm_load_si128(at.add(4).cast()))];
        for j in 0..4 {
            let x = _mm256_set1_epi32(*v[j].add(c) as i32);
            for h in 0..2 { s[h] = _mm256_add_epi64(s[h], _mm256_mul_epu32(x, n[j][h])); }
        }
        for h in 0..2 {
            // two folds by 2^31: s < 2^64 -> < 2^34 -> < 2^31 + 8
            let f = _mm256_add_epi64(_mm256_and_si256(s[h], p), _mm256_srli_epi64::<31>(s[h]));
            s[h] = _mm256_add_epi64(_mm256_and_si256(f, p), _mm256_srli_epi64::<31>(f));
        }
        let packed = _mm256_permute4x64_epi64::<0b11_01_10_00>(_mm256_castps_si256(
            _mm256_shuffle_ps::<0b10_00_10_00>(_mm256_castsi256_ps(s[0]), _mm256_castsi256_ps(s[1]))));
        let r = _mm256_min_epu32(packed, _mm256_sub_epi32(packed, p));
        _mm256_store_si256(at.cast(), r);
    }
}

/// Model C: Z0's u64 four-row cell with k = 2 pivots fused a column, one compare a column
/// (2 (p-1)^2 headroom: the most a u64 cell admits at a 31-bit prime with one subtract).
#[target_feature(enable = "avx2")]
#[no_mangle]
pub unsafe fn fused2_u64(cells: *mut u64, a: *const u32, b: *const u32, len: usize,
    na: __m256i, nb: __m256i, bound: __m256i, sign: __m256i, top: __m256i) {
    for c in 0..len {
        let at = cells.add(4 * c).cast::<__m256i>();
        let s = _mm256_add_epi64(_mm256_load_si256(at),
            _mm256_add_epi64(_mm256_mul_epu32(_mm256_set1_epi32(*a.add(c) as i32), na),
                             _mm256_mul_epu32(_mm256_set1_epi32(*b.add(c) as i32), nb)));
        let over = _mm256_cmpgt_epi64(_mm256_xor_si256(s, sign), top);
        _mm256_store_si256(at, _mm256_blendv_epi8(s, _mm256_sub_epi64(s, bound), over));
    }
}
