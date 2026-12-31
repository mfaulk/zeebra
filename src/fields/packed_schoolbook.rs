//! `out += a * b` over the stored words of a 31-bit prime field, each output coefficient summed in
//! registers and stored once (#2648).
//!
//! The row-by-row schoolbook kernel reads back, in each row, what the previous row stored, and in
//! a subproduct tree that costs 1.3-1.6x at some sizes (`docs/research/2614-schoolbook-layout.md`).
//! Here a block of 16 consecutive outputs is held in registers while every row that reaches it is
//! added in, and then written once. It runs 2-5x faster than the generic kernel on the longer
//! products of a Montgomery field and up to 2x on Mersenne-31's, which [`packs`] picks. The
//! short products, which a subproduct tree makes by the dozen and where that hole lives, stay on
//! the generic kernel: every output-stationary form measured there is slower in isolation
//! (`docs/research/2648-schoolbook-simd.md`).
//!
//! The products are not reduced one by one. A word is below `p < 2^31`, so a product is below
//! `2^62`, and the sums are kept in 64-bit lanes. Every [`FOLD`] rows a lane is folded,
//! `t = h 2^32 + l` becoming `h c + l` with `c = 2^32 mod p`, which keeps it congruent to the sum
//! and below `p 2^32`. Each output is reduced once at the end: by a Montgomery reduction for a
//! Montgomery-form field, whose stored words multiply to `R^2` times the product and so reduce
//! to its stored word, and by folding for Mersenne-31, whose words are residues.
//!
//! NEON on aarch64 and AVX2 on x86_64; elsewhere [`accumulate`] declines and the caller keeps the
//! generic kernel.

/// How a 64-bit sum of products becomes a stored word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Reduction {
    /// Montgomery form with `R = 2^32`; `n_prime` is `-p^{-1} mod 2^32`.
    Montgomery { n_prime: u32 },
    /// `p = 2^31 - 1`, words are canonical residues.
    Mersenne31,
}

/// Outputs a block holds in registers.
const BLOCK: usize = 16;

/// Whether the kernel serves modulus `p`: below `2^31`, so that a folded lane plus a product
/// stays below `2^64`.
pub(crate) const fn serves(p: u32) -> bool {
    p > 2 && p < 1 << 31
}

/// Rows a lane takes between folds. A folded lane is at most `(2^32 - 1)(c + 1)`, and four
/// products of `p - 1` with itself still fit beside it in 64 bits for every `p < 2^31`: below
/// `2^30` both terms are under `2^62`, and above it `c` is `2^32 - 2p` or `2^32 - 3p`, which
/// leaves `2^64 - 2p(2^32 - 2p)` or less. The tests check the tightest moduli.
const FOLD: usize = 4;

/// Whether an `outer x inner` product, `outer <= inner`, takes the kernel rather than the
/// caller's generic row kernel. Measured on aarch64 (`docs/research/2648-schoolbook-simd.md`); x86
/// takes the same shapes until the bench host measures them.
///
/// The generic kernel keeps the short products, where the kernel's reduction of each output is
/// not amortized over enough rows and its 16-output blocks overhang the product. Mersenne-31's own
/// row loop is about twice as fast as a Montgomery field's, so it hands over later.
pub(crate) const fn packs(outer: usize, inner: usize, reduction: Reduction) -> bool {
    if inner < BLOCK {
        return false;
    }
    match reduction {
        Reduction::Montgomery { .. } => outer >= 6 || outer * inner >= 128,
        Reduction::Mersenne31 => {
            outer >= 24 && inner >= 32
                || outer >= 12 && inner >= 48
                || outer >= 8 && inner >= 128
                || outer >= 4 && inner >= 256
        }
    }
}

/// `out += a * b` on stored words, when this target has the kernel and the shape is one it
/// takes; returns whether it ran. `out` is `a.len() + b.len() - 1` words, every word below `p`.
///
/// Inlined, so that a short product, which every caller declines on, pays a comparison and not a
/// call.
#[inline(always)]
pub(crate) fn accumulate(
    a: &[u32],
    b: &[u32],
    out: &mut [u32],
    p: u32,
    reduction: Reduction,
) -> bool {
    let (outer, inner) = if a.len() <= b.len() { (a, b) } else { (b, a) };
    !outer.is_empty()
        && packs(outer.len(), inner.len(), reduction)
        && kernel(outer, inner, out, p, reduction)
}

/// [`accumulate`] at every shape with `outer` non-empty and no longer than `inner`, and `inner` at
/// least [`BLOCK`] long; returns whether this target has the kernel.
#[inline(never)]
fn kernel(outer: &[u32], inner: &[u32], out: &mut [u32], p: u32, reduction: Reduction) -> bool {
    assert!(serves(p) && !outer.is_empty() && outer.len() <= inner.len() && inner.len() >= BLOCK);
    assert_eq!(out.len(), outer.len() + inner.len() - 1);
    let montgomery = matches!(reduction, Reduction::Montgomery { .. });
    let k = Kernel::new(p, reduction);
    macro_rules! run {
        ($isa:ident) => {
            // SAFETY: the instruction set is present, `serves(p)` holds, `outer` is non-empty and
            // no longer than `inner`, `out` has the product's length, and every word is below `p`
            // by the field's invariant.
            unsafe {
                if montgomery {
                    $isa::accumulate::<true>(outer, inner, out, &k)
                } else {
                    $isa::accumulate::<false>(outer, inner, out, &k)
                }
            }
        };
    }
    #[cfg(target_arch = "aarch64")]
    if std::arch::is_aarch64_feature_detected!("neon") {
        run!(neon);
        return true;
    }
    #[cfg(target_arch = "x86_64")]
    if is_x86_feature_detected!("avx2") {
        run!(avx2);
        return true;
    }
    let _ = (out, k);
    false
}

/// The modulus and its two constants.
#[derive(Clone, Copy)]
struct Kernel {
    p: u32,
    /// `-p^{-1} mod 2^32`, under Montgomery.
    n_prime: u32,
    /// `2^32 mod p`.
    c: u32,
}

impl Kernel {
    fn new(p: u32, reduction: Reduction) -> Self {
        let n_prime = match reduction {
            Reduction::Montgomery { n_prime } => n_prime,
            Reduction::Mersenne31 => 0,
        };
        let c = ((1u64 << 32) % u64::from(p)) as u32;
        Kernel { p, n_prime, c }
    }
}

/// Where row `i` of a block reads the inner operand: [`BLOCK`] words from inner index
/// `s = k0 - i`, which may start before 0 or run past the end, so the edges read from
/// zero-padded copies. The inner operand is at least `BLOCK` long.
struct Windows<'a> {
    inner: &'a [u32],
    /// `BLOCK` zeros, then the first `BLOCK` inner words.
    head: [u32; 2 * BLOCK],
    /// The last `BLOCK` inner words, then `BLOCK` zeros.
    tail: [u32; 2 * BLOCK],
}

impl<'a> Windows<'a> {
    #[inline(always)]
    fn new(inner: &'a [u32]) -> Self {
        let n = inner.len();
        debug_assert!(n >= BLOCK);
        let mut head = [0u32; 2 * BLOCK];
        let mut tail = [0u32; 2 * BLOCK];
        head[BLOCK..].copy_from_slice(&inner[..BLOCK]);
        tail[..BLOCK].copy_from_slice(&inner[n - BLOCK..]);
        Windows { inner, head, tail }
    }

    /// A pointer to `BLOCK` readable words whose word `t` is inner word `s + t`, or zero outside
    /// the operand. `s` lies in `[1 - BLOCK, n - 1]`.
    #[inline(always)]
    fn at(&self, s: isize) -> *const u32 {
        let n = self.inner.len() as isize;
        let block = BLOCK as isize;
        debug_assert!(s > -block && s < n);
        // `wrapping_offset` keeps the arithmetic defined; each pointer returned is inside its
        // array with `BLOCK` words after it.
        if s < 0 {
            self.head.as_ptr().wrapping_offset(block + s)
        } else if s > n - block {
            self.tail.as_ptr().wrapping_offset(s - (n - block))
        } else {
            self.inner.as_ptr().wrapping_offset(s)
        }
    }
}

/// The rows of `outer` that reach the block from `k0`: those `i` with `k0 - i` in
/// `[1 - BLOCK, n - 1]`.
#[inline(always)]
fn rows(k0: usize, outer: usize, inner: usize) -> (usize, usize) {
    let first = k0.saturating_sub(inner - 1);
    let last = (outer - 1).min(k0 + BLOCK - 1);
    (first, last)
}

/// The blocks of `out`, at least [`BLOCK`] words, each handed to `block` as its first output, a
/// pointer to its `BLOCK` words, and how many of its leading words to leave as they are. When
/// `BLOCK` does not divide the length, the last block is the last `BLOCK` words and leaves those
/// an earlier block wrote, so nothing is copied.
#[inline(always)]
fn for_each_block(out: &mut [u32], mut block: impl FnMut(usize, *mut u32, usize)) {
    let length = out.len();
    debug_assert!(length >= BLOCK);
    let (full, rest) = out.as_chunks_mut::<BLOCK>();
    let rest = rest.len();
    for (index, chunk) in full.iter_mut().enumerate() {
        block(index * BLOCK, chunk.as_mut_ptr(), 0);
    }
    if rest > 0 {
        block(
            length - BLOCK,
            out[length - BLOCK..].as_mut_ptr(),
            BLOCK - rest,
        );
    }
}

/// `0, 1, .., BLOCK - 1`, from which the last block's finish masks the words it leaves.
static LANE_INDEX: [u32; BLOCK] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];

#[cfg(target_arch = "aarch64")]
mod neon {
    use super::{for_each_block, rows, Kernel, Windows, BLOCK, FOLD, LANE_INDEX};
    use core::arch::aarch64::*;

    /// A block's sums, two 64-bit lanes to a register.
    type Accumulators = [uint64x2_t; BLOCK / 2];

    /// # Safety
    /// NEON is present, `serves(k.p)`, `B` is 8 or 16, `outer` is non-empty and no longer than
    /// `inner`, `out` is `outer.len() + inner.len() - 1` words, and every word is below `k.p`.
    #[target_feature(enable = "neon")]
    pub(super) unsafe fn accumulate<const MONTGOMERY: bool>(
        outer: &[u32],
        inner: &[u32],
        out: &mut [u32],
        k: &Kernel,
    ) {
        let windows = Windows::new(inner);
        let c = vdup_n_u32(k.c);
        let low = vdupq_n_u64(u64::from(u32::MAX));
        for_each_block(out, |k0, at, skip| {
            let (first, last) = rows(k0, outer.len(), inner.len());
            let mut acc: Accumulators = [vdupq_n_u64(0); BLOCK / 2];
            let mut i = first;
            while i <= last {
                let end = (i + FOLD).min(last + 1);
                while i < end {
                    // SAFETY: the window is `BLOCK` readable words.
                    unsafe { row(&mut acc, outer[i], windows.at(k0 as isize - i as isize)) };
                    i += 1;
                }
                // Below `(2^32 - 1)(c + 1) <= p 2^32` after.
                for lane in &mut acc {
                    *lane = vmlal_u32(vandq_u64(*lane, low), vshrn_n_u64::<32>(*lane), c);
                }
            }
            // SAFETY: `at` is `BLOCK` writable words below `p`.
            unsafe {
                if skip == 0 {
                    finish::<MONTGOMERY, false>(&acc, at, 0, k)
                } else {
                    finish::<MONTGOMERY, true>(&acc, at, skip, k)
                }
            };
        });
    }

    /// One row into the block: `acc[t] += x * window[t]` in 64-bit lanes.
    #[inline]
    #[target_feature(enable = "neon")]
    unsafe fn row(acc: &mut Accumulators, x: u32, window: *const u32) {
        let narrow = vdup_n_u32(x);
        let wide = vdupq_n_u32(x);
        for v in 0..BLOCK / 4 {
            let y = vld1q_u32(window.add(4 * v));
            acc[2 * v] = vmlal_u32(acc[2 * v], vget_low_u32(y), narrow);
            acc[2 * v + 1] = vmlal_high_u32(acc[2 * v + 1], y, wide);
        }
    }

    /// Reduce the block's sums, each below `p 2^32`, to words and add them into the `BLOCK` words at
    /// `at`, but for the first `skip`.
    #[inline]
    #[target_feature(enable = "neon")]
    unsafe fn finish<const MONTGOMERY: bool, const MASKED: bool>(
        acc: &Accumulators,
        at: *mut u32,
        skip: usize,
        k: &Kernel,
    ) {
        let skip = vdupq_n_u32(skip as u32);
        let modulus = vdupq_n_u32(k.p);
        let p2 = vdup_n_u32(k.p);
        let n2 = vdup_n_u32(k.n_prime);
        let p64 = vdupq_n_u64(u64::from(k.p));
        for v in 0..BLOCK / 4 {
            let (low, high) = (acc[2 * v], acc[2 * v + 1]);
            let words = if MONTGOMERY {
                // `(t + q p) / 2^32` with `q = t n' mod 2^32`: below `2p`.
                let low = vmlal_u32(low, vmul_u32(vmovn_u64(low), n2), p2);
                let high = vmlal_u32(high, vmul_u32(vmovn_u64(high), n2), p2);
                vshrn_high_n_u64::<32>(vshrn_n_u64::<32>(low), high)
            } else {
                // `2^31 = 1`: from below `p 2^32`, one fold leaves a value below `p + 4`.
                let fold = |t: uint64x2_t| vaddq_u64(vandq_u64(t, p64), vshrq_n_u64::<31>(t));
                vmovn_high_u64(vmovn_u64(fold(low)), fold(high))
            };
            let words = vminq_u32(words, vsubq_u32(words, modulus));
            let words = if MASKED {
                vandq_u32(
                    words,
                    vcgeq_u32(vld1q_u32(LANE_INDEX.as_ptr().add(4 * v)), skip),
                )
            } else {
                words
            };
            let sum = vaddq_u32(vld1q_u32(at.add(4 * v)), words);
            vst1q_u32(at.add(4 * v), vminq_u32(sum, vsubq_u32(sum, modulus)));
        }
    }
}

#[cfg(target_arch = "x86_64")]
mod avx2 {
    use super::{for_each_block, rows, Kernel, Windows, BLOCK, FOLD, LANE_INDEX};
    use core::arch::x86_64::*;

    /// Eight words to a register, the even words' products in one accumulator and the odd
    /// words' in another.
    type Accumulators = [__m256i; BLOCK / 8];

    /// # Safety
    /// As the NEON kernel, with AVX2 for NEON.
    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn accumulate<const MONTGOMERY: bool>(
        outer: &[u32],
        inner: &[u32],
        out: &mut [u32],
        k: &Kernel,
    ) {
        let windows = Windows::new(inner);
        let c = _mm256_set1_epi32(k.c as i32);
        let low = _mm256_set1_epi64x(i64::from(u32::MAX));
        for_each_block(out, |k0, at, skip| {
            let (first, last) = rows(k0, outer.len(), inner.len());
            let mut even: Accumulators = [_mm256_setzero_si256(); BLOCK / 8];
            let mut odd: Accumulators = [_mm256_setzero_si256(); BLOCK / 8];
            let mut i = first;
            while i <= last {
                let end = (i + FOLD).min(last + 1);
                while i < end {
                    // SAFETY: the window is `BLOCK` readable words.
                    unsafe {
                        row(
                            &mut even,
                            &mut odd,
                            outer[i],
                            windows.at(k0 as isize - i as isize),
                        )
                    };
                    i += 1;
                }
                for lane in even.iter_mut().chain(odd.iter_mut()) {
                    *lane = _mm256_add_epi64(
                        _mm256_and_si256(*lane, low),
                        _mm256_mul_epu32(_mm256_srli_epi64::<32>(*lane), c),
                    );
                }
            }
            // SAFETY: `at` is `BLOCK` writable words below `p`.
            unsafe {
                if skip == 0 {
                    finish::<MONTGOMERY, false>(&even, &odd, at, 0, k)
                } else {
                    finish::<MONTGOMERY, true>(&even, &odd, at, skip, k)
                }
            };
        });
    }

    /// One row into the block. `vpmuludq` multiplies the low words of 64-bit lanes, so the odd
    /// words are shifted down into them.
    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn row(even: &mut Accumulators, odd: &mut Accumulators, x: u32, window: *const u32) {
        let x = _mm256_set1_epi32(x as i32);
        for v in 0..BLOCK / 8 {
            let y = _mm256_loadu_si256(window.add(8 * v).cast::<__m256i>());
            even[v] = _mm256_add_epi64(even[v], _mm256_mul_epu32(y, x));
            odd[v] = _mm256_add_epi64(odd[v], _mm256_mul_epu32(_mm256_srli_epi64::<32>(y), x));
        }
    }

    /// A 64-bit sum below `p 2^32` to a word below `2p`, in the low half of its lane.
    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn reduce<const MONTGOMERY: bool>(t: __m256i, k: &Kernel) -> __m256i {
        if MONTGOMERY {
            let q = _mm256_mul_epu32(t, _mm256_set1_epi32(k.n_prime as i32));
            let qp = _mm256_mul_epu32(q, _mm256_set1_epi32(k.p as i32));
            _mm256_srli_epi64::<32>(_mm256_add_epi64(t, qp))
        } else {
            let p64 = _mm256_set1_epi64x(i64::from(k.p));
            _mm256_add_epi64(_mm256_and_si256(t, p64), _mm256_srli_epi64::<31>(t))
        }
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn finish<const MONTGOMERY: bool, const MASKED: bool>(
        even: &Accumulators,
        odd: &Accumulators,
        at: *mut u32,
        skip: usize,
        k: &Kernel,
    ) {
        let modulus = _mm256_set1_epi32(k.p as i32);
        // Lanes at or past `skip` are kept; `skip < BLOCK`, so the signed compare is exact.
        let below = _mm256_set1_epi32(skip as i32 - 1);
        for v in 0..BLOCK / 8 {
            let low = reduce::<MONTGOMERY>(even[v], k);
            let high = _mm256_slli_epi64::<32>(reduce::<MONTGOMERY>(odd[v], k));
            let words = _mm256_blend_epi32::<0b1010_1010>(low, high);
            let words = _mm256_min_epu32(words, _mm256_sub_epi32(words, modulus));
            let words = if MASKED {
                let index = _mm256_loadu_si256(LANE_INDEX.as_ptr().add(8 * v).cast::<__m256i>());
                _mm256_and_si256(words, _mm256_cmpgt_epi32(index, below))
            } else {
                words
            };
            let at = at.add(8 * v).cast::<__m256i>();
            let sum = _mm256_add_epi32(_mm256_loadu_si256(at), words);
            _mm256_storeu_si256(at, _mm256_min_epu32(sum, _mm256_sub_epi32(sum, modulus)));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{kernel, serves, Reduction, BLOCK, FOLD};

    /// Whether this target has the vector kernel.
    const PACKED: bool = cfg!(any(target_arch = "aarch64", target_arch = "x86_64"));

    /// The definition on canonical residues, as the oracle for [`Reduction::Mersenne31`].
    fn naive(a: &[u32], b: &[u32], out: &[u32], p: u32) -> Vec<u32> {
        let mut expected: Vec<u64> = out.iter().map(|&w| u64::from(w)).collect();
        for (i, &x) in a.iter().enumerate() {
            for (j, &y) in b.iter().enumerate() {
                expected[i + j] = (expected[i + j] + u64::from(x) * u64::from(y)) % u64::from(p);
            }
        }
        expected.into_iter().map(|w| w as u32).collect()
    }

    /// Words from a small linear congruential generator, below `p`, with the extremes mixed in.
    fn words(len: usize, seed: u64, p: u32) -> Vec<u32> {
        let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
        (0..len)
            .map(|k| {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                match k % 7 {
                    0 => p - 1,
                    3 => 0,
                    _ => ((state >> 33) % u64::from(p)) as u32,
                }
            })
            .collect()
    }

    /// Mersenne-31 words are residues, so the kernel checks directly against the definition, at
    /// every shape around the block width and the edges' zero padding.
    #[test]
    fn test_the_kernel_adds_the_product_of_residues_onto_out() {
        let p = (1u32 << 31) - 1;
        let lengths: Vec<usize> = (1..=3 * BLOCK + 3)
            .chain([47, 63, 64, 65, 100, 129])
            .collect();
        for &la in &lengths {
            for &lb in lengths.iter().filter(|&&lb| la.max(lb) >= BLOCK) {
                let a = words(la, la as u64, p);
                let b = words(lb, (lb as u64) << 16, p);
                let start = words(la + lb - 1, 0x2648, p);
                let expected = naive(&a, &b, &start, p);
                let (outer, inner) = if la <= lb { (&a, &b) } else { (&b, &a) };
                let mut out = start;
                let ran = kernel(outer, inner, &mut out, p, Reduction::Mersenne31);
                assert_eq!(ran, PACKED);
                if ran {
                    assert_eq!(out, expected, "{la} x {lb}");
                }
            }
        }
    }

    /// The Montgomery form at every shape, whether or not [`super::packs`] would hand it the
    /// kernel, over KoalaBear, BabyBear and two smaller Montgomery-form moduli: stored words in,
    /// stored words out.
    #[test]
    fn test_the_kernel_adds_the_product_of_montgomery_words_onto_out() {
        use crate::fields::PrimeFieldElement32;
        use crate::FiniteField;
        fn check<const P: u32>(max: usize) {
            // `-p^{-1} mod 2^32` by Newton's iteration, five steps from one correct bit.
            let mut inverse = 1u32;
            for _ in 0..5 {
                inverse = inverse.wrapping_mul(2u32.wrapping_sub(P.wrapping_mul(inverse)));
            }
            let reduction = Reduction::Montgomery {
                n_prime: inverse.wrapping_neg(),
            };
            let element = |w: u32| PrimeFieldElement32::<P>::new(u64::from(w));
            let lengths = (1..=max).chain([63, 64, 65, 100]);
            for la in lengths.clone() {
                for lb in lengths.clone().filter(|&lb| lb >= la.max(BLOCK)) {
                    let a: Vec<_> = words(la, la as u64 ^ 0x51, P)
                        .into_iter()
                        .map(element)
                        .collect();
                    let b: Vec<_> = words(lb, lb as u64 ^ 0x52, P)
                        .into_iter()
                        .map(element)
                        .collect();
                    let start: Vec<_> = words(la + lb - 1, 0x53, P)
                        .into_iter()
                        .map(element)
                        .collect();
                    let mut expected = start.clone();
                    for (i, x) in a.iter().enumerate() {
                        for (j, y) in b.iter().enumerate() {
                            expected[i + j] += *x * *y;
                        }
                    }
                    let raw = |v: &[PrimeFieldElement32<P>]| -> Vec<u32> {
                        v.iter().map(|x| x.raw()).collect()
                    };
                    let mut out = raw(&start);
                    if kernel(&raw(&a), &raw(&b), &mut out, P, reduction) {
                        assert_eq!(out, raw(&expected), "{P}: {la} x {lb}");
                    }
                }
            }
        }
        check::<2_130_706_433>(3 * BLOCK + 3);
        check::<2_013_265_921>(2 * BLOCK + 3);
        check::<8_380_417>(BLOCK + 3);
        check::<3329>(BLOCK + 3);
    }

    #[test]
    fn test_the_served_moduli() {
        assert!(serves((1 << 31) - 1));
        assert!(serves(2_013_265_921));
        assert!(serves(3329));
        assert!(!serves(2));
        assert!(!serves(4_294_967_291));
        // A folded lane plus `FOLD` products stays in 64 bits, at the moduli nearest each edge
        // of the argument on `FOLD` and at the fields this serves.
        let fits = |p: u32| {
            let c = (1u128 << 32) % u128::from(p);
            let folded = u128::from(u32::MAX) * (c + 1);
            let product = u128::from(p - 1) * u128::from(p - 1);
            folded + FOLD as u128 * product <= u128::from(u64::MAX)
        };
        for p in [
            (1 << 31) - 1,
            (1 << 31) - 19,
            2_130_706_433,
            2_013_265_921,
            3329,
            3,
        ] {
            assert!(fits(p), "{p}");
        }
        for p in ((1u32 << 30) - 4001..(1 << 30) + 4001).chain(1_431_651_000..1_431_660_000) {
            assert!(fits(p | 1), "{p}");
        }
    }
}
