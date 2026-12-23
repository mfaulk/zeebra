//! The cache-blocked, optionally multicore radix-2 transform (#1367).
//!
//! It performs exactly the butterflies of [`transform_reference`](super::transform), on the same
//! operands, in a different order, so its output is identical to the reference kernel's and the
//! reference stays the differential oracle. After the bit reversal, every pass of length at most
//! `block` runs block by block while the block is cache-resident, reading a compact per-pass twiddle
//! ladder; the remaining passes stream the whole buffer, each tile of twiddles compacted from the
//! strided domain once and reused across every block of the pass.
//!
//! Above the cache the bit reversal moves square tiles through a buffer instead of swapping one
//! pair at a time (#2268); it is the same permutation.
//!
//! Every phase splits into disjoint index ranges, so a team of workers runs it with a barrier
//! between phases. The row kernel ([`Butterflies`]) always receives contiguous twiddles: it is the
//! seam #1208's packed 31-bit butterflies plug into, with this driver unchanged.

use crate::{fields::ConcurrentJob, FiniteField};
use std::sync::{Condvar, Mutex};

/// One row of butterflies: `t = twiddles[j] * odd[j]`, then `even[j], odd[j] = even[j] + t,
/// even[j] - t`, for every `j < even.len()`. `odd` and `twiddles` are at least as long as `even`.
pub(crate) trait Butterflies<F>: Sync {
    fn row(&self, even: &mut [F], odd: &mut [F], twiddles: &[F]);

    /// The passes of length 2 and 4 over `block` in one sweep, `quarter` being the second twiddle
    /// of the length-4 pass. Returns whether it ran; a kernel without them leaves `block` alone.
    #[inline]
    fn first_two_passes(&self, _block: &mut [F], _quarter: F) -> bool {
        false
    }
}

/// The scalar butterfly, the same loop body as the reference kernel.
pub(crate) struct Scalar;

impl<F: FiniteField> Butterflies<F> for Scalar {
    #[inline]
    fn row(&self, even: &mut [F], odd: &mut [F], twiddles: &[F]) {
        for ((a, b), w) in even.iter_mut().zip(odd.iter_mut()).zip(twiddles) {
            let t = *w * *b;
            let u = *a;
            *a = u + t;
            *b = u - t;
        }
    }
}

/// The field's own row ([`FiniteField::butterfly_row`]): packed where the field has packed
/// arithmetic (#1208), the scalar loop elsewhere.
pub(crate) struct Packed;

impl<F: FiniteField> Butterflies<F> for Packed {
    #[inline]
    fn row(&self, even: &mut [F], odd: &mut [F], twiddles: &[F]) {
        F::butterfly_row(even, odd, twiddles);
    }

    #[inline]
    fn first_two_passes(&self, block: &mut [F], quarter: F) -> bool {
        F::butterfly_first_passes(block, quarter)
    }
}

/// Bytes of one cache-resident block of the first passes. Half of a 512 KiB L2, so the block and
/// its twiddle ladder fit together.
const BLOCK_BYTES: usize = 1 << 17;
/// The panic of a member released by a poisoned barrier.
const POISONED: &str = "another transform worker panicked";
/// Twiddles compacted at a time in a streaming pass.
const TILE: usize = 1 << 8;
/// Bytes of the buffer from which the tiled bit reversal starts.
const TILED_REVERSAL_BYTES: usize = 1 << 18;
/// Bytes of one member's tile in the tiled bit reversal, so that it stays in the first-level cache.
const REVERSAL_TILE_BYTES: usize = 1 << 15;
/// The tile's side is at most `2^6` and at least `2^3` elements.
const REVERSAL_BITS: std::ops::RangeInclusive<u32> = 3..=6;

/// How a transform is cut up. `block` and `tile` are powers of two.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Plan {
    pub(crate) block: usize,
    pub(crate) tile: usize,
    pub(crate) workers: usize,
    /// The bit reversal moves tiles of `2^reversal_bits` by `2^reversal_bits` elements; 0 is the
    /// pairwise loop. A size below `2^(2 * reversal_bits)` takes the pairwise loop regardless.
    pub(crate) reversal_bits: u32,
}

impl Plan {
    /// The default cut for `n` elements of `F` over `workers` threads.
    pub(crate) fn new<F>(n: usize, workers: usize) -> Self {
        let workers = workers.clamp(1, (n / 2).max(1));
        let by_bytes = floor_power_of_two((BLOCK_BYTES / std::mem::size_of::<F>().max(1)).max(2));
        // Enough blocks that every worker has one in the cache-resident phase.
        let by_workers = floor_power_of_two((n / workers).max(2));
        Plan {
            block: by_bytes.min(by_workers),
            tile: TILE,
            workers,
            reversal_bits: reversal_bits::<F>(n, workers),
        }
    }
}

/// The tile side of the bit reversal for `n` elements of `F` over `workers` threads, as a bit
/// count; 0 below the cache, or where a team would be left with fewer than four tile pairs each.
fn reversal_bits<F>(n: usize, workers: usize) -> u32 {
    let size = std::mem::size_of::<F>().max(1);
    if n.saturating_mul(size) < TILED_REVERSAL_BYTES {
        return 0;
    }
    let by_bytes = (REVERSAL_TILE_BYTES / size).max(1).ilog2() / 2;
    let team = if workers > 1 {
        (4 * workers).next_power_of_two().ilog2()
    } else {
        0
    };
    let by_team = n.ilog2().saturating_sub(team) / 2;
    let bits = by_bytes.min(by_team).min(*REVERSAL_BITS.end());
    if bits < *REVERSAL_BITS.start() {
        0
    } else {
        bits
    }
}

fn floor_power_of_two(x: usize) -> usize {
    debug_assert!(x > 0);
    1 << (usize::BITS - 1 - x.leading_zeros())
}

/// What runs after the last pass.
#[derive(Clone, Copy)]
pub(crate) enum Finish<F> {
    None,
    /// `values[k] <- scale * values[(n - k) mod n]`: the inverse transform's read-back (#1465).
    ReverseAndScale(F),
}

/// Transform `values` in place over `domain` (the powers of a primitive `n`th root of unity, `n` a
/// power of two), then apply `finish`. The output is identical to
/// [`transform_reference`](super::transform::transform_reference) followed by `finish`.
///
/// With `plan.workers > 1` the phases run on a team of scoped threads, when `F` is `Send + Sync`;
/// a field that is not runs the same phases on the calling thread.
pub(crate) fn transform_blocked<F: FiniteField, K: Butterflies<F>>(
    values: &mut [F],
    domain: &[F],
    plan: Plan,
    kernel: &K,
    finish: Finish<F>,
) {
    let n = values.len();
    assert_eq!(
        n,
        domain.len(),
        "values and domain must have the same length"
    );
    assert!(n.is_power_of_two(), "n is {} but must be a power of 2", n);
    assert!(plan.block.is_power_of_two() && plan.tile.is_power_of_two());
    if n > 1 {
        assert_eq!(
            domain[n / 2],
            -F::one(),
            "domain must be the powers of a primitive {}th root of unity, so that w^{} is -1",
            n,
            n / 2
        );
    }

    let block = plan.block.clamp(1, n);
    let ladder = ladder(domain, block);
    let job = Job {
        context: Context {
            data: Shared {
                ptr: values.as_mut_ptr(),
                len: n,
            },
            domain,
            ladder: &ladder,
            block,
            tile: plan.tile,
            reversal_bits: if n >> (2 * plan.reversal_bits.min(31)) == 0 {
                0
            } else {
                plan.reversal_bits
            },
            workers: plan.workers.clamp(1, (n / 2).max(1)),
            kernel,
            finish,
        },
    };
    if job.context.workers == 1 {
        job.context.member(0, &PhaseBarrier::new(1));
        return;
    }
    if let Err(job) = F::run_concurrent(job) {
        let serial = Context {
            workers: 1,
            ..job.context
        };
        serial.member(0, &PhaseBarrier::new(1));
    }
}

/// The local passes' twiddles, contiguous per pass: for pass length `m <= block`, the `m / 2`
/// values `w^{j n / m}` start at offset `m / 2 - 1`. `block - 1` elements in all.
fn ladder<F: FiniteField>(domain: &[F], block: usize) -> Vec<F> {
    let n = domain.len();
    let mut ladder = Vec::with_capacity(block.saturating_sub(1));
    let mut m = 2;
    while m <= block {
        ladder.extend(domain.iter().step_by(n / m).take(m / 2).copied());
        m *= 2;
    }
    ladder
}

/// A raw view of the buffer, from which members carve disjoint ranges.
struct Shared<F> {
    ptr: *mut F,
    len: usize,
}

impl<F> Clone for Shared<F> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<F> Copy for Shared<F> {}

// SAFETY: members only ever hold disjoint ranges of the buffer at once (each phase's ranges are
// disjoint, and phases are separated by a barrier), which is what `&mut [F]: Send` needs.
unsafe impl<F: Send> Send for Shared<F> {}
unsafe impl<F: Send> Sync for Shared<F> {}

impl<F> Shared<F> {
    /// # Safety
    /// No other live reference may overlap `start..start + len`.
    #[allow(clippy::mut_from_ref)]
    unsafe fn range(&self, start: usize, len: usize) -> &mut [F] {
        debug_assert!(start + len <= self.len);
        // SAFETY: in bounds, and exclusive by the caller's contract.
        unsafe { std::slice::from_raw_parts_mut(self.ptr.add(start), len) }
    }
}

struct Context<'a, F, K> {
    data: Shared<F>,
    domain: &'a [F],
    ladder: &'a [F],
    block: usize,
    tile: usize,
    reversal_bits: u32,
    workers: usize,
    kernel: &'a K,
    finish: Finish<F>,
}

/// `index`'s share of `0..total` when it is cut into `parts` contiguous ranges.
fn share(total: usize, parts: usize, index: usize) -> std::ops::Range<usize> {
    let start = total * index / parts;
    let end = total * (index + 1) / parts;
    start..end
}

impl<F: FiniteField, K: Butterflies<F>> Context<'_, F, K> {
    /// Every phase of the transform, for member `index` of `self.workers`.
    fn member(&self, index: usize, barrier: &PhaseBarrier) {
        let n = self.data.len;
        let workers = self.workers;
        if n > 1 {
            if self.reversal_bits == 0 {
                self.bit_reverse(share(n, workers, index));
            } else {
                self.bit_reverse_tiled(index);
            }
            barrier.wait();

            let blocks = n / self.block;
            for b in share(blocks, workers, index) {
                // SAFETY: blocks are disjoint and each belongs to one member.
                let block = unsafe { self.data.range(b * self.block, self.block) };
                self.local_passes(block);
            }

            let mut m = 2 * self.block;
            while m <= n {
                barrier.wait();
                self.streaming_pass(m, index);
                m *= 2;
            }
        }
        if let Finish::ReverseAndScale(scale) = self.finish {
            barrier.wait();
            self.reverse_and_scale(share(n / 2 + 1, workers, index), scale);
        }
    }

    /// Swap `i` with its `log n`-bit reversal `j` for every `i` in `range` with `j > i`. Each
    /// element is in exactly one pair, owned by its smaller index, so members never collide.
    fn bit_reverse(&self, range: std::ops::Range<usize>) {
        let n = self.data.len;
        let shift = usize::BITS - n.trailing_zeros();
        for i in range {
            let j = i.reverse_bits() >> shift;
            if j > i {
                // SAFETY: `i` and `j` are in bounds, distinct, and touched by this pair only.
                unsafe { std::ptr::swap(self.data.ptr.add(i), self.data.ptr.add(j)) };
            }
        }
    }

    /// The same permutation as [`bit_reverse`](Self::bit_reverse), by tiles (COBRA, Carter and
    /// Gatlin 1998). With `q = reversal_bits`, an index is `(a, b, c)`, `a` and `c` of `q` bits,
    /// and its reversal is `(c', b', a')`. So the rows `(·, b, ·)` and `(·, b', ·)` map onto each
    /// other: a unit of work is one such pair, owned through `b <= b'`, and member `index` takes
    /// every `workers`th unit. Each row is `2^q` contiguous elements.
    fn bit_reverse_tiled(&self, index: usize) {
        let q = self.reversal_bits;
        let side = 1usize << q;
        let middle = self.data.len.trailing_zeros() - 2 * q;
        let high = middle + q;
        let reverse = |x: usize, bits: u32| {
            if bits == 0 {
                0
            } else {
                x.reverse_bits() >> (usize::BITS - bits)
            }
        };
        let reversed: Vec<usize> = (0..side).map(|x| reverse(x, q)).collect();
        // SAFETY (every `range` below): the rows of one unit belong to its member alone, and no
        // two of the references taken here are live at once.
        let row = |a: usize, b: usize| unsafe { self.data.range((a << high) | (b << q), side) };
        let mut tile = vec![F::zero(); side * side];
        let mut units = 0;
        for b in 0..1usize << middle {
            let partner = reverse(b, middle);
            if partner < b {
                continue;
            }
            units += 1;
            if (units - 1) % self.workers != index {
                continue;
            }
            // tile[(a', c)] <- (a, b, c)
            for (a, &a_reversed) in reversed.iter().enumerate() {
                tile[a_reversed << q..][..side].copy_from_slice(row(a, b));
            }
            // (c', b', a') <-> tile[(a', c)], which then holds what belongs at (a, b, c).
            for (c, &c_reversed) in reversed.iter().enumerate() {
                for (a_reversed, x) in row(c_reversed, partner).iter_mut().enumerate() {
                    std::mem::swap(x, &mut tile[(a_reversed << q) | c]);
                }
            }
            if partner != b {
                for (a_reversed, &a) in reversed.iter().enumerate() {
                    row(a, b).copy_from_slice(&tile[a_reversed << q..][..side]);
                }
            }
        }
    }

    /// Every pass of length `m <= block` over one block.
    fn local_passes(&self, block: &mut [F]) {
        let mut m = 2;
        // The ladder holds the length-4 pass's twiddles at 1..3.
        if block.len() >= 4 && self.kernel.first_two_passes(block, self.ladder[2]) {
            m = 8;
        }
        while m <= block.len() {
            let half = m / 2;
            let twiddles = &self.ladder[half - 1..m - 1];
            for chunk in block.chunks_mut(m) {
                let (even, odd) = chunk.split_at_mut(half);
                self.kernel.row(even, odd, twiddles);
            }
            m *= 2;
        }
    }

    /// Member `index`'s share of the pass of length `m > block`. The pass is cut into units of one
    /// tile of one block, ordered tile-major so consecutive units reuse the compacted tile.
    fn streaming_pass(&self, m: usize, index: usize) {
        let n = self.data.len;
        let half = m / 2;
        let stride = n / m;
        let tile = self.tile.min(half);
        let blocks = n / m;
        let tiles = half / tile;
        let mut compacted: Vec<F> = Vec::with_capacity(if stride > 1 { tile } else { 0 });
        let mut current = usize::MAX;
        for unit in share(blocks * tiles, self.workers, index) {
            let (t, b) = (unit / blocks, unit % blocks);
            let twiddles = if stride == 1 {
                &self.domain[t * tile..(t + 1) * tile]
            } else {
                if t != current {
                    compacted.clear();
                    compacted.extend(
                        self.domain[t * tile * stride..]
                            .iter()
                            .step_by(stride)
                            .take(tile)
                            .copied(),
                    );
                    current = t;
                }
                &compacted[..]
            };
            let start = b * m + t * tile;
            // SAFETY: units are disjoint, and each touches only its own two tile-long ranges.
            let (even, odd) = unsafe {
                (
                    self.data.range(start, tile),
                    self.data.range(start + half, tile),
                )
            };
            self.kernel.row(even, odd, twiddles);
        }
    }

    /// `values[k], values[n - k] <- scale * values[n - k], scale * values[k]` for `k` in `range`,
    /// `range` within `0..=n/2`; `k = 0` and `k = n/2` are their own partners.
    fn reverse_and_scale(&self, range: std::ops::Range<usize>, scale: F) {
        let n = self.data.len;
        for k in range {
            let partner = (n - k) % n;
            if partner == k {
                // SAFETY: index `k` belongs to this member alone.
                let x = unsafe { &mut self.data.range(k, 1)[0] };
                *x *= scale;
            } else {
                // SAFETY: `k < n/2 < partner`, and the pair belongs to this member alone.
                unsafe {
                    let a = self.data.ptr.add(k);
                    let b = self.data.ptr.add(partner);
                    let t = *a * scale;
                    *a = *b * scale;
                    *b = t;
                }
            }
        }
    }
}

struct Job<'a, F, K> {
    context: Context<'a, F, K>,
}

impl<F: FiniteField, K: Butterflies<F>> ConcurrentJob<F> for Job<'_, F, K> {
    type Output = ();

    fn run(self) -> Self::Output
    where
        F: Send + Sync,
    {
        let context = &self.context;
        let barrier = PhaseBarrier::new(context.workers);
        let outcomes = crate::util::team::run(context.workers, |index| {
            let _poison = PoisonOnPanic(&barrier);
            context.member(index, &barrier);
        });
        // Resume a cause, not a member the poisoned barrier released.
        let mut panics: Vec<_> = outcomes.into_iter().filter_map(Result::err).collect();
        let released = |payload: &Box<dyn std::any::Any + Send>| {
            payload.downcast_ref::<&str>() == Some(&POISONED)
                || payload.downcast_ref::<String>().map(String::as_str) == Some(POISONED)
        };
        if let Some(cause) = panics.iter().position(|p| !released(p)) {
            std::panic::resume_unwind(panics.swap_remove(cause));
        }
        if let Some(payload) = panics.pop() {
            std::panic::resume_unwind(payload);
        }
    }
}

/// A reusable barrier that a panicking member poisons, so the rest panic instead of waiting
/// forever for it.
struct PhaseBarrier {
    members: usize,
    state: Mutex<BarrierState>,
    released: Condvar,
}

struct BarrierState {
    arrived: usize,
    generation: u64,
    poisoned: bool,
}

impl PhaseBarrier {
    fn new(members: usize) -> Self {
        PhaseBarrier {
            members,
            state: Mutex::new(BarrierState {
                arrived: 0,
                generation: 0,
                poisoned: false,
            }),
            released: Condvar::new(),
        }
    }

    fn wait(&self) {
        if self.members <= 1 {
            return;
        }
        let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
        assert!(!state.poisoned, "{POISONED}");
        state.arrived += 1;
        if state.arrived == self.members {
            state.arrived = 0;
            state.generation += 1;
            self.released.notify_all();
            return;
        }
        let generation = state.generation;
        while state.generation == generation && !state.poisoned {
            state = self.released.wait(state).unwrap_or_else(|e| e.into_inner());
        }
        assert!(!state.poisoned, "{POISONED}");
    }

    fn poison(&self) {
        let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
        state.poisoned = true;
        self.released.notify_all();
    }
}

struct PoisonOnPanic<'a>(&'a PhaseBarrier);

impl Drop for PoisonOnPanic<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.0.poison();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{transform_blocked, Butterflies, Finish, Packed, Plan, Scalar};
    use crate::{
        fft::{
            interpolate::reverse_tail_and_scale,
            transform::transform_reference as transform_in_place,
        },
        fields::{BabyBear, Bls12_381Fr, Bn254Fr, KoalaBear, Zp65537_32},
        FFTDomain, FiniteField, KnownOrder,
    };
    use rand::{prelude::StdRng, SeedableRng};

    /// Plans to cover at `n`: the default at several worker counts, and forced tiny blocks and
    /// tiles, so that the streaming passes and their compaction run at every size.
    fn plans<F>(n: usize) -> Vec<Plan> {
        let mut plans: Vec<Plan> = [1, 2, 3, 8].iter().map(|&w| Plan::new::<F>(n, w)).collect();
        // The tiled bit reversal with one-bit to four-bit sides, so that it runs from n = 4 up,
        // with and without a middle field, alone and on teams larger than its units.
        let tiled = [
            (2, 1, 1, 1),
            (4, 2, 3, 2),
            (8, 4, 8, 1),
            (2, 2, 5, 3),
            (8, 4, 2, 4),
        ];
        for (block, tile, workers, reversal_bits) in tiled {
            for reversal_bits in [0, reversal_bits] {
                plans.push(Plan {
                    block,
                    tile,
                    workers,
                    reversal_bits,
                });
            }
        }
        plans
    }

    /// The blocked transform, forward and inverse, equals the reference kernel at every size from
    /// 2^1 to `2^max_log` and every plan.
    fn agrees_with_the_reference<F: KnownOrder>(seed: u64, max_log: u32) {
        kernel_agrees_with_the_reference::<F, _>(&Scalar, seed, max_log);
    }

    /// [`agrees_with_the_reference`] for any kernel.
    fn kernel_agrees_with_the_reference<F: KnownOrder, K: Butterflies<F>>(
        kernel: &K,
        seed: u64,
        max_log: u32,
    ) {
        let mut rng = StdRng::seed_from_u64(seed);
        for log_n in 1..=max_log.min(F::two_adicity()) {
            let n = 1usize << log_n;
            let w = F::two_adic_root_of_unity(log_n, &mut rng);
            let domain = FFTDomain::from_generator(w, n);
            let input: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
            let scale = F::new(n as u64).inverse();

            let mut forward = input.clone();
            transform_in_place(&mut forward, domain.powers());
            let mut inverse = forward.clone();
            reverse_tail_and_scale(&mut inverse, scale);

            for plan in plans::<F>(n) {
                let mut values = input.clone();
                transform_blocked(&mut values, domain.powers(), plan, kernel, Finish::None);
                assert!(values == forward, "forward, n = {n}, {plan:?}");

                let mut values = input.clone();
                let finish = Finish::ReverseAndScale(scale);
                transform_blocked(&mut values, domain.powers(), plan, kernel, finish);
                assert!(values == inverse, "inverse, n = {n}, {plan:?}");
            }
        }
    }

    /// BN254 Fr, sizes 2^1 to 2^16.
    #[test]
    fn test_blocked_agrees_with_the_reference_over_bn254() {
        agrees_with_the_reference::<Bn254Fr>(0x1367, 16);
    }

    /// The packed kernel over the 31-bit transform fields and a 17-bit one, sizes 2^1 to 2^16:
    /// rows of every length from one element up, so the vector body and its scalar tail both run.
    #[test]
    fn test_the_packed_kernel_agrees_with_the_reference_over_the_narrow_fields() {
        kernel_agrees_with_the_reference::<KoalaBear, _>(&Packed, 0x1208, 16);
        kernel_agrees_with_the_reference::<BabyBear, _>(&Packed, 0x1209, 16);
        kernel_agrees_with_the_reference::<Zp65537_32, _>(&Packed, 0x120a, 16);
    }

    /// A field without packed arithmetic takes the scalar row through the same kernel.
    #[test]
    fn test_the_packed_kernel_is_the_scalar_row_over_a_wide_field() {
        kernel_agrees_with_the_reference::<Bn254Fr, _>(&Packed, 0x120b, 10);
    }

    /// The default plan tiles the bit reversal from 256 KiB up, with a tile of at most 32 KiB,
    /// and leaves a team at least four units a member or the pairwise loop.
    #[test]
    fn test_the_default_plan_tiles_the_bit_reversal_above_the_cache() {
        assert_eq!(Plan::new::<KoalaBear>(1 << 15, 1).reversal_bits, 0);
        assert_eq!(Plan::new::<KoalaBear>(1 << 16, 1).reversal_bits, 6);
        assert_eq!(Plan::new::<Bn254Fr>(1 << 12, 1).reversal_bits, 0);
        assert_eq!(Plan::new::<Bn254Fr>(1 << 13, 1).reversal_bits, 5);
        assert_eq!(Plan::new::<Bls12_381Fr>(1 << 13, 1).reversal_bits, 5);
        // 2^16 elements over 8 workers: 32 units need 5 middle bits, which leaves 11 for two sides.
        assert_eq!(Plan::new::<KoalaBear>(1 << 16, 8).reversal_bits, 5);
        assert_eq!(Plan::new::<KoalaBear>(1 << 20, 8).reversal_bits, 6);
        assert_eq!(Plan::new::<Bn254Fr>(1 << 13, 64).reversal_bits, 0);
    }

    /// The default plan's tiled reversal at 2^17 and 2^18, one worker and a team: the sizes the
    /// sweeps above stop short of over a 4-byte element.
    #[test]
    fn test_the_tiled_bit_reversal_agrees_at_the_default_plans_sizes() {
        type F = KoalaBear;
        let mut rng = StdRng::seed_from_u64(0x2268);
        for log_n in [17, 18] {
            let n = 1usize << log_n;
            let w = F::two_adic_root_of_unity(log_n, &mut rng);
            let domain = FFTDomain::from_generator(w, n);
            let input: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
            let mut expected = input.clone();
            transform_in_place(&mut expected, domain.powers());
            for workers in [1, 3, 8] {
                let plan = Plan::new::<F>(n, workers);
                assert!(plan.reversal_bits > 0);
                let mut values = input.clone();
                transform_blocked(&mut values, domain.powers(), plan, &Packed, Finish::None);
                assert!(values == expected, "n = {n}, {plan:?}");
            }
        }
    }

    /// BLS12-381 Fr, sizes 2^1 to 2^16.
    #[test]
    fn test_blocked_agrees_with_the_reference_over_bls12_381() {
        agrees_with_the_reference::<Bls12_381Fr>(0x1368, 16);
    }

    /// KoalaBear, a 31-bit field whose block holds many more elements, sizes 2^1 to 2^16.
    #[test]
    fn test_blocked_agrees_with_the_reference_over_koalabear() {
        agrees_with_the_reference::<KoalaBear>(0x1369, 16);
    }

    /// A size-one transform is the identity, and its inverse only scales.
    #[test]
    fn test_blocked_size_one() {
        type F = KoalaBear;
        let domain = FFTDomain::new(vec![F::new(1)]);
        let plan = Plan::new::<F>(1, 4);
        let mut values = vec![F::new(7)];
        transform_blocked(&mut values, domain.powers(), plan, &Scalar, Finish::None);
        assert_eq!(values, vec![F::new(7)]);
        let finish = Finish::ReverseAndScale(F::new(3));
        transform_blocked(&mut values, domain.powers(), plan, &Scalar, finish);
        assert_eq!(values, vec![F::new(21)]);
    }

    /// A domain that is not the powers of a primitive root is rejected, as by the reference.
    #[test]
    #[should_panic(expected = "primitive")]
    fn test_blocked_rejects_a_non_primitive_domain() {
        type F = KoalaBear;
        let mut rng = StdRng::seed_from_u64(4919);
        let w = F::two_adic_root_of_unity(2, &mut rng);
        let domain = FFTDomain::new(crate::powers_of(&w, 8));
        let mut values = vec![F::new(1); 8];
        let plan = Plan::new::<F>(8, 2);
        transform_blocked(&mut values, domain.powers(), plan, &Scalar, Finish::None);
    }

    /// A panic in one worker reaches the caller instead of leaving the others at the barrier.
    #[test]
    #[should_panic(expected = "row kernel")]
    fn test_a_worker_panic_propagates() {
        type F = KoalaBear;
        struct Faulty;
        impl super::Butterflies<F> for Faulty {
            fn row(&self, even: &mut [F], _: &mut [F], _: &[F]) {
                if even.len() == 4 {
                    panic!("row kernel");
                }
            }
        }
        let mut rng = StdRng::seed_from_u64(5);
        let w = F::two_adic_root_of_unity(6, &mut rng);
        let domain = FFTDomain::from_generator(w, 64);
        let mut values = vec![F::new(1); 64];
        let plan = Plan {
            block: 4,
            tile: 4,
            workers: 4,
            reversal_bits: 0,
        };
        transform_blocked(&mut values, domain.powers(), plan, &Faulty, Finish::None);
    }
}
