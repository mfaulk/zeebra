//! #2724: a band step that keeps 32-bit cells and fuses `K` pivots a column (feature
//! `research-fused-band`).
//!
//! The shipped band ([`super::band`]) keeps each cell as a `u64` below the lane's bound and spends
//! one compare and subtract per product. Here a cell is a `u32` residue in `[0, p)`, and one load
//! and store of it serves `K` pivots: the products are summed in a `u64` lane and reduced once.
//! `K` is the field's headroom, `cell + K (p - 1)^2 <= u64::MAX`, which [`depth`] computes and the
//! tests prove at the field edges. Every prime of the 31-bit lane admits `K = 4`.
//!
//! The reduction is Barrett's ([`FusedPrime::reduce`]), exact for every `u64`, or folding at
//! `2^31 - 1`. Montgomery's REDC, which #2723's model A assumed at `K = 2`, does not apply: it
//! divides the whole sum by `R`, so the cell would have to enter multiplied by `R`, which takes a
//! product slot of its own and leaves `K = 1` under its `p 2^32` ceiling.
//!
//! Fusing applies where `K` pivots cover the same columns with multipliers already known: the
//! columns of a band past the last of their leads. This module is the step over such a span; the
//! sweep that defers each pivot's tail to fuse it with the next is #2724's follow-up.

use super::{band, Pivot, MAX_LANE31_PRIME};

/// Rows of a fused band: one 256-bit vector of `u32` cells, as #2723 §4 proposes.
pub const FUSED_ROWS: usize = 8;

/// The most products of at most `(p - 1)^2` each that a cell below `p` takes before its `u64`
/// sum could wrap: the largest `k` with `(p - 1) + k (p - 1)^2 <= u64::MAX`.
pub const fn depth(p: u64) -> usize {
    let square = (p - 1) as u128 * (p - 1) as u128;
    if square == 0 {
        return usize::MAX;
    }
    ((u64::MAX as u128 - (p - 1) as u128) / square) as usize
}

/// How a fused column's sum returns to `[0, p)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reduction {
    /// Barrett's, for any prime of the lane.
    Barrett,
    /// Two folds by `2^31` and one subtract, at `p = 2^31 - 1` only.
    Mersenne31,
}

/// A prime of the 31-bit lane with what a fused step reads.
#[derive(Clone, Copy, Debug)]
pub struct FusedPrime {
    p: u64,
    /// `floor((2^64 - 1) / p)`, as the shipped lane's `reduce_wide` keeps it.
    magic: u64,
    reduction: Reduction,
}

impl FusedPrime {
    /// The lane's prime `p` with Barrett's reduction, or folding at `2^31 - 1`; `None` outside the
    /// 31-bit lane.
    pub fn new(p: u32) -> Option<Self> {
        if !(2..=MAX_LANE31_PRIME).contains(&p) {
            return None;
        }
        let reduction = if p == MAX_LANE31_PRIME {
            Reduction::Mersenne31
        } else {
            Reduction::Barrett
        };
        Some(Self::with(p, reduction))
    }

    /// As [`Self::new`], with Barrett's reduction at every prime.
    pub fn barrett(p: u32) -> Option<Self> {
        Self::new(p).map(|_| Self::with(p, Reduction::Barrett))
    }

    fn with(p: u32, reduction: Reduction) -> Self {
        let p = u64::from(p);
        Self {
            p,
            magic: u64::MAX / p,
            reduction,
        }
    }

    /// The prime.
    pub fn modulus(&self) -> u64 {
        self.p
    }

    /// The reduction a fused column takes.
    pub fn reduction(&self) -> Reduction {
        self.reduction
    }

    /// Pivots one fused column may take: [`depth`] of the prime.
    pub fn depth(&self) -> usize {
        depth(self.p)
    }

    /// `x mod p` for every `u64` `x`.
    #[inline(always)]
    pub fn reduce(&self, x: u64) -> u32 {
        match self.reduction {
            Reduction::Barrett => {
                // As the lane's `reduce_wide`: `q` is at most `floor(x / p)` and above
                // `x / p - 2`, so one subtract finishes.
                let q = ((u128::from(x) * u128::from(self.magic)) >> 64) as u64;
                let r = x - q * self.p;
                (if r >= self.p { r - self.p } else { r }) as u32
            }
            Reduction::Mersenne31 => {
                // 2^31 = 1: x < 2^64 folds below 2^33 + 2^31, then below 2^31 + 8.
                let f = (x & 0x7fff_ffff) + (x >> 31);
                let f = (f & 0x7fff_ffff) + (f >> 31);
                (if f >= self.p { f - self.p } else { f }) as u32
            }
        }
    }
}

/// `cells[c W + r] = (cells[c W + r] + sum_i values[i][c] multipliers[i][r]) mod p` over a span of
/// `values[0].len()` columns, one load, `K` products and one reduction a cell and row.
///
/// Each value and multiplier is below `p`, each cell is below `p` and stays so, and `K` is at
/// most the prime's [`depth`].
///
/// # Panics
/// If `K` exceeds the depth, or the spans' lengths differ from each other or from the cells'.
pub fn apply_fused<const W: usize, const K: usize>(
    prime: &FusedPrime,
    cells: &mut [u32],
    values: [&[u32]; K],
    multipliers: &[[u32; W]; K],
) {
    assert!(
        K <= prime.depth(),
        "{K} pivots fused at p = {}, depth {}",
        prime.p,
        prime.depth()
    );
    let len = values.first().map_or(0, |v| v.len());
    assert!(values.iter().all(|v| v.len() == len), "fused spans differ");
    assert_eq!(cells.len(), len * W, "the cells are the span's");
    let wide: [[u64; W]; K] = multipliers.map(|m| m.map(u64::from));
    for (c, cell) in cells.as_chunks_mut::<W>().0.iter_mut().enumerate() {
        let mut sum = cell.map(u64::from);
        for (i, multiplier) in wide.iter().enumerate() {
            let value = u64::from(values[i][c]);
            for (s, &m) in sum.iter_mut().zip(multiplier) {
                *s += value * m;
            }
        }
        for (x, s) in cell.iter_mut().zip(sum) {
            *x = prime.reduce(s);
        }
    }
}

/// The shipped band's step over the same span, for a comparison: `W` rows of `u64` cells kept
/// below `bound`, each pivot applied in turn with one compare and subtract a product.
pub struct ShippedBand {
    band: band::Cells,
    bound: u64,
}

impl ShippedBand {
    /// A zero band of `rows` rows, 4 or 8, over `columns` columns at prime `p` of the 31-bit lane.
    pub fn new(p: u32, rows: usize, columns: usize) -> Option<Self> {
        (2..=MAX_LANE31_PRIME).contains(&p).then(|| {
            let p = u64::from(p);
            // The shipped lane's bound (`Lane::new_31`).
            let square = (p - 1) * (p - 1);
            Self {
                band: band::Cells::new(rows, columns),
                bound: (u64::MAX - square) / p * p,
            }
        })
    }

    /// The band's cells, column `c`'s row `r` at `c * rows + r`.
    pub fn cells(&mut self) -> &mut [u64] {
        self.band.cells()
    }

    /// Applies a dense pivot of `values` from column `start` with `negated[r]` on row `r`, as
    /// the shipped sweep does, with the kernel the CPU selects.
    pub fn apply_dense(&mut self, start: u32, values: &[u32], negated: [u32; FUSED_ROWS]) {
        let pivot = Pivot::Dense {
            start,
            values: values.to_vec(),
        };
        self.band.apply(&pivot, negated, self.bound);
    }

    /// Cell `x` of the band as a residue.
    pub fn residue(&self, x: u64, p: u32) -> u32 {
        (x % u64::from(p)) as u32
    }
}

#[cfg(test)]
mod tests {
    use super::{apply_fused, depth, FusedPrime, Reduction, ShippedBand, FUSED_ROWS};

    const M31: u32 = (1 << 31) - 1;
    const BABY_BEAR: u32 = 2_013_265_921;
    const KOALA_BEAR: u32 = 2_130_706_433;
    const EDGES: [u32; 3] = [M31, BABY_BEAR, KOALA_BEAR];

    /// `(cell + sum values multipliers) mod p` in `u128`, the reference every fused cell meets.
    fn reference(p: u32, cell: u32, products: &[(u32, u32)]) -> u32 {
        let p = u128::from(p);
        let sum = products.iter().fold(u128::from(cell), |s, &(v, m)| {
            s + u128::from(v) * u128::from(m)
        });
        (sum % p) as u32
    }

    /// The headroom at each edge prime is four products, exactly: four fit below `2^64`, five
    /// do not.
    #[test]
    fn test_depth_is_four_at_the_lane_edges() {
        for p in EDGES {
            let (p, square) = (u128::from(p), u128::from(p - 1) * u128::from(p - 1));
            let k = depth(p as u64);
            assert_eq!(k, 4, "p = {p}");
            assert!((p - 1) + k as u128 * square <= u128::from(u64::MAX));
            assert!((p - 1) + (k as u128 + 1) * square > u128::from(u64::MAX));
        }
    }

    /// Below the lane's edge the headroom only grows, and the bound holds at every depth the
    /// function names, exhaustively over small primes and on a sweep of large ones.
    #[test]
    fn test_depth_bounds_the_sum_at_every_prime() {
        let primes = (2u32..2000).chain((0..64).map(|i| M31 - 2 * i));
        for p in primes {
            let square = u128::from(p - 1) * u128::from(p - 1);
            let k = depth(u64::from(p));
            if k == usize::MAX {
                continue;
            }
            assert!(k >= 4, "p = {p}: depth {k}");
            assert!(u128::from(p - 1) + k as u128 * square <= u128::from(u64::MAX));
            assert!(u128::from(p - 1) + (k as u128 + 1) * square > u128::from(u64::MAX));
        }
    }

    /// Both reductions are exact at the edges of `u64`, which the worst fused sums approach.
    #[test]
    fn test_reductions_are_exact_to_u64_max() {
        let mut primes: Vec<FusedPrime> = EDGES.map(|p| FusedPrime::new(p).unwrap()).to_vec();
        primes.push(FusedPrime::barrett(M31).unwrap());
        assert_eq!(primes[0].reduction(), Reduction::Mersenne31);
        assert_eq!(primes[3].reduction(), Reduction::Barrett);
        for prime in primes {
            let p = prime.modulus();
            let worst = (p - 1) + 4 * (p - 1) * (p - 1);
            let edges = [
                0,
                1,
                p - 1,
                p,
                p + 1,
                worst,
                worst - 1,
                u64::MAX,
                u64::MAX - 1,
            ];
            let near = (0..4096u64).flat_map(|i| [i * p, i * p + p - 1, u64::MAX - i]);
            for x in edges.into_iter().chain(near) {
                assert_eq!(u64::from(prime.reduce(x)), x % p, "{x} mod {p}");
            }
        }
    }

    /// Every entry at `p - 1` is the largest sum a fused column can take: at each edge prime
    /// and every depth up to four, all eight rows reduce to the reference.
    #[test]
    fn test_every_entry_at_p_minus_one() {
        for p in EDGES {
            for prime in [FusedPrime::new(p).unwrap(), FusedPrime::barrett(p).unwrap()] {
                let top = p - 1;
                let values = vec![top; 37];
                let mut cells = vec![top; 37 * FUSED_ROWS];
                let multipliers = [[top; FUSED_ROWS]; 4];
                apply_fused::<FUSED_ROWS, 4>(
                    &prime,
                    &mut cells,
                    [&values, &values, &values, &values],
                    &multipliers,
                );
                let want = reference(p, top, &[(top, top); 4]);
                assert!(cells.iter().all(|&c| c == want), "p = {p}");
                let mut cells = vec![top; 37 * FUSED_ROWS];
                apply_fused::<FUSED_ROWS, 2>(
                    &prime,
                    &mut cells,
                    [&values, &values],
                    &multipliers[..2].try_into().unwrap(),
                );
                let want = reference(p, top, &[(top, top); 2]);
                assert!(cells.iter().all(|&c| c == want), "p = {p}, two");
            }
        }
    }

    /// Exhaustive at small widths: every cell, value and multiplier at a small prime, two pivots
    /// fused on a two-row band, against the reference.
    #[test]
    fn test_exhaustive_at_small_primes() {
        for p in [2u32, 3, 5, 7, 11] {
            let prime = FusedPrime::new(p).unwrap();
            for cell in 0..p {
                for a in 0..p {
                    for b in 0..p {
                        for (ma, mb) in (0..p).flat_map(|x| (0..p).map(move |y| (x, y))) {
                            let mut cells = [cell, (cell + 1) % p];
                            apply_fused::<2, 2>(
                                &prime,
                                &mut cells,
                                [&[a], &[b]],
                                &[[ma, mb], [mb, ma]],
                            );
                            assert_eq!(cells[0], reference(p, cell, &[(a, ma), (b, mb)]));
                            assert_eq!(cells[1], reference(p, (cell + 1) % p, &[(a, mb), (b, ma)]));
                        }
                    }
                }
            }
        }
    }

    /// A deterministic stream of residues below `p`, biased to the top of the range.
    fn residues(p: u32, seed: u64, n: usize) -> Vec<u32> {
        let mut state = seed;
        (0..n)
            .map(|_| {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                let x = (state >> 33) as u32 % p;
                if state & 3 == 0 {
                    p - 1 - x % 16
                } else {
                    x
                }
            })
            .collect()
    }

    /// The fused step leaves the residues the shipped band leaves when it applies the same
    /// pivots one at a time, at each edge prime and both widths' worth of rows.
    #[test]
    fn test_fused_matches_the_shipped_band() {
        const SPAN: usize = 301;
        for p in EDGES {
            let prime = FusedPrime::new(p).unwrap();
            let start = residues(p, u64::from(p), SPAN * FUSED_ROWS);
            let pivots: Vec<Vec<u32>> = (0..4).map(|i| residues(p, 7 + i, SPAN)).collect();
            let multipliers: [[u32; FUSED_ROWS]; 4] = std::array::from_fn(|i| {
                residues(p, 100 + i as u64, FUSED_ROWS).try_into().unwrap()
            });

            let mut shipped = ShippedBand::new(p, FUSED_ROWS, SPAN).unwrap();
            for (x, &s) in shipped.cells().iter_mut().zip(&start) {
                *x = u64::from(s);
            }
            for (pivot, &negated) in pivots.iter().zip(&multipliers) {
                shipped.apply_dense(0, pivot, negated);
            }
            let want: Vec<u32> = (shipped.cells().to_vec().into_iter())
                .map(|x| shipped.residue(x, p))
                .collect();

            let mut fused = start.clone();
            apply_fused::<FUSED_ROWS, 4>(
                &prime,
                &mut fused,
                [&pivots[0], &pivots[1], &pivots[2], &pivots[3]],
                &multipliers,
            );
            assert_eq!(fused, want, "p = {p}");
        }
    }

    /// More pivots than the prime's headroom are refused, not wrapped.
    #[test]
    #[should_panic(expected = "5 pivots fused")]
    fn test_past_the_depth_is_refused() {
        let prime = FusedPrime::new(M31).unwrap();
        let mut cells = [0u32; 2];
        apply_fused::<2, 5>(&prime, &mut cells, [&[1]; 5], &[[1, 1]; 5]);
    }

    /// No fused prime outside the 31-bit lane: the band does not exist there, w59 included.
    #[test]
    fn test_only_the_31_bit_lane() {
        assert!(FusedPrime::new(1).is_none());
        assert!(FusedPrime::new(M31 + 2).is_none());
        assert!(ShippedBand::new(u32::MAX, FUSED_ROWS, 1).is_none());
    }
}
