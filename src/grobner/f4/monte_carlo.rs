//! Opt-in Monte Carlo zero skipping (#1184): random block combinations rule dependent pair rows out.
//!
//! The argument and the per-block bound are in `docs/research/monte-carlo-zero-skipping.md`; the
//! whole-call bound is `docs/research/false-zero-bound.md` Theorem 3 (#1309, #1326). In short: a
//! batch's pair rows are cut into blocks; each block is tested by reducing uniformly random
//! combinations of its rows against the current pivots, a nonzero residual becomes a pivot, and
//! after enough zero residuals the rest of the block is discarded. Every row the matrix keeps is
//! still a combination of its original rows, so the output stays inside the ideal; the only possible
//! error is a **missing** relation.
//!
//! A block with a row outside the pivot span either yields a pivot or is discarded wrongly, so the
//! blocks that can err are counted by the blocks that have yielded pivots. Block `j` of those is
//! tested until its error is at most `delta / (j (j + 1))`, which sums to `delta` over any run.

use rand::{rngs::StdRng, SeedableRng};

use crate::{
    grobner::{
        f4::{macaulay::MacaulayMatrix, symbolic::RowKind},
        probabilistic::SeedSource,
    },
    linalg::sparse::SparseRow,
    FiniteField, KnownOrder,
};

/// The most zero residuals one block is tested to. A block that would need more is reduced exactly.
pub const MAX_ZERO_TESTS: u32 = 64;

/// How many zero residuals close a block.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ZeroTestPolicy {
    /// The whole call drops a relation with probability at most `2^-bound_bits`, for every input
    /// and with no cap on blocks: the strength grows with the number of blocks that yielded a
    /// pivot (`false-zero-bound.md` Theorem 3).
    FailureIndexed {
        /// `-log2` of the whole-call bound.
        bound_bits: u32,
    },
    /// The same strength for every block. No whole-call bound is stated. `0` discards every block
    /// untested, which is fault injection.
    Fixed {
        /// Zero residuals per block.
        zero_tests: u32,
    },
}

/// How a batch's screened rows are cut into blocks.
///
/// A block's bounds depend only on what earlier blocks did, which the whole-call bound allows.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum BlockPolicy {
    /// [`Self::DOUBLING_START`] rows, doubling within the batch after each block that yields no
    /// pivot. The default: the fewest coefficient products on five of six census targets (#1322).
    Doubling,
    /// `ceil(sqrt(screened rows))` (Monagan–Pearce §2).
    Sqrt,
    /// This many rows.
    Fixed(usize),
}

impl BlockPolicy {
    /// The first block's rows under [`Self::Doubling`].
    pub const DOUBLING_START: usize = 64;
}

/// What [`f4_monte_carlo`](super::f4_monte_carlo) derives from the field and carries between
/// batches. Leave it at its default; a caller's value is overwritten.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct ScreeningState {
    /// Evidence one zero residual carries, in 1/1024 bit: `floor(1024 log2((1 - a) / a))` for the
    /// field's atom `a`. Zero when the field is too small to test.
    pub millibits: u32,
    /// Blocks that yielded a pivot in the call's earlier batches.
    pub failures: u64,
}

/// The Monte Carlo mode's parameters. Read only by [`f4_monte_carlo`](super::f4_monte_carlo); the
/// exact entry points refuse an [`F4Options`](super::F4Options) that carries one.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonteCarloZeros {
    /// The seed. A call is a deterministic function of the input, the options and this seed; batch
    /// `k` draws from a stream derived from `(seed, k)`.
    pub seed: u64,

    /// Where [`Self::seed`] came from, reported in the guarantee.
    pub seed_source: SeedSource,

    /// The stop rule for a block.
    pub policy: ZeroTestPolicy,

    /// How screened rows are cut into blocks.
    pub blocks: BlockPolicy,

    /// Repetitions of the randomized output check
    /// ([`randomized_output_check`](crate::grobner::randomized_output_check)) after the run, or `0`
    /// for none. A rejection makes the call recompute exactly.
    pub output_check: u32,

    /// Derived state; see [`ScreeningState`].
    pub state: ScreeningState,
}

impl MonteCarloZeros {
    /// `-log2` of the default whole-call bound, the M36 plan's target at 64-bit primes.
    pub const DEFAULT_BOUND_BITS: u32 = 32;

    /// A whole-call bound of `2^-32`, doubling blocks, no output check, and a caller's seed. The
    /// bound then holds for inputs chosen independently of the seed.
    pub const fn new(seed: u64) -> Self {
        Self {
            seed,
            seed_source: SeedSource::Fixed,
            policy: ZeroTestPolicy::FailureIndexed {
                bound_bits: Self::DEFAULT_BOUND_BITS,
            },
            blocks: BlockPolicy::Doubling,
            output_check: 0,
            state: ScreeningState {
                millibits: 0,
                failures: 0,
            },
        }
    }

    /// As [`Self::new`] with a seed drawn from the operating system, so the bound holds for every
    /// input. The seed is recorded in the configuration and in the result.
    pub fn from_entropy() -> Self {
        use rand::RngCore;
        Self {
            seed_source: SeedSource::Entropy,
            ..Self::new(rand::rngs::OsRng.next_u64())
        }
    }

    /// This configuration with the field's test evidence filled in.
    pub(crate) fn resolved<F: KnownOrder>(self) -> Self {
        let a = atom::<F>();
        let bits = ((1.0 - a) / a).log2();
        Self {
            state: ScreeningState {
                millibits: if bits > 0.0 {
                    (bits * 1024.0).floor().min(u32::MAX as f64) as u32
                } else {
                    0
                },
                failures: 0,
            },
            ..self
        }
    }

    /// This configuration for batch `index` of a call in which `failures` blocks yielded a pivot.
    pub(crate) fn for_batch(self, index: u64, failures: u64) -> Self {
        Self {
            seed: split_mix(self.seed ^ split_mix(index)),
            state: ScreeningState {
                failures,
                ..self.state
            },
            ..self
        }
    }

    /// The whole-call bound this configuration states: `2^-bound_bits`, or `1` under a fixed
    /// strength.
    pub fn run_bound(&self) -> f64 {
        match self.policy {
            ZeroTestPolicy::FailureIndexed { bound_bits } => {
                0.5_f64.powi(bound_bits.min(i32::MAX as u32) as i32)
            }
            ZeroTestPolicy::Fixed { .. } => 1.0,
        }
    }

    /// Zero residuals for the next block when `failures` blocks have yielded a pivot, or `None`
    /// when the block must be reduced exactly.
    fn strength(&self, failures: u64) -> Option<u32> {
        match self.policy {
            ZeroTestPolicy::Fixed { zero_tests } => Some(zero_tests),
            ZeroTestPolicy::FailureIndexed { bound_bits } => {
                failure_indexed_strength(self.state.millibits, bound_bits, failures)
            }
        }
    }
}

/// The least `t` with `t * millibits / 1024 >= bound_bits + log2(j (j + 1))` for `j = failures + 1`,
/// or `None` if that exceeds [`MAX_ZERO_TESTS`].
///
/// One zero residual of a block with a row outside the pivot span has probability at most
/// `a / (1 - a)` given the earlier ones (the partition sum of [`per_block_bound`], bounded term by
/// term), so `t` of them have probability at most `2^-bound_bits / (j (j + 1))`. Summed over `j`
/// that telescopes to `2^-bound_bits`.
pub fn failure_indexed_strength(millibits: u32, bound_bits: u32, failures: u64) -> Option<u32> {
    if millibits == 0 {
        return None;
    }
    let j = failures as f64 + 1.0;
    // One millibit of slack covers the rounding of the two logarithms.
    let index_millibits = ((j.log2() + (j + 1.0).log2()) * 1024.0).ceil() as u64 + 1;
    let needed = u64::from(bound_bits) * 1024 + index_millibits;
    let tests = needed.div_ceil(u64::from(millibits));
    (tests <= u64::from(MAX_ZERO_TESTS)).then_some(tests as u32)
}

/// SplitMix64's finalizer, to spread `(seed, batch)` over the seed space.
fn split_mix(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// What screening did. Zero throughout on the exact route.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct MonteCarloStatistics {
    /// Batches that were screened.
    pub batches: usize,
    /// Pair rows taken as pivots unreduced, each the first monic row at its lead.
    pub promoted_rows: usize,
    /// Nonzero pair rows offered to screening: the ones not promoted.
    pub screened_rows: usize,
    /// Rows left for exact elimination because their block needed more than [`MAX_ZERO_TESTS`].
    pub unscreened_rows: usize,
    /// Blocks screened.
    pub blocks: usize,
    /// Blocks that yielded a pivot: the failed tests the whole-call bound is indexed by.
    pub failed_blocks: usize,
    /// The most zero residuals any block was tested to.
    pub strongest_test: u32,
    /// Blocks closed by zero residuals, their remaining rows discarded.
    pub discarded_blocks: usize,
    /// Blocks whose every row became a pivot, which needs no test and carries no risk.
    pub exhausted_blocks: usize,
    /// Random combinations reduced.
    pub combinations: usize,
    /// Of those, the ones that reduced to zero: the zero rows this route still reduces in full.
    pub zero_combinations: usize,
    /// Rows ruled zero without being reduced: screened rows minus the pivots they yielded.
    pub rows_ruled_zero: usize,
    /// New pivots, one per nonzero combination.
    pub pivots: usize,
    /// Coefficient products: combination building plus reduction against pivots.
    pub products: usize,
}

impl MonteCarloStatistics {
    pub(crate) fn record(&mut self, other: &Self) {
        self.batches += other.batches;
        self.promoted_rows += other.promoted_rows;
        self.screened_rows += other.screened_rows;
        self.unscreened_rows += other.unscreened_rows;
        self.blocks += other.blocks;
        self.failed_blocks += other.failed_blocks;
        self.strongest_test = self.strongest_test.max(other.strongest_test);
        self.discarded_blocks += other.discarded_blocks;
        self.exhausted_blocks += other.exhausted_blocks;
        self.combinations += other.combinations;
        self.zero_combinations += other.zero_combinations;
        self.rows_ruled_zero += other.rows_ruled_zero;
        self.pivots += other.pivots;
        self.products = self.products.saturating_add(other.products);
    }
}

/// `alpha^t / prod_{k=1..t} (1 - alpha^k)`: the sum of `alpha^(r_1 + ... + r_t)` over the
/// non-increasing residual ranks `r_1 >= ... >= r_t >= 1` at which a wrong block's zero tests fall.
pub fn per_block_bound(atom: f64, zero_tests: u32) -> f64 {
    let mut bound = 1.0_f64;
    for k in 1..=zero_tests as i32 {
        bound *= atom / (1.0 - atom.powi(k));
    }
    bound.min(1.0)
}

/// The largest probability `F::random` assigns one element.
///
/// Prime fields and characteristic-two fields sample uniformly; an extension of odd characteristic
/// reduces each of its `k` coefficient words mod `p`, so its atom is `(ceil(2^64/p)/2^64)^k`.
pub fn atom<F: KnownOrder>() -> f64 {
    let as_f64 = |limbs: &[u64]| {
        limbs.iter().rev().fold(0.0_f64, |acc, &limb| {
            acc * 18_446_744_073_709_551_616.0 + limb as f64
        })
    };
    let q = as_f64(F::order_limbs());
    let p_limbs = F::characteristic_limbs();
    if F::order_limbs() == p_limbs || p_limbs == [2] {
        return 1.0 / q;
    }
    let p = as_f64(p_limbs);
    let degree = (q.ln() / p.ln()).round() as i32;
    let p_word = p_limbs[0] as u128;
    let word = (1u128 << 64).div_ceil(p_word) as f64 / 18_446_744_073_709_551_616.0;
    word.powi(degree)
}

/// Screen one matrix in place: replace each screened block by its pivots and zero rows.
///
/// The matrix keeps its row count and provenance; a replaced row is a combination of its block's
/// original rows reduced against reducers and earlier pivots, so the row space can only shrink, and
/// it shrinks only on a wrong discard.
pub(crate) fn screen<const N: usize, F: FiniteField>(
    matrix: &mut MacaulayMatrix<N, F>,
    configuration: &MonteCarloZeros,
) -> MonteCarloStatistics {
    const NONE: usize = usize::MAX;
    let rows = matrix.num_rows();
    let columns = matrix.num_columns();
    let mut statistics = MonteCarloStatistics {
        batches: 1,
        ..MonteCarloStatistics::default()
    };

    // Reducers seed the pivot table. A reducer whose column is taken, or that is not monic, does
    // not: it stays in place for exact elimination, which keeps every reducer row nonzero for the
    // structured path.
    let mut pivot = vec![NONE; columns];
    let monic_lead = |index: usize| {
        let row = matrix.matrix().row(index);
        row.leading_column()
            .filter(|_| row.leading_coefficient() == Some(F::ONE))
    };
    for (index, origin) in matrix.row_origins().iter().enumerate() {
        if origin.kind == RowKind::Reducer {
            if let Some(lead) = monic_lead(index).filter(|&lead| pivot[lead] == NONE) {
                pivot[lead] = index;
            }
        }
    }
    // #1322: the first monic pair row at a lead no pivot holds is a pivot as it stands, and is left
    // in place unreduced. Only the rest are screened. Without this each such row costs a whole
    // combination, and they are most of a batch's rank: 1,437 of MQ10's 1,687 pivots.
    let mut screened: Vec<usize> = Vec::new();
    for (index, origin) in matrix.row_origins().iter().enumerate() {
        if origin.kind == RowKind::Reducer || matrix.matrix().row(index).is_zero() {
            continue;
        }
        match monic_lead(index).filter(|&lead| pivot[lead] == NONE) {
            Some(lead) => {
                pivot[lead] = index;
                statistics.promoted_rows += 1;
            }
            None => screened.push(index),
        }
    }
    statistics.screened_rows = screened.len();
    if screened.is_empty() {
        return statistics;
    }

    let mut block_rows = match configuration.blocks {
        BlockPolicy::Doubling => BlockPolicy::DOUBLING_START,
        BlockPolicy::Sqrt => (screened.len() as f64).sqrt().ceil() as usize,
        BlockPolicy::Fixed(rows) => rows,
    }
    .max(1);
    let mut rng = StdRng::seed_from_u64(configuration.seed);
    let mut fresh: Vec<SparseRow<F>> = Vec::new();
    // Where each block's rows go: (destination row, index into `fresh` or NONE for zero).
    let mut writes: Vec<(usize, usize)> = Vec::new();
    let mut cells = vec![F::ZERO; columns];

    let mut start = 0;
    while start < screened.len() {
        let block = &screened[start..screened.len().min(start.saturating_add(block_rows))];
        start += block.len();
        // The strength is fixed before the block's first draw, from what earlier blocks did.
        let failures = configuration.state.failures + statistics.failed_blocks as u64;
        let Some(zero_tests) = configuration.strength(failures) else {
            statistics.unscreened_rows += block.len();
            continue;
        };
        statistics.blocks += 1;
        statistics.strongest_test = statistics.strongest_test.max(zero_tests);
        let first_fresh = fresh.len();
        let mut zeros = 0;
        while zeros < zero_tests && fresh.len() - first_fresh < block.len() {
            statistics.combinations += 1;
            let mut lowest = columns;
            for &index in block {
                let row = matrix.matrix().row(index);
                let lambda = F::random(&mut rng);
                if lambda.is_zero() {
                    continue;
                }
                statistics.products += row.nonzeros();
                for &(column, value) in row.entries() {
                    cells[column] += lambda * value;
                }
                lowest = lowest.min(row.leading_column().unwrap_or(columns));
            }
            for column in lowest..columns {
                let factor = cells[column];
                if factor.is_zero() || pivot[column] == NONE {
                    continue;
                }
                let source = pivot[column];
                let reducer = if source < rows {
                    matrix.matrix().row(source)
                } else {
                    &fresh[source - rows]
                };
                statistics.products += reducer.nonzeros();
                for &(c, value) in reducer.entries() {
                    cells[c] -= factor * value;
                }
            }
            let mut residual = SparseRow::from_dense(&cells);
            cells[lowest..].iter_mut().for_each(|cell| *cell = F::ZERO);
            if residual.is_zero() {
                statistics.zero_combinations += 1;
                zeros += 1;
                continue;
            }
            residual.normalize();
            let lead = residual.leading_column().expect("nonzero residual");
            debug_assert_eq!(
                pivot[lead], NONE,
                "a reduced residual leads at a free column"
            );
            pivot[lead] = rows + fresh.len();
            fresh.push(residual);
        }
        let found = fresh.len() - first_fresh;
        statistics.pivots += found;
        statistics.failed_blocks += usize::from(found > 0);
        if found == 0 && configuration.blocks == BlockPolicy::Doubling {
            block_rows = block_rows.saturating_mul(2);
        }
        statistics.rows_ruled_zero += block.len() - found;
        if found == block.len() {
            statistics.exhausted_blocks += 1;
        } else {
            statistics.discarded_blocks += 1;
        }
        for (offset, &destination) in block.iter().enumerate() {
            let source = if offset < found {
                first_fresh + offset
            } else {
                NONE
            };
            writes.push((destination, source));
        }
    }

    let mut fresh: Vec<Option<SparseRow<F>>> = fresh.into_iter().map(Some).collect();
    let target = matrix.matrix_mut().rows_mut();
    for (destination, source) in writes {
        target[destination] = if source == NONE {
            SparseRow::zero()
        } else {
            fresh[source].take().expect("each pivot is written once")
        };
    }
    statistics
}

#[cfg(test)]
mod tests {
    use super::{
        atom, failure_indexed_strength, per_block_bound, BlockPolicy, MonteCarloZeros,
        ZeroTestPolicy, MAX_ZERO_TESTS,
    };
    use crate::{
        fields::{PrimeFieldElement64, Zp2147483647},
        grobner::{
            benchmark_systems::{cyclic, eco, katsura},
            f4::{
                f4_monte_carlo, f4_reported, f4_with_options, BatchOrder, F4Error, F4Options,
                F4Reduction, F4Verification, GradedEngine, ReductionStrategy,
            },
            probabilistic::{OutputCheckOutcome, ProbabilisticRoute, SeedSource},
        },
        linalg::Backend,
        poly::MonomialOrder,
        KnownOrder, MultivariatePolynomial,
    };

    type F = Zp2147483647;
    type Goldilocks = PrimeFieldElement64<18446744069414584321>;
    const ORDERS: [MonomialOrder; 3] = [
        MonomialOrder::Lexicographic,
        MonomialOrder::GradedLexicographic,
        MonomialOrder::GradedReverseLexicographic,
    ];
    const SEEDS: [u64; 3] = [1, 0x1184, u64::MAX];

    fn parse<const N: usize, G: KnownOrder>(
        names: [&str; N],
        strings: &[&str],
    ) -> Vec<MultivariatePolynomial<N, G>> {
        strings
            .iter()
            .map(|s| MultivariatePolynomial::parse(s, names).unwrap())
            .collect()
    }

    fn corpus() -> Vec<Vec<MultivariatePolynomial<3, F>>> {
        let names = ["x", "y", "z"];
        [
            &["x^2 + y", "x^2 + z"][..],
            &["x + y + z", "x*y + x*z + y*z", "x*y*z - 1"],
            &["x^2*y + x", "x*y^2 + y"],
            &["x^3 - 2*x*y", "x^2*y - 2*y^2 + x"],
            &["x*z - y^2", "x^3 - z^2"],
            &["x^3 - y", "x^2 - z", "x - y*z", "y^2 - 1"],
            &["x^2 + y^2 + z^2", "x*y + y*z"],
            &["x^2 + y + 1", "y^2 + z + 2", "z^2 + x + 3"],
            &["x^2 + y", "x^2 + z", "x^2 + y + z"],
            &["x + y", "3*x + 3*y", "y^2 - 1"],
            &["x", "x - 1"],
        ]
        .iter()
        .map(|strings| parse(names, strings))
        .collect()
    }

    fn mc(options: &F4Options, configuration: MonteCarloZeros) -> F4Options {
        F4Options {
            verification: F4Verification {
                monte_carlo: Some(configuration),
                ..options.verification
            },
            ..options.clone()
        }
    }

    /// The Monte Carlo basis, which must equal `expected`, and its screening counts.
    fn agrees<const N: usize, G: KnownOrder>(
        system: &[MultivariatePolynomial<N, G>],
        order: MonomialOrder,
        options: &F4Options,
        configuration: MonteCarloZeros,
        expected: &[MultivariatePolynomial<N, G>],
    ) -> super::MonteCarloStatistics {
        let result = f4_monte_carlo(system, order, &mc(options, configuration)).unwrap();
        assert_eq!(
            result.basis,
            expected,
            "{configuration:?} under {}",
            order.name()
        );
        result.statistics.monte_carlo
    }

    #[test]
    fn test_the_bound_is_the_partition_sum() {
        let alpha = 1.0 / 2_147_483_647.0;
        let two = per_block_bound(alpha, 2);
        let closed = alpha * alpha / ((1.0 - alpha) * (1.0 - alpha * alpha));
        assert!((two / closed - 1.0).abs() < 1e-12);
        assert!((two / 2.168_404e-19 - 1.0).abs() < 1e-5, "{two}");
        assert_eq!(per_block_bound(alpha, 0), 1.0);
        assert!(per_block_bound(alpha, 3) < two * alpha * 1.000_001);
        // Small fields: the bound is honest, and large enough to say the mode is pointless there.
        assert!(per_block_bound(0.5, 2) > 0.5);
        assert_eq!(atom::<F>(), alpha);
        assert_eq!(atom::<Goldilocks>(), 1.0 / 18_446_744_069_414_584_321.0);
    }

    #[test]
    fn test_exact_entry_points_refuse_the_mode() {
        let system = katsura::<3, F>();
        let order = MonomialOrder::GradedReverseLexicographic;
        let options = mc(&F4Options::conventional(), MonteCarloZeros::new(1));
        let refused = |error: F4Error| matches!(error, F4Error::InvalidOptions { .. });
        assert!(refused(
            f4_with_options(&system, order, &options).unwrap_err()
        ));
        assert!(refused(
            f4_reported(&system, order, &options).0.unwrap_err()
        ));
        let adaptive = F4Options {
            reduction: F4Reduction {
                graded_engine: GradedEngine::Adaptive,
                ..options.reduction
            },
            ..options.clone()
        };
        assert!(refused(
            f4_with_options(&system, order, &adaptive).unwrap_err()
        ));
        assert!(refused(
            f4_monte_carlo(&system, order, &F4Options::conventional()).unwrap_err()
        ));
    }

    #[test]
    fn test_the_basis_is_the_exact_one_on_the_corpus() {
        let presets = [
            F4Options::conventional(),
            F4Options::baseline(),
            F4Options {
                reduction: F4Reduction {
                    strategy: ReductionStrategy::Unstructured,
                    elimination: Backend::Sparse,
                    ..F4Reduction::conventional()
                },
                ..F4Options::conventional()
            },
            F4Options {
                reduction: F4Reduction {
                    batch_order: BatchOrder::FaugereLachartre,
                    ..F4Reduction::conventional()
                },
                ..F4Options::conventional()
            },
            F4Options {
                reduction: F4Reduction {
                    reduce_batch_rows: false,
                    ..F4Reduction::conventional()
                },
                ..F4Options::conventional()
            },
        ];
        for system in corpus() {
            for order in ORDERS {
                let (expected, _) =
                    f4_with_options(&system, order, &F4Options::conventional()).unwrap();
                for options in &presets {
                    for seed in SEEDS {
                        for blocks in [
                            BlockPolicy::Doubling,
                            BlockPolicy::Sqrt,
                            BlockPolicy::Fixed(1),
                            BlockPolicy::Fixed(3),
                            BlockPolicy::Fixed(usize::MAX),
                        ] {
                            let configuration = MonteCarloZeros {
                                blocks,
                                ..MonteCarloZeros::new(seed)
                            };
                            agrees(&system, order, options, configuration, &expected);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn test_the_basis_is_the_exact_one_on_the_benchmark_families() {
        fn check<const N: usize>(system: Vec<MultivariatePolynomial<N, F>>, name: &str) {
            for order in [
                MonomialOrder::GradedReverseLexicographic,
                MonomialOrder::GradedLexicographic,
            ] {
                let (expected, exact) =
                    f4_with_options(&system, order, &F4Options::conventional()).unwrap();
                for seed in SEEDS {
                    let counts = agrees(
                        &system,
                        order,
                        &F4Options::conventional(),
                        MonteCarloZeros::new(seed),
                        &expected,
                    );
                    // Reduced batch rows are unique, so both routes see the same matrices and
                    // the rows ruled zero are exactly the rows the exact route reduced to zero.
                    assert_eq!(counts.rows_ruled_zero, exact.zero_rows, "{name}");
                    assert_eq!(counts.unscreened_rows, 0, "{name}");
                    assert!(counts.blocks > 0, "{name}");
                    // #1322: a batch's first row at each pair lcm is a pivot without a test, so
                    // the pivots screening pays a combination for are fewer than those it skips.
                    assert!(counts.promoted_rows > counts.pivots, "{name}: {counts:?}");
                }
            }
        }
        check(katsura::<4, F>(), "katsura-4");
        check(katsura::<5, F>(), "katsura-5");
        check(cyclic::<4, F>(), "cyclic-4");
        check(cyclic::<5, F>(), "cyclic-5");
        check(eco::<6, F>(), "eco-6");
    }

    #[test]
    fn test_a_seed_reproduces_the_counts_and_seeds_differ() {
        let system = katsura::<5, F>();
        let order = MonomialOrder::GradedReverseLexicographic;
        let run = |seed| {
            let options = mc(&F4Options::conventional(), MonteCarloZeros::new(seed));
            f4_monte_carlo(&system, order, &options).unwrap()
        };
        let (first, again, other) = (run(3), run(3), run(4));
        assert_eq!(first.statistics.monte_carlo, again.statistics.monte_carlo);
        assert_eq!(first.guarantee, again.guarantee);
        assert_eq!(first.basis, other.basis);
        // What the bound rests on does not depend on the draws once no block fails.
        let (a, b) = (first.statistics.monte_carlo, other.statistics.monte_carlo);
        assert_eq!(
            (a.blocks, a.pivots, a.rows_ruled_zero),
            (b.blocks, b.pivots, b.rows_ruled_zero)
        );
        assert_eq!(first.guarantee.run_bound, 0.5_f64.powi(32));
        assert_eq!(first.guarantee.wrong_output_bound(), 0.5_f64.powi(32));
        assert_eq!(first.guarantee.route, ProbabilisticRoute::ConventionalF4);
        assert_eq!(
            (first.guarantee.seed, first.guarantee.seed_source),
            (3, SeedSource::Fixed)
        );
        assert_eq!(first.guarantee.failures, a.failed_blocks as u64);
        assert!(a.failed_blocks > 0 && a.strongest_test == 2, "{a:?}");
        assert!(!first.guarantee.certified);
    }

    /// A seed from the operating system is recorded, reported as such, and gives the exact basis.
    #[test]
    fn test_an_entropy_seed_is_recorded_in_the_guarantee() {
        let system = katsura::<4, F>();
        let order = MonomialOrder::GradedReverseLexicographic;
        let (expected, _) = f4_with_options(&system, order, &F4Options::conventional()).unwrap();
        let configuration = MonteCarloZeros::from_entropy();
        assert_eq!(configuration.seed_source, SeedSource::Entropy);
        let result = f4_monte_carlo(
            &system,
            order,
            &mc(&F4Options::conventional(), configuration),
        )
        .unwrap();
        assert_eq!(result.basis, expected);
        assert_eq!(result.guarantee.seed, configuration.seed);
        assert_eq!(result.guarantee.seed_source, SeedSource::Entropy);
    }

    /// The strength steps up exactly where one more failure would break the telescoping sum, at
    /// both panel field sizes, and a field too small to test is not screened.
    #[test]
    fn test_strengths_follow_the_failure_index() {
        let millibits = |a: f64| (((1.0 - a) / a).log2() * 1024.0).floor() as u32;
        let (small, large) = (millibits(atom::<F>()), millibits(atom::<Goldilocks>()));
        // 2^31 - 1 at 2^-30: two zeros while j (j + 1) <= 2^32, three after.
        assert_eq!(failure_indexed_strength(small, 30, 0), Some(2));
        assert_eq!(failure_indexed_strength(small, 30, 60_000), Some(2));
        assert_eq!(failure_indexed_strength(small, 30, 70_000), Some(3));
        // A 64-bit prime at 2^-32: one zero, then two.
        assert_eq!(failure_indexed_strength(large, 32, 0), Some(1));
        assert_eq!(failure_indexed_strength(large, 32, 60_000), Some(1));
        assert_eq!(failure_indexed_strength(large, 32, 70_000), Some(2));
        assert_eq!(failure_indexed_strength(large, 64, 0), Some(2));

        // The allocation is sound: each block's partition-sum bound is within its share, so the
        // shares sum to at most the stated bound over any number of failures.
        for (a, m, bits) in [
            (atom::<F>(), small, 30),
            (atom::<Goldilocks>(), large, 32),
            (1.0 / 32003.0, millibits(1.0 / 32003.0), 32),
        ] {
            let delta = 0.5_f64.powi(bits as i32);
            for failures in [0u64, 1, 9, 123, 45_999, 65_535, 65_536, 1 << 20, 1 << 40] {
                let t = failure_indexed_strength(m, bits, failures).unwrap();
                let j = failures as f64 + 1.0;
                assert!(
                    per_block_bound(a, t) <= delta / (j * (j + 1.0)),
                    "{a} {failures}"
                );
            }
        }

        assert_eq!(failure_indexed_strength(0, 32, 0), None);
        // One bit per test at q = 3: 32 bits, one for j (j + 1) = 2, and the rounding slack.
        assert_eq!(failure_indexed_strength(1024, 32, 0), Some(34));
        assert_eq!(failure_indexed_strength(1, 32, 0), None);
        assert!(failure_indexed_strength(small, 32 * MAX_ZERO_TESTS, 0).is_none());
    }

    /// A fixed strength states no whole-call bound, and still returns the exact basis here.
    #[test]
    fn test_a_fixed_strength_states_no_bound() {
        let system = katsura::<5, F>();
        let order = MonomialOrder::GradedReverseLexicographic;
        let (expected, _) = f4_with_options(&system, order, &F4Options::conventional()).unwrap();
        for zero_tests in [1, 2, 5] {
            let configuration = MonteCarloZeros {
                policy: ZeroTestPolicy::Fixed { zero_tests },
                ..MonteCarloZeros::new(9)
            };
            let options = mc(&F4Options::conventional(), configuration);
            let result = f4_monte_carlo(&system, order, &options).unwrap();
            assert_eq!(result.basis, expected);
            assert_eq!(result.guarantee.run_bound, 1.0);
            assert_eq!(result.statistics.monte_carlo.strongest_test, zero_tests);
        }
    }

    /// A bound no number of tests under the limit reaches leaves every block to exact elimination.
    #[test]
    fn test_an_unreachable_bound_screens_nothing() {
        let system = katsura::<5, F>();
        let order = MonomialOrder::GradedReverseLexicographic;
        let (expected, _) = f4_with_options(&system, order, &F4Options::conventional()).unwrap();
        let configuration = MonteCarloZeros {
            policy: ZeroTestPolicy::FailureIndexed {
                bound_bits: 32 * MAX_ZERO_TESTS,
            },
            ..MonteCarloZeros::new(9)
        };
        let counts = agrees(
            &system,
            order,
            &F4Options::conventional(),
            configuration,
            &expected,
        );
        assert_eq!(counts.unscreened_rows, counts.screened_rows);
        assert_eq!((counts.blocks, counts.combinations), (0, 0));
    }

    /// Fault injection: zero tests discard every block untested. The basis loses relations, its
    /// stated bound is 1, and certification refuses it.
    #[test]
    fn test_a_wrong_zero_is_caught_by_certification() {
        let system = katsura::<4, F>();
        let order = MonomialOrder::GradedReverseLexicographic;
        let (expected, _) = f4_with_options(&system, order, &F4Options::conventional()).unwrap();
        let blind = MonteCarloZeros {
            policy: ZeroTestPolicy::Fixed { zero_tests: 0 },
            ..MonteCarloZeros::new(1)
        };
        let wrong = f4_monte_carlo(&system, order, &mc(&F4Options::conventional(), blind)).unwrap();
        assert_ne!(wrong.basis, expected);
        assert_eq!(wrong.guarantee.wrong_output_bound(), 1.0);
        assert!(wrong.statistics.monte_carlo.discarded_blocks > 0);

        let checked = F4Options {
            verification: F4Verification {
                certify: true,
                ..F4Verification::default()
            },
            ..F4Options::conventional()
        };
        assert!(matches!(
            f4_monte_carlo(&system, order, &mc(&checked, blind)),
            Err(F4Error::CertificationFailed { .. })
        ));
        let honest =
            f4_monte_carlo(&system, order, &mc(&checked, MonteCarloZeros::new(1))).unwrap();
        assert_eq!(honest.basis, expected);
        assert!(honest.guarantee.certified);
        assert_eq!(honest.guarantee.wrong_output_bound(), 0.0);
    }

    /// Fault injection against the output check: it rejects the basis that lost relations, the
    /// call returns the exact one and says so, and an honest run is accepted with the tighter
    /// bound.
    #[test]
    fn test_a_wrong_zero_is_caught_by_the_output_check() {
        let system = katsura::<4, F>();
        let order = MonomialOrder::GradedReverseLexicographic;
        let (expected, _) = f4_with_options(&system, order, &F4Options::conventional()).unwrap();
        let blind = MonteCarloZeros {
            policy: ZeroTestPolicy::Fixed { zero_tests: 0 },
            output_check: 1,
            ..MonteCarloZeros::new(1)
        };
        let rerun = f4_monte_carlo(&system, order, &mc(&F4Options::conventional(), blind)).unwrap();
        assert_eq!(rerun.basis, expected);
        assert_eq!(
            rerun.guarantee.output_check,
            OutputCheckOutcome::RejectedThenExact { repetitions: 1 }
        );
        assert!(rerun.guarantee.is_exact());
        assert_eq!(rerun.statistics.monte_carlo.blocks, 0);

        let honest = MonteCarloZeros {
            output_check: 2,
            ..MonteCarloZeros::new(1)
        };
        let checked =
            f4_monte_carlo(&system, order, &mc(&F4Options::conventional(), honest)).unwrap();
        assert_eq!(checked.basis, expected);
        assert_eq!(
            checked.guarantee.output_check,
            OutputCheckOutcome::Accepted { repetitions: 2 }
        );
        assert!(checked.guarantee.wrong_output_bound() < 0.5_f64.powi(61));
    }
}
