//! Block elimination of a Macaulay matrix, and the arrangements it was measured against.
//!
//! Symbolic preprocessing produces two kinds of row, and they play opposite roles: a pair row is
//! the work, a reducer multiple is the machinery that reduces it. The reducer multiples also come
//! with a property the elimination would otherwise have to discover.
//!
//! > **Reducer-block invariant.** Every reducer multiple has a distinct leading monomial, and no
//! > reducer multiple leads with a pair's lcm.
//!
//! Symbolic preprocessing establishes both halves. A reducer is added for a monomial `u` only when
//! `u` is not yet covered, and adding it covers `u`, so no monomial acquires two reducers; and every
//! pair lcm is seeded as covered before the closure starts, so no lcm acquires a reducer at all.
//! Pair rows lead with their pair's lcm, and nothing else does.
//!
//! Macaulay columns descend under the monomial order, so a row's leading column is its leading
//! monomial. Arranging the reducer rows first, ascending by leading column, therefore makes the
//! upper-left block unit upper triangular *by construction*, and
//! [`reduce_rows_against_pivots_with`] can take those pivots as given.
//!
//! The invariant is checked rather than trusted — see [`check_reducer_block`]. A duplicated leading
//! column would make block elimination drop a relation, which is a wrong answer that looks like a
//! right one.
//!
//! [`BlockPlan`] exists because the lever here is the row *arrangement*, not the elimination
//! function: an upper block that is already echelon is left alone by a full `row_echelon` too, so
//! the split-aware function on its own saves only the pivot-discovery scan. Keeping every
//! arrangement callable is what let the choice be made by measurement rather than by argument.

use std::collections::HashMap;

#[cfg(doc)]
use crate::linalg::echelon::reduce_rows_against_pivots_with;
use crate::{
    grobner::f4::{macaulay::MacaulayMatrix, symbolic::RowKind},
    linalg::{
        echelon::{reduce_rows_against_pivots_tuned, row_echelon_tuned, Backend},
        lane::{wide::WideLane, Lane},
        sparse::{back_substitute_pivots_stoppable, EliminationStatistics, SparseMatrix},
        Halt, Stop,
    },
    FiniteField,
};

/// How a Macaulay matrix's rows are arranged, and what is then done to them.
///
/// Four arrangements rather than two, because "block elimination wins" decomposes into claims that
/// have to be separable to be measured — whether the arrangement helps, whether the split-aware
/// elimination helps on top of it, and whether making the block an identity helps further. Two of
/// the four were measured and kept only as the evidence that rejected them; see §7.1 of
/// `docs/MILESTONE-F4-OPTIMIZATION.md` and `examples/f4_blocks.rs`, which reproduces the numbers.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum BlockPlan {
    /// The rows in the order preprocessing produced them, one echelon pass. The baseline.
    #[default]
    Baseline,

    /// Reducer rows first, then one echelon pass over everything.
    ///
    /// The control. The reducer block is already echelon, so a full pass performs no row operation
    /// on it either — and measured counters confirm this plan is indistinguishable from
    /// [`BlockPlan::ReducersFirstBlock`] in row operations and peak nonzeros on every instance.
    /// That is what establishes the lever as the arrangement rather than the function.
    ReducersFirstEchelon,

    /// Reducer rows first, taken as pivots without a pivot scan and without being touched.
    ///
    /// What [`crate::grobner::ReductionStrategy::Structured`] selects.
    ReducersFirstBlock,

    /// As [`BlockPlan::ReducersFirstBlock`], with the reducer block interreduced first.
    ///
    /// Makes the upper-left block the identity on its own columns, so a pair row needs one
    /// subtraction per reducer column instead of a chain of them — at the cost of filling in the
    /// reducer block, which the other plans never touch. **Measured and rejected**: the fill-in
    /// costs more than the shorter chains save, end to end and on replayed batches alike.
    InterreducedBlock,
}

/// What a block elimination did.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct BlockOutcome {
    /// The elimination's own counters, with any preparatory work folded in.
    pub statistics: EliminationStatistics,

    /// Pivots established without a single row operation: the reducer block.
    pub free_pivots: usize,

    /// Rows the back-substitution pass examined, or `None` when it did not run.
    ///
    /// Distinguishes "the pass was off" from "the pass ran and found nothing to do", which are the
    /// two readings of a zero and mean opposite things about whether #477's debt exists.
    pub back_substituted_rows: Option<usize>,
}

/// Whether a batch elimination leaves its rows merely echelon, or reduced.
///
/// The lever #477 is about. Echelon is enough to *extract* candidates — a row's leading column is
/// the same either way, so the selection cannot change — but it leaves every candidate carrying
/// entries in other pivots' columns, i.e. reducible monomials in its tail. That debt accumulates
/// over every batch and is paid once at the end, by final interreduction, as a matrix two orders
/// of magnitude larger in cells than the comparand's.
///
/// Reducing here is not free, and the arithmetic does not say which way it goes: the batch matrices
/// are much larger than the one final interreduction builds, back-substitution is quadratic in the
/// rows whatever the sparsity (#168), and [`BlockPlan::InterreducedBlock`] was already measured and
/// rejected for filling in the reducer block — which is the same fill-in, paid before the
/// elimination instead of after it.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum RowForm {
    /// Leave the rows in echelon form. The shipped behaviour.
    #[default]
    Echelon,

    /// Clear every pivot column from every other row after the plan's elimination.
    ///
    /// Applies to whichever [`BlockPlan`] ran, including the ones that take the reducer block as
    /// given: the pass is a second sweep over the result, not a different elimination.
    Reduced,
}

/// Why a reducer block was not the triangular prefix block elimination relies on.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BlockViolation {
    /// A reducer row was zero, so it carries no pivot.
    ZeroRow { row: usize },

    /// A reducer row's leading coefficient was not one.
    UnnormalizedPivot { row: usize },

    /// Two reducer rows led with the same column.
    DuplicateLead {
        first: usize,
        second: usize,
        column: usize,
    },

    /// A reducer row led with a later column than the next one, so the prefix is not triangular.
    OutOfOrder { row: usize },

    /// A pair row led with a column a reducer row owns.
    ///
    /// Not a precondition of [`reduce_rows_against_pivots_with`] — such a row would simply be
    /// reduced — but a violation of the reducer-block invariant, and therefore of the reason the
    /// block is triangular without being made so.
    PairRowSharesAReducerLead { row: usize, column: usize },
}

/// Check the structure [`BlockPlan::ReducersFirstBlock`] relies on, as a value rather than a panic.
///
/// A function rather than only an assertion because `cargo test --release` has to be able to check
/// it: a `debug_assert` is compiled out of exactly the profile the milestone measures in.
pub fn check_reducer_block<F: FiniteField>(
    matrix: &SparseMatrix<F>,
    split: usize,
) -> Result<(), BlockViolation> {
    let mut leads: Vec<usize> = Vec::with_capacity(split);
    for row in 0..split {
        let sparse = matrix.row(row);
        let Some(column) = sparse.leading_column() else {
            return Err(BlockViolation::ZeroRow { row });
        };
        if sparse.leading_coefficient() != Some(F::ONE) {
            return Err(BlockViolation::UnnormalizedPivot { row });
        }
        if let Some(&previous) = leads.last() {
            if previous == column {
                return Err(BlockViolation::DuplicateLead {
                    first: row - 1,
                    second: row,
                    column,
                });
            }
            if previous > column {
                return Err(BlockViolation::OutOfOrder { row });
            }
        }
        leads.push(column);
    }

    for row in split..matrix.num_rows() {
        if let Some(column) = matrix.row(row).leading_column() {
            if leads.binary_search(&column).is_ok() {
                return Err(BlockViolation::PairRowSharesAReducerLead { row, column });
            }
        }
    }

    Ok(())
}

/// Eliminate a Macaulay matrix under the given plan.
///
/// # Panics
/// In a debug build, if the reducer block violates [`check_reducer_block`]. In any build,
/// [`reduce_rows_against_pivots_with`] rejects a duplicated or unnormalized pivot itself, so the
/// case that would give a wrong answer is refused either way.
///
/// # Errors
/// The live entry count that crossed `max_nonzeros`, as the elimination functions report it.
pub fn eliminate<const N: usize, F: FiniteField>(
    plan: BlockPlan,
    backend: Backend,
    matrix: &mut MacaulayMatrix<N, F>,
    max_nonzeros: usize,
) -> Result<BlockOutcome, usize> {
    eliminate_to(plan, RowForm::Echelon, backend, matrix, max_nonzeros)
}

/// [`eliminate`], with the row form the result is left in chosen by the caller.
///
/// # Panics
/// As [`eliminate`].
///
/// # Errors
/// The live entry count that crossed `max_nonzeros`, from either pass.
pub fn eliminate_to<const N: usize, F: FiniteField>(
    plan: BlockPlan,
    form: RowForm,
    backend: Backend,
    matrix: &mut MacaulayMatrix<N, F>,
    max_nonzeros: usize,
) -> Result<BlockOutcome, usize> {
    eliminate_to_in(
        plan,
        form,
        backend,
        None,
        false,
        matrix,
        max_nonzeros,
        Stop::NEVER,
    )
    .map_err(Halt::entries)
}

/// The lane a forward pass against the reducer block runs in: a word lane (#1183, #1409) or the
/// 9-limb lane (#1817).
pub(crate) enum ForwardLane<'a, F> {
    Word(&'a Lane<F>),
    Wide(&'a WideLane<F>),
}

impl<F> Clone for ForwardLane<'_, F> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<F> Copy for ForwardLane<'_, F> {}

/// [`eliminate_to`], with the forward pass against the reducer block run in `lane` when one is
/// given (#1183). The lane reproduces [`Backend::Adaptive`]'s rows entry for entry, so a caller
/// passes one only under that backend.
///
/// # Panics
/// As [`eliminate`].
///
/// # Errors
/// As [`eliminate_to`], or [`Halt::Stopped`] once `stop` is requested: every pass reads it before
/// each row (#2603).
#[allow(clippy::too_many_arguments)]
pub(crate) fn eliminate_to_in<const N: usize, F: FiniteField>(
    plan: BlockPlan,
    form: RowForm,
    backend: Backend,
    lane: Option<ForwardLane<'_, F>>,
    uncounted: bool,
    matrix: &mut MacaulayMatrix<N, F>,
    max_nonzeros: usize,
    stop: Stop<'_>,
) -> Result<BlockOutcome, Halt> {
    debug_assert!(lane.is_none() || backend == Backend::Adaptive);
    let mut outcome =
        eliminate_in_echelon(plan, backend, lane, uncounted, matrix, max_nonzeros, stop)?;
    if form == RowForm::Reduced {
        // The second pass is sparse whatever the backend chose for the first. The dense and
        // accumulated kernels exist for the pivot-discovery sweep over a batch matrix; this pass
        // visits only the rows that hold a pivot column, which is the shape the sparse one is
        // already output-sensitive in, and duplicating it per backend would be three copies of a
        // pass whose cost this issue exists to find out.
        let rows = back_substitute_pivots_stoppable(
            matrix.matrix_mut(),
            max_nonzeros,
            &mut outcome.statistics,
            stop,
        )?;
        outcome.back_substituted_rows = Some(rows);
    }
    Ok(outcome)
}

/// The plan's own elimination, leaving the rows in echelon form. `uncounted` is
/// [`F4Reduction::uncounted_forward`](crate::grobner::F4Reduction::uncounted_forward) (#1818).
fn eliminate_in_echelon<const N: usize, F: FiniteField>(
    plan: BlockPlan,
    backend: Backend,
    lane: Option<ForwardLane<'_, F>>,
    uncounted: bool,
    matrix: &mut MacaulayMatrix<N, F>,
    max_nonzeros: usize,
    stop: Stop<'_>,
) -> Result<BlockOutcome, Halt> {
    let forward = |matrix: &mut SparseMatrix<F>, split| match lane {
        Some(ForwardLane::Word(lane)) => lane.kernel().reduce_rows_against_pivots_stoppable(
            lane,
            matrix,
            split,
            max_nonzeros,
            stop,
        ),
        Some(ForwardLane::Wide(lane)) => {
            lane.reduce_rows_against_pivots_stoppable(matrix, split, max_nonzeros, stop)
        }
        None => {
            reduce_rows_against_pivots_tuned(backend, uncounted, matrix, split, max_nonzeros, stop)
        }
    };
    let echelon = |matrix: &mut SparseMatrix<F>| {
        row_echelon_tuned(backend, uncounted, matrix, max_nonzeros, stop)
    };
    if plan == BlockPlan::Baseline {
        let statistics = echelon(matrix.matrix_mut())?;
        return Ok(BlockOutcome {
            statistics,
            free_pivots: 0,
            back_substituted_rows: None,
        });
    }

    let split = matrix.partition_reducers_first();
    debug_assert_eq!(
        check_reducer_block(matrix.matrix(), split),
        Ok(()),
        "the reducer block is not the triangular prefix symbolic preprocessing makes it"
    );

    match plan {
        BlockPlan::Baseline => unreachable!("handled above"),

        // Every row is eliminated, including the reducer block against itself — which costs
        // nothing, since the block's leading columns are already distinct. The arrangement is the
        // only difference from the baseline.
        BlockPlan::ReducersFirstEchelon => Ok(BlockOutcome {
            statistics: echelon(matrix.matrix_mut())?,
            free_pivots: 0,
            back_substituted_rows: None,
        }),

        BlockPlan::ReducersFirstBlock => Ok(BlockOutcome {
            statistics: forward(matrix.matrix_mut(), split)?,
            free_pivots: split,
            back_substituted_rows: None,
        }),

        BlockPlan::InterreducedBlock => {
            let initial_nonzeros = matrix.nonzeros();
            let mut preparation = EliminationStatistics {
                initial_nonzeros,
                peak_nonzeros: initial_nonzeros,
                ..Default::default()
            };
            interreduce_prefix(matrix.matrix_mut(), split, max_nonzeros, &mut preparation)?;

            let mut statistics = forward(matrix.matrix_mut(), split)?;
            // The elimination measured the matrix it was handed, which interreduction had already
            // rewritten. Reported against the matrix as built, so the counters stay comparable
            // with the other plans.
            statistics.initial_nonzeros = initial_nonzeros;
            statistics.row_operations += preparation.row_operations;
            statistics.peak_nonzeros = statistics.peak_nonzeros.max(preparation.peak_nonzeros);
            Ok(BlockOutcome {
                statistics,
                free_pivots: split,
                back_substituted_rows: None,
            })
        }
    }
}

/// Clear every prefix pivot column from every other prefix row.
///
/// Right to left, so that a row is already free of every pivot column to its own right by the time
/// it is subtracted from anything — which is what makes one subtraction per pivot column enough.
/// Leading columns and leading coefficients are untouched, so the prefix remains the pivot block
/// [`reduce_rows_against_pivots_with`] requires.
fn interreduce_prefix<F: FiniteField>(
    matrix: &mut SparseMatrix<F>,
    split: usize,
    max_nonzeros: usize,
    statistics: &mut EliminationStatistics,
) -> Result<(), usize> {
    let mut pivot_of_column: HashMap<usize, usize> = HashMap::with_capacity(split);
    for index in 0..split {
        if let Some(column) = matrix.row(index).leading_column() {
            pivot_of_column.insert(column, index);
        }
    }

    let mut resident = matrix.nonzeros();
    let mut scratch: Vec<(usize, F)> = Vec::new();
    for index in (0..split).rev() {
        let mut row = std::mem::take(&mut matrix.rows_mut()[index]);
        resident -= row.nonzeros();

        // Entry zero is this row's own pivot and stays. A subtraction clears the entry at
        // `position` without disturbing anything to its left, because the row subtracted leads
        // with that very column — so the cursor does not advance when it fires.
        let mut position = 1;
        while position < row.entries().len() {
            let (column, coefficient) = row.entries()[position];
            match pivot_of_column.get(&column) {
                Some(&pivot) if pivot > index => {
                    row.subtract_scaled(matrix.row(pivot), &coefficient, &mut scratch);
                    statistics.row_operations += 1;
                    let live = resident + row.nonzeros();
                    statistics.peak_nonzeros = statistics.peak_nonzeros.max(live);
                    if live > max_nonzeros {
                        return Err(live);
                    }
                }
                _ => position += 1,
            }
        }

        resident += row.nonzeros();
        matrix.rows_mut()[index] = row;
    }

    Ok(())
}

/// How many of a batch's rows are reducer multiples, which bounds what any of this can save.
pub fn reducer_rows<const N: usize, F: FiniteField>(matrix: &MacaulayMatrix<N, F>) -> usize {
    matrix
        .row_origins()
        .iter()
        .filter(|row| row.kind == RowKind::Reducer)
        .count()
}

#[cfg(test)]
mod tests {
    use super::{check_reducer_block, eliminate, reducer_rows, BlockPlan, BlockViolation};
    use crate::linalg::dispatch::LaneOptions;
    use crate::{
        fields::{Zp13, Zp2147483647},
        grobner::{
            benchmark_systems::{cyclic, katsura},
            f4::{
                macaulay::MacaulayMatrix,
                options::F4Options,
                symbolic::{symbolic_preprocessing, MonicBasis, RowKind},
                trace_batches, F4Lanes, F4Parallel,
            },
            pairs::CriticalPair,
        },
        identities::Zero,
        linalg::echelon::Backend,
        poly::MonomialOrder,
        FiniteField, MultivariatePolynomial, One,
    };

    type F = Zp13;
    const VARS: [&str; 3] = ["x", "y", "z"];
    const ALL_ORDERS: [MonomialOrder; 3] = [
        MonomialOrder::Lexicographic,
        MonomialOrder::GradedLexicographic,
        MonomialOrder::GradedReverseLexicographic,
    ];
    const ALL_PLANS: [BlockPlan; 4] = [
        BlockPlan::Baseline,
        BlockPlan::ReducersFirstEchelon,
        BlockPlan::ReducersFirstBlock,
        BlockPlan::InterreducedBlock,
    ];

    fn system(strings: &[&str]) -> Vec<MultivariatePolynomial<3, F>> {
        strings
            .iter()
            .map(|s| MultivariatePolynomial::parse(s, VARS).unwrap())
            .collect()
    }

    /// Every pair of a system, as one batch.
    fn all_pairs<const N: usize, G: FiniteField>(
        polynomials: &[MultivariatePolynomial<N, G>],
        order: MonomialOrder,
    ) -> Vec<CriticalPair<N>> {
        let mut pairs = Vec::new();
        for left in 0..polynomials.len() {
            for right in (left + 1)..polynomials.len() {
                pairs.push(CriticalPair::new(polynomials, left, right, order));
            }
        }
        pairs
    }

    /// The Macaulay matrix of every pair of a system, before elimination.
    fn matrix_of(strings: &[&str], order: MonomialOrder) -> MacaulayMatrix<3, F> {
        let polynomials = system(strings);
        let basis = MonicBasis::new(&polynomials, order);
        let pairs = all_pairs(&polynomials, order);
        let preprocessed = symbolic_preprocessing(&basis, &pairs);
        MacaulayMatrix::build(&basis, &preprocessed, order)
    }

    /// The small systems the hand checks and the per-plan comparisons run over.
    fn corpus() -> Vec<Vec<&'static str>> {
        vec![
            vec!["x^2 + y", "x^2 + z"],
            vec!["x^2 - y", "x*y - 1"],
            vec!["x + y + z", "x*y + x*z + y*z", "x*y*z - 1"],
            vec!["x^2*y + x", "x*y^2 + y"],
            vec!["x^3 - 2*x*y", "x^2*y - 2*y^2 + x"],
            vec!["x*z - y^2", "x^3 - z^2"],
            vec!["x^3 - y", "x^2 - z", "x - y*z", "y^2 - 1"],
            vec!["x^2 + y^2 + z^2", "x*y + y*z"],
            vec!["x^2 + y + 1", "y^2 + z + 2", "z^2 + x + 3"],
            // Three generators sharing a leading monomial, so several pairs share an lcm.
            vec!["x^2 + y", "x^2 + z", "x^2 + y + z"],
        ]
    }

    /// Partitioning puts every reducer row first, ascending by leading column, and keeps the pair
    /// rows in arrival order.
    #[test]
    fn test_partitioning_sorts_the_reducer_block_and_preserves_the_pair_order() {
        for order in ALL_ORDERS {
            for strings in corpus() {
                let original = matrix_of(&strings, order);
                let mut matrix = original.clone();
                let split = matrix.partition_reducers_first();

                assert!(matrix.row_origins()[..split]
                    .iter()
                    .all(|row| row.kind == RowKind::Reducer));
                assert!(matrix.row_origins()[split..]
                    .iter()
                    .all(|row| row.kind != RowKind::Reducer));
                for window in matrix.matrix().rows()[..split].windows(2) {
                    assert!(
                        window[0].leading_column() < window[1].leading_column(),
                        "{:?} under {}: the reducer block is not ascending",
                        strings,
                        order.name()
                    );
                }
                let pairs_before: Vec<_> = original
                    .row_origins()
                    .iter()
                    .filter(|row| row.kind != RowKind::Reducer)
                    .collect();
                let pairs_after: Vec<_> = matrix.row_origins()[split..].iter().collect();
                assert_eq!(pairs_before, pairs_after, "{}", order.name());
            }
        }
    }

    /// Every row still round-trips to its own polynomial after the rows are permuted.
    #[test]
    fn test_partitioning_keeps_coefficients_with_their_provenance() {
        for order in ALL_ORDERS {
            let polynomials = system(&["x^3 - y", "x^2 - z", "x - y*z", "y^2 - 1"]);
            let basis = MonicBasis::new(&polynomials, order);
            let pairs = all_pairs(&polynomials, order);
            let preprocessed = symbolic_preprocessing(&basis, &pairs);
            let mut matrix = MacaulayMatrix::build(&basis, &preprocessed, order);
            matrix.partition_reducers_first();

            for index in 0..matrix.num_rows() {
                let origin = matrix.row_origins()[index];
                assert_eq!(
                    matrix.row_polynomial(index),
                    basis.shifted_polynomial(origin.basis_index, &origin.multiplier),
                    "{}: row {}",
                    order.name(),
                    index
                );
            }
        }
    }

    /// The reducer block has distinct leading columns and unit pivots on every corpus batch.
    #[test]
    fn test_the_reducer_block_is_a_unit_triangular_prefix() {
        for order in ALL_ORDERS {
            for strings in corpus() {
                let mut matrix = matrix_of(&strings, order);
                let split = matrix.partition_reducers_first();
                assert_eq!(
                    check_reducer_block(matrix.matrix(), split),
                    Ok(()),
                    "{:?} under {}",
                    strings,
                    order.name()
                );
            }
        }
    }

    /// The reducer-block invariant holds on every batch of a real computation, in release too.
    ///
    /// The claim is about symbolic preprocessing, so it is checked on the batches F4 actually
    /// builds rather than on hand-written ones, and through a function rather than a
    /// `debug_assert` — which the profile the milestone measures in compiles out.
    #[test]
    fn test_the_invariant_holds_on_every_traced_batch() {
        type G = Zp2147483647;

        fn check<const N: usize>(
            name: &str,
            generators: &[MultivariatePolynomial<N, G>],
            order: MonomialOrder,
        ) {
            let (_, _, trace) =
                trace_batches(generators, order, &F4Options::baseline()).expect("within limits");
            for (index, batch) in trace.batches().iter().enumerate() {
                let preprocessed = symbolic_preprocessing(&batch.basis, &batch.pairs);
                let reducers = preprocessed
                    .rows
                    .iter()
                    .filter(|row| row.kind == RowKind::Reducer)
                    .count();
                let mut matrix = MacaulayMatrix::build(&batch.basis, &preprocessed, order);
                let split = matrix.partition_reducers_first();
                assert_eq!(
                    check_reducer_block(matrix.matrix(), split),
                    Ok(()),
                    "{} under {}: batch {}",
                    name,
                    order.name(),
                    index
                );
                assert_eq!(
                    split,
                    reducers,
                    "{} under {}: batch {}",
                    name,
                    order.name(),
                    index
                );
            }
        }

        for order in ALL_ORDERS {
            check("cyclic-4", &cyclic::<4, G>(), order);
            check("katsura-5", &katsura::<5, G>(), order);
        }
    }

    /// The hand-verifiable batch: x^2+y and x^2+z need no reducer, so the block is empty.
    #[test]
    fn test_a_batch_with_no_reducer_rows_splits_at_zero() {
        for order in ALL_ORDERS {
            let mut matrix = matrix_of(&["x^2 + y", "x^2 + z"], order);
            assert_eq!(matrix.num_rows(), 2, "{}", order.name());
            assert_eq!(reducer_rows(&matrix), 0, "{}", order.name());
            assert_eq!(matrix.partition_reducers_first(), 0, "{}", order.name());
        }
    }

    /// A batch of no pairs has no rows, which is the only way the split can be the row count.
    ///
    /// Every pair contributes two rows and neither is a reducer, so "every row is a reducer" is
    /// unreachable for a nonempty batch rather than merely unusual.
    #[test]
    fn test_an_empty_batch_splits_at_its_row_count() {
        let order = MonomialOrder::Lexicographic;
        let polynomials = system(&["x^2 + y"]);
        let basis = MonicBasis::new(&polynomials, order);
        let preprocessed = symbolic_preprocessing(&basis, &[]);
        let mut matrix = MacaulayMatrix::build(&basis, &preprocessed, order);
        assert_eq!(matrix.num_rows(), 0);
        assert_eq!(matrix.partition_reducers_first(), 0);

        for strings in corpus() {
            let matrix = matrix_of(&strings, order);
            let pair_rows = matrix
                .row_origins()
                .iter()
                .filter(|row| row.kind != RowKind::Reducer)
                .count();
            assert!(
                pair_rows >= 2,
                "{:?}: a nonempty batch has pair rows",
                strings
            );
        }
    }

    /// A hand-checkable block: x^2-y and x*y-1 need the reducer that puts the block above the pair.
    #[test]
    fn test_a_hand_verifiable_block() {
        // Under lex the pair is (x^2 - y, x*y - 1) with lcm x^2*y, so the halves are y*(x^2 - y)
        // and x*(x*y - 1): rows x^2*y - y^2 and x^2*y - x. The monomial y^2 is divisible by
        // nothing, x is divisible by nothing, so the one reducible monomial is none of them --
        // the batch needs no reducer. Adding y^2 - 1 makes y^2 reducible and gives exactly one.
        let order = MonomialOrder::Lexicographic;
        let mut matrix = matrix_of(&["x^2 - y", "x*y - 1", "y^2 - 1"], order);
        let before = matrix.row_origins().to_vec();
        let split = matrix.partition_reducers_first();

        assert_eq!(
            split,
            before
                .iter()
                .filter(|row| row.kind == RowKind::Reducer)
                .count()
        );
        assert_eq!(check_reducer_block(matrix.matrix(), split), Ok(()));
        // The block's own columns are the first `split` leading columns, strictly increasing, and
        // each row is zero to the left of its own pivot -- upper triangular, with ones on the
        // diagonal.
        for row in 0..split {
            let sparse = matrix.matrix().row(row);
            assert_eq!(sparse.leading_coefficient(), Some(F::ONE));
            for other in 0..row {
                let column = matrix.matrix().row(other).leading_column().unwrap();
                assert!(
                    sparse.coefficient(column).is_zero(),
                    "row {} is nonzero in row {}'s pivot column",
                    row,
                    other
                );
            }
        }
    }

    /// Every plan finds the same rank, the same zero rows, and the same pivot columns.
    ///
    /// The pivot columns of a row echelon form do not depend on the order the rows were in, so
    /// this is the property the arrangements must share — and the one candidate extraction reads.
    #[test]
    fn test_every_plan_agrees_on_rank_and_pivot_columns() {
        for order in ALL_ORDERS {
            for strings in corpus() {
                let original = matrix_of(&strings, order);
                let mut expected: Option<(usize, usize, Vec<usize>)> = None;

                for plan in ALL_PLANS {
                    let mut matrix = original.clone();
                    let outcome = eliminate(plan, Backend::Sparse, &mut matrix, usize::MAX)
                        .expect("unbounded cannot fail");
                    let mut pivots: Vec<usize> = (0..matrix.num_rows())
                        .filter_map(|index| matrix.matrix().row(index).leading_column())
                        .collect();
                    pivots.sort_unstable();
                    let observed = (
                        outcome.statistics.rank,
                        outcome.statistics.zero_rows,
                        pivots,
                    );
                    match &expected {
                        None => expected = Some(observed),
                        Some(reference) => assert_eq!(
                            &observed,
                            reference,
                            "{:?} under {} disagreed at {:?}",
                            strings,
                            order.name(),
                            plan
                        ),
                    }
                }
            }
        }
    }

    /// The structured plans report the reducer block as free pivots; the baseline reports none.
    #[test]
    fn test_free_pivots_are_the_reducer_block() {
        for order in ALL_ORDERS {
            for strings in corpus() {
                let original = matrix_of(&strings, order);
                let reducers = original
                    .row_origins()
                    .iter()
                    .filter(|row| row.kind == RowKind::Reducer)
                    .count();

                for (plan, expected) in [
                    (BlockPlan::Baseline, 0),
                    (BlockPlan::ReducersFirstEchelon, 0),
                    (BlockPlan::ReducersFirstBlock, reducers),
                    (BlockPlan::InterreducedBlock, reducers),
                ] {
                    let mut matrix = original.clone();
                    let outcome = eliminate(plan, Backend::Sparse, &mut matrix, usize::MAX)
                        .expect("unbounded cannot fail");
                    assert_eq!(
                        outcome.free_pivots,
                        expected,
                        "{:?} under {} at {:?}",
                        strings,
                        order.name(),
                        plan
                    );
                }
            }
        }
    }

    /// Interreducing the block leaves a pivot column with one entry in the block, and the pivots
    /// themselves untouched.
    #[test]
    fn test_interreduction_clears_the_block_without_moving_its_pivots() {
        for order in ALL_ORDERS {
            for strings in corpus() {
                let mut arranged = matrix_of(&strings, order);
                let split = arranged.partition_reducers_first();
                let leads: Vec<usize> = (0..split)
                    .map(|row| arranged.matrix().row(row).leading_column().unwrap())
                    .collect();

                let mut matrix = matrix_of(&strings, order);
                eliminate(
                    BlockPlan::InterreducedBlock,
                    Backend::Sparse,
                    &mut matrix,
                    usize::MAX,
                )
                .expect("unbounded cannot fail");

                for (row, &column) in leads.iter().enumerate() {
                    assert_eq!(
                        matrix.matrix().row(row).leading_column(),
                        Some(column),
                        "{:?} under {}: pivot {} moved",
                        strings,
                        order.name(),
                        row
                    );
                    for other in 0..split {
                        if other == row {
                            continue;
                        }
                        assert!(
                            matrix.matrix().row(other).coefficient(column).is_zero(),
                            "{:?} under {}: column {} is not cleared in row {}",
                            strings,
                            order.name(),
                            column,
                            other
                        );
                    }
                }
            }
        }
    }

    /// Every plan honours the entry budget, refusing the work rather than reporting it afterwards.
    #[test]
    fn test_every_plan_enforces_the_entry_budget() {
        let order = MonomialOrder::GradedReverseLexicographic;
        let original = matrix_of(&["x^3 - y", "x^2 - z", "x - y*z", "y^2 - 1"], order);
        let initial = original.nonzeros();

        for plan in ALL_PLANS {
            let mut matrix = original.clone();
            assert_eq!(
                eliminate(plan, Backend::Sparse, &mut matrix, initial - 1),
                Err(initial),
                "{:?}: a budget below the input should be refused immediately",
                plan
            );
            let mut matrix = original.clone();
            assert!(
                eliminate(plan, Backend::Sparse, &mut matrix, usize::MAX).is_ok(),
                "{:?}",
                plan
            );
        }
    }

    /// A duplicated reducer lead is reported rather than silently dropping a relation.
    #[test]
    fn test_a_duplicated_reducer_lead_is_a_violation() {
        let order = MonomialOrder::Lexicographic;
        let polynomials = system(&["x^2 + y", "x^2 + z"]);
        let basis = MonicBasis::new(&polynomials, order);
        let pairs = all_pairs(&polynomials, order);
        let preprocessed = symbolic_preprocessing(&basis, &pairs);
        let matrix = MacaulayMatrix::build(&basis, &preprocessed, order);

        // Both rows lead with x^2, so treating both as pivots is exactly the violation.
        assert_eq!(
            check_reducer_block(matrix.matrix(), 2),
            Err(BlockViolation::DuplicateLead {
                first: 0,
                second: 1,
                column: 0
            })
        );
        // And treating the first as a pivot leaves the second leading with its column.
        assert_eq!(
            check_reducer_block(matrix.matrix(), 1),
            Err(BlockViolation::PairRowSharesAReducerLead { row: 1, column: 0 })
        );
    }

    /// A zero, unnormalized, or descending prefix row is reported as the violation it is.
    #[test]
    fn test_the_remaining_prefix_violations_are_reported() {
        use crate::linalg::sparse::{SparseMatrix, SparseRow};

        let unnormalized = SparseMatrix::new(3, vec![SparseRow::new(&[(0, F::new(3))])]);
        assert_eq!(
            check_reducer_block(&unnormalized, 1),
            Err(BlockViolation::UnnormalizedPivot { row: 0 })
        );

        let zero = SparseMatrix::new(3, vec![SparseRow::<F>::zero()]);
        assert_eq!(
            check_reducer_block(&zero, 1),
            Err(BlockViolation::ZeroRow { row: 0 })
        );

        let descending = SparseMatrix::new(
            3,
            vec![
                SparseRow::new(&[(1, F::ONE)]),
                SparseRow::new(&[(0, F::ONE)]),
            ],
        );
        assert_eq!(
            check_reducer_block(&descending, 2),
            Err(BlockViolation::OutOfOrder { row: 1 })
        );

        // An empty prefix is vacuously fine, and so is a matrix with nothing in it.
        assert_eq!(check_reducer_block(&descending, 0), Ok(()));
        assert_eq!(
            check_reducer_block(&SparseMatrix::<F>::new(0, Vec::new()), 0),
            Ok(())
        );
    }

    /// #1183, #1409: on every batch of each system, the 31-bit lane, or with `wide` the 64-bit
    /// lane, leaves the adaptive backend's echelon and reduced rows exactly, with its work
    /// counters, under both block plans.
    fn lane_reproduces_every_batch<const N: usize, G: FiniteField>(
        generators: &[MultivariatePolynomial<N, G>],
        wide: bool,
    ) {
        let lane = if wide {
            LaneOptions::PRIME64
                .select::<G>()
                .expect("a prime from 2^32 with a 64-bit lane")
        } else {
            LaneOptions::PRIME31.select::<G>().expect("a 31-bit prime")
        };
        forward_lane_reproduces_every_batch(generators, super::ForwardLane::Word(&lane));
    }

    /// [`lane_reproduces_every_batch`] for a given lane.
    fn forward_lane_reproduces_every_batch<const N: usize, G: FiniteField>(
        generators: &[MultivariatePolynomial<N, G>],
        lane: super::ForwardLane<'_, G>,
    ) {
        use super::{eliminate_to_in, RowForm, Stop};
        let order = MonomialOrder::GradedReverseLexicographic;
        let (_, _, trace) =
            trace_batches(generators, order, &F4Options::conventional()).expect("within limits");
        assert!(!trace.batches().is_empty());
        for (index, batch) in trace.batches().iter().enumerate() {
            let preprocessed = symbolic_preprocessing(&batch.basis, &batch.pairs);
            let built = MacaulayMatrix::build(&batch.basis, &preprocessed, order);
            for plan in [BlockPlan::ReducersFirstBlock, BlockPlan::InterreducedBlock] {
                for form in [RowForm::Echelon, RowForm::Reduced] {
                    let run = |lane| {
                        let mut matrix = built.clone();
                        let outcome = eliminate_to_in(
                            plan,
                            form,
                            Backend::Adaptive,
                            lane,
                            false,
                            &mut matrix,
                            usize::MAX,
                            Stop::NEVER,
                        )
                        .unwrap();
                        (matrix, outcome)
                    };
                    let (expected, reference) = run(None);
                    let (actual, outcome) = run(Some(lane));
                    assert_eq!(actual, expected, "batch {index}, {plan:?}, {form:?}");
                    let (s, r) = (&outcome.statistics, &reference.statistics);
                    assert_eq!(
                        (s.rank, s.zero_rows, s.row_operations, s.pivot_inversions),
                        (r.rank, r.zero_rows, r.row_operations, r.pivot_inversions),
                        "batch {index}, {plan:?}, {form:?}"
                    );
                    assert_eq!(s.final_nonzeros, r.final_nonzeros);
                    assert_eq!(outcome.free_pivots, reference.free_pivots);
                }
            }
        }
    }

    #[test]
    fn test_31_bit_lane_reproduces_the_adaptive_echelon_form() {
        use crate::fields::{BabyBear, KoalaBear, Mersenne31};
        lane_reproduces_every_batch(&katsura::<6, Mersenne31>(), false);
        lane_reproduces_every_batch(&cyclic::<5, BabyBear>(), false);
        lane_reproduces_every_batch(&katsura::<5, KoalaBear>(), false);
        lane_reproduces_every_batch(&cyclic::<5, Zp2147483647>(), false);
    }

    #[test]
    fn test_64_bit_lane_reproduces_the_adaptive_echelon_form() {
        use crate::fields::{PrimeFieldElement64, Zp18446744069414584321, Zp18446744073709551557};
        type Zp4294967311 = PrimeFieldElement64<4294967311>;
        lane_reproduces_every_batch(&katsura::<6, Zp18446744069414584321>(), true);
        lane_reproduces_every_batch(&cyclic::<5, Zp18446744073709551557>(), true);
        lane_reproduces_every_batch(&katsura::<5, Zp4294967311>(), true);
    }

    /// Five quadratics in five variables holding every monomial of degree at most two, with
    /// seeded coefficients across the field's range.
    fn dense_mq<G: FiniteField>() -> Vec<MultivariatePolynomial<5, G>> {
        use rand::{rngs::StdRng, SeedableRng};
        let mut rng = StdRng::seed_from_u64(1817);
        let mut monomials = vec![[0u32; 5]];
        for i in 0..5 {
            let mut e = [0; 5];
            e[i] = 1;
            monomials.push(e);
            for j in i..5 {
                let mut e = [0; 5];
                e[i] += 1;
                e[j] += 1;
                monomials.push(e);
            }
        }
        (0..5)
            .map(|_| {
                let terms: Vec<_> = monomials
                    .iter()
                    .map(|e| (crate::Monomial::new(e), G::random(&mut rng) + G::ONE))
                    .collect();
                MultivariatePolynomial::new(&terms)
            })
            .collect()
    }

    /// #1817: the 9-limb lane leaves the adaptive backend's echelon and reduced rows exactly, with
    /// its work counters, on every batch of Katsura-5 and dense MQ over BN254's and BLS12-381's
    /// scalar fields.
    #[test]
    fn test_wide_lane_reproduces_the_adaptive_echelon_form() {
        use crate::{
            fields::{Bls12_381Fr, Bn254Fr},
            linalg::lane::wide::WideLane,
        };
        fn field<G: FiniteField>() {
            let lane = WideLane::<G>::offered().expect("a field the lane is offered");
            let lane = super::ForwardLane::Wide(&lane);
            forward_lane_reproduces_every_batch(&katsura::<6, G>(), lane);
            forward_lane_reproduces_every_batch(&dense_mq::<G>(), lane);
        }
        field::<Bn254Fr>();
        field::<Bls12_381Fr>();
    }

    /// #1817: F4 with the 9-limb lane on its serial forward pass returns the reduced basis and
    /// batch counters it returns without it, forced on every batch and under the reuse rule.
    #[test]
    fn test_wide_lane_keeps_the_f4_basis() {
        use crate::{
            fields::{Bls12_381Fr, Bn254Fr},
            grobner::f4::{f4_reported, ParallelForward},
        };
        fn agrees<const N: usize, G: FiniteField>(
            generators: &[MultivariatePolynomial<N, G>],
            min_reuse: usize,
        ) {
            let options = |on: bool| F4Options {
                lanes: F4Lanes {
                    wide_lane: on,
                    forward_lane_min_reuse: min_reuse,
                    ..F4Lanes::default()
                },
                parallel: F4Parallel {
                    forward: ParallelForward::Serial,
                    ..F4Parallel::default()
                },
                ..F4Options::conventional()
            };
            let order = MonomialOrder::GradedReverseLexicographic;
            let (expected, reference) = f4_reported(generators, order, &options(false));
            let (actual, statistics) = f4_reported(generators, order, &options(true));
            assert_eq!(actual.unwrap(), expected.unwrap());
            let work = |s: &crate::grobner::f4::F4Statistics| {
                (
                    s.batches,
                    s.elements_added,
                    s.row_operations,
                    s.total_initial_nonzeros,
                    s.total_final_nonzeros,
                )
            };
            assert_eq!(work(&statistics), work(&reference));
        }
        agrees(&katsura::<6, Bn254Fr>(), 0);
        agrees(&katsura::<6, Bn254Fr>(), 40);
        // A worker pass does not take the lane: the same batches go to the team either way.
        // (Its row operations vary from run to run, so they are not compared.)
        let team = |on: bool| F4Options {
            lanes: F4Lanes {
                wide_lane: on,
                forward_lane_min_reuse: 0,
                ..F4Lanes::default()
            },
            parallel: F4Parallel {
                forward: ParallelForward::Forced { workers: 2 },
                ..F4Parallel::default()
            },
            ..F4Options::conventional()
        };
        let order = MonomialOrder::GradedReverseLexicographic;
        let system = katsura::<6, Bn254Fr>();
        let (off, off_stats) = f4_reported(&system, order, &team(false));
        let (on, on_stats) = f4_reported(&system, order, &team(true));
        assert_eq!(on.unwrap(), off.unwrap());
        assert!(off_stats.parallel_forward.batches > 0);
        assert_eq!(
            on_stats.parallel_forward.batches,
            off_stats.parallel_forward.batches
        );
        agrees(&katsura::<6, Bls12_381Fr>(), 0);
        agrees(&dense_mq::<Bn254Fr>(), 0);
        agrees(&cyclic::<5, Bls12_381Fr>(), 0);
    }

    /// #1817: the 9-limb lane answers to the forward lanes' reuse rule and to its own switch, and
    /// is selected only for a field it is offered to.
    #[test]
    fn test_forward_wide_lane_follows_the_previous_batch_reuse() {
        use crate::{
            fields::{Bn254Fr, Mersenne31, Proth68Fr},
            linalg::dispatch::{select, Kernel, Request},
        };
        let lanes = |wide_lane, forward_lane_min_reuse| F4Lanes {
            wide_lane,
            forward_lane_min_reuse,
            ..F4Lanes::baseline()
        };
        let on = lanes(true, 40);
        assert!(!on.forward_wide(None));
        assert!(!on.forward_wide(Some((39 * 10, 10))));
        assert!(on.forward_wide(Some((40 * 10, 10))));
        assert!(lanes(true, 0).forward_wide(None));
        assert!(!lanes(false, 0).forward_wide(None));
        assert!(!lanes(false, 40).forward_wide(Some((400, 1))));
        // The word lanes' switches do not turn it on, nor it them.
        let word = F4Options {
            lanes: F4Lanes {
                prime31_lane: true,
                prime64_lane: true,
                forward_lane_min_reuse: 0,
                ..F4Lanes::default()
            },
            ..F4Options::conventional()
        };
        assert!(!word.lanes.forward_wide(None));
        let wide = F4Options {
            lanes: lanes(true, 0),
            ..F4Options::conventional()
        };
        assert!(wide.forward_lanes(None).select::<Mersenne31>().is_none());
        let kernel = |request: bool| Request {
            lanes: wide.forward_lanes(None),
            wide: request,
            ..Request::default()
        };
        assert!(matches!(
            select::<Bn254Fr>(Backend::Adaptive, kernel(wide.lanes.forward_wide(None))),
            Kernel::Wide(_)
        ));
        assert!(matches!(
            select::<Proth68Fr>(Backend::Adaptive, kernel(true)),
            Kernel::Field(_)
        ));
    }

    /// #1817: conventional F4 ignores the switch over a field the lane is not offered to: no lane
    /// at all (BabyBear, Goldilocks, a six-limb field, a full 256-bit modulus, 2^255 - 19) and a
    /// modulus under 2^192 (Proth68's scalar field). It is off at every preset.
    #[test]
    fn test_wide_lane_is_ignored_where_it_is_not_offered() {
        use crate::{
            fields::{
                BabyBear, Bls12_381Fq, Curve25519Fq, Proth68Fr, Secp256k1Fq,
                Zp18446744069414584321 as Goldilocks,
            },
            grobner::f4::{f4_reported, ParallelForward},
            linalg::dispatch::{select, Kernel, Request},
        };
        fn ignored<G: FiniteField>() {
            let options = |on: bool| F4Options {
                lanes: F4Lanes {
                    wide_lane: on,
                    forward_lane_min_reuse: 0,
                    ..F4Lanes::default()
                },
                parallel: F4Parallel {
                    forward: ParallelForward::Serial,
                    ..F4Parallel::default()
                },
                ..F4Options::conventional()
            };
            let order = MonomialOrder::GradedReverseLexicographic;
            let system = katsura::<5, G>();
            let (expected, _) = f4_reported(&system, order, &options(false));
            let (actual, _) = f4_reported(&system, order, &options(true));
            assert_eq!(actual.unwrap(), expected.unwrap());
            let request = Request {
                wide: options(true).lanes.forward_wide(None),
                ..Request::default()
            };
            assert!(request.wide);
            assert!(matches!(
                select::<G>(Backend::Adaptive, request),
                Kernel::Field(_)
            ));
        }
        ignored::<BabyBear>();
        ignored::<Goldilocks>();
        ignored::<Bls12_381Fq>();
        ignored::<Secp256k1Fq>();
        ignored::<Curve25519Fq>();
        ignored::<Proth68Fr>();
        for options in [
            F4Options::default(),
            F4Options::conventional(),
            F4Options::recommended(),
            F4Options::baseline(),
        ] {
            assert!(!options.lanes.wide_lane && !options.signature.wide_lane);
        }
    }

    /// #1183, #1409: F4 with the 31-bit lane, or with `wide` the 64-bit lane, on its serial
    /// forward pass returns the reduced basis and batch counters it returns without it.
    fn lane_keeps_the_basis<const N: usize, G: FiniteField>(
        generators: &[MultivariatePolynomial<N, G>],
        wide: bool,
    ) {
        use crate::grobner::f4::{f4_reported, ParallelForward};
        let options = |on: bool| F4Options {
            lanes: F4Lanes {
                prime31_lane: on && !wide,
                prime64_lane: on && wide,
                forward_lane_min_reuse: 0,
                ..F4Lanes::default()
            },
            parallel: F4Parallel {
                forward: ParallelForward::Serial,
                ..F4Parallel::default()
            },
            ..F4Options::conventional()
        };
        for order in ALL_ORDERS {
            let (expected, reference) = f4_reported(generators, order, &options(false));
            let (actual, statistics) = f4_reported(generators, order, &options(true));
            assert_eq!(actual.unwrap(), expected.unwrap(), "{order:?}");
            let work = |s: &crate::grobner::f4::F4Statistics| {
                (
                    s.batches,
                    s.elements_added,
                    s.row_operations,
                    s.total_initial_nonzeros,
                    s.total_final_nonzeros,
                )
            };
            assert_eq!(work(&statistics), work(&reference), "{order:?}");
        }
    }

    #[test]
    fn test_31_bit_lane_keeps_the_f4_basis() {
        use crate::{
            fields::{BabyBear, KoalaBear, Mersenne31},
            grobner::benchmark_systems::eco,
        };
        lane_keeps_the_basis(&katsura::<6, Mersenne31>(), false);
        lane_keeps_the_basis(&cyclic::<5, BabyBear>(), false);
        lane_keeps_the_basis(&eco::<6, KoalaBear>(), false);
        lane_keeps_the_basis(&katsura::<5, Zp2147483647>(), false);
        // Outside the range the option is ignored.
        lane_keeps_the_basis(&katsura::<5, F>(), false);
    }

    #[test]
    fn test_64_bit_lane_keeps_the_f4_basis() {
        use crate::{
            fields::{PrimeFieldElement64, Zp18446744069414584321, Zp18446744073709551557},
            grobner::benchmark_systems::eco,
        };
        type Zp4294967311 = PrimeFieldElement64<4294967311>;
        lane_keeps_the_basis(&katsura::<6, Zp18446744069414584321>(), true);
        lane_keeps_the_basis(&cyclic::<5, Zp18446744073709551557>(), true);
        lane_keeps_the_basis(&eco::<6, Zp4294967311>(), true);
        // Below 2^32 the field offers no 64-bit lane and the option is ignored.
        lane_keeps_the_basis(&katsura::<5, Zp2147483647>(), true);
        lane_keeps_the_basis(&katsura::<5, F>(), true);
    }

    /// #1308: the lane is offered only after a batch with enough row operations per row, never
    /// to a run's first batch, and to every batch at a threshold of zero.
    #[test]
    fn test_forward_lane_follows_the_previous_batch_reuse() {
        use crate::fields::{Mersenne31, Zp18446744069414584321};
        let options = |prime31_lane, prime64_lane, forward_lane_min_reuse| F4Options {
            lanes: F4Lanes {
                prime31_lane,
                prime64_lane,
                forward_lane_min_reuse,
                ..F4Lanes::default()
            },
            ..F4Options::conventional()
        };
        let on = options(true, true, 40);
        assert!(on.forward_lanes(None).select::<Mersenne31>().is_none());
        assert!(on
            .forward_lanes(Some((39 * 10, 10)))
            .select::<Mersenne31>()
            .is_none());
        assert!(on
            .forward_lanes(Some((40 * 10, 10)))
            .select::<Mersenne31>()
            .is_some());
        assert!(on
            .forward_lanes(Some((40 * 10, 10)))
            .select::<Zp18446744069414584321>()
            .is_some());
        // Each lane needs its own switch, and a field outside both ranges takes none.
        assert!(options(false, true, 40)
            .forward_lanes(Some((400, 1)))
            .select::<Mersenne31>()
            .is_none());
        assert!(options(true, false, 40)
            .forward_lanes(Some((400, 1)))
            .select::<Zp18446744069414584321>()
            .is_none());
        assert!(on.forward_lanes(Some((400, 1))).select::<F>().is_none());
        // Zero admits every batch, the first included.
        assert!(options(true, true, 0)
            .forward_lanes(None)
            .select::<Mersenne31>()
            .is_some());
        assert!(F4Options::conventional().lanes.forward_lane_min_reuse > 0);
    }

    /// #1308: F4 under the rule returns the basis it returns with the lane off.
    #[test]
    fn test_forward_lane_rule_keeps_the_f4_basis() {
        use crate::{
            fields::{Mersenne31, Zp18446744069414584321},
            grobner::f4::{f4_with_options, ParallelForward},
        };
        let order = MonomialOrder::GradedReverseLexicographic;
        for min in [1, 40, 1000] {
            let options = |on: bool| F4Options {
                lanes: F4Lanes {
                    prime31_lane: on,
                    prime64_lane: on,
                    forward_lane_min_reuse: min,
                    ..F4Lanes::default()
                },
                parallel: F4Parallel {
                    forward: ParallelForward::Serial,
                    ..F4Parallel::default()
                },
                ..F4Options::conventional()
            };
            let system = katsura::<6, Mersenne31>();
            assert_eq!(
                f4_with_options(&system, order, &options(true)).unwrap().0,
                f4_with_options(&system, order, &options(false)).unwrap().0,
                "minimum {min}"
            );
            let system = cyclic::<5, Zp18446744069414584321>();
            assert_eq!(
                f4_with_options(&system, order, &options(true)).unwrap().0,
                f4_with_options(&system, order, &options(false)).unwrap().0,
                "minimum {min}"
            );
        }
    }

    /// #1273, #2459: conventional F4's two word lanes and the signature engine's 31-bit lane are
    /// on at `recommended` and `conventional` and off at `baseline`.
    #[test]
    fn test_31_bit_lane_presets() {
        for on in [F4Options::recommended(), F4Options::conventional()] {
            assert!(on.lanes.prime31_lane && on.lanes.prime64_lane);
            assert!(on.signature.prime31_lane);
        }
        let baseline = F4Options::baseline();
        assert!(!baseline.lanes.prime31_lane && !baseline.lanes.prime64_lane);
        assert!(!baseline.signature.prime31_lane);
    }

    /// #1610: the signature engine's four-row band is on at the default and `recommended` and
    /// off at `baseline`.
    #[test]
    fn test_signature_band_presets() {
        assert!(F4Options::conventional().signature.band);
        assert!(F4Options::conventional().signature.band);
        assert!(!F4Options::baseline().signature.band);
    }
}
