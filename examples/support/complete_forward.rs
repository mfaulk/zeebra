//! #1558's forward pass, swapped in through the research-only elimination hook so the library is
//! unchanged. A pair row that becomes a pivot is also reduced, right of its lead, against every
//! pivot known at that moment, reducers and pivots discovered earlier in the batch alike, which
//! is what msolve does. A new pivot therefore holds no entry in any column that already had one.
//!
//! [`Forward::Head`] is the control: the default route's head reduction, rewritten here. It must
//! reproduce the default's counts exactly, or the complete arm's counts are not comparable with
//! the #1352 records.
use zeebra::{
    grobner::{
        f4::{
            candidate, macaulay::MacaulayMatrix, structured::BlockOutcome, symbolic::MonicBasis,
            BatchObserver,
        },
        pairs::CriticalPair,
        F4Options,
    },
    linalg::{
        sparse::{back_substitute_pivots_within, EliminationStatistics, SparseMatrix, SparseRow},
        DenseAccumulator,
    },
    FiniteField,
};

const NONE: usize = usize::MAX;

/// How far a pair row is reduced before it is published as a pivot.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Forward {
    /// Until its lead has no pivot, as `BatchOrder::Forward` does.
    Head,
    /// Then right of its lead against every pivot known at that moment.
    Complete,
}

pub struct Observer {
    pub forward: Forward,
}

impl<const N: usize, F: FiniteField> BatchObserver<N, F> for Observer {
    fn batch(&mut self, _: &MonicBasis<N, F>, _: &[CriticalPair<N>]) {}

    fn eliminate(
        &mut self,
        matrix: &mut MacaulayMatrix<N, F>,
        options: &F4Options,
    ) -> Option<Result<BlockOutcome, usize>> {
        Some(eliminate(matrix, options, self.forward))
    }
}

fn eliminate<const N: usize, F: FiniteField>(
    matrix: &mut MacaulayMatrix<N, F>,
    options: &F4Options,
    forward: Forward,
) -> Result<BlockOutcome, usize> {
    assert!(
        options.reduction.reduce_batch_rows,
        "the control mirrors the reduced-rows route only"
    );
    let allowance = options.live_entry_allowance::<F>();
    let split = matrix.partition_reducers_first();
    let columns = matrix.num_columns();

    // Every column an input row leads is not a candidate: the default's selection, which reads
    // symbolic preprocessing's leading monomials, and those are exactly these.
    let mut selected = vec![true; columns];
    for row in matrix.matrix().rows() {
        if let Some(column) = row.leading_column() {
            selected[column] = false;
        }
    }

    let taken = std::mem::replace(matrix.matrix_mut(), SparseMatrix::zero(0, columns));
    let mut rows: Vec<SparseRow<F>> = taken.rows().to_vec();
    drop(taken);

    let initial = rows.iter().map(SparseRow::nonzeros).sum::<usize>();
    let mut statistics = EliminationStatistics {
        initial_nonzeros: initial,
        peak_nonzeros: initial,
        ..Default::default()
    };
    if initial > allowance {
        return Err(initial);
    }

    let mut pivot_of = vec![NONE; columns];
    for (index, row) in rows[..split].iter().enumerate() {
        let lead = row.leading_column().expect("a reducer row is not zero");
        assert_eq!(row.leading_coefficient(), Some(F::ONE));
        assert_eq!(pivot_of[lead], NONE, "two reducers share a lead");
        pivot_of[lead] = index;
        statistics.rank += 1;
    }

    let mut resident = initial;
    let mut accumulator = DenseAccumulator::new(columns);
    let mut scratch = Vec::new();
    for index in split..rows.len() {
        let row = std::mem::take(&mut rows[index]);
        resident -= row.nonzeros();
        accumulator.load(&row);
        drop(row);
        while let Some(column) = accumulator.leading_column() {
            match pivot_of[column] {
                NONE => {
                    if accumulator.normalize() {
                        statistics.pivot_inversions += 1;
                    }
                    pivot_of[column] = index;
                    statistics.rank += 1;
                    break;
                }
                pivot => {
                    let factor = accumulator.leading_coefficient().expect("nonzero row");
                    accumulator.subtract_scaled(&rows[pivot], factor);
                    statistics.row_operations += 1;
                    let live = resident + accumulator.nonzeros();
                    statistics.peak_nonzeros = statistics.peak_nonzeros.max(live);
                    if live > allowance {
                        return Err(live);
                    }
                }
            }
        }
        let mut row = accumulator.take();

        if forward == Forward::Complete && !row.is_zero() {
            // Ascending: a subtraction at `column` changes nothing left of it, because the pivot
            // subtracted leads there, so the cursor holds until the entry is gone.
            let mut position = 1;
            while position < row.entries().len() {
                let (column, coefficient) = row.entries()[position];
                match pivot_of[column] {
                    NONE => position += 1,
                    pivot => {
                        row.subtract_scaled(&rows[pivot], &coefficient, &mut scratch);
                        statistics.row_operations += 1;
                        let live = resident + row.nonzeros();
                        statistics.peak_nonzeros = statistics.peak_nonzeros.max(live);
                        if live > allowance {
                            return Err(live);
                        }
                    }
                }
            }
        }

        if row.is_zero() {
            statistics.zero_rows += 1;
        }
        resident += row.nonzeros();
        statistics.peak_nonzeros = statistics.peak_nonzeros.max(resident);
        rows[index] = row;
    }
    statistics.final_nonzeros = resident;

    *matrix.matrix_mut() = SparseMatrix::new(columns, rows);

    // The default's finishing pass, chosen as the default chooses it on a serial run.
    let has_candidates = matrix
        .matrix()
        .rows()
        .iter()
        .any(|row| row.leading_column().is_some_and(|c| selected[c]));
    let workspace = columns * (size_of::<F>() + size_of::<usize>() + size_of::<bool>());
    let visits = if !has_candidates {
        0
    } else if workspace > candidate::WORKSPACE_LIMIT {
        back_substitute_pivots_within(matrix.matrix_mut(), allowance, &mut statistics)?
    } else {
        candidate::finish(
            matrix.matrix_mut(),
            &selected,
            allowance,
            candidate::WORKSPACE_LIMIT,
            &mut statistics,
        )?
        .0
    };
    Ok(BlockOutcome {
        statistics,
        free_pivots: split,
        back_substituted_rows: Some(visits),
    })
}
