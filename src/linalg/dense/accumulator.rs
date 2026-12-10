//! Dense scratch preserves zero cells outside `[lead, tail)`; the matrix and pivots stay sparse.

use crate::{
    linalg::{
        sparse::{EliminationStatistics, SparseMatrix, SparseRow},
        PivotIndex,
    },
    FiniteField,
};

/// A dense row used as the working register of a sparse elimination.
#[derive(Clone, Debug)]
pub struct DenseAccumulator<F: FiniteField> {
    pub(super) cells: Vec<F>,
    pub(super) lead: usize,
    pub(super) tail: usize,
    pub(super) nonzeros: usize,
    /// Applications to the row now held, for #1033's density checkpoints.
    #[cfg(feature = "research-work")]
    applied: usize,
}

impl<F: FiniteField> DenseAccumulator<F> {
    /// An accumulator holding the zero row of the given width.
    pub fn new(num_columns: usize) -> Self {
        Self {
            cells: vec![F::zero(); num_columns],
            lead: num_columns,
            tail: 0,
            nonzeros: 0,
            #[cfg(feature = "research-work")]
            applied: 0,
        }
    }

    /// The number of cells the accumulator spans.
    pub fn num_columns(&self) -> usize {
        self.cells.len()
    }

    /// The number of cells that are not zero.
    pub fn nonzeros(&self) -> usize {
        self.nonzeros
    }

    /// Scatter a sparse row in.
    ///
    /// # Panics
    /// If the accumulator is not the zero row, which would silently add the two.
    pub fn load(&mut self, row: &SparseRow<F>) {
        assert_eq!(self.nonzeros, 0, "the accumulator still holds a row");
        #[cfg(feature = "research-work")]
        crate::linalg::work::counters(|work| {
            work.rows_loaded += 1;
            work.dense_load_entries += row.nonzeros();
        });
        for (column, coefficient) in row.entries() {
            self.cells[*column] = *coefficient;
        }
        self.lead = row.leading_column().unwrap_or(self.cells.len());
        self.tail = row.trailing_column().map_or(0, |column| column + 1);
        self.nonzeros = row.nonzeros();
        #[cfg(feature = "research-work")]
        {
            self.applied = 0;
            crate::linalg::work::density_intake(self.nonzeros, self.lead, self.cells.len());
        }
    }

    /// Gather the row back out, leaving the accumulator zero.
    pub fn take(&mut self) -> SparseRow<F> {
        #[cfg(feature = "research-work")]
        crate::linalg::work::counters(|work| {
            work.dense_gather_cells += self.tail.saturating_sub(self.lead);
            work.dense_gather_entries += self.nonzeros;
            work.rows_zero += usize::from(self.nonzeros == 0);
        });
        let mut entries: Vec<(usize, F)> = Vec::with_capacity(self.nonzeros);
        for column in self.lead..self.tail {
            let cell = std::mem::replace(&mut self.cells[column], F::zero());
            if !cell.is_zero() {
                entries.push((column, cell));
            }
        }
        debug_assert_eq!(entries.len(), self.nonzeros);
        #[cfg(feature = "research-work")]
        crate::linalg::work::density_end(
            self.nonzeros,
            entries.first().map_or(0, |e| e.0),
            self.cells.len(),
        );
        self.lead = self.cells.len();
        self.tail = 0;
        self.nonzeros = 0;
        // Columns ascend and zeros are skipped, so this is canonical by construction.
        SparseRow::from_sorted_unchecked(entries)
    }

    /// The first nonzero column, tightening the stored lower bound on the way.
    pub fn leading_column(&mut self) -> Option<usize> {
        if self.nonzeros == 0 {
            self.lead = self.cells.len();
            self.tail = 0;
            return None;
        }
        let mut column = self.lead;
        // `lead` is a lower bound and a nonzero exists, so this terminates inside the buffer.
        while self.cells[column].is_zero() {
            column += 1;
        }
        #[cfg(feature = "research-work")]
        crate::linalg::work::counters(|work| work.dense_scan_cells += column - self.lead + 1);
        self.lead = column;
        Some(column)
    }

    /// The coefficient in the first nonzero column, or `None` for the zero row.
    ///
    /// Reads the stored bound rather than scanning, so it is only correct after
    /// [`DenseAccumulator::leading_column`].
    pub fn leading_coefficient(&self) -> Option<F> {
        if self.nonzeros == 0 {
            return None;
        }
        Some(self.cells[self.lead])
    }

    /// `self -= factor * row`, in time proportional to the row's support.
    pub fn subtract_scaled(&mut self, row: &SparseRow<F>, factor: F) {
        if factor.is_zero() || row.is_zero() {
            return;
        }
        #[cfg(feature = "research-work")]
        {
            crate::linalg::work::pivot(row.nonzeros());
            crate::linalg::work::density_application(
                self.nonzeros,
                self.lead,
                self.cells.len(),
                self.applied,
                row.nonzeros(),
            );
            self.applied += 1;
        }
        // Paid once per row operation; Shoup's quotient for a 64-bit modulus below 2^63 (#779).
        let factor = factor.prepare_factor();
        for (column, coefficient) in row.entries() {
            // A field has no zero divisors and a sparse row stores no zero coefficient, so the
            // scaled entry is nonzero and the inner loop needs no test for it.
            debug_assert!(!coefficient.is_zero(), "a stored coefficient is zero");
            let before = self.cells[*column];
            let after = before - coefficient.mul_prepared(&factor);
            self.cells[*column] = after;
            self.nonzeros += usize::from(before.is_zero());
            self.nonzeros -= usize::from(after.is_zero());
        }
        if let Some(column) = row.leading_column() {
            self.lead = self.lead.min(column);
        }
        if let Some(column) = row.trailing_column() {
            self.tail = self.tail.max(column + 1);
        }
    }

    /// Subtract from every column the multiple of its pivot that clears it, walking ascending to
    /// the tail, and return the number of subtractions and the pivot entries they read.
    ///
    /// A pivot's entries lie at or right of its lead, so one ascending walk clears every pivoted
    /// column, not only those left of the row's own lead.
    pub(crate) fn sweep<'p>(
        &mut self,
        pivot_of: impl Fn(usize) -> Option<&'p SparseRow<F>>,
    ) -> (usize, usize)
    where
        F: 'p,
    {
        let (operations, products, _) = self.sweep_with_peak(pivot_of);
        (operations, products)
    }

    /// [`Self::sweep`], also returning the most nonzeros held after any one subtraction, or zero
    /// when there was none.
    pub(crate) fn sweep_with_peak<'p>(
        &mut self,
        pivot_of: impl Fn(usize) -> Option<&'p SparseRow<F>>,
    ) -> (usize, usize, usize)
    where
        F: 'p,
    {
        let (mut operations, mut products, mut peak) = (0, 0, 0);
        let mut column = self.lead;
        while column < self.tail {
            let factor = self.cells[column];
            if !factor.is_zero() {
                if let Some(pivot) = pivot_of(column) {
                    self.subtract_scaled(pivot, factor);
                    operations += 1;
                    products += pivot.nonzeros();
                    peak = peak.max(self.nonzeros);
                }
            }
            column += 1;
        }
        (operations, products, peak)
    }

    /// Scale so the leading coefficient is one, reporting whether an inverse was needed.
    ///
    /// Scaling is unconditional, as in `crate::linalg::dense::rows`: zero times anything is
    /// zero, so testing for a zero cell decided nothing and only kept the loop from being widened.
    /// `inverse` is nonzero and a field has no zero divisors, so scaling cannot change which cells
    /// are zero and `nonzeros` is unaffected.
    pub fn normalize(&mut self) -> bool {
        let Some(coefficient) = self.leading_coefficient() else {
            return false;
        };
        if coefficient == F::ONE {
            return false;
        }
        // One inverse for the row, not one division per cell.
        let inverse = coefficient.inverse();
        #[cfg(feature = "research-work")]
        crate::linalg::work::counters(|work| work.normalized_cells += self.tail - self.lead);
        for column in self.lead..self.tail {
            self.cells[column] *= inverse;
        }
        debug_assert_eq!(self.cells[self.lead], F::ONE);
        true
    }

    /// `self -= factor * pivot` for a monic `pivot` that leads in the row's own lead column, whose
    /// cell holds `factor`: the lead's product is known to cancel, so the lead is cleared rather
    /// than computed.
    ///
    /// With `COUNTED`, the nonzero count stays exact at two zero tests a product. Without, it is
    /// left stale, for a caller that has shown it does not need it, and [`Self::recount`] restores
    /// it (#1818).
    fn clear_lead<const COUNTED: bool>(&mut self, pivot: &SparseRow<F>, factor: F) {
        let Some((&(column, one), rest)) = pivot.entries().split_first() else {
            return;
        };
        debug_assert_eq!(
            column, self.lead,
            "the pivot leads in the row's lead column"
        );
        debug_assert!(one == F::ONE, "a monic pivot");
        debug_assert!(self.cells[column] == factor && !factor.is_zero());
        self.cells[column] = F::zero();
        let factor = factor.prepare_factor();
        if COUNTED {
            self.nonzeros -= 1;
            for (column, coefficient) in rest {
                let before = self.cells[*column];
                let after = before - coefficient.mul_prepared(&factor);
                self.cells[*column] = after;
                self.nonzeros += usize::from(before.is_zero());
                self.nonzeros -= usize::from(after.is_zero());
            }
        } else {
            for (column, coefficient) in rest {
                self.cells[*column] -= coefficient.mul_prepared(&factor);
            }
        }
        if let Some(&(column, _)) = rest.last() {
            self.tail = self.tail.max(column + 1);
        }
    }

    /// Restore the nonzero count from the cells, after a [`Self::clear_lead`] that left it stale.
    fn recount(&mut self) {
        self.nonzeros = if self.lead < self.tail {
            self.cells[self.lead..self.tail]
                .iter()
                .filter(|cell| !cell.is_zero())
                .count()
        } else {
            0
        };
    }

    /// [`Self::leading_column`] without the nonzero count: the scan stops at the tail instead.
    fn leading_column_before_tail(&mut self) -> Option<usize> {
        let mut column = self.lead;
        while column < self.tail && self.cells[column].is_zero() {
            column += 1;
        }
        self.lead = column;
        (column < self.tail).then_some(column)
    }
}

/// Whether [`eliminate_rows`] may take [`eliminate_from_uncounted`] when asked (#1818). Off under
/// `research-work`, whose density trace reads the count on every application.
const UNCOUNTED_APPLICATIONS: bool = !cfg!(feature = "research-work");

#[cfg(test)]
thread_local! {
    /// Applications run uncounted and recounts paid, so the oracle tests can show they ran both.
    static GATE: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

/// [`crate::linalg::row_echelon_with`] with sparse pivots and a dense working row.
pub(crate) fn accumulated_row_echelon<F: FiniteField>(
    matrix: &mut SparseMatrix<F>,
    max_nonzeros: usize,
    uncounted: bool,
) -> Result<EliminationStatistics, usize> {
    let initial_nonzeros = matrix.nonzeros();
    let mut statistics = EliminationStatistics {
        initial_nonzeros,
        peak_nonzeros: initial_nonzeros,
        ..Default::default()
    };
    if initial_nonzeros > max_nonzeros {
        return Err(initial_nonzeros);
    }

    let mut pivot_of_column = PivotIndex::new(matrix.num_columns(), matrix.num_rows());
    let mut resident = initial_nonzeros;
    #[cfg(feature = "research-multirow")]
    if super::band::mode() != super::band::Mode::Single {
        super::band::eliminate_from(
            matrix,
            0,
            &mut pivot_of_column,
            &mut statistics,
            &mut resident,
            max_nonzeros,
        )?;
        statistics.final_nonzeros = resident;
        return Ok(statistics);
    }
    let mut accumulator = DenseAccumulator::new(matrix.num_columns());
    eliminate_rows(
        matrix,
        0,
        &mut pivot_of_column,
        &mut statistics,
        &mut resident,
        &mut accumulator,
        max_nonzeros,
        uncounted,
    )?;

    statistics.final_nonzeros = resident;
    debug_assert_eq!(statistics.final_nonzeros, matrix.nonzeros());
    debug_assert_eq!(statistics.rank, matrix.nonzero_rows());
    debug_assert_eq!(statistics.rank + statistics.zero_rows, matrix.num_rows());
    Ok(statistics)
}

/// [`crate::linalg::reduce_rows_against_pivots_with`] with sparse pivots and a dense working row.
pub(crate) fn accumulated_reduce_rows_against_pivots<F: FiniteField>(
    matrix: &mut SparseMatrix<F>,
    split: usize,
    pivot_of_column: &mut PivotIndex,
    statistics: &mut EliminationStatistics,
    max_nonzeros: usize,
    uncounted: bool,
) -> Result<(), usize> {
    let mut resident = statistics.initial_nonzeros;
    #[cfg(feature = "research-multirow")]
    if super::band::mode() != super::band::Mode::Single {
        super::band::eliminate_from(
            matrix,
            split,
            pivot_of_column,
            statistics,
            &mut resident,
            max_nonzeros,
        )?;
        statistics.final_nonzeros = resident;
        return Ok(());
    }
    let mut accumulator = DenseAccumulator::new(matrix.num_columns());
    eliminate_rows(
        matrix,
        split,
        pivot_of_column,
        statistics,
        &mut resident,
        &mut accumulator,
        max_nonzeros,
        uncounted,
    )?;
    statistics.final_nonzeros = resident;
    Ok(())
}

/// [`crate::linalg::echelon::sweep_rows_against_pivots`] through a dense working row.
///
/// Unlike [`eliminate_from`], a row does not stop at its first unpivoted column: it walks every
/// column to its tail, so the result is free of every upper pivot column, not only those left of
/// its own lead. A pivot's entries lie at or right of its lead, so one ascending walk suffices.
pub(crate) fn accumulated_sweep_rows_against_pivots<F: FiniteField>(
    matrix: &mut SparseMatrix<F>,
    split: usize,
    pivot_of_column: &PivotIndex,
    statistics: &mut EliminationStatistics,
    max_nonzeros: usize,
) -> Result<(), usize> {
    let mut resident = statistics.initial_nonzeros;
    let mut accumulator = DenseAccumulator::new(matrix.num_columns());
    for index in split..matrix.num_rows() {
        // Dropped once scattered, so the live count holds one copy of the row, not two.
        let row = std::mem::take(&mut matrix.rows_mut()[index]);
        resident -= row.nonzeros();
        accumulator.load(&row);
        drop(row);
        let mut column = accumulator.lead;
        while column < accumulator.tail {
            let factor = accumulator.cells[column];
            if !factor.is_zero() {
                if let Some(pivot) = pivot_of_column.pivot_of(column) {
                    accumulator.subtract_scaled(matrix.row(pivot), factor);
                    statistics.row_operations += 1;
                    let live = resident + accumulator.nonzeros();
                    statistics.peak_nonzeros = statistics.peak_nonzeros.max(live);
                    if live > max_nonzeros {
                        return Err(live);
                    }
                }
            }
            column += 1;
        }
        let row = accumulator.take();
        if row.is_zero() {
            statistics.zero_rows += 1;
        }
        resident += row.nonzeros();
        statistics.peak_nonzeros = statistics.peak_nonzeros.max(resident);
        matrix.rows_mut()[index] = row;
    }
    statistics.final_nonzeros = resident;
    Ok(())
}

/// Rows `[first..]` through [`eliminate_from`], or with `uncounted` through
/// [`eliminate_from_uncounted`] (#1818, off at every preset).
#[allow(clippy::too_many_arguments)]
fn eliminate_rows<F: FiniteField>(
    matrix: &mut SparseMatrix<F>,
    first: usize,
    pivot_of_column: &mut PivotIndex,
    statistics: &mut EliminationStatistics,
    resident: &mut usize,
    accumulator: &mut DenseAccumulator<F>,
    max_nonzeros: usize,
    uncounted: bool,
) -> Result<(), usize> {
    if uncounted && UNCOUNTED_APPLICATIONS {
        eliminate_from_uncounted(
            matrix,
            first,
            pivot_of_column,
            statistics,
            resident,
            accumulator,
            max_nonzeros,
        )
    } else {
        eliminate_from(
            matrix,
            first,
            pivot_of_column,
            statistics,
            resident,
            accumulator,
            max_nonzeros,
        )
    }
}

/// Rows `[first..]` reduced through `accumulator` against `pivot_of_column`.
fn eliminate_from<F: FiniteField>(
    matrix: &mut SparseMatrix<F>,
    first: usize,
    pivot_of_column: &mut PivotIndex,
    statistics: &mut EliminationStatistics,
    resident: &mut usize,
    accumulator: &mut DenseAccumulator<F>,
    max_nonzeros: usize,
) -> Result<(), usize> {
    #[cfg(feature = "research-work")]
    let mut allocated = if crate::linalg::work::enabled() {
        matrix.entry_capacity()
    } else {
        0
    };
    #[cfg(feature = "research-work")]
    crate::linalg::work::memory(
        *resident,
        allocated,
        accumulator.cells.capacity() * std::mem::size_of::<F>(),
        0,
        std::mem::size_of::<(usize, F)>(),
    );
    for index in first..matrix.num_rows() {
        #[cfg(feature = "research-work")]
        let _discovery = crate::linalg::work::discovery_row(index);
        // Taken out so the pivot rows, which are still in the matrix, can be read while this one
        // is rewritten. A pivot's index is always one already processed, so never this one.
        let row = std::mem::take(&mut matrix.rows_mut()[index]);
        *resident -= row.nonzeros();
        #[cfg(feature = "research-work")]
        let (original_entries, original_capacity) = (row.nonzeros(), row.capacity());
        #[cfg(feature = "research-work")]
        crate::linalg::work::target(index);
        accumulator.load(&row);

        while let Some(column) = accumulator.leading_column() {
            #[cfg(feature = "research-work")]
            crate::linalg::work::discovery_pivot(
                column,
                pivot_of_column.pivot_of(column),
                first,
                pivot_of_column
                    .pivot_of(column)
                    .map_or(0, |pivot| matrix.row(pivot).nonzeros()),
            );
            match pivot_of_column.pivot_of(column) {
                Some(pivot_index) => {
                    // Every pivot's leading coefficient is one, so the factor that clears this
                    // column is this row's own leading coefficient.
                    let factor = accumulator
                        .leading_coefficient()
                        .expect("a row with a leading column has a leading coefficient");
                    accumulator.subtract_scaled(matrix.row(pivot_index), factor);
                    statistics.row_operations += 1;
                    let live = *resident + accumulator.nonzeros();
                    statistics.peak_nonzeros = statistics.peak_nonzeros.max(live);
                    if live > max_nonzeros {
                        return Err(live);
                    }
                }
                None => {
                    if accumulator.normalize() {
                        statistics.pivot_inversions += 1;
                    }
                    pivot_of_column.insert(column, index);
                    statistics.rank += 1;
                    break;
                }
            }
        }

        let row = accumulator.take();
        #[cfg(feature = "research-work")]
        crate::linalg::work::discovery_finish(row.leading_column());
        #[cfg(feature = "research-work")]
        {
            // The loaded input row still owns its buffer until this iteration ends.
            crate::linalg::work::memory(
                *resident + original_entries + row.nonzeros(),
                allocated + row.capacity(),
                accumulator.cells.capacity() * std::mem::size_of::<F>(),
                0,
                std::mem::size_of::<(usize, F)>(),
            );
            allocated = allocated.saturating_sub(original_capacity) + row.capacity();
        }
        if row.is_zero() {
            statistics.zero_rows += 1;
        }
        *resident += row.nonzeros();
        statistics.peak_nonzeros = statistics.peak_nonzeros.max(*resident);
        matrix.rows_mut()[index] = row;
    }
    Ok(())
}

/// [`eliminate_from`] with #1818's uncounted applications: an application whose bound shows the
/// live count cannot pass the peak runs with no zero tests, and the row is recounted when the
/// bound stops showing it. Rows, statistics and the budget's error are [`eliminate_from`]'s; the
/// oracle tests hold it to them. Never reached under `research-work`, whose density trace reads
/// the count on every application.
fn eliminate_from_uncounted<F: FiniteField>(
    matrix: &mut SparseMatrix<F>,
    first: usize,
    pivot_of_column: &mut PivotIndex,
    statistics: &mut EliminationStatistics,
    resident: &mut usize,
    accumulator: &mut DenseAccumulator<F>,
    max_nonzeros: usize,
) -> Result<(), usize> {
    // Every caller has checked the input against the budget, and every later peak passed the
    // check, so an application that cannot pass the peak cannot pass the budget either.
    debug_assert!(statistics.peak_nonzeros <= max_nonzeros);
    for index in first..matrix.num_rows() {
        // Taken out so the pivot rows, which are still in the matrix, can be read while this one
        // is rewritten. A pivot's index is always one already processed, so never this one.
        let row = std::mem::take(&mut matrix.rows_mut()[index]);
        *resident -= row.nonzeros();
        accumulator.load(&row);
        // The row's nonzeros: exact while `counted`, otherwise an upper bound (#1818).
        let mut bound = accumulator.nonzeros;
        let mut counted = true;

        loop {
            let found = if counted {
                accumulator.leading_column()
            } else {
                accumulator.leading_column_before_tail()
            };
            let Some(column) = found else {
                break;
            };
            match pivot_of_column.pivot_of(column) {
                Some(pivot_index) => {
                    // Every pivot's leading coefficient is one, so the factor that clears this
                    // column is this row's own leading coefficient.
                    let pivot = matrix.row(pivot_index);
                    let factor = accumulator.cells[column];
                    statistics.row_operations += 1;
                    // Cleared, the lead leaves the row, and the pivot adds at most its other
                    // entries, all right of the lead and left of the new tail.
                    let tail = accumulator
                        .tail
                        .max(pivot.trailing_column().map_or(0, |last| last + 1));
                    bound = (bound + pivot.nonzeros() - 2).min(tail - column - 1);
                    if *resident + bound <= statistics.peak_nonzeros {
                        // The live count cannot pass the peak, so neither the peak nor the
                        // budget, which the peak never exceeds, can move: skip the count.
                        accumulator.clear_lead::<false>(pivot, factor);
                        counted = false;
                        #[cfg(test)]
                        GATE.with(|gate| gate.set((gate.get().0 + 1, gate.get().1)));
                        continue;
                    }
                    if counted {
                        accumulator.clear_lead::<true>(pivot, factor);
                    } else {
                        accumulator.clear_lead::<false>(pivot, factor);
                        accumulator.recount();
                        counted = true;
                        #[cfg(test)]
                        GATE.with(|gate| gate.set((gate.get().0, gate.get().1 + 1)));
                    }
                    bound = accumulator.nonzeros();
                    let live = *resident + bound;
                    statistics.peak_nonzeros = statistics.peak_nonzeros.max(live);
                    if live > max_nonzeros {
                        return Err(live);
                    }
                }
                None => {
                    if !counted {
                        accumulator.recount();
                        counted = true;
                    }
                    if accumulator.normalize() {
                        statistics.pivot_inversions += 1;
                    }
                    pivot_of_column.insert(column, index);
                    statistics.rank += 1;
                    break;
                }
            }
        }
        if !counted {
            accumulator.recount();
        }

        let row = accumulator.take();
        if row.is_zero() {
            statistics.zero_rows += 1;
        }
        *resident += row.nonzeros();
        statistics.peak_nonzeros = statistics.peak_nonzeros.max(*resident);
        matrix.rows_mut()[index] = row;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::DenseAccumulator;
    use crate::{fields::Zp13, linalg::sparse::SparseRow, FiniteField, One};

    type F = Zp13;

    fn row(entries: &[(usize, u64)]) -> SparseRow<F> {
        SparseRow::new(
            &entries
                .iter()
                .map(|(column, value)| (*column, F::new(*value)))
                .collect::<Vec<_>>(),
        )
    }

    /// #1033: the forward density trace files each application's products under the target's
    /// density before it, and records the row at intake, at each checkpoint and at the end.
    #[cfg(feature = "research-work")]
    #[test]
    fn test_density_trace_buckets_products_by_target_density() {
        use crate::linalg::work::{measure, DENSITY_BUCKETS};
        let ((), report) = measure(|| {
            let mut accumulator = DenseAccumulator::<F>::new(10);
            // Two nonzeros from lead 0 over ten columns: 20%, bucket 4 of 20.
            accumulator.load(&row(&[(0, 1), (1, 1)]));
            let full = row(&(0..10).map(|c| (c, 1)).collect::<Vec<_>>());
            accumulator.leading_column();
            accumulator.subtract_scaled(&full, F::one());
            // Eight nonzeros remain, from lead 2: 8 of 8 columns, the top bucket.
            assert_eq!(accumulator.leading_column(), Some(2));
            let tail = row(&[(2, 1), (3, 1)]);
            accumulator.subtract_scaled(&tail, -F::one());
            accumulator.take();
        });
        let trace = &report.outside_batch.forward_density;
        let mut expected = [0; DENSITY_BUCKETS];
        expected[4] = 10;
        expected[DENSITY_BUCKETS - 1] = 2;
        assert_eq!(trace.products_by_span, expected);
        assert_eq!(
            trace.products_by_span.iter().sum::<usize>(),
            report.outside_batch.forward.coefficient_products
        );
        // Width density before the second application is 8 of 10: bucket 16.
        assert_eq!(trace.products_by_width[16], 2);
        assert_eq!(trace.rows_at_checkpoint[0][4], 1, "intake at 20%");
        assert_eq!(trace.rows_at_checkpoint[1][DENSITY_BUCKETS - 1], 1);
        assert_eq!(trace.rows_at_end.iter().sum::<usize>(), 1);
    }

    /// Loading and taking a row round-trips and leaves the accumulator zero again.
    #[test]
    fn test_load_and_take_round_trip() {
        let mut accumulator = DenseAccumulator::<F>::new(8);
        let original = row(&[(1, 3), (5, 7)]);
        accumulator.load(&original);
        assert_eq!(accumulator.nonzeros(), 2);
        assert_eq!(accumulator.take(), original);
        assert_eq!(accumulator.nonzeros(), 0);
        assert_eq!(accumulator.take(), SparseRow::zero());
    }

    /// Loading over a row that was not taken out is rejected rather than summing the two.
    #[test]
    #[should_panic(expected = "still holds a row")]
    fn test_load_over_a_live_row_panics() {
        let mut accumulator = DenseAccumulator::<F>::new(4);
        accumulator.load(&row(&[(0, 1)]));
        accumulator.load(&row(&[(1, 1)]));
    }

    /// Subtracting a scaled row tracks the leading column and the nonzero count exactly.
    #[test]
    fn test_subtract_scaled_tracks_the_support() {
        let mut accumulator = DenseAccumulator::<F>::new(6);
        accumulator.load(&row(&[(0, 2), (3, 1)]));

        // Clearing column 0 with a pivot that also touches columns 2 and 5.
        accumulator.subtract_scaled(&row(&[(0, 1), (2, 4), (5, 1)]), F::new(2));
        assert_eq!(accumulator.leading_column(), Some(2));
        assert_eq!(accumulator.nonzeros(), 3);
        assert_eq!(accumulator.take(), row(&[(2, 5), (3, 1), (5, 11)]));
    }

    /// At a modulus where the scatter takes Shoup's path, every boundary factor and coefficient
    /// gives the `u128` result, and cells that cancel leave the support.
    #[test]
    fn test_subtract_scaled_matches_wide_reduction_below_2_63() {
        use crate::fields::PrimeFieldElement64;
        const P: u64 = 9223372036854775783;
        type G = PrimeFieldElement64<P>;
        let values = [1, 2, P / 2, P - 2, P - 1];
        let pivot: Vec<(usize, u64)> = values
            .iter()
            .enumerate()
            .map(|(i, v)| (2 * i, *v))
            .collect();
        let pivot_row = SparseRow::new(
            &pivot
                .iter()
                .map(|(c, v)| (*c, G::new(*v)))
                .collect::<Vec<_>>(),
        );
        for factor in [0, 1, 2, P - 2, P - 1] {
            for start in [0, 1, P - 1] {
                let mut accumulator = DenseAccumulator::<G>::new(10);
                let loaded: Vec<(usize, G)> = (0..10).map(|c| (c, G::new(start))).collect();
                accumulator.load(&SparseRow::new(&loaded));
                accumulator.subtract_scaled(&pivot_row, G::new(factor));
                let mut expected = vec![start as u128; 10];
                for (column, value) in &pivot {
                    let product = (factor as u128 * *value as u128) % P as u128;
                    expected[*column] = (expected[*column] + P as u128 - product) % P as u128;
                }
                let live = expected.iter().filter(|v| **v != 0).count();
                assert_eq!(
                    accumulator.nonzeros(),
                    live,
                    "factor {factor}, start {start}"
                );
                let got: Vec<u128> = accumulator
                    .cells
                    .iter()
                    .map(|cell| cell.value() as u128)
                    .collect();
                assert_eq!(got, expected, "factor {factor}, start {start}");
            }
        }
    }

    /// Subtracting a row from itself with factor one empties the accumulator.
    #[test]
    fn test_self_subtraction_cancels() {
        let mut accumulator = DenseAccumulator::<F>::new(16);
        let original = row(&[(0, 5), (7, 9), (15, 12)]);
        accumulator.load(&original);
        accumulator.subtract_scaled(&original, F::ONE);
        assert_eq!(accumulator.nonzeros(), 0);
        assert_eq!(accumulator.leading_column(), None);
        assert_eq!(accumulator.take(), SparseRow::zero());
    }

    /// Normalizing divides through by the leading coefficient and reports the inverse it needed.
    #[test]
    fn test_normalize() {
        let mut accumulator = DenseAccumulator::<F>::new(5);
        accumulator.load(&row(&[(1, 5), (3, 2)]));
        assert_eq!(accumulator.leading_column(), Some(1));
        assert!(accumulator.normalize(), "an inverse was required");
        // 5 inverse mod 13 is 8, and 2 * 8 = 3.
        assert_eq!(accumulator.take(), row(&[(1, 1), (3, 3)]));

        let mut monic = DenseAccumulator::<F>::new(5);
        monic.load(&row(&[(1, 1), (3, 7)]));
        assert_eq!(monic.leading_column(), Some(1));
        assert!(!monic.normalize(), "no inverse should have been computed");
        assert_eq!(monic.take(), row(&[(1, 1), (3, 7)]));
    }

    /// A zero-width accumulator holds the zero row and never reports a leading column.
    #[test]
    fn test_zero_width() {
        let mut accumulator = DenseAccumulator::<F>::new(0);
        assert_eq!(accumulator.num_columns(), 0);
        accumulator.load(&SparseRow::zero());
        assert_eq!(accumulator.leading_column(), None);
        assert_eq!(accumulator.take(), SparseRow::zero());
    }

    /// The forward loop as it stood before #1818, on the accumulator's public steps: every
    /// application counted, the lead multiplied, the span scaled. The oracle the tests below hold
    /// [`super::eliminate_from`] to.
    fn reference_eliminate_from<G: FiniteField>(
        matrix: &mut crate::linalg::sparse::SparseMatrix<G>,
        first: usize,
        pivot_of_column: &mut crate::linalg::PivotIndex,
        statistics: &mut crate::linalg::sparse::EliminationStatistics,
        resident: &mut usize,
        max_nonzeros: usize,
    ) -> Result<(), usize> {
        let mut accumulator = DenseAccumulator::new(matrix.num_columns());
        for index in first..matrix.num_rows() {
            let row = std::mem::take(&mut matrix.rows_mut()[index]);
            *resident -= row.nonzeros();
            accumulator.load(&row);
            while let Some(column) = accumulator.leading_column() {
                match pivot_of_column.pivot_of(column) {
                    Some(pivot_index) => {
                        let factor = accumulator.leading_coefficient().unwrap();
                        accumulator.subtract_scaled(matrix.row(pivot_index), factor);
                        statistics.row_operations += 1;
                        let live = *resident + accumulator.nonzeros();
                        statistics.peak_nonzeros = statistics.peak_nonzeros.max(live);
                        if live > max_nonzeros {
                            return Err(live);
                        }
                    }
                    None => {
                        if accumulator.normalize() {
                            statistics.pivot_inversions += 1;
                        }
                        pivot_of_column.insert(column, index);
                        statistics.rank += 1;
                        break;
                    }
                }
            }
            let row = accumulator.take();
            if row.is_zero() {
                statistics.zero_rows += 1;
            }
            *resident += row.nonzeros();
            statistics.peak_nonzeros = statistics.peak_nonzeros.max(*resident);
            matrix.rows_mut()[index] = row;
        }
        Ok(())
    }

    type Outcome<G> = (
        Result<(), usize>,
        crate::linalg::sparse::SparseMatrix<G>,
        crate::linalg::sparse::EliminationStatistics,
    );

    /// One forward pass over rows `[split..]` from the state the public entry points set up:
    /// through [`super::eliminate_rows`] with the switch given, or with `None` the reference.
    fn forward<G: FiniteField>(
        uncounted: Option<bool>,
        matrix: &crate::linalg::sparse::SparseMatrix<G>,
        split: usize,
        max_nonzeros: usize,
    ) -> Outcome<G> {
        let mut matrix = matrix.clone();
        let initial_nonzeros = matrix.nonzeros();
        let mut statistics = crate::linalg::sparse::EliminationStatistics {
            initial_nonzeros,
            peak_nonzeros: initial_nonzeros,
            ..Default::default()
        };
        let mut pivots = crate::linalg::PivotIndex::new(matrix.num_columns(), matrix.num_rows());
        for index in 0..split {
            let column = matrix.row(index).leading_column().unwrap();
            pivots.insert(column, index);
            statistics.rank += 1;
        }
        let mut resident = initial_nonzeros;
        let result = if let Some(uncounted) = uncounted {
            let mut accumulator = DenseAccumulator::new(matrix.num_columns());
            super::eliminate_rows(
                &mut matrix,
                split,
                &mut pivots,
                &mut statistics,
                &mut resident,
                &mut accumulator,
                max_nonzeros,
                uncounted,
            )
        } else {
            reference_eliminate_from(
                &mut matrix,
                split,
                &mut pivots,
                &mut statistics,
                &mut resident,
                max_nonzeros,
            )
        };
        statistics.final_nonzeros = resident;
        (result, matrix, statistics)
    }

    /// A matrix whose upper `split` rows are monic pivots with distinct leads and whose lower rows
    /// are sparse noise plus combinations of one another, so rows cancel, fill in and vanish.
    fn oracle_matrix<G: FiniteField>(
        rng: &mut rand::rngs::StdRng,
        width: usize,
        split: usize,
        lower: usize,
        density: f64,
    ) -> crate::linalg::sparse::SparseMatrix<G> {
        use rand::{seq::SliceRandom, Rng};
        let element = |rng: &mut rand::rngs::StdRng| loop {
            let value = G::new(rng.gen::<u64>());
            if !value.is_zero() {
                return value;
            }
        };
        let mut leads: Vec<usize> = (0..width).collect();
        leads.shuffle(rng);
        let mut rows = Vec::new();
        for &lead in &leads[..split] {
            let mut entries = vec![(lead, G::ONE)];
            for column in lead + 1..width {
                if rng.gen_bool(density) {
                    entries.push((column, element(rng)));
                }
            }
            rows.push(SparseRow::new(&entries));
        }
        let mut noise: Vec<SparseRow<G>> = Vec::new();
        for _ in 0..lower {
            let mut entries = Vec::new();
            for column in 0..width {
                if rng.gen_bool(density) {
                    entries.push((column, element(rng)));
                }
            }
            let mut row = SparseRow::new(&entries);
            // A third of the rows are a combination of two earlier ones: rank defects and zeros.
            if noise.len() >= 2 && rng.gen_bool(0.33) {
                let a = &noise[rng.gen_range(0..noise.len())];
                let b = &noise[rng.gen_range(0..noise.len())];
                let mut accumulator = DenseAccumulator::new(width);
                accumulator.load(a);
                accumulator.subtract_scaled(b, element(rng));
                row = accumulator.take();
            }
            noise.push(row);
        }
        rows.extend(noise);
        crate::linalg::sparse::SparseMatrix::new(width, rows)
    }

    /// #1818's oracle: the forward pass, with the switch as given, reproduces the pre-#1818 loop's
    /// rows, their capacities, every statistic, and the budget's error at every budget from the
    /// input to the peak.
    fn forward_matches_the_reference<G: FiniteField>(seed: u64, uncounted_switch: bool) {
        use rand::{Rng, SeedableRng};
        let mut rng = rand::rngs::StdRng::seed_from_u64(seed);
        super::GATE.with(|gate| gate.set((0, 0)));
        for case in 0..40 {
            let width = rng.gen_range(1..60);
            let split = rng.gen_range(0..=width / 2);
            let lower = rng.gen_range(0..40);
            let density = [0.03, 0.1, 0.3, 0.7][case % 4];
            let matrix = oracle_matrix::<G>(&mut rng, width, split, lower, density);
            let (result, expected, statistics) = forward(None, &matrix, split, usize::MAX);
            assert_eq!(result, Ok(()));
            let (got, rows, got_statistics) =
                forward(Some(uncounted_switch), &matrix, split, usize::MAX);
            assert_eq!(got, Ok(()), "case {case}");
            assert_eq!(got_statistics, statistics, "case {case}");
            assert!(rows.rows() == expected.rows(), "case {case}");
            for (row, expected) in rows.rows().iter().zip(expected.rows()) {
                assert_eq!(row.capacity(), expected.capacity(), "case {case}");
            }
            for budget in matrix.nonzeros()..=statistics.peak_nonzeros {
                let reference = forward(None, &matrix, split, budget);
                let shipped = forward(Some(uncounted_switch), &matrix, split, budget);
                assert_eq!(shipped.0, reference.0, "case {case}, budget {budget}");
                assert_eq!(shipped.2, reference.2, "case {case}, budget {budget}");
                assert!(shipped.1.rows() == reference.1.rows());
            }
        }
        let (uncounted, recounts) = super::GATE.with(std::cell::Cell::get);
        if !(uncounted_switch && super::UNCOUNTED_APPLICATIONS) {
            assert_eq!(
                (uncounted, recounts),
                (0, 0),
                "the switch is off: the old loop ran"
            );
        } else {
            assert!(uncounted > 0, "no application ran uncounted");
            assert!(
                recounts > 0,
                "no application left the uncounted state mid-row"
            );
        }
    }

    #[test]
    fn test_forward_matches_the_reference_over_a_31_bit_prime() {
        forward_matches_the_reference::<crate::fields::Mersenne31>(1818, true);
    }

    #[test]
    fn test_forward_matches_the_reference_over_goldilocks() {
        forward_matches_the_reference::<crate::fields::Zp18446744069414584321>(1819, true);
    }

    #[test]
    fn test_forward_matches_the_reference_over_bn254() {
        forward_matches_the_reference::<crate::fields::Bn254Fr>(1820, true);
    }

    /// A tiny field cancels by chance on nearly every application, the count's hardest case.
    #[test]
    fn test_forward_matches_the_reference_over_a_tiny_field() {
        forward_matches_the_reference::<F>(1821, true);
    }

    /// With the switch off, every field's forward pass is the pre-#1818 loop: the reference's rows,
    /// capacities, statistics and budget errors, and the uncounted path never entered.
    #[test]
    fn test_the_switch_off_path_is_the_old_loop() {
        forward_matches_the_reference::<crate::fields::Mersenne31>(1822, false);
        forward_matches_the_reference::<crate::fields::Zp18446744069414584321>(1823, false);
        forward_matches_the_reference::<crate::fields::Bn254Fr>(1824, false);
        forward_matches_the_reference::<F>(1825, false);
    }
}
