//! Per selection round, including all-rejected rounds and failed attempts (#1947).
use super::{SigF4Error, SigF4Statistics};
use crate::grobner::F4Error;
use std::time::Duration;

/// Work in one signature queue round. Counts and clocks are deltas, except for
/// the degree, post-round queue size, matrix shape and local live-byte peak.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SignatureBatch {
    pub degree: u64,
    /// Pending entries removed before applying the criteria, including inputs.
    pub entries: usize,
    /// Selected targets including input rows, excluding promoted reducers.
    pub selected: usize,
    pub rows: usize,
    pub columns: usize,
    pub reducer_rows: usize,
    pub matrix_entries: u64,
    pub peak_live_bytes: usize,
    pub rejected_product: usize,
    pub rejected_koszul: usize,
    pub rejected_zero_row: usize,
    pub rejected_rewrite: usize,
    pub rejected_duplicate: usize,
    pub zero_rows: usize,
    /// Pivot-tail products of the round's eliminations (#2458).
    #[cfg(feature = "research-round-products")]
    pub coefficient_products: u64,
    #[cfg(feature = "research-round-products")]
    pub products_on_zero_rows: u64,
    pub pending: usize,
    pub bookkeeping: Duration,
    pub symbolic: Duration,
    pub elimination: Duration,
    pub wall: Duration,
    /// False for the last, partial round of an engine error.
    pub completed: bool,
}

/// Return true to stop after a completed signature round, before another batch
/// or final interreduction. A stop yields `F4Error::StoppedByObserver`.
pub trait SignatureBatchObserver {
    /// Optionally collect selected claim matrices before promotion or fallback.
    /// Snapshot allocations are outside the live budget.
    fn capture(&mut self) -> Option<&mut dyn super::capture::CaptureSink> {
        None
    }

    fn should_stop(&mut self, batch: &SignatureBatch) -> bool;
}

/// A measured signature attempt, including one discarded before conventional F4.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SignatureAttempt {
    pub wall: Duration,
    /// Peak charged against the live budget, including a refused charge.
    pub peak_live_bytes: usize,
    pub stop: Option<F4Error>,
    pub batches: Vec<SignatureBatch>,
}

impl SignatureBatch {
    // Isolate the three high-water marks while the engine updates this round.
    // finish restores the run maxima even on a refusal.
    pub(super) fn begin(s: &mut SigF4Statistics) -> Self {
        Self {
            rows: std::mem::take(&mut s.max_matrix_rows),
            columns: std::mem::take(&mut s.max_matrix_columns),
            peak_live_bytes: std::mem::take(&mut s.claim_peak_live_bytes),
            selected: s.targets - s.promoted_reducers,
            reducer_rows: s.reducer_rows,
            matrix_entries: s.matrix_entries,
            rejected_product: s.rejected_product,
            rejected_koszul: s.rejected_koszul,
            rejected_zero_row: s.rejected_zero_row,
            rejected_rewrite: s.rejected_rewrite,
            rejected_duplicate: s.rejected_duplicate,
            zero_rows: s.zero_rows,
            #[cfg(feature = "research-round-products")]
            coefficient_products: s.coefficient_products,
            #[cfg(feature = "research-round-products")]
            products_on_zero_rows: s.products_on_zero_rows,
            bookkeeping: s.bookkeeping,
            symbolic: s.symbolic,
            elimination: s.elimination,
            ..Self::default()
        }
    }

    pub(super) fn finish(self, s: &mut SigF4Statistics, result: &Result<bool, SigF4Error>) -> Self {
        if let Err(SigF4Error::Budget(F4Error::TooManyLiveBytes { bytes, .. })) = result {
            s.claim_peak_live_bytes = s.claim_peak_live_bytes.max(*bytes);
        }
        let batch = Self {
            rows: s.max_matrix_rows,
            columns: s.max_matrix_columns,
            peak_live_bytes: s.claim_peak_live_bytes,
            selected: s.targets - s.promoted_reducers - self.selected,
            reducer_rows: s.reducer_rows - self.reducer_rows,
            matrix_entries: s.matrix_entries - self.matrix_entries,
            rejected_product: s.rejected_product - self.rejected_product,
            rejected_koszul: s.rejected_koszul - self.rejected_koszul,
            rejected_zero_row: s.rejected_zero_row - self.rejected_zero_row,
            rejected_rewrite: s.rejected_rewrite - self.rejected_rewrite,
            rejected_duplicate: s.rejected_duplicate - self.rejected_duplicate,
            zero_rows: s.zero_rows - self.zero_rows,
            #[cfg(feature = "research-round-products")]
            coefficient_products: s.coefficient_products - self.coefficient_products,
            #[cfg(feature = "research-round-products")]
            products_on_zero_rows: s.products_on_zero_rows - self.products_on_zero_rows,
            bookkeeping: s.bookkeeping - self.bookkeeping,
            symbolic: s.symbolic - self.symbolic,
            elimination: s.elimination - self.elimination,
            completed: result.is_ok(),
            ..Self::default()
        };
        s.max_matrix_rows = self.rows.max(batch.rows);
        s.max_matrix_columns = self.columns.max(batch.columns);
        s.claim_peak_live_bytes = self.peak_live_bytes.max(batch.peak_live_bytes);
        batch
    }
}
