//! #1817's count: how many coefficient products each cell of the field reducer's working row
//! takes before it is read, which is what a delayed-reduction lane for a 4-limb field would keep
//! of the reductions (`docs/research/1817-signature-cell-depth.md`).
//!
//! The accounting is #1801's (`docs/research/bn254-reduction-count.md` §1 and §2): a lane pays one
//! wide reduction per cell the row loaded or a product touched, and one field product per pivot
//! application to rescale the multiplier. A pivot's tail only reaches columns to its right, so a
//! cell has all its products by the time the reducer passes it, and the cells are tallied when
//! the row ends.
//!
//! The reducer has no handle on its caller, so rows report to a process-wide tally: [`take`]
//! before a run and after it. Runs in one process must not overlap.

use std::{
    cell::Cell,
    sync::{Mutex, PoisonError},
};

/// A cell no entry was loaded into and no product reached.
const UNTOUCHED: u32 = u32::MAX;

/// Which reducer a row belongs to: batch elimination, or the final interreduction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Section {
    Batches = 0,
    Interreduction = 1,
}

/// The tally of one [`Section`].
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CellDepths {
    /// Rows reduced: calls of the field reducer with at least one entry.
    pub rows: u64,
    /// Entries the rows loaded.
    pub loaded: u64,
    /// Pivot applications, `A`: a lane rescales one multiplier for each.
    pub applications: u64,
    /// Coefficient products, `P`: the entries right of the lead of every pivot applied.
    pub products: u64,
    /// `cells[d]`: cells read after `d` products. Their sum is the reads, `R`.
    pub cells: Vec<u64>,
}

impl CellDepths {
    /// Cells read, `R`: every cell a row loaded or a product touched.
    pub fn reads(&self) -> u64 {
        self.cells.iter().sum()
    }

    /// The reductions a lane still does, `R + A`, against the `P` the field route does today.
    pub fn kept(&self) -> u64 {
        self.reads() + self.applications
    }

    /// The most products one cell took before its read.
    pub fn deepest(&self) -> usize {
        self.cells.len().saturating_sub(1)
    }

    /// The reads of cells that took `from..=to` products, and the products that landed in them.
    pub fn between(&self, from: usize, to: usize) -> (u64, u64) {
        let mut sum = (0, 0);
        for (depth, &cells) in self.cells.iter().enumerate().skip(from) {
            if depth > to {
                break;
            }
            sum.0 += cells;
            sum.1 += cells * depth as u64;
        }
        sum
    }

    fn add(&mut self, other: &Self) {
        self.rows += other.rows;
        self.loaded += other.loaded;
        self.applications += other.applications;
        self.products += other.products;
        if self.cells.len() < other.cells.len() {
            self.cells.resize(other.cells.len(), 0);
        }
        for (mine, theirs) in self.cells.iter_mut().zip(&other.cells) {
            *mine += theirs;
        }
    }
}

/// One row's working cells: the products each has taken, and which were ever written.
pub struct Row {
    depth: Vec<u32>,
    written: Vec<u32>,
    count: CellDepths,
    section: Section,
}

impl Row {
    /// A row over `ncols` columns that loads an entry at each of `columns`.
    pub fn load(columns: impl IntoIterator<Item = usize>, ncols: usize, section: Section) -> Self {
        let mut row = Self {
            depth: vec![UNTOUCHED; ncols],
            written: Vec::new(),
            count: CellDepths::default(),
            section,
        };
        for column in columns {
            debug_assert_eq!(row.depth[column], UNTOUCHED, "an entry per column");
            row.depth[column] = 0;
            row.written.push(column as u32);
            row.count.loaded += 1;
        }
        row.count.rows = u64::from(row.count.loaded > 0);
        row
    }

    /// A pivot is applied: one product into each of `tail`, its columns right of its lead.
    pub fn apply(&mut self, tail: impl IntoIterator<Item = usize>) {
        self.count.applications += 1;
        for column in tail {
            self.count.products += 1;
            let depth = &mut self.depth[column];
            if *depth == UNTOUCHED {
                *depth = 0;
                self.written.push(column as u32);
            }
            *depth += 1;
        }
    }

    /// The row's tally: each written cell is read once, with the products it took.
    pub fn finish(&mut self) -> CellDepths {
        let mut count = std::mem::take(&mut self.count);
        for column in self.written.drain(..) {
            let depth = std::mem::replace(&mut self.depth[column as usize], UNTOUCHED) as usize;
            if count.cells.len() <= depth {
                count.cells.resize(depth + 1, 0);
            }
            count.cells[depth] += 1;
        }
        count
    }
}

impl Drop for Row {
    fn drop(&mut self) {
        let count = self.finish();
        if count.rows > 0 {
            TALLY.lock().unwrap_or_else(PoisonError::into_inner)[self.section as usize].add(&count);
        }
    }
}

static TALLY: Mutex<[CellDepths; 2]> = Mutex::new([
    CellDepths {
        rows: 0,
        loaded: 0,
        applications: 0,
        products: 0,
        cells: Vec::new(),
    },
    CellDepths {
        rows: 0,
        loaded: 0,
        applications: 0,
        products: 0,
        cells: Vec::new(),
    },
]);

thread_local! {
    /// Set by the interreduction's entry to the reducer, for the row it is about to reduce.
    static INTERREDUCING: Cell<bool> = const { Cell::new(false) };
}

/// The next row this thread reduces is the interreduction's.
pub(super) fn mark_interreduction() {
    INTERREDUCING.with(|flag| flag.set(true));
}

/// The section of the row this thread is about to reduce; clears the mark.
pub(super) fn section() -> Section {
    if INTERREDUCING.with(|flag| flag.replace(false)) {
        Section::Interreduction
    } else {
        Section::Batches
    }
}

/// The tallies since the last call, indexed by [`Section`], and resets them.
pub fn take() -> [CellDepths; 2] {
    std::mem::take(&mut *TALLY.lock().unwrap_or_else(PoisonError::into_inner))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::Bn254Fr,
        grobner::{
            benchmark_systems::katsura,
            sigf4::{sig_f4_reported, SigF4Options},
        },
        MonomialOrder,
    };

    /// A row loaded at columns 0 and 2, a pivot reaching 1, 2 and 3 and one reaching 2 and 3:
    /// four cells read, after 0, 1, 2 and 2 products.
    #[test]
    fn test_a_row_counts_products_per_cell() {
        let mut row = Row::load([0, 2], 6, Section::Batches);
        row.apply([1, 2, 3]);
        row.apply([2, 3]);
        let count = row.finish();
        assert_eq!(
            count,
            CellDepths {
                rows: 1,
                loaded: 2,
                applications: 2,
                products: 5,
                cells: vec![1, 1, 2],
            }
        );
        assert_eq!(count.reads(), 4);
        assert_eq!(count.kept(), 6);
        assert_eq!(count.deepest(), 2);
        assert_eq!(count.between(0, 0), (1, 0));
        assert_eq!(count.between(1, 4), (3, 5));
        assert_eq!(count.between(3, usize::MAX), (0, 0));
        // The row is left clean: a second finish counts nothing.
        assert_eq!(row.finish(), CellDepths::default());
    }

    #[test]
    fn test_an_empty_row_is_not_a_row() {
        let mut row = Row::load([], 4, Section::Batches);
        assert_eq!(row.finish(), CellDepths::default());
    }

    #[test]
    fn test_tallies_add_cell_by_cell() {
        let mut sum = CellDepths {
            rows: 1,
            loaded: 2,
            applications: 1,
            products: 3,
            cells: vec![1, 3],
        };
        sum.add(&CellDepths {
            rows: 1,
            loaded: 1,
            applications: 2,
            products: 7,
            cells: vec![0, 1, 0, 2],
        });
        assert_eq!(
            sum,
            CellDepths {
                rows: 2,
                loaded: 3,
                applications: 3,
                products: 10,
                cells: vec![1, 4, 0, 2],
            }
        );
        assert_eq!(sum.products, sum.between(0, usize::MAX).1);
    }

    /// The one test that reads the process-wide tally. On a live run the engine's own product
    /// counters and the tally agree, in each section, and every product is in a counted cell.
    #[test]
    fn test_the_tally_matches_the_engines_products_over_bn254() {
        let system = katsura::<6, Bn254Fr>();
        let options = SigF4Options {
            workers: 1,
            ..SigF4Options::default()
        };
        take();
        let (basis, stats) =
            sig_f4_reported(&system, MonomialOrder::GradedReverseLexicographic, &options);
        basis.expect("the run completes");
        let [batches, interreduction] = take();
        assert_eq!(stats.lane_batches, 0, "no lane at four limbs");
        assert!(batches.products > 0);
        assert_eq!(batches.products, stats.coefficient_products);
        assert_eq!(interreduction.products, stats.interreduction_products);
        for count in [&batches, &interreduction] {
            assert_eq!(count.products, count.between(0, usize::MAX).1);
            assert!(count.reads() >= count.loaded);
            assert!(count.kept() >= count.applications);
        }
    }
}
