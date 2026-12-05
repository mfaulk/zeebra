//! #1636's count: what orders the work of the signature engine's symbolic preprocessing.
//!
//! Per thread and off until [`start`], as `lane_census` is. The stage is a closure. It builds the
//! batch's target rows, then searches every column those rows hold for a reducer; a reducer
//! found is built as a row, and the columns that row is first to hold are searched in their
//! turn. The census files each unit of that work under its **round**:
//!
//! - round 0 builds the target rows, which need nothing the batch produces;
//! - round `k` searches the columns first seen in round `k - 1` and builds the rows of the
//!   reducers found.
//!
//! A unit of round `k` needs one result of round `k - 1` and none of a later round, so a stage
//! that ran each round's units beside each other would run the rounds one after another, and
//! the number of rounds is the length of the dependency chain. The engine's work list is first
//! in, first out, so the round the census gives a column is the least any order could.
//!
//! A row's terms are each one monomial product and one lookup of the monomial table, but for a
//! reducer row's lead, which is the column that was searched and is not looked up again. A lookup
//! is an **insert** when the table has never held the monomial, a first **sighting** when the
//! batch has not held it (every insert is one), and a repeat otherwise. Only the engine's
//! default row construction is counted: the hooks are not in the row-reuse or flat-buffer paths.

use std::cell::RefCell;

/// One round of a batch's closure.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Round {
    /// Columns searched for a reducer. Zero in round 0.
    pub searches: u64,
    /// Searches the monomial's cached answer settled, no element examined.
    pub cached: u64,
    /// Searches the lead index answered. The rest scanned the elements added since the cache.
    pub indexed: u64,
    /// Elements scanned and index nodes visited.
    pub examined: u64,
    /// Rows built: the targets in round 0, the reducers found after it.
    pub rows: u64,
    /// The rows' terms, less each reducer row's lead: a monomial product and a table lookup each.
    pub terms: u64,
    /// The most such terms in one row.
    pub longest_row: u64,
    /// Lookups that put a monomial in the table.
    pub inserts: u64,
    /// Lookups that were a column's first in the batch, inserts among them: the columns the
    /// next round searches.
    pub sightings: u64,
}

/// One batch's symbolic stage.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Batch {
    pub rounds: Vec<Round>,
    /// Columns sorted.
    pub columns: u64,
    /// Row terms renumbered to their column's place in the sort.
    pub handles: u64,
}

/// Every batch of a run, in order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SymbolicCensus {
    pub batches: Vec<Batch>,
}

#[derive(Default)]
struct State {
    on: bool,
    census: SymbolicCensus,
    /// The batch being counted.
    batch: Option<Batch>,
    /// The round each column of the work list was first seen in.
    round_of: Vec<u32>,
    /// The round of the column being searched and of the row it finds.
    round: usize,
    /// The table's length after the last row.
    table_len: usize,
}

impl State {
    fn round(&mut self) -> &mut Round {
        let batch = self.batch.as_mut().expect("a batch is open");
        if batch.rounds.len() <= self.round {
            batch.rounds.resize(self.round + 1, Round::default());
        }
        &mut batch.rounds[self.round]
    }

    /// A row of the current round has `terms` terms and left the table and the work list at
    /// these lengths.
    fn row(&mut self, terms: usize, table_len: usize, work_len: usize) {
        let inserts = (table_len - self.table_len) as u64;
        let sightings = (work_len - self.round_of.len()) as u64;
        self.table_len = table_len;
        self.round_of.resize(work_len, self.round as u32);
        let round = self.round();
        round.rows += 1;
        round.terms += terms as u64;
        round.longest_row = round.longest_row.max(terms as u64);
        round.inserts += inserts;
        round.sightings += sightings;
    }
}

thread_local! {
    static STATE: RefCell<State> = RefCell::new(State::default());
}

/// Clears this thread's counts and starts counting.
pub fn start() {
    STATE.with_borrow_mut(|s| {
        *s = State {
            on: true,
            ..State::default()
        };
    });
}

/// Stops counting and returns this thread's counts.
pub fn finish() -> SymbolicCensus {
    STATE.with_borrow_mut(|s| std::mem::take(s).census)
}

/// Whether this thread is counting.
pub(super) fn active() -> bool {
    STATE.with_borrow(|s| s.on)
}

/// A batch's symbolic stage begins with the table at `table_len` monomials.
pub(super) fn begin(table_len: usize) {
    STATE.with_borrow_mut(|s| {
        if s.on {
            s.batch = Some(Batch::default());
            s.round_of.clear();
            s.round = 0;
            s.table_len = table_len;
        }
    });
}

/// A target row was built.
pub(super) fn target(terms: usize, table_len: usize, work_len: usize) {
    STATE.with_borrow_mut(|s| {
        if s.batch.is_some() {
            s.row(terms, table_len, work_len);
        }
    });
}

/// The column at `index` of the work list is about to be searched.
pub(super) fn column(index: usize) {
    STATE.with_borrow_mut(|s| {
        if s.batch.is_some() {
            s.round = s.round_of[index] as usize + 1;
            s.round().searches += 1;
        }
    });
}

/// How the search [`column`] announced was answered: from the cache alone when it examined
/// nothing and was not `indexed`.
pub(super) fn search(indexed: bool, examined: u64) {
    STATE.with_borrow_mut(|s| {
        if s.batch.is_some() {
            let round = s.round();
            round.examined += examined;
            round.indexed += u64::from(indexed);
            round.cached += u64::from(!indexed && examined == 0);
        }
    });
}

/// The reducer the last search found was built as a row of `terms` terms after its lead.
pub(super) fn reducer(terms: usize, table_len: usize, work_len: usize) {
    target(terms, table_len, work_len);
}

/// The batch's `columns` columns were sorted and its rows' `handles` terms renumbered.
pub(super) fn end(columns: usize, handles: usize) {
    STATE.with_borrow_mut(|s| {
        if let Some(mut batch) = s.batch.take() {
            batch.columns = columns as u64;
            batch.handles = handles as u64;
            s.census.batches.push(batch);
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::Zp2147483647,
        grobner::{
            benchmark_systems::katsura,
            sigf4::{sig_f4_reported, SigF4Options},
        },
        MonomialOrder,
    };

    /// The hooks file a row under the round after its column's, a column under the round of the
    /// row that first held it, and a lookup as an insert, a first sighting or a repeat.
    #[test]
    fn test_the_hooks_file_units_by_round() {
        start();
        begin(10);
        // Two targets: 3 terms (2 new to the table, 3 new to the batch), then 2 terms (1 repeat).
        target(3, 12, 3);
        target(2, 12, 4);
        // Column 0 has a reducer of 4 terms that brings columns 4 and 5; column 1 has none;
        // column 4, seen in round 1, has a reducer that brings nothing new.
        column(0);
        search(false, 7);
        reducer(4, 13, 6);
        column(1);
        search(false, 0);
        column(2);
        search(true, 3);
        column(3);
        search(false, 0);
        column(4);
        search(false, 2);
        reducer(2, 13, 6);
        column(5);
        search(false, 0);
        end(6, 11);
        let census = finish();
        let rounds = vec![
            Round {
                rows: 2,
                terms: 5,
                longest_row: 3,
                inserts: 2,
                sightings: 4,
                ..Round::default()
            },
            Round {
                searches: 4,
                cached: 2,
                indexed: 1,
                examined: 10,
                rows: 1,
                terms: 4,
                longest_row: 4,
                inserts: 1,
                sightings: 2,
            },
            Round {
                searches: 2,
                cached: 1,
                examined: 2,
                rows: 1,
                terms: 2,
                longest_row: 2,
                ..Round::default()
            },
        ];
        let batch = Batch {
            rounds,
            columns: 6,
            handles: 11,
        };
        assert_eq!(census.batches, vec![batch]);
    }

    /// Nothing is counted before `start` or after `finish`.
    #[test]
    fn test_nothing_is_counted_when_off() {
        begin(0);
        target(3, 3, 3);
        column(0);
        search(false, 1);
        end(3, 3);
        assert_eq!(finish(), SymbolicCensus::default());
    }

    /// On Katsura-7 the census holds the engine's own totals: a batch for each of its batches,
    /// the targets it built in round 0 and its reducer rows after it, one search for every
    /// column, and every column a first sighting. The basis is the uncounted run's.
    #[test]
    fn test_the_census_holds_the_engines_totals() {
        let system = katsura::<7, Zp2147483647>();
        let order = MonomialOrder::GradedReverseLexicographic;
        let options = SigF4Options::default();
        let (plain, _) = sig_f4_reported(&system, order, &options);
        start();
        let (basis, statistics) = sig_f4_reported(&system, order, &options);
        let census = finish();
        assert_eq!(basis.unwrap(), plain.unwrap());
        assert_eq!(census.batches.len(), statistics.batches);
        let sum = |f: fn(&Round) -> u64, from: usize| -> u64 {
            let rounds = |b: &Batch| b.rounds.iter().skip(from).map(f).sum::<u64>();
            census.batches.iter().map(rounds).sum()
        };
        let targets: u64 = census.batches.iter().map(|b| b.rounds[0].rows).sum();
        // A promoted reducer row (#961) is counted a target and was built a reducer.
        let promoted = statistics.promoted_reducers as u64;
        assert_eq!(targets + promoted, statistics.targets as u64);
        assert_eq!(sum(|r| r.rows, 1), statistics.reducer_rows as u64);
        let columns: u64 = census.batches.iter().map(|b| b.columns).sum();
        assert_eq!(sum(|r| r.searches, 0), columns);
        assert_eq!(sum(|r| r.sightings, 0), columns);
        let handles: u64 = census.batches.iter().map(|b| b.handles).sum();
        assert_eq!(sum(|r| r.terms, 0) + sum(|r| r.rows, 1), handles);
        assert!(sum(|r| r.inserts, 0) <= columns);
        assert!(census.batches.iter().any(|b| b.rounds.len() > 2));
        for batch in &census.batches {
            assert_eq!(batch.rounds[0].searches, 0);
            // A round's searches are the round before's first sightings.
            for pair in batch.rounds.windows(2) {
                assert_eq!(pair[1].searches, pair[0].sightings);
                assert!(pair[1].rows <= pair[1].searches);
            }
            assert_eq!(batch.rounds.last().unwrap().sightings, 0);
        }
    }
}
