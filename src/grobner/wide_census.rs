//! #1916's census: where conventional F4 reads or writes a whole exponent vector, and how much
//! of it is zero.
//!
//! A [`Site`] tallies full-width monomials: each is `N` exponent slots read, written or hashed,
//! and the tally keeps how many of them were nonzero. An [`Event`] counts work that reads support
//! lists and no full width. The counts are process-wide atomics, so one solve is read at a time:
//! [`reset`], run, [`snapshot`].

use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

use crate::Monomial;

/// A place that passes over full-width monomials.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Site {
    /// Setup: the scan for each generator's leading term.
    SetupLead,
    /// Setup: the monic copy of each generator.
    SetupClone,
    /// Setup: reading each generator term to form its sort key.
    SetupSortKey,
    /// Setup: writing each generator's terms in order.
    SetupWrite,
    /// Reading each generator term again for the closure's support lists.
    IndexGenerators,
    /// Reading each new row's terms for the closure's support lists.
    IndexRows,
    /// The pair update's lead, converted to a support list.
    IndexLeads,
    /// A stored pair: its lcm and two multipliers, written.
    PairStored,
    /// Symbolic preprocessing: each pair half's multiplier written and read back, and its lcm
    /// hashed.
    SymbolicSeed,
    /// Symbolic preprocessing: one full-width monomial written per column.
    SymbolicColumns,
    /// Symbolic preprocessing: one multiplier written per reducer row, and its lead hashed.
    SymbolicReducers,
    /// Construction: the columns copied into the sort and out of it, and the row origins cloned.
    ConstructionCopy,
    /// Construction: the two operands of each comparison in the column sort.
    ConstructionCompare,
    /// Elimination and extraction: a column hashed to ask whether a row led with it.
    CoveredProbe,
    /// Extraction: a new row's terms written from the columns.
    ExtractionWrite,
    /// After the loop: the two operands of each lead-divides-lead test.
    MaterializeDivides,
    /// After the loop: each kept element's terms hashed into a polynomial.
    MaterializeTerms,
}

/// Work on support lists, with no full-width read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Event {
    /// Reducer search: scan steps the folded support mask decided.
    ReducerMaskDecided,
    /// Reducer search: support-list divisions tried after the mask.
    ReducerTests,
    /// Reducer search: support entries those divisions read.
    ReducerSlots,
    /// Pair update: lcms formed as support lists.
    PairLcms,
    /// Pair update: support entries those lcms merged.
    PairLcmSlots,
    /// Pair update, criterion B: pending pairs visited, removed ones included.
    PendingVisited,
    /// Pair update, criterion B: exponents read from a stored full-width lcm.
    CriterionBSlots,
    /// Setup: comparisons of two sort keys.
    SortKeyCompares,
}

const SITES: usize = Site::MaterializeTerms as usize + 1;
const EVENTS: usize = Event::SortKeyCompares as usize + 1;

/// Full-width monomials at one site.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Tally {
    /// Monomials passed.
    pub monomials: u64,
    /// Exponent slots: `N` a monomial.
    pub slots: u64,
    /// Slots holding a nonzero exponent.
    pub nonzero: u64,
}

static TALLIES: [[AtomicU64; 3]; SITES] = [const { [const { AtomicU64::new(0) }; 3] }; SITES];
static COUNTS: [AtomicU64; EVENTS] = [const { AtomicU64::new(0) }; EVENTS];

impl Site {
    /// Every site, in declaration order.
    pub const ALL: [Site; SITES] = [
        Site::SetupLead,
        Site::SetupClone,
        Site::SetupSortKey,
        Site::SetupWrite,
        Site::IndexGenerators,
        Site::IndexRows,
        Site::IndexLeads,
        Site::PairStored,
        Site::SymbolicSeed,
        Site::SymbolicColumns,
        Site::SymbolicReducers,
        Site::ConstructionCopy,
        Site::ConstructionCompare,
        Site::CoveredProbe,
        Site::ExtractionWrite,
        Site::MaterializeDivides,
        Site::MaterializeTerms,
    ];
}

impl Event {
    /// Every event, in declaration order.
    pub const ALL: [Event; EVENTS] = [
        Event::ReducerMaskDecided,
        Event::ReducerTests,
        Event::ReducerSlots,
        Event::PairLcms,
        Event::PairLcmSlots,
        Event::PendingVisited,
        Event::CriterionBSlots,
        Event::SortKeyCompares,
    ];
}

/// `passes` passes over each of `monomials` at `site`.
pub(crate) fn dense<'a, const N: usize>(
    site: Site,
    passes: u64,
    monomials: impl IntoIterator<Item = &'a Monomial<N>>,
) {
    let (mut count, mut nonzero) = (0u64, 0u64);
    for monomial in monomials {
        count += 1;
        nonzero += monomial.exponents().iter().filter(|&&e| e != 0).count() as u64;
    }
    let tally = &TALLIES[site as usize];
    tally[0].fetch_add(passes * count, Relaxed);
    tally[1].fetch_add(passes * count * N as u64, Relaxed);
    tally[2].fetch_add(passes * nonzero, Relaxed);
}

/// `amount` more of `event`.
pub(crate) fn count(event: Event, amount: usize) {
    COUNTS[event as usize].fetch_add(amount as u64, Relaxed);
}

/// Zero every tally and count.
pub fn reset() {
    for cell in TALLIES.iter().flatten().chain(&COUNTS) {
        cell.store(0, Relaxed);
    }
}

/// The tallies by site and the counts by event.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Census {
    pub sites: Vec<(Site, Tally)>,
    pub events: Vec<(Event, u64)>,
}

/// The census since the last [`reset`].
pub fn snapshot() -> Census {
    let sites = Site::ALL
        .iter()
        .map(|&site| {
            let [monomials, slots, nonzero] = &TALLIES[site as usize];
            let tally = Tally {
                monomials: monomials.load(Relaxed),
                slots: slots.load(Relaxed),
                nonzero: nonzero.load(Relaxed),
            };
            (site, tally)
        })
        .collect();
    let events = Event::ALL
        .iter()
        .map(|&event| (event, COUNTS[event as usize].load(Relaxed)))
        .collect();
    Census { sites, events }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A tally holds `N` slots a monomial a pass and the nonzero ones among them; a count adds.
    #[test]
    fn test_a_tally_counts_slots_and_nonzero_exponents() {
        // Differences, not totals: the census is process-wide.
        let before = snapshot();
        let monomials = [
            Monomial::<40>::univariate(3, 2),
            &Monomial::<40>::univariate(0, 1) * &Monomial::<40>::univariate(39, 5),
        ];
        dense(Site::MaterializeTerms, 2, monomials.iter());
        count(Event::CriterionBSlots, 7);
        let after = snapshot();
        let site = Site::MaterializeTerms as usize;
        let (was, is) = (before.sites[site].1, after.sites[site].1);
        assert_eq!(is.monomials - was.monomials, 4, "two monomials, two passes");
        assert_eq!(is.slots - was.slots, 160);
        assert_eq!(is.nonzero - was.nonzero, 6);
        let event = Event::CriterionBSlots as usize;
        assert_eq!(after.events[event].1 - before.events[event].1, 7);
    }
}
