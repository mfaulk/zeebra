//! #1638's count: what in final interreduction and in bookkeeping waits on what.
//!
//! Both stages run on the calling thread at every worker count. The census splits each into its
//! parts, clocks the parts, and counts the units of each part that read nothing another unit of
//! the same part writes.
//!
//! **Final interreduction** (`Engine::interreduce_in_columns`) builds a closure, orders its
//! columns, and sweeps each minimal element's tail against rows that are fixed before the sweep
//! starts. No sweep reads another sweep's result, so the census keeps each seed's products: the
//! largest is the floor of the sweep on any number of workers. The closure is built in rounds,
//! as symbolic preprocessing is (#1636): a reducer row found in one round brings the columns
//! the next round searches.
//!
//! **Bookkeeping** is the selection of a batch's targets and the insertion of its new elements.
//! Insertion makes every pair of a new element with an older one, asks the syzygy store whether
//! the pair's signature is covered, and inserts the pair's Koszul signature. The store is the
//! only thing one pair writes and another reads, so the census logs a round's store calls and
//! replays them ([`replay`]) against the store as it stood when the round began. The store is
//! one bucket a signature index and a call touches its own bucket only, so the replay also
//! clocks each index's calls by themselves.

use std::time::{Duration, Instant};

use super::signature::{Signature, SyzygySource, SyzygyStore};

/// One round of the interreduction closure: the columns it searched for a reducer, the reducer
/// rows it built and the terms of those rows.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ClosureRound {
    pub searched: usize,
    pub reducers: usize,
    pub terms: usize,
}

/// Final interreduction by part.
#[derive(Clone, Debug, Default)]
pub struct Interreduction {
    pub seeds: usize,
    /// Terms of the seeds' rows, interned before the first round.
    pub seed_terms: usize,
    pub columns: usize,
    pub rounds: Vec<ClosureRound>,
    /// Each seed's products in the sweep, in sweep order.
    pub seed_products: Vec<u64>,
    /// The minimal-basis selection and the closure.
    pub closure: Duration,
    /// Sorting the columns and renumbering the rows.
    pub order: Duration,
    /// Converting the rows to lane form, when the sweep is in a lane.
    pub lane: Duration,
    pub sweep: Duration,
    /// Building each reduced row's output.
    pub build: Duration,
}

/// One syzygy-store call of an insertion round.
#[derive(Clone, Copy, Debug)]
pub(super) enum Op<const N: usize> {
    /// The syzygy criterion on a new pair's signature.
    Query(Signature<N>),
    /// A pair's Koszul signature.
    Insert(Signature<N>),
}

/// What [`replay`] found in one round's store calls.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StoreCounts {
    pub queries: usize,
    /// Queries the store covered as it stood when the round began.
    pub covered_before: usize,
    /// Queries covered only by a Koszul signature inserted earlier in the same round.
    pub covered_in_round: usize,
    /// Queries not covered when they were made: the pairs pushed.
    pub pushed: usize,
    /// Pushed pairs that a Koszul signature inserted later in the round covers.
    pub pushed_covered_later: usize,
    pub inserts: usize,
    /// Inserts the store covered as it stood when the round began: refused by a read.
    pub inserts_covered_before: usize,
    /// Inserts the store kept.
    pub inserts_kept: usize,
}

/// A round's store calls, clocked six ways. Each is the best of three.
#[derive(Clone, Copy, Debug, Default)]
pub struct StoreClocks {
    /// As the engine made them, in order.
    pub serial: Duration,
    /// The inserts alone, in order.
    pub inserts: Duration,
    /// Every query against the store as the round began: reads only.
    pub queries_before: Duration,
    /// The queries that pass, against the store as the round ended: reads only.
    pub recheck: Duration,
    /// Every insert's signature against the store as the round began: reads only.
    pub insert_checks: Duration,
    /// The inserts that pass that read, in order.
    pub inserts_passing: Duration,
}

/// One signature index's store calls in a round: how many, and their time in the engine's order
/// with every other index's calls left out.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct IndexCalls {
    pub calls: u64,
    pub serial: Duration,
}

/// Replays one round's store calls. `before` is the store when the round began and `after` the
/// engine's store when it ended. The last value is indexed by signature index.
pub(super) fn replay<const N: usize>(
    before: &SyzygyStore<N>,
    after: &SyzygyStore<N>,
    ops: &[Op<N>],
) -> (StoreCounts, StoreClocks, Vec<IndexCalls>) {
    let mut counts = StoreCounts::default();
    let mut serial = before.clone();
    let mut survivors = Vec::new();
    let mut passing = Vec::new();
    for op in ops {
        match *op {
            Op::Insert(s) => {
                counts.inserts += 1;
                if before.covering(&s).is_some() {
                    counts.inserts_covered_before += 1;
                } else {
                    passing.push(s);
                }
                counts.inserts_kept += usize::from(serial.insert(s, SyzygySource::Koszul));
            }
            Op::Query(t) => {
                counts.queries += 1;
                if before.covering(&t).is_some() {
                    counts.covered_before += 1;
                    continue;
                }
                survivors.push(t);
                if serial.covering(&t).is_some() {
                    counts.covered_in_round += 1;
                } else {
                    counts.pushed += 1;
                    counts.pushed_covered_later += usize::from(after.covering(&t).is_some());
                }
            }
        }
    }
    assert_eq!(
        serial.len(),
        after.len(),
        "the replay's store is the engine's"
    );
    let best = |run: &dyn Fn() -> Duration| (0..3).map(|_| run()).min().unwrap_or_default();
    let index_of = |op: &Op<N>| match op {
        Op::Insert(s) | Op::Query(s) => s.index as usize,
    };
    let indices = ops.iter().map(index_of).max().map_or(0, |i| i + 1);
    let mut by_index = vec![IndexCalls::default(); indices];
    for (index, calls) in by_index.iter_mut().enumerate() {
        let own: Vec<Op<N>> = ops
            .iter()
            .filter(|op| index_of(op) == index)
            .copied()
            .collect();
        calls.calls = own.len() as u64;
        calls.serial = best(&|| {
            let mut store = before.clone();
            let clock = Instant::now();
            let mut hits = 0usize;
            for op in &own {
                match *op {
                    Op::Insert(s) => hits += usize::from(store.insert(s, SyzygySource::Koszul)),
                    Op::Query(t) => hits += usize::from(store.covering(&t).is_some()),
                }
            }
            std::hint::black_box(hits);
            clock.elapsed()
        });
    }
    let clocks = StoreClocks {
        serial: best(&|| {
            let mut store = before.clone();
            let clock = Instant::now();
            let mut hits = 0usize;
            for op in ops {
                match *op {
                    Op::Insert(s) => hits += usize::from(store.insert(s, SyzygySource::Koszul)),
                    Op::Query(t) => hits += usize::from(store.covering(&t).is_some()),
                }
            }
            std::hint::black_box(hits);
            clock.elapsed()
        }),
        inserts: best(&|| {
            let mut store = before.clone();
            let clock = Instant::now();
            let mut hits = 0usize;
            for op in ops {
                if let Op::Insert(s) = *op {
                    hits += usize::from(store.insert(s, SyzygySource::Koszul));
                }
            }
            std::hint::black_box(hits);
            clock.elapsed()
        }),
        queries_before: best(&|| {
            let clock = Instant::now();
            let mut hits = 0usize;
            for op in ops {
                if let Op::Query(t) = *op {
                    hits += usize::from(before.covering(&t).is_some());
                }
            }
            std::hint::black_box(hits);
            clock.elapsed()
        }),
        recheck: best(&|| {
            let clock = Instant::now();
            let mut hits = 0usize;
            for t in &survivors {
                hits += usize::from(after.covering(t).is_some());
            }
            std::hint::black_box(hits);
            clock.elapsed()
        }),
        insert_checks: best(&|| {
            let clock = Instant::now();
            let mut hits = 0usize;
            for op in ops {
                if let Op::Insert(s) = *op {
                    hits += usize::from(before.covering(&s).is_some());
                }
            }
            std::hint::black_box(hits);
            clock.elapsed()
        }),
        inserts_passing: best(&|| {
            let mut store = before.clone();
            let clock = Instant::now();
            for s in &passing {
                store.insert(*s, SyzygySource::Koszul);
            }
            let elapsed = clock.elapsed();
            assert_eq!(
                store.len(),
                after.len(),
                "the passing inserts make the store"
            );
            elapsed
        }),
    };
    (counts, clocks, by_index)
}

/// One batch's bookkeeping.
#[derive(Clone, Debug, Default)]
pub struct Round {
    /// Pending pairs the selection sorted.
    pub pending: usize,
    /// Distinct signatures among them: one syzygy query each, on a store nothing writes meanwhile.
    pub signatures: usize,
    pub rewriter_calls: u64,
    pub targets: usize,
    /// Elements the batch added.
    pub elements: usize,
    /// `(new, older)` pairs visited.
    pub pairs: u64,
    pub store: StoreCounts,
    pub clocks: StoreClocks,
    /// The store's calls of the round by signature index.
    pub by_index: Vec<IndexCalls>,
    /// Sorting the pending pairs.
    pub select_sort: Duration,
    /// The criteria on each distinct signature.
    pub select_criteria: Duration,
    /// Placing each new element among the ratio ranks.
    pub rank: Duration,
    /// The pair loops, store calls included.
    pub pair_loop: Duration,
    /// The rest of insertion.
    pub insert_rest: Duration,
}

/// The census of one run.
#[derive(Clone, Debug, Default)]
pub struct StageCensus {
    /// `None` when the column-space interreduction did not make the basis.
    pub interreduction: Option<Interreduction>,
    pub rounds: Vec<Round>,
}

/// The engine's log of the insertion round under way.
#[derive(Debug)]
pub(super) struct RoundLog<const N: usize> {
    pub(super) before: SyzygyStore<N>,
    pub(super) ops: Vec<Op<N>>,
    pub(super) rank: Duration,
    pub(super) pair_loop: Duration,
}

impl<const N: usize> RoundLog<N> {
    pub(super) fn new(before: SyzygyStore<N>) -> Self {
        Self {
            before,
            ops: Vec::new(),
            rank: Duration::ZERO,
            pair_loop: Duration::ZERO,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::Zp32003,
        grobner::{
            benchmark_systems::{eco, katsura},
            sigf4::{sig_f4_reported, SigF4Options},
        },
        Monomial, MonomialOrder,
    };

    fn sig(exponents: [u32; 3]) -> Signature<3> {
        Signature::new(Monomial::new(&exponents), 0)
    }

    /// A query is covered by the store as the round began, by an insert before it in the round,
    /// by one after it, or by nothing.
    #[test]
    fn test_replay_sorts_queries_by_what_covers_them() {
        let mut before = SyzygyStore::<3>::new(1);
        before.insert(sig([2, 0, 0]), SyzygySource::ZeroRow);
        let ops = [
            Op::Query(sig([3, 1, 0])), // covered before
            Op::Insert(sig([0, 2, 0])),
            Op::Query(sig([1, 2, 1])), // covered in the round
            Op::Query(sig([1, 1, 2])), // pushed; the insert below covers it
            Op::Insert(sig([0, 0, 2])),
            Op::Insert(sig([0, 3, 0])), // not kept: (0, 2, 0) divides it
            Op::Query(sig([1, 1, 1])),  // pushed
            Op::Insert(sig([2, 1, 0])), // covered before
        ];
        let mut after = before.clone();
        after.insert(sig([0, 2, 0]), SyzygySource::Koszul);
        after.insert(sig([0, 0, 2]), SyzygySource::Koszul);
        let (counts, _, by_index) = replay(&before, &after, &ops);
        assert_eq!(by_index.len(), 1);
        assert_eq!(by_index[0].calls, 8);
        let expected = StoreCounts {
            queries: 4,
            covered_before: 1,
            covered_in_round: 1,
            pushed: 2,
            pushed_covered_later: 1,
            inserts: 4,
            inserts_covered_before: 1,
            inserts_kept: 2,
        };
        assert_eq!(counts, expected);
    }

    /// The census adds up to the engine's own counters on Katsura-6 and Eco-7.
    #[test]
    fn test_the_census_adds_up_to_the_engines_counters() {
        let order = MonomialOrder::GradedReverseLexicographic;
        let options = SigF4Options::default();
        let runs = [
            sig_f4_reported(&katsura::<7, Zp32003>(), order, &options),
            sig_f4_reported(&eco::<7, Zp32003>(), order, &options),
        ];
        for (basis, s) in runs {
            basis.unwrap();
            let census = &s.stage_census;
            // A selection that finds no target is a round of its own and no batch.
            let selected = census.rounds.iter().filter(|r| r.targets > 0).count();
            assert_eq!(selected, s.batches);
            let sum = |f: &dyn Fn(&Round) -> u64| census.rounds.iter().map(f).sum::<u64>();
            assert_eq!(sum(&|r| r.pairs), s.pair_work.visited);
            assert_eq!(sum(&|r| r.store.pushed as u64), s.pair_work.pushed);
            assert_eq!(sum(&|r| r.store.inserts as u64), s.pair_work.koszul.calls);
            assert_eq!(sum(&|r| r.rewriter_calls), s.pair_work.rewriter_calls);
            assert_eq!(sum(&|r| r.elements as u64), s.elements_added as u64);
            assert_eq!(
                sum(&|r| r.targets as u64) + s.promoted_reducers as u64,
                s.targets as u64
            );
            for r in &census.rounds {
                let c = r.store;
                assert_eq!(c.covered_before + c.covered_in_round + c.pushed, c.queries);
                assert!(c.inserts_covered_before + c.inserts_kept <= c.inserts);
                let calls: u64 = r.by_index.iter().map(|i| i.calls).sum();
                assert_eq!(calls, (c.queries + c.inserts) as u64);
                assert!(r.signatures <= r.pending && r.targets <= r.signatures);
            }
            let inter = census
                .interreduction
                .as_ref()
                .expect("the column-space route ran");
            assert_eq!(inter.seed_products.len(), inter.seeds);
            assert_eq!(
                inter.seed_products.iter().sum::<u64>(),
                s.interreduction_products
            );
            let reducers: usize = inter.rounds.iter().map(|r| r.reducers).sum();
            assert_eq!(inter.seeds + reducers, s.interreduction_rows);
            assert_eq!(inter.columns, s.interreduction_columns);
            let terms: usize = inter.rounds.iter().map(|r| r.terms).sum();
            assert_eq!(inter.seed_terms + terms, s.interreduction_nonzeros);
            let searched: usize = inter.rounds.iter().map(|r| r.searched).sum();
            assert_eq!(searched + inter.seeds, inter.columns);
        }
    }
}
