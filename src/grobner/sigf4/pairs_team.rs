//! The pair loop on the team (#1806, `SignatureTuning::pairs_team`).
//!
//! A new element's pairs with the older elements are a function of two elements; the syzygy store
//! is the only thing the loop shares. A block of elements is therefore read in two steps. The
//! team builds every pair and asks the store as it stood when the block began. The calling thread
//! then settles, in the serial loop's order, what that store did not answer. The first step's
//! answers are final because a stored signature is dropped only for a divisor of it: what the
//! store covered when the block began stays covered. What it did not cover can be covered only by
//! an entry of the block, so the second step reads those alone
//! ([`SyzygyStore::covering_in_round`]).
//!
//! The store's drops wait for the block's end (#1874). The first step lists the entries each
//! Koszul signature divides, and the second marks them dropped when it keeps the signature, so
//! the entries stored before the block keep their positions until [`SyzygyStore::end_round`]
//! compacts each bucket once. Those positions also make the rejection counts exact: a pair is
//! counted by the source of the entry that covered it as the block began, unless an insert
//! before its turn dropped that entry, in which case the live store is asked again, as the serial
//! loop would.

use std::{
    ops::Range,
    sync::atomic::{AtomicUsize, Ordering as AtomicOrdering},
    time::{Duration, Instant},
};

use super::{
    divides, gcd_is_one, mask, quotient_by_gcd, rejects, share, Engine, Pending, QueryClock,
    Signature, Source, SyzygySource, SyzygyStore, Terms,
};
use crate::{
    grobner::sigf4::{signature::ScanWork, SigF4Error},
    FiniteField, Monomial,
};

/// Elements a block holds before it is settled, and so the most threads its first step can use.
/// The second step scans the block's own entries for every pair the first left open, so that
/// cost grows with the square of the block; once the store's drops waited for the block's end it
/// was not what bounded the stage, and 64 read as well as 16 or 32 on dense MQ-20 and bilinear
/// 4×12 at 8 workers with fewer teams spawned (`docs/research/1874-pairs-team-marks.md` §4).
/// Small under test so that a batch spans blocks.
const BLOCK_ELEMENTS: usize = if cfg!(test) { 3 } else { 64 };

/// [`BLOCK_ELEMENTS`], or under `research-sigf4` the positive `ZEEBRA_PAIRS_BLOCK` (#1874's read).
fn block_elements() -> usize {
    #[cfg(all(feature = "research-sigf4", not(test)))]
    if let Some(n) = std::env::var("ZEEBRA_PAIRS_BLOCK")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .filter(|&n| n > 0)
    {
        return n;
    }
    BLOCK_ELEMENTS
}
/// Pairs below which a block's first step runs on the calling thread: a team costs its spawns.
const TEAM_PAIRS: usize = if cfg!(test) { 1 } else { 1 << 14 };

/// A pair the store as the block began did not settle.
struct Open<const N: usize> {
    koszul: Signature<N>,
    /// The pair's signature and its two elements; `None` for a pair the product criterion
    /// rejected, whose Koszul signature is all that is left to insert.
    pair: Option<(Signature<N>, u32, u32)>,
    /// The store as the block began covers `koszul`, so its insert is refused.
    refused: bool,
    /// The positions of the entries stored as the block began that `koszul` divides.
    drops: Vec<u32>,
}

/// A pair whose signature the store covered as the block began, by the entry at `position` of
/// bucket `index`. Counted by that entry's source unless an insert before its turn dropped the
/// entry; its signature is rebuilt only then.
struct Covered {
    /// The element's open pairs that come before it in the serial loop.
    opens_before: u32,
    partner: u32,
    index: u32,
    position: u32,
    source: SyzygySource,
}

/// One new element's pairs, read against the store as its block began.
#[derive(Default)]
struct Read<const N: usize> {
    covered: bool,
    singular: usize,
    created: usize,
    product: usize,
    rejected_koszul: usize,
    rejected_zero_row: usize,
    /// Product-rejected pairs whose Koszul signature the store already covered.
    refused: u64,
    queries: ScanWork,
    koszul_scans: ScanWork,
    sweep_scans: ScanWork,
    open: Vec<Open<N>>,
    by_store: Vec<Covered>,
    /// #1907: this read's wall and the part of it in the store, on the member that made it;
    /// zero unless the call measures stages.
    wall: Duration,
    criteria: Duration,
}

/// The signature of the pair of `id` and `g`, the larger half's.
fn pair_signature<const N: usize>(
    keys: &[(Signature<N>, Monomial<N>)],
    ranks: &[u32],
    id: usize,
    g: usize,
) -> Signature<N> {
    let ((sig, lead), (g_sig, g_lead)) = (keys[id], keys[g]);
    let (winner, w_lead, o_lead) = if ranks[id] > ranks[g] {
        (sig, lead, g_lead)
    } else {
        (g_sig, g_lead, lead)
    };
    Signature::new(
        winner.mono * quotient_by_gcd(&o_lead, &w_lead),
        winner.index,
    )
}

/// The serial loop's arithmetic for element `id` against every older one, with the store read
/// and not written.
fn read<const N: usize>(
    keys: &[(Signature<N>, Monomial<N>)],
    lead_masks: &[u64],
    ranks: &[u32],
    store: &SyzygyStore<N>,
    id: usize,
    measure: bool,
) -> Read<N> {
    let (sig, lead) = keys[id];
    let (lead_mask, rank) = (lead_masks[id], ranks[id]);
    let mut out = Read::default();
    let whole = measure.then(Instant::now);
    let mut criteria = QueryClock::new(measure);
    for g in 0..id {
        let (g_sig, g_lead) = keys[g];
        out.covered =
            out.covered || (!rejects(lead_masks[g], lead_mask) && divides(&g_lead, &lead));
        let (element, partner, winner, w_lead, o_lead) = match rank.cmp(&ranks[g]) {
            std::cmp::Ordering::Equal => {
                out.singular += 1;
                continue;
            }
            std::cmp::Ordering::Greater => (id, g, sig, lead, g_lead),
            std::cmp::Ordering::Less => (g, id, g_sig, g_lead, lead),
        };
        out.created += 1;
        let koszul = Signature::new(winner.mono * o_lead, winner.index);
        let product = gcd_is_one(&lead, &g_lead);
        let pair = if product {
            out.product += 1;
            None
        } else {
            let t = Signature::new(
                winner.mono * quotient_by_gcd(&o_lead, &w_lead),
                winner.index,
            );
            criteria.start();
            let covering = store.covering_position(&t, &mut out.queries);
            criteria.stop();
            match covering {
                Some((position, source)) => {
                    match source {
                        SyzygySource::Koszul => out.rejected_koszul += 1,
                        SyzygySource::ZeroRow => out.rejected_zero_row += 1,
                    }
                    out.by_store.push(Covered {
                        opens_before: out.open.len() as u32,
                        partner: g as u32,
                        index: t.index,
                        position,
                        source,
                    });
                    continue;
                }
                None => Some((t, element as u32, partner as u32)),
            }
        };
        criteria.start();
        let refused = store
            .covering_counted(&koszul, &mut out.koszul_scans)
            .is_some();
        criteria.stop();
        if product && refused {
            out.refused += 1;
        } else {
            let mut drops = Vec::new();
            if !refused {
                criteria.start();
                store.dividing_positions(&koszul, &mut out.sweep_scans, &mut drops);
                criteria.stop();
            }
            out.open.push(Open {
                koszul,
                pair,
                refused,
                drops,
            });
        }
    }
    out.criteria = criteria.spent;
    out.wall = whole.map_or(Duration::ZERO, |whole| whole.elapsed());
    out
}

impl<const N: usize, F: FiniteField> Engine<'_, N, F> {
    /// Whether a batch's new elements take the team's pair loop.
    pub(super) fn pairs_on_team(&self) -> bool {
        #[cfg(any(test, feature = "research-sigf4"))]
        if self.options.research.reference_pairs {
            return false;
        }
        self.options.pairs_team && self.options.workers > 1
    }

    /// Adds a batch's new elements to the basis, then reads their pairs a block at a time. True
    /// if one of them is a unit. An element is ranked and enrolled before the next, as the serial
    /// loop does; its pairs read nothing that enrolling a later element changes.
    pub(super) fn insert_on_team(
        &mut self,
        new: Vec<(Signature<N>, Terms<N, F>)>,
        coprime: &mut super::coprime_stop::CoprimeStop,
        degree: u64,
    ) -> Result<bool, SigF4Error> {
        let first = self.basis.len();
        let mut outcome = Ok(false);
        let updating = Instant::now();
        for (sig, terms) in new {
            let lead = terms.view().mono(&self.table, 0);
            if lead.is_one() {
                outcome = Ok(true);
                break;
            }
            self.rank(&sig, &lead);
            if let Err(error) = self.enroll(sig, lead, mask(&lead), terms) {
                outcome = Err(error);
                break;
            }
        }
        self.stats.remainder.update += updating.elapsed();
        // #2647: the check reads the basis alone, so it can fire before the pair read; the
        // enrolled elements' pairs are skipped exactly when the stop takes them.
        if outcome == Ok(false) && self.coprime_stops_before_pairs(coprime, degree, first) {
            return Ok(false);
        }
        self.pairs_of(first..self.basis.len());
        outcome
    }

    fn pairs_of(&mut self, new: Range<usize>) {
        let known = self.pair_keys.len();
        self.pair_keys
            .extend(self.basis[known..].iter().map(|e| (e.sig, e.lead)));
        let workers = self.options.workers;
        let measure = self.options.measure_stages;
        let block = block_elements();
        let mut start = new.start;
        while start < new.end {
            let end = new.end.min(start + block);
            let pairs: usize = (start..end).sum();
            let team = if pairs < TEAM_PAIRS {
                1
            } else {
                workers.min(end - start)
            };
            self.stats.pairs_team_blocks += usize::from(team > 1);
            // #1907: the block's two steps, each one wall on the calling thread. The first is
            // divided between the pairs and the criteria by its members' clocks.
            let step = Instant::now();
            self.syzygies.begin_round();
            let (keys, lead_masks, ranks, store) = (
                &self.pair_keys,
                &self.lead_masks,
                &self.ratio_rank,
                &self.syzygies,
            );
            let next = AtomicUsize::new(start);
            let claimed = crate::util::team::run(team, |_| {
                let mut done = Vec::new();
                loop {
                    let id = next.fetch_add(1, AtomicOrdering::Relaxed);
                    if id >= end {
                        break done;
                    }
                    done.push((id, read(keys, lead_masks, ranks, store, id, measure)));
                }
            });
            let mut reads: Vec<Option<Read<N>>> = (start..end).map(|_| None).collect();
            for member in claimed {
                let done = member.unwrap_or_else(|payload| std::panic::resume_unwind(payload));
                for (id, found) in done {
                    reads[id - start] = Some(found);
                }
            }
            let step = step.elapsed();
            let (mut in_store, mut in_reads) = (Duration::ZERO, Duration::ZERO);
            for found in reads.iter().flatten() {
                in_store += found.criteria;
                in_reads += found.wall;
            }
            let step_criteria = share(step, in_store, in_reads);
            let (settling, settled) = (Instant::now(), self.stats.remainder.criteria);
            for (id, found) in (start..end).zip(reads) {
                self.settle_pairs(id, found.expect("every element of the block was read"));
            }
            let mut compacting = QueryClock::new(measure);
            compacting.start();
            self.syzygies.end_round();
            compacting.stop();
            let remainder = &mut self.stats.remainder;
            remainder.criteria += compacting.spent;
            let settle_criteria = remainder.criteria - settled;
            remainder.criteria += step_criteria;
            remainder.pairs +=
                (step - step_criteria) + settling.elapsed().saturating_sub(settle_criteria);
            if team > 1 {
                remainder.pairs_team += step;
            }
            start = end;
        }
    }

    /// The serial loop's writes for one element, in its order: the store's inserts, the queue,
    /// and the counters.
    fn settle_pairs(&mut self, id: usize, found: Read<N>) {
        self.new_leads += usize::from(!found.covered);
        self.stats.pairs_singular += found.singular;
        self.stats.pairs_created += found.created;
        self.stats.rejected_product += found.product;
        self.stats.rejected_koszul += found.rejected_koszul;
        self.stats.rejected_zero_row += found.rejected_zero_row;
        let work = &mut self.stats.pair_work;
        work.visited += id as u64;
        work.koszul_skipped += (found.rejected_koszul + found.rejected_zero_row) as u64;
        work.creation_queries.calls += found.queries.calls;
        work.creation_queries.masks += found.queries.masks;
        work.creation_queries.divisibility += found.queries.divisibility;
        work.creation_queries.hits += found.queries.hits;
        work.koszul.calls += found.refused;
        work.koszul.covering.calls += found.refused;
        work.koszul.covering.hits += found.refused;
        work.koszul.covering.masks += found.koszul_scans.masks;
        work.koszul.covering.divisibility += found.koszul_scans.divisibility;
        work.koszul.sweep.masks += found.sweep_scans.masks;
        work.koszul.sweep.divisibility += found.sweep_scans.divisibility;
        let mut criteria = QueryClock::new(self.options.measure_stages);
        let mut by_store = found.by_store.iter().peekable();
        for (j, open) in found.open.into_iter().enumerate() {
            while let Some(c) = by_store.next_if(|c| c.opens_before as usize <= j) {
                self.attribute(id, c);
            }
            if let Some((t, _, _)) = &open.pair {
                let mut scan = ScanWork::default();
                criteria.start();
                let hit = self.syzygies.covering_in_round(t, &mut scan);
                criteria.stop();
                let work = &mut self.stats.pair_work;
                work.creation_queries.masks += scan.masks;
                work.creation_queries.divisibility += scan.divisibility;
                if hit {
                    work.creation_queries.hits += 1;
                    work.koszul_skipped += 1;
                    self.stats.rejected_koszul += 1;
                    continue;
                }
            }
            let work = &mut self.stats.pair_work.koszul;
            if open.refused {
                work.calls += 1;
                work.covering.calls += 1;
                work.covering.hits += 1;
            } else {
                criteria.start();
                self.syzygies
                    .insert_in_round(open.koszul, SyzygySource::Koszul, &open.drops, work);
                criteria.stop();
            }
            if let Some((sig, element, other)) = open.pair {
                self.stats.pair_work.pushed += 1;
                self.push(Pending {
                    sig,
                    source: Source::Pair { element, other },
                });
            }
        }
        for c in by_store {
            self.attribute(id, c);
        }
        self.stats.remainder.criteria += criteria.spent;
    }

    /// A covered pair at its turn: if an insert since its block began dropped the entry that
    /// covered it, the live store names the source, as the serial loop's query would.
    fn attribute(&mut self, id: usize, c: &Covered) {
        if !self.syzygies.dropped_in_round(c.index, c.position) {
            return;
        }
        let t = pair_signature(&self.pair_keys, &self.ratio_rank, id, c.partner as usize);
        let mut scan = ScanWork::default();
        let mut criteria = QueryClock::new(self.options.measure_stages);
        criteria.start();
        let live = self
            .syzygies
            .covering_live(&t, &mut scan)
            .expect("what the store covered stays covered");
        criteria.stop();
        self.stats.remainder.criteria += criteria.spent;
        let work = &mut self.stats.pair_work.creation_queries;
        work.masks += scan.masks;
        work.divisibility += scan.divisibility;
        let stats = &mut self.stats;
        match (c.source, live) {
            (SyzygySource::ZeroRow, SyzygySource::Koszul) => {
                stats.rejected_zero_row -= 1;
                stats.rejected_koszul += 1;
            }
            (SyzygySource::Koszul, SyzygySource::ZeroRow) => {
                stats.rejected_koszul -= 1;
                stats.rejected_zero_row += 1;
            }
            _ => {}
        }
    }
}
