//! #2156: the cascade pass with the serial pass's promotions (#961) joined to it
//! (`docs/research/2147-signature-pivot-groups.md` §4).
//!
//! When an element announces a lead whose reducer row the serial pass would promote, that row
//! gets a slot at once and joins the rank order at its signature. Ranks are signatures: a row's
//! lead waits until every row of smaller signature, promoted ones included, has announced. A
//! promoted row exists before that wait can pass its rank, because its promoter's signature is
//! smaller and the promoter inserts it before announcing. A free worker takes the least
//! available row, so the least unfinished row is always held or about to be: the promoter's
//! worker takes it at the latest once the promoter is finished.
//!
//! #2457: the pass takes one row to a claim. A row that announces a lead publishes its head
//! there, and later rows reduce by it until its own tail is done ([`Shared::pivot_of`]). Phase A
//! is banded all the same.

use std::{
    cell::Cell,
    cmp::Ordering,
    sync::{
        atomic::{
            AtomicU32,
            Ordering::{Acquire, Relaxed, Release},
        },
        Mutex, OnceLock,
    },
    time::Instant,
};

use super::{backoff, Claim, Kind, Outcome, Shared, WALL};
use crate::{
    grobner::sigf4::{
        engine::{Workspace, NONE},
        signature::Signature,
    },
    FiniteField, MonomialOrder,
};

/// The serial pass's promotion test (#961) for an element of signature `t` leading at a
/// column: the reducer row it promotes, as its signature and index, if any.
pub(in crate::grobner::sigf4) type Promote<'a, const N: usize> =
    dyn Fn(&Signature<N>, u32) -> Option<(Signature<N>, u32)> + Sync + 'a;

/// The frontier once every row has announced.
const DONE: u32 = u32::MAX;

/// #2758: each announced lead's column, with the signature of the reducer row there, ascending by
/// signature. Only such a reducer can make a head and its final row differ for a later row
/// (`docs/research/m49-s-column-guard.md`).
#[derive(Default)]
pub(in crate::grobner::sigf4) struct Behind<const N: usize> {
    leads: Vec<(Signature<N>, u32)>,
}

impl<const N: usize> Behind<N> {
    pub(in crate::grobner::sigf4) fn insert(
        &mut self,
        sig: Signature<N>,
        column: u32,
        order: MonomialOrder,
    ) {
        let at = self
            .leads
            .partition_point(|(s, _)| s.cmp_in(&sig, order) == Ordering::Less);
        self.leads.insert(at, (sig, column));
    }

    /// The bound of the head of a row of signature `t` leading at `lead`: the least recorded
    /// signature not below `t` at a column after `lead`. The head serves rows up to it.
    pub(in crate::grobner::sigf4) fn bound(
        &self,
        t: &Signature<N>,
        lead: u32,
        order: MonomialOrder,
    ) -> Option<Signature<N>> {
        let at = self
            .leads
            .partition_point(|(s, _)| s.cmp_in(t, order) == Ordering::Less);
        self.leads[at..]
            .iter()
            .find(|&&(_, c)| c > lead)
            .map(|&(s, _)| s)
    }
}

/// A promoted row waiting for a worker.
struct Item<const N: usize> {
    sig: Signature<N>,
    slot: u32,
}

struct Order<const N: usize> {
    /// The next target no worker has taken.
    next_c: usize,
    /// The least target that has not announced.
    next_target: usize,
    /// Promoted rows that have not announced, largest signature first.
    waiting: Vec<(Signature<N>, u32)>,
    /// Every promoted signature, ascending.
    all: Vec<Signature<N>>,
    /// Rows available to a worker, largest signature first.
    pool: Vec<Item<N>>,
    /// Promoted slots in use.
    used: usize,
    behind: Behind<N>,
}

pub(super) struct Ranked<const N: usize> {
    targets: usize,
    order: MonomialOrder,
    state: Mutex<Order<N>>,
    /// The slot of the least row that has not announced, or [`DONE`]. Stored under `state`
    /// (release) after the announcement it reflects.
    frontier: AtomicU32,
    /// Each promoted slot's signature and reducer row, set before the slot is visible.
    promoted: Vec<OnceLock<(Signature<N>, u32)>>,
}

enum Work {
    One(usize),
    Wait,
    Exit,
}

impl<const N: usize> Ranked<N> {
    pub(super) fn new(targets: usize, capacity: usize, order: MonomialOrder) -> Self {
        Self {
            targets,
            order,
            state: Mutex::new(Order {
                next_c: 0,
                next_target: 0,
                waiting: Vec::new(),
                all: Vec::new(),
                pool: Vec::new(),
                used: 0,
                behind: Behind::default(),
            }),
            frontier: AtomicU32::new(if targets == 0 { DONE } else { 0 }),
            promoted: (0..capacity).map(|_| OnceLock::new()).collect(),
        }
    }

    pub(super) fn capacity(&self) -> usize {
        self.promoted.len()
    }

    /// Each promoted slot's signature and reducer row, in slot order.
    pub(super) fn promoted(&self) -> Vec<(Signature<N>, u32)> {
        self.promoted
            .iter()
            .map_while(|p| p.get().copied())
            .collect()
    }
}

impl<const N: usize, F: FiniteField> Claim<'_, N, F> {
    fn sig_of(&self, ranked: &Ranked<N>, slot: usize) -> Signature<N> {
        if slot < ranked.targets {
            self.targets[slot].0
        } else {
            ranked.promoted[slot - ranked.targets]
                .get()
                .expect("a promoted slot is set before it is read")
                .0
        }
    }

    /// Every row of smaller signature than `t` has announced: an empty owner slot then means no
    /// earlier owner.
    fn known(&self, ranked: &Ranked<N>, t: &Signature<N>) -> bool {
        let f = ranked.frontier.load(Acquire);
        f == DONE || self.sig_of(ranked, f as usize).cmp_in(t, ranked.order) != Ordering::Less
    }

    /// Row `slot` has its lead at `lead` (or ended zero). Its promotion, if any, joins the rank
    /// order before the frontier can pass it, unless a row of that signature was already
    /// promoted: one-row claims announce elements in rank order, so that is the serial pass's
    /// `taken` rule. Returns the bound of the row's head ([`Behind::bound`]).
    fn ranked_announce(
        &self,
        shared: &Shared<N, F>,
        ranked: &Ranked<N>,
        slot: usize,
        lead: Option<usize>,
        promotion: Option<(Signature<N>, u32)>,
    ) -> Option<Signature<N>> {
        let order = ranked.order;
        let m = ranked.targets;
        let entries = promotion.map(|(_, r)| self.block.reducer_entries(r as usize));
        let mut state = ranked.state.lock().expect("never poisoned");
        // A row leads only once every smaller row has announced, so every lead an earlier row
        // holds is recorded here.
        let bound = lead.and_then(|c| {
            let bound = state
                .behind
                .bound(&self.sig_of(ranked, slot), c as u32, order);
            let r = self.block.at[c];
            if r != NONE {
                state
                    .behind
                    .insert(self.block.sigs[r as usize], c as u32, order);
            }
            bound
        });
        if let (Some((s, r)), Some(entries)) = (promotion, entries) {
            let at = state
                .all
                .partition_point(|w| w.cmp_in(&s, order) == Ordering::Less);
            if state.all.get(at) != Some(&s) {
                state.all.insert(at, s);
                let p = state.used;
                assert!(p < ranked.promoted.len(), "a promoted row has a slot");
                state.used += 1;
                let _ = ranked.promoted[p].set((s, r));
                let promoted = (m + p) as u32;
                *shared.pre[m + p].lock().expect("never poisoned") = Some((entries, 0));
                let at = state
                    .waiting
                    .partition_point(|(w, _)| w.cmp_in(&s, order) == Ordering::Greater);
                state.waiting.insert(at, (s, promoted));
                let at = state
                    .pool
                    .partition_point(|i| i.sig.cmp_in(&s, order) == Ordering::Greater);
                state.pool.insert(
                    at,
                    Item {
                        sig: s,
                        slot: promoted,
                    },
                );
            }
        }
        shared.announced[slot].store(true, Relaxed);
        if slot >= m {
            let at = state
                .waiting
                .iter()
                .position(|(_, w)| *w as usize == slot)
                .expect("a promoted row announces once");
            state.waiting.remove(at);
        }
        while state.next_target < m && shared.announced[state.next_target].load(Relaxed) {
            state.next_target += 1;
        }
        let target = (state.next_target < m).then(|| state.next_target);
        let frontier = match (target, state.waiting.last()) {
            (Some(k), Some(&(s, p))) => {
                if s.cmp_in(&self.targets[k].0, order) == Ordering::Less {
                    p
                } else {
                    k as u32
                }
            }
            (Some(k), None) => k as u32,
            (None, Some(&(_, p))) => p,
            (None, None) => DONE,
        };
        ranked.frontier.store(frontier, Release);
        bound
    }

    /// The least available row.
    fn take(&self, ranked: &Ranked<N>) -> Work {
        let order = ranked.order;
        let m = ranked.targets;
        let mut state = ranked.state.lock().expect("never poisoned");
        let next = (state.next_c < m).then(|| self.targets[state.next_c].0);
        if let Some(item) = state
            .pool
            .pop_if(|item| next.is_none_or(|t| item.sig.cmp_in(&t, order) == Ordering::Less))
        {
            return Work::One(item.slot as usize);
        }
        if next.is_none() {
            return if ranked.frontier.load(Acquire) == DONE {
                Work::Exit
            } else {
                Work::Wait
            };
        }
        let first = state.next_c;
        state.next_c += 1;
        Work::One(first)
    }

    /// A worker's cascade pass: the least available row, until every row has announced and none
    /// is left.
    pub(super) fn ranked_pass(
        &self,
        shared: &Shared<N, F>,
        ranked: &Ranked<N>,
        mut workspace: Option<Workspace<F>>,
    ) {
        let mut round = 0;
        while !shared.stopped() {
            match self.take(ranked) {
                Work::Exit => break,
                Work::Wait => {
                    if !backoff(shared, &mut round, self.deadline) {
                        break;
                    }
                }
                Work::One(slot) => {
                    round = 0;
                    let workspace = workspace.get_or_insert_with(|| self.block.workspace());
                    self.ranked_finish(shared, ranked, workspace, slot);
                }
            }
        }
    }

    /// [`Self::finish`] for any row by signature rank.
    fn ranked_finish(
        &self,
        shared: &Shared<N, F>,
        ranked: &Ranked<N>,
        workspace: &mut Workspace<F>,
        slot: usize,
    ) {
        let t = self.sig_of(ranked, slot);
        let order = ranked.order;
        let (entries, early) = shared.pre[slot]
            .lock()
            .expect("never poisoned")
            .take()
            .expect("a row is taken once");
        if self.deadline.is_some_and(|d| Instant::now() >= d) {
            shared.halt(WALL);
        }
        #[cfg(test)]
        if let (Some(adversary), true) = (&self.adversary, slot < ranked.targets) {
            adversary.hold(slot, ranked.targets);
        }
        let earlier = |j: u32| {
            j != NONE
                && j as usize != slot
                && self.sig_of(ranked, j as usize).cmp_in(&t, order) == Ordering::Less
        };
        let mut known = false;
        let lead = Cell::new(false);
        let bound = Cell::new(None);
        let mut polls = 0;
        let mut resolve = |c: usize| {
            if self.safe_point(shared, &mut polls, slot) {
                return None;
            }
            if let Some(pivot) = self.block.admissible_pivot(c, &t) {
                if self.check {
                    let r = self.block.at[c] as usize;
                    assert_eq!(
                        self.block.sigs[r].cmp_in(&t, order),
                        Ordering::Less,
                        "a reducer pivot must have a smaller signature"
                    );
                }
                return Some(pivot);
            }
            let mut j = shared.owner[c].load(Acquire);
            if !known && j as usize != slot && !earlier(j) {
                // As in the one-row pass, with signatures for ranks: a promoted row of smaller
                // signature joins before the frontier can pass it.
                let mut round = 0;
                let mut waited = false;
                loop {
                    if self.known(ranked, &t) {
                        known = true;
                        j = shared.owner[c].load(Acquire);
                        break;
                    }
                    j = shared.owner[c].load(Acquire);
                    if earlier(j) {
                        break;
                    }
                    if !waited {
                        waited = true;
                        shared.announcement_waits.fetch_add(1, Relaxed);
                    }
                    if !backoff(shared, &mut round, self.deadline) {
                        return None;
                    }
                }
            }
            if earlier(j) {
                let j = j as usize;
                let mut round = 0;
                let mut pivot = shared.pivot_of(j, &t, order);
                if pivot.is_none() {
                    shared.final_waits.fetch_add(1, Relaxed);
                }
                let pivot = loop {
                    if let Some(done) = pivot {
                        break done;
                    }
                    if !backoff(shared, &mut round, self.deadline) {
                        return None;
                    }
                    pivot = shared.pivot_of(j, &t, order);
                };
                assert_eq!(pivot.kind, Kind::Element, "only an element is a pivot (E2)");
                return Some(pivot.pivot());
            }
            if !lead.get() {
                lead.set(true);
                shared.owner[c].store(slot as u32, Release);
                #[cfg(test)]
                if let Some(adversary) = &self.adversary {
                    adversary.pause(slot, u64::from(polls), adversary.slow_announcement);
                }
                let promotion = (self.block.classify(&t, &[(c as u32, F::one())]) == Kind::Element)
                    .then(|| self.promote.and_then(|promote| promote(&t, c as u32)))
                    .flatten();
                bound.set(self.ranked_announce(shared, ranked, slot, Some(c), promotion));
                #[cfg(test)]
                if let Some(adversary) = &self.adversary {
                    adversary.pause(slot, u64::from(polls), adversary.slow_publication);
                }
            }
            None
        };
        // The pass stops reducing where the row announces its lead, so that what it returns is
        // the row's head: later rows reduce by it while this one reduces its own tail.
        let mut announced = false;
        let (mut row, mut later) = workspace.reduce_pivots(&entries, |c| {
            if announced {
                return None;
            }
            let pivot = resolve(c);
            announced = lead.get();
            pivot
        });
        if announced && !shared.stopped() {
            if let Some(&(at, value)) = row.first() {
                if self.block.classify(&t, &[(at, F::one())]) == Kind::Element {
                    let inverse = value.inverse();
                    let head: Vec<_> = row.iter().map(|&(c, v)| (c, v * inverse)).collect();
                    let lane = self.block.lane_row(&head);
                    shared.charge(Self::entry_bytes(&head), self.live_limit);
                    let outcome = Outcome {
                        kind: Kind::Element,
                        row: if lane.is_some() && !self.block.field_copies {
                            Vec::new()
                        } else {
                            head
                        },
                        products: 0,
                        lane,
                        applied: Vec::new(),
                    };
                    let _ = shared.heads[slot].set((outcome, bound.get()));
                }
                #[cfg(test)]
                if let Some(adversary) = &self.adversary {
                    adversary.pause(slot, 0, adversary.slow_tail);
                }
                let (tail, more) = workspace.reduce_pivots(&row, &mut resolve);
                row = tail;
                later += more;
            }
        }
        if !lead.get() {
            self.ranked_announce(shared, ranked, slot, None, None);
        }
        if shared.stopped() {
            return;
        }
        let kind = self.block.classify(&t, &row);
        if kind == Kind::Element {
            let inverse = row[0].1.inverse();
            for (_, v) in &mut row {
                *v *= inverse;
            }
        }
        let lane = if kind == Kind::Element {
            self.block.lane_row(&row)
        } else {
            None
        };
        let bytes = Self::entry_bytes(&row);
        if lane.is_some() && !self.block.field_copies {
            row = Vec::new();
        }
        shared.charge(bytes, self.live_limit);
        let published = shared.finals[slot].0.set(Outcome {
            kind,
            row,
            products: early + later,
            lane,
            applied: Vec::new(),
        });
        assert!(published.is_ok(), "a row is finished once");
    }
}
