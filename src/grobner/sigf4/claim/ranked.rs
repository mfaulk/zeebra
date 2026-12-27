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
//! A band of four or eight targets is cut before any promoted row known when it is taken. A
//! promotion among its earlier rows (or one an earlier row makes while the band waits) would need a
//! promoted row the band cannot wait for, since that row waits on the band's own rows. The
//! sweep then freezes the rows after it, or, if found at the band's first wait, abandons all
//! of them, and those rows go back to the pool to be redone alone from their phase-A rows. A row
//! that had already announced keeps its announcement: its lead lies left of every column the
//! promoted row can reach.
//!
//! #2242: where two candidate reducer rows share a signature the pass takes one row to a claim
//! ([`Claim::one_row_pass`]), since a band's out-of-order announcements could promote the wrong
//! one. Phase A is banded all the same.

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
        census::{self, Why},
        engine::{Reduced, Workspace, NONE},
        signature::Signature,
    },
    linalg::lane::{BandLead, LaneBand, LaneRow, MAX_BAND_ROWS},
    FiniteField, MonomialOrder,
};

/// The serial pass's promotion test (#961) for an element of signature `t` leading at a
/// column: the reducer row it promotes, as its signature and index, if any.
pub(in crate::grobner::sigf4) type Promote<'a, const N: usize> =
    dyn Fn(&Signature<N>, u32) -> Option<(Signature<N>, u32)> + Sync + 'a;

/// The frontier once every row has announced.
const DONE: u32 = u32::MAX;

/// A row waiting for a worker: a promoted row, or a target given back by its band.
struct Item<const N: usize> {
    sig: Signature<N>,
    slot: u32,
    /// The row announced its lead in the band that gave it back.
    led: bool,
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
    One { slot: usize, led: bool },
    Band { first: usize, len: usize },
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

    fn give_back(&self, items: impl IntoIterator<Item = Item<N>>) {
        let order = self.order;
        let mut state = self.state.lock().expect("never poisoned");
        for item in items {
            let at = state
                .pool
                .partition_point(|i| i.sig.cmp_in(&item.sig, order) == Ordering::Greater);
            state.pool.insert(at, item);
        }
        census::unclaimed(self.targets - state.next_c + state.pool.len());
    }

    /// Whether a promoted row lies strictly between two signatures.
    fn intrudes(&self, low: &Signature<N>, high: &Signature<N>) -> bool {
        let order = self.order;
        let state = self.state.lock().expect("never poisoned");
        let at = state
            .all
            .partition_point(|s| s.cmp_in(low, order) != Ordering::Greater);
        state
            .all
            .get(at)
            .is_some_and(|s| s.cmp_in(high, order) == Ordering::Less)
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

    /// Row `slot` has its lead (or ended zero). Its promotion, if any, joins the rank order
    /// before the frontier can pass it, unless a row of that signature was already promoted:
    /// one-row claims announce elements in rank order, so that is the serial pass's `taken`
    /// rule (a band, which does not, runs only where no two candidates share a signature).
    /// Returns the promotion made.
    fn ranked_announce(
        &self,
        shared: &Shared<N, F>,
        ranked: &Ranked<N>,
        slot: usize,
        promotion: Option<(Signature<N>, u32)>,
    ) -> Option<Signature<N>> {
        census::announced();
        let order = ranked.order;
        let m = ranked.targets;
        let entries = promotion.map(|(_, r)| self.block.reducer_entries(r as usize));
        let mut state = ranked.state.lock().expect("never poisoned");
        let mut made = None;
        if let (Some((s, r)), Some(entries)) = (promotion, entries) {
            let at = state
                .all
                .partition_point(|w| w.cmp_in(&s, order) == Ordering::Less);
            if state.all.get(at) != Some(&s) {
                made = Some(s);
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
                        led: false,
                    },
                );
                census::unclaimed(m - state.next_c + state.pool.len());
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
        made
    }

    /// The least available row, or the next targets as a band cut before any promoted row.
    fn take(&self, ranked: &Ranked<N>) -> Work {
        let order = ranked.order;
        let m = ranked.targets;
        let mut state = ranked.state.lock().expect("never poisoned");
        let next = (state.next_c < m).then(|| self.targets[state.next_c].0);
        if let Some(item) = state
            .pool
            .pop_if(|item| next.is_none_or(|t| item.sig.cmp_in(&t, order) == Ordering::Less))
        {
            census::unclaimed(m - state.next_c + state.pool.len());
            return Work::One {
                slot: item.slot as usize,
                led: item.led,
            };
        }
        let Some(t) = next else {
            return if ranked.frontier.load(Acquire) == DONE {
                Work::Exit
            } else {
                Work::Wait
            };
        };
        let first = state.next_c;
        let len = if self.band && !self.one_row_pass {
            let at = state
                .all
                .partition_point(|s| s.cmp_in(&t, order) != Ordering::Greater);
            let limit = state.all.get(at);
            self.targets[first..m.min(first + self.band_rows)]
                .iter()
                .take_while(|(s, _)| limit.is_none_or(|l| s.cmp_in(l, order) == Ordering::Less))
                .count()
        } else {
            1
        };
        state.next_c += len;
        census::unclaimed(m - state.next_c + state.pool.len());
        if len >= 2 {
            Work::Band { first, len }
        } else {
            Work::One {
                slot: first,
                led: false,
            }
        }
    }

    /// A worker's cascade pass: the least available row, until every row has announced and none
    /// is left.
    pub(super) fn ranked_pass(
        &self,
        shared: &Shared<N, F>,
        ranked: &Ranked<N>,
        mut workspace: Option<Workspace<F>>,
        mut band: Option<&mut LaneBand<F>>,
    ) {
        let _seat = shared.census.seat();
        let mut round = 0;
        let mut idle = None;
        while !shared.stopped() {
            match self.take(ranked) {
                Work::Exit => break,
                Work::Wait => {
                    idle.get_or_insert_with(|| census::wait(Why::Idle));
                    if !backoff(shared, &mut round, self.deadline) {
                        break;
                    }
                }
                Work::One { slot, led } => {
                    round = 0;
                    idle = None;
                    let _claim = census::claim(1);
                    let workspace = workspace.get_or_insert_with(|| self.block.workspace());
                    self.ranked_finish(shared, ranked, workspace, slot, led);
                }
                Work::Band { first, len } => {
                    round = 0;
                    idle = None;
                    let _claim = census::claim(len);
                    let band = band.as_deref_mut().expect("a band claim has a band");
                    self.ranked_band(shared, ranked, band, first, len);
                }
            }
        }
        drop(idle);
    }

    /// [`Self::finish`] for any row by signature rank; `led` when its band announced its lead.
    fn ranked_finish(
        &self,
        shared: &Shared<N, F>,
        ranked: &Ranked<N>,
        workspace: &mut Workspace<F>,
        slot: usize,
        led: bool,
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
        let lead = Cell::new(led);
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
                let mut waiting = None;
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
                        waiting = Some(census::wait(Why::Announcement));
                    }
                    if !backoff(shared, &mut round, self.deadline) {
                        return None;
                    }
                }
                drop(waiting);
            }
            if earlier(j) {
                let j = j as usize;
                let mut round = 0;
                let mut waiting = None;
                let mut pivot = shared.pivot_of(j, &t, order);
                if pivot.is_none() {
                    shared.final_waits.fetch_add(1, Relaxed);
                    waiting = Some(census::wait(Why::Final));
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
                drop(waiting);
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
                self.ranked_announce(shared, ranked, slot, promotion);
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
            announced = lead.get() && !led;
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
                    };
                    let _ = shared.heads[slot].set((outcome, shared.reducer_from(&t, order)));
                }
                let (tail, more) = workspace.reduce_pivots(&row, &mut resolve);
                row = tail;
                later += more;
            }
        }
        if !lead.get() {
            self.ranked_announce(shared, ranked, slot, None);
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
        });
        assert!(published.is_ok(), "a row is finished once");
    }

    /// [`Self::band_finish`] for targets `first..first + len`, which no promoted row known when
    /// they were taken lies between. Rows the sweep cannot finish go back to the pool.
    fn ranked_band(
        &self,
        shared: &Shared<N, F>,
        ranked: &Ranked<N>,
        band: &mut LaneBand<F>,
        first: usize,
        len: usize,
    ) {
        let targets = &self.targets[first..first + len];
        let order = ranked.order;
        let reducers = self.reducers();
        let pre: Vec<Reduced<F>> = (first..first + len)
            .map(|k| {
                shared.pre[k]
                    .lock()
                    .expect("never poisoned")
                    .take()
                    .expect("phase A reduced every target")
            })
            .collect();
        if self.deadline.is_some_and(|d| Instant::now() >= d) {
            shared.halt(WALL);
        }
        #[cfg(test)]
        if let Some(adversary) = &self.adversary {
            adversary.hold(first, self.targets.len());
        }
        let rows: Vec<&[(u32, F)]> = pre.iter().map(|(row, _)| row.as_slice()).collect();
        let (low, high) = (targets[0].0, targets[len - 1].0);
        let before = |j: u32| {
            j != NONE && self.sig_of(ranked, j as usize).cmp_in(&low, order) == Ordering::Less
        };
        let abandoned = Cell::new(false);
        let mut known = false;
        let mut polls = 0;
        let mut led = [false; MAX_BAND_ROWS];
        let swept = band.sweep(
            &rows,
            |i, c| {
                let t = &targets[i].0;
                if self.safe_point(shared, &mut polls, first + i) || abandoned.get() {
                    return None;
                }
                if self.block.admits(c, t) {
                    return Some(&reducers[self.block.at[c] as usize]);
                }
                let mut j = shared.owner[c].load(Acquire);
                if !known && !before(j) {
                    let mut round = 0;
                    let mut waited = false;
                    let mut waiting = None;
                    loop {
                        if self.known(ranked, &low) {
                            known = true;
                            // Every promotion before the band is known now, and none of the
                            // band's rows has led: a promoted row inside the band ends it.
                            if ranked.intrudes(&low, &high) {
                                abandoned.set(true);
                                return None;
                            }
                            j = shared.owner[c].load(Acquire);
                            break;
                        }
                        j = shared.owner[c].load(Acquire);
                        if before(j) {
                            break;
                        }
                        if !waited {
                            waited = true;
                            shared.announcement_waits.fetch_add(1, Relaxed);
                            waiting = Some(census::wait(Why::Announcement));
                        }
                        if !backoff(shared, &mut round, self.deadline) {
                            return None;
                        }
                    }
                    drop(waiting);
                }
                if !before(j) {
                    return None;
                }
                let j = j as usize;
                let mut round = 0;
                let mut waiting = None;
                let mut pivot = shared.pivot_of(j, &t, order);
                if pivot.is_none() {
                    shared.final_waits.fetch_add(1, Relaxed);
                    waiting = Some(census::wait(Why::Final));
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
                drop(waiting);
                assert_eq!(pivot.kind, Kind::Element, "only an element is a pivot (E2)");
                Some(
                    pivot
                        .lane
                        .as_ref()
                        .expect("an element of a lane batch has a lane row"),
                )
            },
            |i, c| {
                let t = &targets[i].0;
                let pivot = self.block.classify(t, &[(c as u32, F::one())]) == Kind::Element;
                let mut keep = rows.len();
                if !abandoned.get() && !shared.stopped() {
                    led[i] = true;
                    let owned = shared.owner[c].swap((first + i) as u32, Release);
                    debug_assert_eq!(owned, NONE, "one row leads at a column (E2)");
                    #[cfg(test)]
                    if let Some(adversary) = &self.adversary {
                        adversary.pause(first + i, c as u64, adversary.slow_announcement);
                    }
                    let promotion = pivot
                        .then(|| self.promote.and_then(|promote| promote(t, c as u32)))
                        .flatten();
                    if let Some(s) = self.ranked_announce(shared, ranked, first + i, promotion) {
                        // The rows after the promoted one need it, and it needs this band's.
                        keep = i
                            + 1
                            + targets[i + 1..]
                                .iter()
                                .take_while(|(later, _)| later.cmp_in(&s, order) == Ordering::Less)
                                .count();
                    }
                    #[cfg(test)]
                    if let Some(adversary) = &self.adversary {
                        adversary.pause(first + i, c as u64, adversary.slow_publication);
                    }
                }
                BandLead { pivot, keep }
            },
        );
        if shared.stopped() {
            return;
        }
        let finished = if abandoned.get() {
            0
        } else {
            swept
                .iter()
                .position(|row| row.frozen.is_some())
                .unwrap_or(len)
        };
        for (i, led) in led.iter().enumerate().take(finished) {
            if !led {
                self.ranked_announce(shared, ranked, first + i, None);
            }
        }
        // A frozen row's cells stay in the band until resumed: clear them, as it is redone.
        for (k, row) in swept.iter().enumerate() {
            if let Some(from) = row.frozen {
                let _ = band.resume(k, from, 0, |_| unreachable!("no relation is applied"));
            }
        }
        let mut pre = pre;
        let rest = pre.split_off(finished);
        let mut lengths = [0u64; MAX_BAND_ROWS];
        for (i, (swept, (_, early))) in swept.into_iter().zip(pre).enumerate() {
            let t = &targets[i].0;
            let own: u64 = (0..i)
                .filter(|j| swept.applied >> j & 1 == 1)
                .map(|j| lengths[j])
                .sum();
            let mut row = swept.out;
            let kind = self.block.classify(t, &row);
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
            lengths[i] = lane.as_ref().map_or(0, LaneRow::nonzeros);
            let bytes = Self::entry_bytes(&row);
            if lane.is_some() && !self.block.field_copies {
                row = Vec::new();
            }
            shared.charge(bytes, self.live_limit);
            let published = shared.finals[first + i].0.set(Outcome {
                kind,
                row,
                products: early + swept.products + own,
                lane,
            });
            assert!(published.is_ok(), "a target is finished once");
        }
        if rest.is_empty() {
            return;
        }
        let back: Vec<Item<N>> = rest
            .into_iter()
            .enumerate()
            .map(|(i, row)| {
                let k = first + finished + i;
                *shared.pre[k].lock().expect("never poisoned") = Some(row);
                Item {
                    sig: self.targets[k].0,
                    slot: k as u32,
                    led: led[finished + i],
                }
            })
            .collect();
        ranked.give_back(back);
    }
}
