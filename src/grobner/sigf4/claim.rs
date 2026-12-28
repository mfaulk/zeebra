//! M31-S2 (#904): one batch's elimination under #902's "prereduce + claim" schedule
//! (`docs/research/m31-parallel-signature-elimination.md` §3, §12).
//!
//! Phase A reduces every target against the reducer block alone, in parallel (design 2). The
//! cascade pass then takes targets in signature order. At an entry with no admissible reducer, a
//! target applies the column owner's final row if an earlier target owns the column; otherwise it
//! waits until every earlier target has announced its lead or ended zero, after which owner slots
//! are authoritative. It applies only rows of design 1's pivot map `P_k` and stops only with no
//! entry in `dom P_k`, which are Theorem 1's two conditions, so every row equals design 1's.
//!
//! Termination: every wait is on a smaller rank, the smallest unfinished target never waits, and
//! targets are taken in rank order by running workers, so some worker always progresses.
//!
//! Publication (E1), without `unsafe`: a final row is a `OnceLock` (release on set, acquire on
//! get). A target stores its owner slot (release) before announcing; announcing sets the target's
//! flag and advances the counter over every consecutive set flag. Flag stores, counter loads and
//! the counter's compare-exchange are all `SeqCst`, so of two targets announcing out of rank order
//! at least one sees the other's flag and the counter never stalls below a set flag. A reader that
//! loads (acquire) a counter past `j` therefore sees `j`'s slot.

use crate::grobner::team_idle;
use std::{
    cmp::Ordering,
    mem::size_of,
    sync::{
        atomic::{
            AtomicBool, AtomicU32, AtomicU64, AtomicU8, AtomicUsize,
            Ordering::{Acquire, Relaxed, Release, SeqCst},
        },
        Arc, Barrier, Mutex, OnceLock,
    },
    time::{Duration, Instant},
};

use super::{
    engine::{PivotRow, Reduced, ReducerBlock, Workspace, NONE},
    signature::Signature,
};
use crate::{
    fields::ConcurrentJob,
    grobner::resource_policy::{ResidentOver, ResidentWatch},
    linalg::lane::LaneBand,
    FiniteField,
};

mod band;
mod ranked;

pub(super) use ranked::Promote;
use ranked::Ranked;

/// How a target ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    Zero,
    Singular,
    Element,
}

/// A target's final row: monic for an element, as reduced otherwise (design 1's convention).
pub(super) struct Outcome<F> {
    pub(super) kind: Kind,
    pub(super) row: Vec<(u32, F)>,
    pub(super) products: u64,
    /// #945: an element's row in lane form, when the batch reduces in lanes.
    pub(super) lane: Option<crate::linalg::lane::LaneRow<F>>,
    /// #1918: under [`Claim::record_applied`], the earlier targets whose final rows this row
    /// applied, each at least once; empty otherwise.
    pub(super) applied: Vec<u32>,
}

impl<F> Outcome<F> {
    fn pivot(&self) -> PivotRow<'_, F> {
        match &self.lane {
            Some(row) => PivotRow::Lane(row),
            None => PivotRow::Field(self.row.as_slice()),
        }
    }
}

/// Why a batch was abandoned. Nothing of it reaches the basis (E3).
#[derive(Debug)]
pub(super) enum Stop {
    Wall,
    LiveBytes {
        bytes: usize,
        limit: usize,
    },
    /// #1759: the live share was spent and the process passed the watched resident limit.
    Resident(ResidentOver),
}

pub(super) struct Report<F> {
    pub(super) outcomes: Vec<Outcome<F>>,
    pub(super) announcement_waits: u64,
    pub(super) final_waits: u64,
    pub(super) head_pivots: u64,
    pub(super) peak_live_bytes: usize,
    /// This schedule's own bytes, which the budget is not charged (#1271): the coordination
    /// slots, the workspaces past the first and every phase-A row.
    pub(super) scratch_bytes: usize,
    /// Wall of phase A (to the barrier) and of the cascade pass.
    pub(super) phase_a: Duration,
    pub(super) cascade: Duration,
    /// #2156: under [`Claim::promote`], each promoted reducer row's index and outcome, in
    /// signature order.
    pub(super) promoted: Vec<(u32, Outcome<F>)>,
}

pub(super) struct Claim<'a, const N: usize, F> {
    pub(super) block: &'a ReducerBlock<'a, N, F>,
    pub(super) targets: &'a [(Signature<N>, Vec<(u32, F)>)],
    pub(super) workers: usize,
    pub(super) check: bool,
    pub(super) deadline: Option<Instant>,
    pub(super) live_limit: Option<usize>,
    /// #1759: past `live_limit` this resident watch decides the stop, not the limit.
    pub(super) watch: Option<Arc<ResidentWatch>>,
    /// What the batch holds before any target is finished, as the serial cascade charges it.
    pub(super) fixed_bytes: usize,
    /// #1641: a claim is [`Self::band_rows`] adjacent targets, swept in one band in each pass
    /// ([`band`]). The block must reduce in a lane that bands.
    pub(super) band: bool,
    /// #2250: the targets in a band claim, 4 or 8 ([`super::SignatureTuning::band_width`]).
    pub(super) band_rows: usize,
    /// #2156: the serial pass's promotion test (#961). With it, an element's promoted row joins
    /// the pass in signature order when the element announces, so no batch is given up.
    pub(super) promote: Option<&'a Promote<'a, N>>,
    /// The most rows `promote` can add: a bound on the batch's reducer rows of its degree.
    pub(super) promote_capacity: usize,
    /// #1918: record in each [`Outcome::applied`] the earlier targets it applied, so a batch
    /// given up at a promotion can keep the rows no promotion reaches.
    pub(super) record_applied: bool,
    #[cfg(test)]
    pub(super) adversary: Option<Adversary>,
}

const RUNNING: u8 = 0;
const WALL: u8 = 1;
const LIVE: u8 = 2;
const RESIDENT: u8 = 3;
/// Safe points between deadline reads.
const POLL: u32 = 1024;

/// One value per cache line, so a worker polling a slot does not share a line another writes.
#[repr(align(128))]
struct Padded<T>(T);

/// State the workers share for one batch.
struct Shared<const N: usize, F> {
    pre: Vec<Mutex<Option<Reduced<F>>>>,
    finals: Vec<Padded<OnceLock<Outcome<F>>>>,
    /// #2457: a ranked row as it stood when it announced its lead: reduced up to that column,
    /// monic there, its tail not yet reduced. A later row reduces by it until the final row is
    /// published. Nothing of it reaches the basis.
    ///
    /// The head and the final row differ by the pivots the row's own tail meets. A later row
    /// gets the same remainder from either only if it would meet the same pivot at each of those
    /// columns, and it does not where a reducer row is admissible to it and not to the head's
    /// row. So a head carries the least reducer signature not below its row's, and serves rows
    /// up to that signature only.
    heads: Vec<OnceLock<(Outcome<F>, Option<Signature<N>>)>>,
    /// The reducer rows' signatures, ascending; empty unless the pass is ranked.
    reducer_sigs: Vec<Signature<N>>,
    head_pivots: AtomicU64,
    owner: Vec<AtomicU32>,
    announced: Vec<AtomicBool>,
    /// Every target below this rank has announced.
    counter: AtomicUsize,
    next_a: AtomicUsize,
    next_c: AtomicUsize,
    stop: AtomicU8,
    stop_bytes: AtomicUsize,
    live: AtomicUsize,
    peak: AtomicUsize,
    scratch: AtomicUsize,
    watch: Option<Arc<ResidentWatch>>,
    announcement_waits: AtomicU64,
    final_waits: AtomicU64,
    barrier_passed: OnceLock<Instant>,
    ranked: Option<Ranked<N>>,
    #[cfg(test)]
    safe_points: AtomicU64,
}

impl<const N: usize, F> Shared<N, F> {
    fn stopped(&self) -> bool {
        self.stop.load(Relaxed) != RUNNING
    }

    fn halt(&self, reason: u8) {
        let _ = self.stop.compare_exchange(RUNNING, reason, SeqCst, SeqCst);
    }

    /// Row `j` as a pivot for a row of signature `t`: its final row once published, else its
    /// head where that serves `t`, else nothing yet.
    fn pivot_of(
        &self,
        j: usize,
        t: &Signature<N>,
        order: crate::MonomialOrder,
    ) -> Option<&Outcome<F>> {
        self.finals[j].0.get().or_else(|| {
            let (head, until) = self.heads[j].get()?;
            if until.is_some_and(|s| s.cmp_in(t, order) == Ordering::Less) {
                return None;
            }
            self.head_pivots.fetch_add(1, Relaxed);
            Some(head)
        })
    }

    /// The least reducer signature not below `t`.
    fn reducer_from(&self, t: &Signature<N>, order: crate::MonomialOrder) -> Option<Signature<N>> {
        let at = self
            .reducer_sigs
            .partition_point(|s| s.cmp_in(t, order) == Ordering::Less);
        self.reducer_sigs.get(at).copied()
    }

    fn charge(&self, bytes: usize, limit: Option<usize>) {
        let now = self.live.fetch_add(bytes, Relaxed) + bytes;
        self.peak.fetch_max(now, Relaxed);
        if limit.is_some_and(|limit| now > limit) {
            match &self.watch {
                Some(watch) => {
                    if watch.over().is_some() {
                        self.halt(RESIDENT);
                    }
                }
                None => {
                    self.stop_bytes.fetch_max(now, Relaxed);
                    self.halt(LIVE);
                }
            }
        }
    }

    /// Target `k` has its lead (or ended zero): set its flag, then advance the counter past every
    /// consecutive announced rank.
    fn announce(&self, k: usize) {
        self.announced[k].store(true, SeqCst);
        let mut c = self.counter.load(SeqCst);
        while c < self.announced.len() && self.announced[c].load(SeqCst) {
            match self.counter.compare_exchange(c, c + 1, SeqCst, SeqCst) {
                Ok(_) => c += 1,
                Err(now) => c = now,
            }
        }
    }
}

/// Spins, then yields; reads the deadline every [`POLL`] rounds. False once the batch stops.
fn backoff<const N: usize, F>(
    shared: &Shared<N, F>,
    round: &mut u32,
    deadline: Option<Instant>,
) -> bool {
    *round = round.wrapping_add(1);
    if *round < 64 {
        std::hint::spin_loop();
    } else {
        std::thread::yield_now();
    }
    if round.is_multiple_of(POLL) && deadline.is_some_and(|d| Instant::now() >= d) {
        shared.halt(WALL);
    }
    !shared.stopped()
}

impl<const N: usize, F: FiniteField> Claim<'_, N, F> {
    fn entry_bytes(row: &[(u32, F)]) -> usize {
        std::mem::size_of_val(row)
    }

    fn run_with(
        &self,
        workers: usize,
        spawn: impl FnOnce(&Shared<N, F>, &Barrier),
    ) -> Result<Report<F>, Stop> {
        let m = self.targets.len();
        let ncols = self.block.ncols;
        let ranked = self
            .promote
            .map(|_| Ranked::new(m, self.promote_capacity, self.block.order));
        // A promoted row takes a slot past the targets'.
        let slots = m + ranked.as_ref().map_or(0, Ranked::capacity);
        let shared = Shared {
            pre: (0..slots).map(|_| Mutex::new(None)).collect(),
            finals: (0..slots).map(|_| Padded(OnceLock::new())).collect(),
            heads: (0..slots).map(|_| OnceLock::new()).collect(),
            reducer_sigs: if ranked.is_some() {
                let order = self.block.order;
                let mut sigs = self.block.sigs.to_vec();
                sigs.sort_unstable_by(|a, b| a.cmp_in(b, order));
                sigs
            } else {
                Vec::new()
            },
            head_pivots: AtomicU64::new(0),
            owner: (0..ncols).map(|_| AtomicU32::new(NONE)).collect(),
            announced: (0..slots).map(|_| AtomicBool::new(false)).collect(),
            counter: AtomicUsize::new(0),
            next_a: AtomicUsize::new(0),
            next_c: AtomicUsize::new(0),
            stop: AtomicU8::new(RUNNING),
            stop_bytes: AtomicUsize::new(0),
            live: AtomicUsize::new(0),
            peak: AtomicUsize::new(0),
            scratch: AtomicUsize::new(0),
            watch: self.watch.clone(),
            announcement_waits: AtomicU64::new(0),
            final_waits: AtomicU64::new(0),
            barrier_passed: OnceLock::new(),
            ranked,
            #[cfg(test)]
            safe_points: AtomicU64::new(0),
        };
        // #1271: the budget is charged what one worker's serial cascade holds, the fixed bytes and
        // each final row. This schedule's own bytes are counted apart and never refuse a batch,
        // so a refusal does not depend on the team.
        let slots = slots
            * (size_of::<Mutex<Option<Reduced<F>>>>()
                + size_of::<Padded<OnceLock<Outcome<F>>>>()
                + size_of::<AtomicBool>())
            + ncols * size_of::<AtomicU32>();
        let workspaces = if self.band {
            // #2156: a ranked band worker also reduces one row at a time.
            let one_row = if self.promote.is_some() {
                workers * self.block.workspace_bytes()
            } else {
                0
            };
            (workers * LaneBand::<F>::bytes(ncols, self.band_rows) + one_row)
                .saturating_sub(self.block.workspace_bytes())
        } else {
            (workers - 1) * self.block.workspace_bytes()
        };
        shared.scratch.store(slots + workspaces, Relaxed);
        shared.charge(self.fixed_bytes, self.live_limit);
        if self.deadline.is_some_and(|d| Instant::now() >= d) {
            shared.halt(WALL);
        }
        let barrier = Barrier::new(workers);
        let stage = team_idle::stage(team_idle::Stage::PhaseA);
        let started = Instant::now();
        spawn(&shared, &barrier);
        drop(stage);
        let ended = Instant::now();
        let passed = shared.barrier_passed.get().copied().unwrap_or(ended);
        match shared.stop.load(SeqCst) {
            RUNNING => {}
            WALL => return Err(Stop::Wall),
            RESIDENT => {
                let over = shared.watch.as_deref().and_then(ResidentWatch::stopped);
                return Err(Stop::Resident(
                    over.expect("a resident halt latches its read"),
                ));
            }
            _ => {
                return Err(Stop::LiveBytes {
                    bytes: shared.stop_bytes.load(SeqCst),
                    limit: self.live_limit.unwrap_or(usize::MAX),
                })
            }
        }
        let promoted = shared
            .ranked
            .as_ref()
            .map_or_else(Vec::new, Ranked::promoted);
        let (phase_a, cascade) = (passed - started, ended - passed);
        let mut finals = shared.finals.into_iter().map(|f| f.0.into_inner());
        let outcomes = finals
            .by_ref()
            .take(m)
            .map(|f| f.expect("every target finished"))
            .collect();
        let mut promoted: Vec<(Signature<N>, u32, Outcome<F>)> = promoted
            .into_iter()
            .zip(finals)
            .map(|((s, r), f)| (s, r, f.expect("every promoted row finished")))
            .collect();
        let order = self.block.order;
        promoted.sort_by(|a, b| a.0.cmp_in(&b.0, order));
        Ok(Report {
            outcomes,
            promoted: promoted.into_iter().map(|(_, r, o)| (r, o)).collect(),
            announcement_waits: shared.announcement_waits.into_inner(),
            final_waits: shared.final_waits.into_inner(),
            head_pivots: shared.head_pivots.into_inner(),
            peak_live_bytes: shared.peak.into_inner(),
            scratch_bytes: shared.scratch.into_inner(),
            phase_a,
            cascade,
        })
    }

    /// The pass on the calling thread alone, for a field that cannot cross threads.
    pub(super) fn serial(self) -> Result<Report<F>, Stop> {
        self.run_with(1, |shared, barrier| self.worker(shared, barrier))
    }

    fn worker(&self, shared: &Shared<N, F>, barrier: &Barrier) {
        let m = self.targets.len();
        if shared.stopped() {
            barrier.wait();
            return;
        }
        if self.band {
            return self.band_worker(shared, barrier);
        }
        let mut workspace = self.block.workspace();
        loop {
            let k = shared.next_a.fetch_add(1, Relaxed);
            if k >= m || shared.stopped() {
                break;
            }
            let (t, entries) = &self.targets[k];
            let mut polls = 0;
            let done = workspace.reduce_pivots(entries, |c| {
                if self.safe_point(shared, &mut polls, k) {
                    return None;
                }
                let pivot = self.block.admissible_pivot(c, t);
                pivot
            });
            shared
                .scratch
                .fetch_add(Self::entry_bytes(&done.0), Relaxed);
            *shared.pre[k].lock().expect("never poisoned") = Some(done);
        }
        let waiting = team_idle::wait(team_idle::Wait::Barrier);
        if barrier.wait().is_leader() {
            let _ = shared.barrier_passed.set(Instant::now());
        }
        {
            drop(waiting);
            team_idle::enter(team_idle::Stage::Cascade);
        }
        if let Some(ranked) = &shared.ranked {
            return self.ranked_pass(shared, ranked, Some(workspace));
        }
        loop {
            let k = shared.next_c.fetch_add(1, Relaxed);
            if k >= m || shared.stopped() {
                break;
            }
            self.finish(shared, &mut workspace, k);
        }
    }

    /// A pivot safe point: the adversary's hook, and the deadline every [`POLL`] calls. True once
    /// the batch stops; the caller then drains its row without further reduction.
    fn safe_point(&self, shared: &Shared<N, F>, polls: &mut u32, k: usize) -> bool {
        *polls = polls.wrapping_add(1);
        #[cfg(test)]
        if let Some(adversary) = &self.adversary {
            adversary.pause(k, u64::from(*polls), 0);
            let seen = shared.safe_points.fetch_add(1, Relaxed) + 1;
            if adversary.cancel_after.is_some_and(|n| seen >= n) {
                shared.halt(WALL);
            }
        }
        #[cfg(not(test))]
        let _ = k;
        if polls.is_multiple_of(POLL) && self.deadline.is_some_and(|d| Instant::now() >= d) {
            shared.halt(WALL);
        }
        shared.stopped()
    }

    /// Target `k`'s cascade pass from its phase-A row; publishes its outcome unless the batch stops.
    fn finish(&self, shared: &Shared<N, F>, workspace: &mut Workspace<F>, k: usize) {
        let (t, _) = &self.targets[k];
        let order = self.block.order;
        let (entries, early) = shared.pre[k]
            .lock()
            .expect("never poisoned")
            .take()
            .expect("phase A reduced every target");
        if self.deadline.is_some_and(|d| Instant::now() >= d) {
            shared.halt(WALL);
        }
        #[cfg(test)]
        if let Some(adversary) = &self.adversary {
            adversary.hold(k, self.targets.len());
        }
        let mut known = false;
        let mut lead = false;
        let mut polls = 0;
        let mut applied = Vec::new();
        let (mut row, later) = workspace.reduce_pivots(&entries, |c| {
            if self.safe_point(shared, &mut polls, k) {
                return None;
            }
            if let Some(pivot) = self.block.admissible_pivot(c, t) {
                if self.check {
                    let r = self.block.at[c] as usize;
                    assert_eq!(
                        self.block.sigs[r].cmp_in(t, order),
                        Ordering::Less,
                        "a reducer pivot must have a smaller signature"
                    );
                }
                return Some(pivot);
            }
            let mut j = shared.owner[c].load(Acquire);
            if !known && (j == NONE || j as usize > k) {
                // Either the slot fills with an earlier owner (write-once, so authoritative at
                // once) or every earlier target announces and an empty slot means no owner. A
                // later target cannot fill the slot first: it announces only after `k` does.
                let mut round = 0;
                let mut waited = false;
                let mut waiting = None;
                loop {
                    if shared.counter.load(Acquire) >= k {
                        known = true;
                        j = shared.owner[c].load(Acquire);
                        break;
                    }
                    j = shared.owner[c].load(Acquire);
                    if j != NONE && (j as usize) < k {
                        break;
                    }
                    if !waited {
                        waited = true;
                        shared.announcement_waits.fetch_add(1, Relaxed);
                        {
                            waiting = Some(team_idle::wait(team_idle::Wait::Announcement));
                        }
                    }
                    if !backoff(shared, &mut round, self.deadline) {
                        return None;
                    }
                }
                drop(waiting);
            }
            if j != NONE && (j as usize) < k {
                let j = j as usize;
                let mut round = 0;
                if shared.finals[j].0.get().is_none() {
                    shared.final_waits.fetch_add(1, Relaxed);
                }
                let _waiting = (shared.finals[j].0.get().is_none())
                    .then(|| team_idle::wait(team_idle::Wait::Final));
                let pivot = loop {
                    if let Some(done) = shared.finals[j].0.get() {
                        break done;
                    }
                    if !backoff(shared, &mut round, self.deadline) {
                        return None;
                    }
                };
                assert_eq!(pivot.kind, Kind::Element, "only an element is a pivot (E2)");
                if self.check {
                    assert_eq!(
                        self.targets[j].0.cmp_in(t, order),
                        Ordering::Less,
                        "an earlier target must have a smaller signature"
                    );
                }
                if self.record_applied {
                    applied.push(j as u32);
                }
                return Some(pivot.pivot());
            }
            if !lead {
                lead = true;
                shared.owner[c].store(k as u32, Release);
                #[cfg(test)]
                if let Some(adversary) = &self.adversary {
                    adversary.pause(k, u64::from(polls), adversary.slow_announcement);
                }
                shared.announce(k);
                #[cfg(test)]
                if let Some(adversary) = &self.adversary {
                    adversary.pause(k, u64::from(polls), adversary.slow_publication);
                }
            }
            None
        });
        if !lead {
            shared.announce(k);
        }
        if shared.stopped() {
            return;
        }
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
        // #1384: charged in field form, whichever form is kept.
        let bytes = Self::entry_bytes(&row);
        // Each pivot is held once: the field row is rebuilt from the lane form at settlement.
        if lane.is_some() && !self.block.field_copies {
            row = Vec::new();
        }
        shared.charge(bytes, self.live_limit);
        let published = shared.finals[k].0.set(Outcome {
            kind,
            row,
            products: early + later,
            lane,
            applied,
        });
        assert!(published.is_ok(), "a target is finished once");
    }
}

impl<const N: usize, F: FiniteField> ConcurrentJob<F> for Claim<'_, N, F> {
    type Output = Result<Report<F>, Stop>;

    fn run(self) -> Self::Output
    where
        F: Send + Sync,
    {
        let claims = if self.band {
            self.targets.len().div_ceil(self.band_rows)
        } else {
            self.targets.len()
        };
        let workers = self.workers.min(claims).max(1);
        self.run_with(workers, |shared, barrier| {
            std::thread::scope(|scope| {
                let members: Vec<_> = (1..workers)
                    .map(|_| crate::util::team::spawn(scope, || self.worker(shared, barrier)))
                    .collect();
                self.worker(shared, barrier);
                crate::util::team::join_all(members);
            });
        })
    }
}

/// Deterministic adverse scheduling for the tests (plan §9.2): seeded yields at every safe point,
/// later targets let ahead, and delays around announcement and publication.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Adversary {
    pub(crate) seed: u64,
    /// Yield at a safe point with probability `yield_permille / 1000`.
    pub(crate) yield_permille: u64,
    /// Hold target `k` back by `(targets − k)` yields before its cascade pass, so later targets
    /// reach their waits first.
    pub(crate) reverse: bool,
    /// Yields between storing a lead's owner slot and announcing it.
    pub(crate) slow_announcement: u64,
    /// Yields between announcing a lead and finishing the row: readers must wait on the final row.
    pub(crate) slow_publication: u64,
    /// Stop as on a crossed wall budget after this many safe points.
    pub(crate) cancel_after: Option<u64>,
}

#[cfg(test)]
impl Adversary {
    fn mix(&self, k: usize, step: u64) -> u64 {
        let mut z = self.seed ^ ((k as u64) << 32) ^ step.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn pause(&self, k: usize, step: u64, extra: u64) {
        let draw = self.mix(k, step);
        let yields = extra + u64::from(draw % 1000 < self.yield_permille) * (1 + (draw >> 40) % 8);
        for _ in 0..yields {
            std::thread::yield_now();
        }
    }

    fn hold(&self, k: usize, targets: usize) {
        if self.reverse {
            for _ in 0..(targets - k) * 4 {
                std::thread::yield_now();
            }
        }
    }
}
