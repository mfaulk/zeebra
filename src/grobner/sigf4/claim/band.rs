//! #1641: the claim schedule with four (or, #2250, eight) adjacent targets to a claim, each claim
//! one band sweep ([`crate::linalg::lane::LaneBand`]).
//!
//! Phase A: no row of a band is a pivot for another, so a band is swept against the reducer
//! block as design 2's pass is. Cascade pass: a row takes the reducers it is admitted to and the
//! final rows of targets *before its band*; where it needs an earlier row of its own band it
//! records a relation, as the serial pass's band does. The band waits where a one-row claim
//! waits, but only on targets before its first, and a row announces its lead when the sweep finds
//! it. Each row therefore applies the rows of design 1's pivot map in column order and nothing
//! else (Theorem 1), and the parent module's termination argument holds band for band: every
//! wait is on a smaller band, and the smallest unfinished band never waits.
//!
//! The cascade's target set is fixed, so no row is frozen: a batch design 1 would promote in is
//! found from the outcomes and abandoned whole, as without the band.

use crate::grobner::team_idle;
use std::{
    cmp::Ordering,
    sync::{
        atomic::Ordering::{Acquire, Relaxed, Release},
        Barrier,
    },
    time::Instant,
};

use super::{backoff, Claim, Kind, Outcome, Shared, WALL};
use crate::{
    grobner::sigf4::engine::{Reduced, NONE},
    linalg::lane::{BandLead, LaneBand, LaneRow, MAX_BAND_ROWS},
    FiniteField,
};

impl<const N: usize, F: FiniteField> Claim<'_, N, F> {
    /// [`Self::worker`] with [`Self::band_rows`] adjacent targets to a claim.
    #[inline(never)]
    pub(super) fn band_worker(&self, shared: &Shared<N, F>, barrier: &Barrier) {
        let m = self.targets.len();
        let (lane, _) = self.block.lane.as_ref().expect("a band reduces in a lane");
        let mut band = LaneBand::with_rows(*lane, self.block.ncols, self.band_rows)
            .expect("the batch's lane bands");
        loop {
            let first = shared.next_a.fetch_add(self.band_rows, Relaxed);
            if first >= m || shared.stopped() {
                break;
            }
            self.band_block(shared, &mut band, first);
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
            return self.ranked_pass(shared, ranked, None);
        }
        loop {
            let first = shared.next_c.fetch_add(self.band_rows, Relaxed);
            if first >= m || shared.stopped() {
                break;
            }
            self.band_finish(shared, &mut band, first);
        }
    }

    pub(super) fn reducers(&self) -> &[LaneRow<F>] {
        self.block
            .lane
            .as_ref()
            .expect("a band reduces in a lane")
            .1
    }

    /// Phase A for the band of targets from `first`.
    fn band_block(&self, shared: &Shared<N, F>, band: &mut LaneBand<F>, first: usize) {
        let targets = &self.targets[first..self.targets.len().min(first + band.rows())];
        let rows: Vec<&[(u32, F)]> = targets.iter().map(|(_, row)| row.as_slice()).collect();
        let reducers = self.reducers();
        let mut polls = 0;
        let done = band.sweep(
            &rows,
            |i, c| {
                if self.safe_point(shared, &mut polls, first + i) {
                    return None;
                }
                self.block
                    .admits(c, &targets[i].0)
                    .then(|| &reducers[self.block.at[c] as usize])
            },
            |_, _| BandLead {
                pivot: false,
                keep: rows.len(),
            },
        );
        for (i, row) in done.into_iter().enumerate() {
            shared
                .scratch
                .fetch_add(Self::entry_bytes(&row.out), Relaxed);
            *shared.pre[first + i].lock().expect("never poisoned") = Some((row.out, row.products));
        }
    }

    /// The cascade pass for the band of targets from `first`, from their phase-A rows; publishes
    /// their outcomes unless the batch stops.
    fn band_finish(&self, shared: &Shared<N, F>, band: &mut LaneBand<F>, first: usize) {
        let targets = &self.targets[first..self.targets.len().min(first + band.rows())];
        let order = self.block.order;
        let reducers = self.reducers();
        let pre: Vec<Reduced<F>> = (first..first + targets.len())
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
        // Every target before the band has announced: an owner slot is then authoritative.
        let mut known = false;
        let mut polls = 0;
        let mut led = [false; MAX_BAND_ROWS];
        // #1918: the earlier targets each row applied, outside the band; its own band's rows
        // are in the sweep's `applied` bits.
        let mut applied: [Vec<u32>; MAX_BAND_ROWS] = std::array::from_fn(|_| Vec::new());
        let swept = band.sweep(
            &rows,
            |i, c| {
                let t = &targets[i].0;
                if self.safe_point(shared, &mut polls, first + i) {
                    return None;
                }
                if self.block.admits(c, t) {
                    return Some(&reducers[self.block.at[c] as usize]);
                }
                let mut j = shared.owner[c].load(Acquire);
                if !known && (j == NONE || j as usize >= first) {
                    // As in the one-row pass, with the band's first rank for the row's own: the
                    // band's rows fill slots as the sweep finds their leads, and the sweep
                    // itself sees those.
                    let mut round = 0;
                    let mut waited = false;
                    let mut waiting = None;
                    loop {
                        if shared.counter.load(Acquire) >= first {
                            known = true;
                            j = shared.owner[c].load(Acquire);
                            break;
                        }
                        j = shared.owner[c].load(Acquire);
                        if j != NONE && (j as usize) < first {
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
                if j == NONE || j as usize >= first {
                    return None;
                }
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
                    applied[i].push(j as u32);
                }
                Some(
                    pivot
                        .lane
                        .as_ref()
                        .expect("an element of a lane batch has a lane row"),
                )
            },
            |i, c| {
                let pivot =
                    self.block.classify(&targets[i].0, &[(c as u32, F::one())]) == Kind::Element;
                // A stopped sweep's rows are not the batch's; they are announced below.
                if !shared.stopped() {
                    led[i] = true;
                    let owned = shared.owner[c].swap((first + i) as u32, Release);
                    debug_assert_eq!(owned, NONE, "one target leads at a column (E2)");
                    #[cfg(test)]
                    if let Some(adversary) = &self.adversary {
                        adversary.pause(first + i, c as u64, adversary.slow_announcement);
                    }
                    shared.announce(first + i);
                    #[cfg(test)]
                    if let Some(adversary) = &self.adversary {
                        adversary.pause(first + i, c as u64, adversary.slow_publication);
                    }
                }
                BandLead {
                    pivot,
                    keep: rows.len(),
                }
            },
        );
        for (i, led) in led.iter().enumerate().take(targets.len()) {
            if !led {
                shared.announce(first + i);
            }
        }
        if shared.stopped() {
            return;
        }
        // What applying each finished row of the band costs a later one.
        let mut lengths = [0u64; MAX_BAND_ROWS];
        for (i, (swept, (_, early))) in swept.into_iter().zip(&pre).enumerate() {
            let t = &targets[i].0;
            let own: u64 = (0..i)
                .filter(|j| swept.applied >> j & 1 == 1)
                .map(|j| lengths[j])
                .sum();
            let mut applied = std::mem::take(&mut applied[i]);
            if self.record_applied {
                applied.extend(
                    (0..i)
                        .filter(|j| swept.applied >> j & 1 == 1)
                        .map(|j| (first + j) as u32),
                );
            }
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
                applied,
            });
            assert!(published.is_ok(), "a target is finished once");
        }
    }
}
