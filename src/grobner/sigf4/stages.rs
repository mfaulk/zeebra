//! The signature call outside symbolic preprocessing, elimination and interreduction, split by
//! stage (#1907), and conventional F4's call outside its five named stages (#1935).
//!
//! `setup`, `selection`, `pairs`, `criteria`, `extraction` and `update` are disjoint walls of the
//! calling thread and lie outside the named stages; what the call spent outside all of them is
//! [`SignatureStages::other`]. `elimination_setup` and `elimination_settle` are parts of
//! elimination, repeated here because they run on the calling thread at every worker count.
//!
//! Conventional F4 fills `setup`, `selection` (`PairQueue::select_batch`), `criteria`
//! (`PairQueue::filter_batch`), `pairs` (`PairQueue::push_pairs_from_leads`) and `update` (the
//! basis insert). Its extraction is a named stage, so `extraction` stays zero there, and so do the
//! team and elimination parts.

use std::time::{Duration, Instant};

/// Where a signature call's time outside its three named stages went.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SignatureStages {
    /// Sorting a degree's pending entries and assembling its targets, less `criteria`.
    pub selection: Duration,
    /// The pair loop of each new element (pair signatures, the product criterion, the queue), less
    /// `criteria`. Under [`SignatureTuning::pairs_team`](super::SignatureTuning::pairs_team) it
    /// holds the team's step and the calling thread's settling of it.
    pub pairs: Duration,
    /// The syzygy store's queries and inserts and the rewrite checks, at selection and in the
    /// pair loop. Read per query, so it is filled only under
    /// [`SigF4Options::measure_stages`](super::SigF4Options::measure_stages); without it this
    /// time stays in `selection` and `pairs`.
    ///
    /// The team's step is one wall for both `pairs` and `criteria`. It is divided in the ratio of
    /// the members' own clocks, summed, so the two still add up to the step's wall.
    pub criteria: Duration,
    /// The wall of the pair loop's steps that ran on more than one thread: a part of
    /// `pairs + criteria`, and zero when the loop is serial.
    pub pairs_team: Duration,
    /// Turning a batch's surviving rows into basis elements and releasing the batch's matrix:
    /// what an elimination call spends outside the elimination clock.
    pub extraction: Duration,
    /// Ranking and enrolling new elements in the basis and its indexes, hashing their terms
    /// included. In conventional F4, the monic insert and its term sort.
    pub update: Duration,
    /// Conventional F4 only (#1935): before the first batch, normalizing the generators, building
    /// the monic basis with each element's term sort, and seeding the pair queue. Zero on the
    /// signature route, whose preparation stays in `other`.
    pub setup: Duration,
    /// Conventional F4 only (#1941): inside `setup`, the monic basis's term sorts alone.
    pub setup_sort: Duration,
    /// Inside elimination: building a batch's rows, pivot map and lane block
    /// ([`SigF4Statistics::elimination_setup`](super::SigF4Statistics::elimination_setup)).
    pub elimination_setup: Duration,
    /// Inside elimination: settling a batch's outcomes in signature order
    /// ([`SigF4Statistics::elimination_settle`](super::SigF4Statistics::elimination_settle)).
    pub elimination_settle: Duration,
}

impl SignatureStages {
    /// The six stages outside the named ones.
    pub fn sum(&self) -> Duration {
        self.setup + self.selection + self.pairs + self.criteria + self.extraction + self.update
    }

    /// `total` less the three named stages: what this split divides.
    pub fn remainder(total: Duration, named: Duration) -> Duration {
        total.saturating_sub(named)
    }

    /// What the remainder holds outside the six stages: the run loop, the early stops,
    /// certification and, on the signature route, reading the input.
    pub fn other(&self, remainder: Duration) -> Duration {
        remainder.saturating_sub(self.sum())
    }
}

/// A clock for an interval entered once per pair or per query. Unread when off: a start or a stop
/// is then a test of one `Option` the caller holds in a local.
#[derive(Clone, Copy)]
pub(super) struct QueryClock {
    on: bool,
    open: Option<Instant>,
    pub(super) spent: Duration,
}

impl QueryClock {
    pub(super) fn new(on: bool) -> Self {
        Self {
            on,
            open: None,
            spent: Duration::ZERO,
        }
    }

    #[inline(always)]
    pub(super) fn start(&mut self) {
        if self.on {
            self.open = Some(Instant::now());
        }
    }

    #[inline(always)]
    pub(super) fn stop(&mut self) {
        if let Some(open) = self.open.take() {
            self.spent += open.elapsed();
        }
    }
}

/// `wall` divided in the ratio `part : whole` of clocks summed over a team's members.
pub(super) fn share(wall: Duration, part: Duration, whole: Duration) -> Duration {
    if whole.is_zero() {
        return Duration::ZERO;
    }
    let ratio = (part.as_secs_f64() / whole.as_secs_f64()).min(1.0);
    wall.mul_f64(ratio)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A clock that is off reads nothing, and one that is on accumulates its intervals.
    #[test]
    fn test_a_query_clock_reads_only_when_on() {
        let mut off = QueryClock::new(false);
        off.start();
        assert!(off.open.is_none());
        off.stop();
        assert_eq!(off.spent, Duration::ZERO);
        let mut on = QueryClock::new(true);
        on.start();
        std::thread::sleep(Duration::from_millis(2));
        on.stop();
        on.stop();
        assert!(on.spent >= Duration::from_millis(2));
    }

    /// A team step's wall is divided by the members' summed clocks and never exceeds the wall.
    #[test]
    fn test_share_divides_a_wall_by_member_clocks() {
        let wall = Duration::from_millis(100);
        let ms = Duration::from_millis;
        assert_eq!(share(wall, ms(300), ms(1200)), ms(25));
        assert_eq!(share(wall, ms(5), Duration::ZERO), Duration::ZERO);
        assert_eq!(share(wall, ms(9), ms(3)), wall);
    }

    /// The remainder is the total less the named stages, and `other` is what the five leave.
    #[test]
    fn test_other_is_the_remainder_less_the_six_stages() {
        let ms = Duration::from_millis;
        let stages = SignatureStages {
            selection: ms(1),
            pairs: ms(2),
            criteria: ms(3),
            extraction: ms(4),
            update: ms(5),
            setup: ms(1),
            setup_sort: ms(1),
            pairs_team: ms(2),
            elimination_setup: ms(50),
            elimination_settle: ms(60),
        };
        assert_eq!(stages.sum(), ms(16));
        let remainder = SignatureStages::remainder(ms(120), ms(100));
        assert_eq!(remainder, ms(20));
        assert_eq!(stages.other(remainder), ms(4));
        assert_eq!(stages.other(ms(10)), Duration::ZERO);
    }
}
