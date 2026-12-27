//! #2443: who computes in the ranked cascade, instant by instant.
//!
//! The marks compile in every build. Without `research-cascade-census` they are zero-sized and
//! empty, apart from the `team_idle` wait a wait guard carries, so a call site has no `cfg`.
//! Under the feature, [`start`] arms the calling thread; each ranked batch it then runs logs
//! every worker's claims and waits and the count of rows no worker holds, and [`finish`] returns
//! one [`BatchCensus`] a batch.
//!
//! A cascade worker is in exactly one state at a time: not yet seated or already gone, taking
//! (seated, between claims), idle (no row to take), computing (inside a claim and not waiting),
//! or inside a claim waiting for the frontier (announcement) or for an earlier row (final).
//! Each wait is cut where `claim::backoff` stops spinning and starts yielding.
//!
//! [`sleep_in_waits`] is the census's one arm that changes the schedule: a wait past its spins
//! sleeps instead of yielding, which frees its core as a parked worker would and wakes it late.

#[cfg(feature = "research-cascade-census")]
mod recording;

#[cfg(feature = "research-cascade-census")]
pub(crate) use recording::{announced, claim, round, slept, unclaimed, wait, Batch};
#[cfg(feature = "research-cascade-census")]
pub use recording::{finish, sleep_in_waits, start, BatchCensus, WorkerCensus};

#[cfg(not(feature = "research-cascade-census"))]
pub(crate) use off::{announced, claim, round, slept, unclaimed, wait, Batch};

/// What a cascade worker waits for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Why {
    /// No row to take: every row is held, and not every one has announced.
    Idle,
    /// A held row at a column no earlier row owns yet, until the frontier reaches its signature.
    Announcement,
    /// A held row that needs an earlier row's final row.
    Final,
}

impl Why {
    /// The stage report's wait for this one. An idle worker waits on announcements too.
    #[inline(always)]
    fn team_idle(self) -> crate::grobner::team_idle::Wait {
        match self {
            Why::Idle | Why::Announcement => crate::grobner::team_idle::Wait::Announcement,
            Why::Final => crate::grobner::team_idle::Wait::Final,
        }
    }
}

#[cfg(not(feature = "research-cascade-census"))]
mod off {
    use super::Why;
    use crate::grobner::team_idle;
    use std::time::Duration;

    /// Zero-sized: no batch is logged.
    pub(crate) struct Batch;

    /// Zero-sized, with a `Drop` so that `drop(guard)` reads the same in both builds.
    pub(crate) struct Guard;

    impl Drop for Guard {
        #[inline(always)]
        fn drop(&mut self) {}
    }

    /// The stage report's wait alone.
    pub(crate) struct WaitGuard(#[allow(dead_code)] team_idle::WaitGuard);

    impl Batch {
        #[inline(always)]
        pub(crate) fn new(
            _ranked: bool,
            _targets: usize,
            _columns: usize,
            _workers: usize,
        ) -> Self {
            Batch
        }

        #[inline(always)]
        pub(crate) fn seat(&self) -> Guard {
            Guard
        }

        #[inline(always)]
        pub(crate) fn finish(&self, _phase_a: Duration, _cascade: Duration, _promoted: usize) {}
    }

    #[inline(always)]
    pub(crate) fn claim(_rows: usize) -> Guard {
        Guard
    }

    #[inline(always)]
    pub(crate) fn wait(why: Why) -> WaitGuard {
        WaitGuard(team_idle::wait(why.team_idle()))
    }

    #[inline(always)]
    pub(crate) fn round() {}

    /// False: a wait past its spins yields.
    #[inline(always)]
    pub(crate) fn slept() -> bool {
        false
    }

    #[inline(always)]
    pub(crate) fn unclaimed(_rows: usize) {}

    #[inline(always)]
    pub(crate) fn announced() {}
}
