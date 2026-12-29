//! #1953, adapted from #1798: where a call's thread-seconds go, by stage.
//!
//! [`start`] arms the calling thread. From then until [`finish`], that thread's stage marks
//! (`stage`, `enter`) cut the call into a timeline, every thread spawned through
//! `util::team` records the interval it was alive (its seat), and every instrumented wait
//! records the interval it lasted. Each interval is laid over the timeline, so a helper that
//! waits through three stages is charged to each for the part that fell in it.
//!
//! For a stage of wall `W` on `w` workers, with `S` the seat-seconds of spawned threads and `Q`
//! the seconds every thread spent in a wait:
//!
//! - available = `W × w`; busy = `W + S − Q`; idle = available − busy = `(W × (w − 1) − S) + Q`.
//! - The first idle term is the **empty seats**: thread-seconds no thread existed to use. It is
//!   `W × (w − 1)` for a stage that spawns nothing, and negative where a team of `w` runs
//!   beside a caller that only joins it, which that caller's join wait then cancels.
//! - The **one-thread seconds** of a stage are (empty seats + waits for work) ÷ `(w − 1)`: the
//!   wall for which the seats beside the caller had nothing to do.
//!
//! Busy is wall-clock, not CPU: a thread the scheduler has descheduled still counts as busy, and
//! a mutex wait is not separated from work. The waits that spin ([`Wait::spins`]) burn CPU, so
//! a process CPU clock reads about busy plus those.
//!
//! The marks compile in every build. Without `research-team-idle` their guards are zero-sized
//! and their bodies empty, so a call site carries no `cfg` and a default build carries no code
//! for it (#2218). The recording and its report exist only under the feature.

#[cfg(feature = "research-team-idle")]
mod recording;

#[cfg(feature = "research-team-idle")]
pub(crate) use recording::{enlist, enter, span, stage, wait};
#[cfg(feature = "research-team-idle")]
pub use recording::{finish, start, start_levels, Report, StageIdle, StageLevels};

#[cfg(not(feature = "research-team-idle"))]
pub(crate) use off::{enlist, enter, span, stage, wait};

/// A part of a Gröbner call, as the calling thread passes through it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Stage {
    /// Everything no mark below covers: input preparation, the loop between batches, the tail.
    /// No mark names it: only the recording does.
    #[cfg_attr(not(feature = "research-team-idle"), allow(dead_code))]
    Other,
    /// Bookkeeping: selecting a batch's targets.
    Select,
    /// Bookkeeping: inserting a batch's new elements and making their pairs.
    Insert,
    /// The symbolic stage outside the four parts below: building pieces and rounds, appending a
    /// piece's rows, and every round the team does not read.
    Symbolic,
    /// The team's scan of a piece.
    SymbolicScan,
    /// The lookups a scan deferred, made on the calling thread.
    SymbolicMerge,
    /// Writing the merge's answers back into the scanned rows.
    SymbolicFix,
    /// The reducer searches of a round, on the calling thread.
    SymbolicSearch,
    /// Sorting the columns and renumbering every handle.
    SymbolicOrder,
    /// Building a batch's rows, pivot map and lane block.
    Setup,
    /// The claim elimination to its barrier.
    PhaseA,
    /// The claim elimination's cascade pass.
    Cascade,
    /// Reducing promoted rows against the cascade's rows.
    Promoted,
    /// Design 2's parallel pass before a serial pass.
    Prereduce,
    /// The rest of the elimination: the serial pass.
    SerialPass,
    /// Settling a batch's outcomes in signature order.
    Settle,
    /// Final interreduction outside its sweep: the closure, the ordering and the output rows.
    Interreduction,
    /// Final interreduction's sweep.
    InterreductionSweep,
    // Conventional F4, also on the adaptive route.
    F4Setup,
    F4Select,
    F4Criteria,
    F4Update,
    F4Pairs,
    F4Symbolic,
    F4Construction,
    F4Elimination,
    F4Backward,
    F4Extraction,
    F4Interreduction,
}

/// Why a thread that exists is not working.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Wait {
    /// A helper with no phase to run: the calling thread is working alone.
    Work,
    /// A worker that finished phase A before the slowest did.
    Barrier,
    /// A cascade target waiting for every earlier target to announce its lead.
    Announcement,
    /// A cascade target waiting for an earlier target's final row.
    Final,
    /// The calling thread waiting for the symbolic helpers to finish a phase.
    Helpers,
    /// A thread joining the ones it spawned, with no work of its own left.
    Join,
}

/// #2627: a part of a thread's work that the level sweep tells apart. Not a wait: a thread in a
/// span still computes unless it is also in a wait.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Span {
    /// A ranked cascade row between publishing its head and publishing its final row.
    Tail,
    /// A wait for an earlier row's final row while that row's head exists and does not serve
    /// the waiting row.
    Guarded,
}

impl Span {
    pub const ALL: [Span; 2] = [Span::Tail, Span::Guarded];
}

/// The marks of a build without the recording: nothing to arm, so nothing to do.
#[cfg(not(feature = "research-team-idle"))]
mod off {
    use super::{Span, Stage, Wait};

    /// Zero-sized, as [`StageGuard`].
    pub(crate) struct SpanGuard;

    impl Drop for SpanGuard {
        #[inline(always)]
        fn drop(&mut self) {}
    }

    #[inline(always)]
    pub(crate) fn span(_span: Span) -> SpanGuard {
        SpanGuard
    }

    /// Zero-sized. It implements `Drop` so that a call site's `drop(guard)` means the same in
    /// both builds.
    pub(crate) struct StageGuard;

    impl Drop for StageGuard {
        #[inline(always)]
        fn drop(&mut self) {}
    }

    /// Zero-sized, as [`StageGuard`].
    pub(crate) struct WaitGuard;

    impl Drop for WaitGuard {
        #[inline(always)]
        fn drop(&mut self) {}
    }

    #[inline(always)]
    pub(crate) fn stage(_stage: Stage) -> StageGuard {
        StageGuard
    }

    #[inline(always)]
    pub(crate) fn enter(_stage: Stage) {}

    #[inline(always)]
    pub(crate) fn wait(_wait: Wait) -> WaitGuard {
        WaitGuard
    }

    /// The closure itself: no thread joins a recording.
    #[inline(always)]
    pub(crate) fn enlist<T, F: FnOnce() -> T + Send>(f: F) -> F {
        f
    }
}
