//! #2600: the wall read inside a batch. The batch loop checks `max_wall_time` between batches,
//! and one batch at the top of a ladder can outlast the wall several times over (34–56 s past a
//! 120 s wall on #2010's MQ n = 20 rows, all of it in the serial pass). The batch's long loops
//! poll a [`StepWall`] instead, every few rows, and abandon the batch once the wall has passed.

use std::time::Instant;

/// The loops that poll, for the tests' injected deadline.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Step {
    /// The serial symbolic closure and the team's rounds.
    Symbolic,
    /// Phase A's pre-reduction of the targets.
    Prereduce,
    /// The serial pass over the targets and promoted rows.
    Elimination,
}

impl Step {
    /// Rows between clock reads. A symbolic row is a reducer search and one row's interning; an
    /// elimination row is a whole row reduction, microseconds to milliseconds on these batches.
    const fn every(self) -> u32 {
        match self {
            Self::Symbolic => 256,
            Self::Prereduce | Self::Elimination => 8,
        }
    }
}

#[cfg(test)]
thread_local! {
    /// A test's injected deadline: polls of this step see the wall as already passed.
    static EXPIRED: std::cell::Cell<Option<Step>> = const { std::cell::Cell::new(None) };
}

/// Makes every armed poll of `step` on this thread see a passed wall, until the guard drops. The
/// batch loop's own check reads the real clock, so under a long budget only `step` stops the run.
#[cfg(test)]
pub(super) fn expire(step: Step) -> impl Drop {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            EXPIRED.set(None);
        }
    }
    EXPIRED.set(Some(step));
    Reset
}

/// The deadline `step` polls against: `end` when armed, or now under a test's [`expire`].
pub(super) fn deadline(step: Step, end: Option<Instant>) -> Option<Instant> {
    #[cfg(test)]
    if end.is_some() && EXPIRED.get() == Some(step) {
        return Some(Instant::now());
    }
    let _ = step;
    end
}

/// A loop's poll of the wall: no clock read at all without a deadline, and one every
/// [`Step::every`] rows with one, the first row included.
pub(super) struct StepWall {
    deadline: Option<Instant>,
    every: u32,
    rows: u32,
}

impl StepWall {
    pub(super) fn new(step: Step, end: Option<Instant>) -> Self {
        Self::resolved(step, deadline(step, end))
    }

    /// A poll of a deadline [`deadline`] has already resolved, for a worker thread, which does
    /// not see the coordinating thread's injected one.
    pub(super) fn resolved(step: Step, deadline: Option<Instant>) -> Self {
        Self {
            deadline,
            every: step.every(),
            rows: 0,
        }
    }

    /// True if the deadline has passed, read now: once per round or piece of work.
    pub(super) fn passed_now(&self) -> bool {
        self.deadline
            .is_some_and(|deadline| Instant::now() >= deadline)
    }

    /// True once the deadline has passed, read at every `every`-th call.
    #[inline]
    pub(super) fn passed(&mut self) -> bool {
        let Some(deadline) = self.deadline else {
            return false;
        };
        let due = self.rows == 0;
        self.rows += 1;
        if self.rows == self.every {
            self.rows = 0;
        }
        due && Instant::now() >= deadline
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn test_no_deadline_never_passes() {
        let mut wall = StepWall::new(Step::Elimination, None);
        assert!((0..100).all(|_| !wall.passed()));
    }

    #[test]
    fn test_a_passed_deadline_is_seen_on_the_first_row_and_every_period() {
        let past = Instant::now();
        let mut wall = StepWall::new(Step::Elimination, Some(past));
        let seen: Vec<bool> = (0..17).map(|_| wall.passed()).collect();
        let period = Step::Elimination.every() as usize;
        for (k, &s) in seen.iter().enumerate() {
            assert_eq!(s, k % period == 0, "row {k}");
        }
    }

    #[test]
    fn test_a_future_deadline_does_not_pass() {
        let later = Instant::now() + Duration::from_secs(3600);
        let mut wall = StepWall::new(Step::Symbolic, Some(later));
        assert!((0..1000).all(|_| !wall.passed()));
    }

    #[test]
    fn test_an_injected_expiry_touches_only_its_step_and_only_when_armed() {
        let later = Instant::now() + Duration::from_secs(3600);
        let _expired = expire(Step::Elimination);
        assert!(StepWall::new(Step::Elimination, Some(later)).passed());
        assert!(!StepWall::new(Step::Symbolic, Some(later)).passed());
        assert!(!StepWall::new(Step::Elimination, None).passed());
    }

    /// A wall that passes inside the second batch's symbolic closure, pre-reduction or serial
    /// pass stops the run there: the typed wall error, the second batch started, and none of its
    /// rows reduced or inserted. The wall is injected (the budget itself is an hour), so the stop
    /// lands inside the step on every machine.
    #[test]
    fn test_a_wall_passing_inside_a_step_stops_the_step() {
        use crate::{
            fields::Zp32003,
            grobner::{
                benchmark_systems::katsura,
                f4::F4Error,
                sigf4::{sig_f4_reported, SigF4Error, SigF4Options},
            },
            MonomialOrder,
        };
        let system = katsura::<6, Zp32003>();
        let order = MonomialOrder::GradedReverseLexicographic;
        let at = |workers: usize, wall: Duration| SigF4Options {
            workers,
            parallel_cascade: false,
            max_wall_time: Some(wall),
            ..SigF4Options::default()
        };
        for (step, workers) in [
            (Step::Symbolic, 1),
            (Step::Symbolic, 2),
            (Step::Prereduce, 2),
            (Step::Elimination, 1),
            (Step::Elimination, 2),
        ] {
            // A spent wall stops at the second batch's boundary: the first batch's work alone.
            let (result, first) = sig_f4_reported(&system, order, &at(workers, Duration::ZERO));
            assert!(
                result.is_err() && first.batches == 1,
                "{step:?} w={workers}"
            );
            let _expired = expire(step);
            let (result, s) =
                sig_f4_reported(&system, order, &at(workers, Duration::from_secs(3600)));
            assert!(
                matches!(
                    result,
                    Err(SigF4Error::Budget(F4Error::TimeBudgetExceeded { .. }))
                ),
                "{step:?} w={workers}: {result:?}"
            );
            assert_eq!(
                s.batches, 2,
                "{step:?} w={workers}: stopped inside the second batch"
            );
            assert_eq!(
                (s.elements_added, s.coefficient_products),
                (first.elements_added, first.coefficient_products),
                "{step:?} w={workers}: no row of the stopped batch was reduced"
            );
        }
    }
}
