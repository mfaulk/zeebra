//! #2603: the wall read inside a conventional F4 batch. The batch loop checks `max_wall_time`
//! between batches, and one batch could outlast the wall several times over (173 s past a 20 s wall
//! on dense MQ-20 at 2^31 - 1, all of it in the serial forward kernel). Once the loop has armed the
//! wall, a batch's serial closure, serial forward kernels and candidate finishing read the flag
//! of the #1867 watchdog between rows, and the batch is abandoned whole once it is set.

use std::{
    sync::{atomic::AtomicBool, Arc},
    time::{Duration, Instant},
};

use super::{parallel, symbolic_intern};
use crate::linalg::Stop;

/// The loops that read the stop, for the tests' injected expiry.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Step {
    /// The serial symbolic closure.
    Symbolic,
    /// The serial forward kernels, the packed `GF(2)` route and Faugère–Lachartre's passes.
    Forward,
    /// Candidate finishing, serial or on workers.
    Finish,
}

#[cfg(test)]
thread_local! {
    /// A test's injected expiry: an armed batch's `step` reads a stop already requested.
    static EXPIRED: std::cell::Cell<Option<Step>> = const { std::cell::Cell::new(None) };
}

/// The flag an expired step reads.
#[cfg(test)]
static SPENT: AtomicBool = AtomicBool::new(true);

/// Makes `step` of every armed batch on this thread read a requested stop, until the guard drops.
/// The batch loop's own check reads the real clock, so under a long budget only `step` stops.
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

/// A batch's stop: the watchdog's flag once the batch loop has armed the wall, or none. Without a
/// wall nothing is read but the thread-local the parallel passes already read, and no clock.
pub(super) struct BatchStop {
    deadline: Option<(Instant, Duration)>,
    flag: Option<Arc<AtomicBool>>,
}

impl BatchStop {
    /// The stop for the batch about to run on this thread.
    pub(super) fn armed() -> Self {
        let deadline = symbolic_intern::armed_deadline();
        Self {
            deadline,
            flag: deadline.map(parallel::watched),
        }
    }

    /// No stop, for a batch built outside the batch loop.
    pub(super) const fn none() -> Self {
        Self {
            deadline: None,
            flag: None,
        }
    }

    /// The stop `step`'s loops read.
    pub(super) fn at(&self, step: Step) -> Stop<'_> {
        #[cfg(test)]
        if self.flag.is_some() && EXPIRED.get() == Some(step) {
            return Stop::on(&SPENT);
        }
        let _ = step;
        self.flag.as_deref().map_or(Stop::NEVER, Stop::on)
    }

    /// The batch loop's time stop for the batch of `pairs`, at its selection degree.
    #[cold]
    #[inline(never)]
    pub(super) fn error<const N: usize>(
        &self,
        pairs: &[crate::grobner::pairs::CriticalPair<N>],
    ) -> super::F4Error {
        let deadline = self.deadline.expect("only an armed batch stops");
        parallel::Late::at(deadline).error(pairs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::{Gf256, Zp2, Zp32003},
        grobner::{
            benchmark_systems::{cyclic, katsura},
            f4::{
                f4_reported, options::Gf2Elimination, BatchOrder, F4Error, F4Options, F4Statistics,
                ParallelForward, ParallelSymbolic,
            },
            field_equations::with_field_equations,
        },
        FiniteField, MonomialOrder, MultivariatePolynomial,
    };

    /// Stops `step` of the second batch, with the wall injected (the budget itself is an hour), so
    /// the stop lands inside the step on every machine: the typed wall error, and exactly the first
    /// batch's work, so no row of the stopped batch reached the basis or the counters. A spent wall
    /// stops at the second batch's boundary instead, which is what says there is a second batch,
    /// and its first batch's counters say the route ran.
    fn stops_inside<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        step: Step,
        configure: impl Fn(&mut F4Options),
        route: impl Fn(&F4Statistics) -> bool,
    ) -> Result<(), String> {
        let order = MonomialOrder::GradedReverseLexicographic;
        let at = |wall: Duration| {
            let mut options = F4Options::conventional();
            options.parallel.symbolic = ParallelSymbolic::Serial;
            options.parallel.forward = ParallelForward::Serial;
            configure(&mut options);
            options.limits.max_wall_time = Some(wall);
            options
        };
        let (result, first) = f4_reported(system, order, &at(Duration::ZERO));
        if !(result.is_err() && first.batches == 1) {
            return Err(format!("no second batch: {result:?}"));
        }
        if !route(&first) {
            return Err("the route did not run".into());
        }
        let _expired = expire(step);
        let (result, stopped) = f4_reported(system, order, &at(Duration::from_secs(3600)));
        if !matches!(result, Err(F4Error::TimeBudgetExceeded { .. })) {
            return Err(format!(
                "not stopped: {:?}",
                result.map(|basis| basis.len())
            ));
        }
        let work = |s: &F4Statistics| (s.batches, s.elements_added, s.row_operations);
        if work(&stopped) != work(&first) {
            return Err(format!(
                "{:?} after the stop, {:?} before",
                work(&stopped),
                work(&first)
            ));
        }
        Ok(())
    }

    #[test]
    fn test_a_stop_inside_a_batch_abandons_the_batch() {
        let k6 = katsura::<6, Zp32003>();
        let workers = |n| {
            move |o: &mut F4Options| o.parallel.forward = ParallelForward::Forced { workers: n }
        };
        let fl = |o: &mut F4Options| o.reduction.batch_order = BatchOrder::FaugereLachartre;
        let packed = |o: &mut F4Options| o.reduction.gf2_elimination = Gf2Elimination::FullWidth;
        let boolean = with_field_equations(&cyclic::<6, Zp2>()).expect("GF(2) has field equations");
        let any = |_: &F4Statistics| true;
        let finished_on_workers = |s: &F4Statistics| s.candidate_reduction.parallel_batches > 0;
        let on_workers = |s: &F4Statistics| s.parallel_forward.batches > 0;
        let cases = [
            (
                "serial closure",
                stops_inside(&k6, Step::Symbolic, |_| {}, any),
            ),
            ("word lane", stops_inside(&k6, Step::Forward, |_| {}, any)),
            (
                "serial finishing",
                stops_inside(&k6, Step::Finish, |_| {}, any),
            ),
            (
                "finishing on workers",
                stops_inside(&k6, Step::Finish, workers(2), finished_on_workers),
            ),
            (
                "Faugère–Lachartre",
                stops_inside(&k6, Step::Forward, fl, any),
            ),
            (
                "Faugère–Lachartre on workers",
                stops_inside(
                    &k6,
                    Step::Forward,
                    |o| {
                        fl(o);
                        workers(2)(o);
                    },
                    on_workers,
                ),
            ),
            (
                "field kernel",
                stops_inside(&katsura::<6, Gf256>(), Step::Forward, |_| {}, any),
            ),
            (
                "packed GF(2)",
                stops_inside(&boolean, Step::Forward, packed, |s| {
                    s.packed_gf2.batches > 0
                }),
            ),
        ];
        let failed: Vec<String> = cases
            .into_iter()
            .filter_map(|(case, outcome)| outcome.err().map(|why| format!("{case}: {why}")))
            .collect();
        assert!(failed.is_empty(), "{failed:#?}");
    }

    #[test]
    fn test_no_wall_reads_no_stop() {
        let stop = BatchStop::none();
        let _expired = expire(Step::Forward);
        assert!(!stop.at(Step::Forward).requested());
    }
}
