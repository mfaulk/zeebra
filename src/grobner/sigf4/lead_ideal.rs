//! #1140: end a graded-lex run once its leads look complete, by handing the current elements to
//! conventional F4 rather than running the signature basis to completion.
//!
//! Soundness. Every element is a polynomial combination of the inputs (each row is a monomial
//! multiple of an input or an element), so for any subset `R` of them `<R ∪ F> = I`. Conventional
//! F4 returns the reduced Gröbner basis of the ideal its input generates, which is unique, so
//! `f4(R ∪ F)` is exactly what the full run, or `f4(F)`, returns. No signature invariant is
//! needed, and the result is correct whether or not the leads were complete. When they were, every
//! S-polynomial of `R` reduces to zero and F4 returns the interreduced `R`; the statistics record
//! whether its leads matched.
//!
//! When to hand off. The trigger decides cost only. An incomplete lead set leaves F4 real work, so
//! the handoff waits until a whole signature degree has added no new minimal lead; on eco-9 a
//! trigger of one quiet batch would have fired at every degree from 7. It also waits while fewer
//! entries are pending than there are minimal leads, where finishing the signature run is cheaper
//! than an F4 pass over the leads' pairs (eco-9: 13 pending against 119 leads).

use std::time::{Duration, Instant};

use super::{Engine, SigF4Error, SigF4Options};
use crate::{
    grobner::f4::{f4_cancellable_reported, F4Options},
    poly::MonomialOrder,
    FiniteField, Monomial, MultivariatePolynomial,
};

pub(super) struct LeadIdealStop {
    enabled: bool,
    /// The signature degree being run, and the new-lead count before its first batch.
    pub(super) degree: u64,
    pub(super) degree_start: usize,
}

impl LeadIdealStop {
    pub(super) fn new(order: MonomialOrder, enabled: bool) -> Self {
        Self {
            enabled: enabled && order == MonomialOrder::GradedLexicographic,
            degree: 0,
            degree_start: 0,
        }
    }

    /// Before a batch of signature degree `degree`, with `leads` new minimal leads so far.
    pub(super) fn observe(&mut self, degree: u64, leads: usize) {
        if degree != self.degree {
            self.degree = degree;
            self.degree_start = leads;
        }
    }

    /// After a batch: its degree is finished (`next` is the queue's next degree) without a new
    /// minimal lead, and at least as many entries are pending as there are minimal leads.
    pub(super) fn due(&self, leads: usize, next: Option<u64>, pending: usize) -> bool {
        self.enabled
            && next.is_some_and(|d| d > self.degree)
            && leads == self.degree_start
            && pending >= leads
    }
}

/// The handoff's F4 options: the engine's workers (#1243) and the remaining wall budget.
fn handoff_options(options: &SigF4Options, wall: Option<(Instant, Duration)>) -> F4Options {
    let remaining = wall.map(|(start, budget)| budget.saturating_sub(start.elapsed()));
    crate::grobner::sigf4::conventional_options(options, remaining)
}

impl<const N: usize, F: FiniteField> Engine<'_, N, F> {
    /// The reduced basis of the input ideal, by conventional F4 over the elements at minimal
    /// leads and the inputs.
    pub(super) fn hand_off(
        &mut self,
        generators: &[MultivariatePolynomial<N, F>],
        wall: Option<(Instant, Duration)>,
        cancel: Option<&dyn Fn() -> bool>,
    ) -> Result<Vec<MultivariatePolynomial<N, F>>, SigF4Error> {
        let clock = Instant::now();
        let mut seed = self.minimal_elements();
        let mut leads: Vec<Monomial<N>> = seed
            .iter()
            .map(|p| p.leading_monomial(self.order))
            .collect();
        seed.extend(generators.iter().cloned());
        let options = handoff_options(self.options, wall);
        let (result, _) = f4_cancellable_reported(&seed, self.order, &options, cancel);
        self.stats.lead_ideal_stop = true;
        self.stats.lead_ideal_handoff = clock.elapsed();
        let reduced = result.map_err(SigF4Error::Budget)?;
        let mut kept: Vec<Monomial<N>> = reduced
            .iter()
            .map(|p| p.leading_monomial(self.order))
            .collect();
        kept.sort();
        leads.sort();
        self.stats.lead_ideal_complete = kept == leads;
        Ok(reduced)
    }

    /// One element per minimal lead, the first inserted on a tie.
    pub(super) fn minimal_elements(&self) -> Vec<MultivariatePolynomial<N, F>> {
        self.minimal_ids()
            .into_iter()
            .map(|id| MultivariatePolynomial::new(&self.basis[id].terms.pairs(&self.table)))
            .collect()
    }

    /// How many minimal leads the elements have.
    #[cfg(feature = "research-sigf4")]
    pub(super) fn minimal_lead_count(&self) -> usize {
        self.minimal_ids().len()
    }

    fn minimal_ids(&self) -> Vec<usize> {
        let leads: Vec<Monomial<N>> = self.basis.iter().map(|element| element.lead).collect();
        super::columns::minimal(&leads, self.order)
            .into_iter()
            .map(|id| id as usize)
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::grobner::{
        f4::{ParallelForward, ParallelSymbolic},
        sigf4::SigF4Options,
    };

    /// #1243: the handoff's F4 runs on the engine's workers, so a one-worker graded-lex run is
    /// not silently parallel, and it keeps the remaining wall budget.
    #[test]
    fn handoff_runs_on_the_engine_workers() {
        let one = handoff_options(&SigF4Options::default(), None);
        assert_eq!(one.parallel.forward, ParallelForward::Serial);
        assert_eq!(one.parallel.symbolic, ParallelSymbolic::Serial);
        let four = handoff_options(
            &SigF4Options {
                workers: 4,
                ..SigF4Options::default()
            },
            Some((Instant::now(), Duration::from_secs(60))),
        );
        assert_eq!(four.parallel.forward.max_workers(), 4);
        assert_eq!(four.parallel.symbolic.workers(), 4);
        assert!(four
            .limits
            .max_wall_time
            .is_some_and(|w| w <= Duration::from_secs(60)));
    }

    /// #2308: the leg is conventional F4 by name, so the dispatcher cannot send its seed back to
    /// the signature engine. Everything else is the shipping default.
    #[test]
    fn handoff_is_conventional_f4() {
        use crate::grobner::{F4Options, GradedEngine};

        for workers in [1, 4] {
            let leg = handoff_options(
                &SigF4Options {
                    workers,
                    ..SigF4Options::default()
                },
                None,
            );
            assert_eq!(leg.reduction.graded_engine, GradedEngine::Conventional);
            assert_eq!(leg.reduction, F4Options::conventional().reduction);
            assert_eq!(leg.pairs, F4Options::default().pairs);
            assert_eq!(leg.lanes, F4Options::default().lanes);
        }
    }
}
