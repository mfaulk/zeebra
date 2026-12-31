//! #1538: end the run once the elements at minimal leads have pairwise coprime leads and reduce
//! every input to zero (`docs/research/sigf4-early-stop-census.md` §5).
//!
//! Soundness, with no signature argument. Leads that are pairwise coprime make the elements at them
//! a Gröbner basis of the ideal they generate (Buchberger's product criterion). Every element lies
//! in the input ideal, and an input that reduces to zero by them lies in theirs, so the two ideals
//! are equal and those elements are a Gröbner basis of it. The engine's whole basis contains them
//! and lies in the ideal, so it is a Gröbner basis too, and the interreduction that follows returns
//! the reduced basis, which is unique: the output is the full run's.
//!
//! When to check. Cost only. After a finished signature degree with work still queued, and only if
//! a lead no earlier lead divided has arrived since the last check: no other insertion changes the
//! elements at minimal leads. The leads are scanned in the order, smallest first, and the scan gives
//! up at the first minimal lead that shares a variable with another, so it keeps at most `N`. The
//! reduction stops at the first input with a remainder, and once it has spent as many products as
//! the run's elimination has so far.

use std::{
    cmp::Ordering,
    collections::{hash_map::Entry, BinaryHeap, HashMap},
};

use super::{divides, gcd_is_one, mask, queue_degree, Engine};
use crate::{grobner::divmask::rejects, poly::MonomialOrder, FiniteField, Monomial};

pub(super) struct CoprimeStop {
    enabled: bool,
    /// The engine's new-lead count at the last check.
    pub(super) checked: usize,
}

impl CoprimeStop {
    pub(super) fn new(enabled: bool) -> Self {
        Self {
            enabled,
            checked: 0,
        }
    }

    /// After a batch of signature degree `degree`, with `leads` new minimal leads so far and the
    /// queue's next degree `next`: that degree is finished, work is left, and a new lead came.
    pub(super) fn due(&mut self, degree: u64, next: Option<u64>, leads: usize) -> bool {
        let due = self.enabled && next.is_some_and(|d| d > degree) && leads > self.checked;
        if due {
            self.checked = leads;
        }
        due
    }
}

impl<const N: usize, F: FiniteField> Engine<'_, N, F> {
    /// #2647: after a batch's new elements (`first..` of the basis) are enrolled and before their
    /// pair update, whether the coprime stop fires. The check reads the basis alone, and the pair
    /// update does not change the basis, so its answer here is the loop's answer after the update
    /// — but the update is skipped when it fires, which is the whole point.
    ///
    /// The `due` gate's new-lead count would normally come from the update. `covered` is a
    /// function of the enrolled leads alone, so the scan below counts exactly what the update
    /// would: the gate, the check frequency and the stopped basis do not move.
    pub(super) fn coprime_stops_before_pairs(
        &mut self,
        coprime: &mut CoprimeStop,
        degree: u64,
        first: usize,
    ) -> bool {
        if !self.options.coprime_stop {
            return false;
        }
        let mut leads = self.new_leads;
        for id in first..self.basis.len() {
            let (lead, lead_mask) = (self.basis[id].lead, self.lead_masks[id]);
            let covered = (0..id).any(|g| {
                !rejects(self.lead_masks[g], lead_mask) && divides(&self.basis[g].lead, &lead)
            });
            leads += usize::from(!covered);
        }
        let next = self.queue.keys().next().copied().map(queue_degree);
        if coprime.due(degree, next, leads) && self.coprime_complete() {
            self.new_leads = leads;
            self.stats.coprime_stop = true;
            true
        } else {
            false
        }
    }

    /// Whether the elements at minimal leads have pairwise coprime leads and reduce every input to
    /// zero. Counts the check and its products into the statistics.
    pub(super) fn coprime_complete(&mut self) -> bool {
        let Some(ids) = self.coprime_minimal() else {
            return false;
        };
        self.stats.coprime_stop_checks += 1;
        let rows = ids
            .into_iter()
            .map(|id| {
                let element = &self.basis[id];
                let terms = element.terms.pairs(&self.table);
                (mask(&element.lead), element.lead, terms[1..].to_vec())
            })
            .collect();
        let mut reducer = Reducer::new(self.order, rows);
        let limit = self.stats.coefficient_products;
        let zero = self
            .inputs
            .iter()
            .all(|input| reducer.reduces_to_zero(input, limit));
        self.stats.coprime_stop_products += reducer.products;
        zero
    }

    /// The elements at minimal leads, the first inserted on a tie, if their leads are pairwise
    /// coprime.
    fn coprime_minimal(&self) -> Option<Vec<usize>> {
        let mut ids: Vec<usize> = (0..self.basis.len()).collect();
        let lead = |id: usize| &self.basis[id].lead;
        ids.sort_by(|&a, &b| self.order.cmp(lead(a), lead(b)).then(a.cmp(&b)));
        let mut kept: Vec<usize> = Vec::new();
        for id in ids {
            let (m, l) = (self.lead_masks[id], lead(id));
            // A graded order puts every divisor first, so each kept lead is minimal when read.
            if kept
                .iter()
                .any(|&k| self.lead_masks[k] & !m == 0 && divides(lead(k), l))
            {
                continue;
            }
            if kept.iter().any(|&k| !gcd_is_one(lead(k), l)) {
                return None;
            }
            kept.push(id);
        }
        Some(kept)
    }
}

/// A monomial under the run's order, for the reduction's heap.
struct Key<const N: usize>(Monomial<N>, MonomialOrder);

impl<const N: usize> Ord for Key<N> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.1.cmp(&self.0, &other.0)
    }
}
impl<const N: usize> PartialOrd for Key<N> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl<const N: usize> PartialEq for Key<N> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}
impl<const N: usize> Eq for Key<N> {}

/// A reducer: its lead's mask, its lead and its tail. Elements are monic.
type Row<const N: usize, F> = (u64, Monomial<N>, Vec<(Monomial<N>, F)>);

/// Top-reduction by at most `N` monic elements, the dividing one with the fewest terms each time:
/// the rule, and so the product count, of #946's census.
struct Reducer<const N: usize, F: FiniteField> {
    order: MonomialOrder,
    rows: Vec<Row<N, F>>,
    /// Reducer terms past the lead, the unit of `coefficient_products`.
    products: u64,
}

impl<const N: usize, F: FiniteField> Reducer<N, F> {
    fn new(order: MonomialOrder, mut rows: Vec<Row<N, F>>) -> Self {
        rows.sort_by(|a, b| a.2.len().cmp(&b.2.len()).then(order.cmp(&a.1, &b.1)));
        Self {
            order,
            rows,
            products: 0,
        }
    }

    /// Whether `terms` reduces to zero, giving up as not zero before `limit` products are spent.
    fn reduces_to_zero(&mut self, terms: &[(Monomial<N>, F)], limit: u64) -> bool {
        let order = self.order;
        let mut sum = (HashMap::new(), BinaryHeap::new());
        for &(m, c) in terms {
            add(&mut sum, m, c, order);
        }
        while let Some(Key(m, _)) = sum.1.pop() {
            let Some(c) = sum.0.remove(&m).filter(|c: &F| !c.is_zero()) else {
                continue;
            };
            let mm = mask(&m);
            let Some((_, lead, tail)) = self
                .rows
                .iter()
                .find(|(rm, lead, _)| rm & !mm == 0 && divides(lead, &m))
            else {
                return false;
            };
            if self.products + tail.len() as u64 > limit {
                return false;
            }
            let mult = m.checked_div(lead).expect("the lead divides");
            let minus = F::zero() - c;
            for &(t, d) in tail {
                add(&mut sum, t * mult, d * minus, order);
            }
            self.products += tail.len() as u64;
        }
        true
    }
}

/// A running sum: each monomial's coefficient, and the monomials in a heap by the order.
type Sum<const N: usize, F> = (HashMap<Monomial<N>, F>, BinaryHeap<Key<N>>);

fn add<const N: usize, F: FiniteField>(
    sum: &mut Sum<N, F>,
    m: Monomial<N>,
    c: F,
    order: MonomialOrder,
) {
    match sum.0.entry(m) {
        Entry::Occupied(mut e) => *e.get_mut() += c,
        Entry::Vacant(e) => {
            e.insert(c);
            sum.1.push(Key(m, order));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::{Zp13, Zp32003},
        grobner::{
            f4::F4Options,
            sigf4::{dispatch::signature_options, sig_f4_reported, SigF4Options},
        },
    };

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    #[test]
    fn coprime_stop_is_off_at_every_preset_and_reaches_the_dispatched_engine() {
        assert!(!SigF4Options::default().coprime_stop);
        assert!(!SigF4Options::checked().coprime_stop);
        assert!(!F4Options::default().signature.coprime_stop);
        assert!(!F4Options::baseline().signature.coprime_stop);
        let on = F4Options::default().configured(|o| o.signature.coprime_stop = true);
        assert!(signature_options::<Zp32003>(&on, 1).coprime_stop);
    }

    fn m(e: [u32; 2]) -> Monomial<2> {
        Monomial::new(&e)
    }

    /// By `x - 1` and `y - 2`: `xy - 2` reduces to zero, `xy - 3` does not, and a limit below the
    /// reduction's cost refuses it.
    #[test]
    fn reducer_substitutes_the_point() {
        let f = |c: u64| Zp32003::new(c);
        let rows = vec![
            (mask(&m([1, 0])), m([1, 0]), vec![(m([0, 0]), f(32002))]),
            (mask(&m([0, 1])), m([0, 1]), vec![(m([0, 0]), f(32001))]),
        ];
        let mut reducer = Reducer::new(GREVLEX, rows);
        let xy = |c: u64| [(m([1, 1]), f(1)), (m([0, 0]), f(32003 - c))];
        assert!(reducer.reduces_to_zero(&xy(2), u64::MAX));
        assert_eq!(reducer.products, 2);
        assert!(!reducer.reduces_to_zero(&xy(3), u64::MAX));
        assert!(!reducer.reduces_to_zero(&xy(2), reducer.products + 1));
    }

    /// #2647: the stop keeps the full run's basis whether it fires before the finished degree's
    /// pair update (higher-degree pairs already queued: `skip_pairs`) or after it (the stop
    /// degree consumed the whole queue, so the loop's check fires as before).
    fn stop_keeps_the_basis<const N: usize>(skip_pairs: bool) {
        use crate::grobner::sigf4::{tests::dense_quadratics, SignatureTuning};
        let system = dense_quadratics::<N, Zp13>(7);
        for workers in [1, 3] {
            let full = SigF4Options {
                workers,
                ..SigF4Options::checked()
            };
            let stopped = SigF4Options {
                tuning: SignatureTuning {
                    coprime_stop: true,
                    ..SigF4Options::checked().tuning
                },
                workers,
                ..SigF4Options::checked()
            };
            let (full_basis, full_stats) = sig_f4_reported(&system, GREVLEX, &full);
            let (stopped_basis, stopped_stats) = sig_f4_reported(&system, GREVLEX, &stopped);
            assert!(
                stopped_stats.coprime_stop,
                "{N} variables, {workers} workers: the stop fires"
            );
            assert_eq!(
                stopped_basis.expect("finishes"),
                full_basis.expect("finishes"),
                "{N} variables, {workers} workers: the basis is the full run's"
            );
            if skip_pairs {
                // The full run's later batches add no element (the basis is already a Gröbner
                // basis), so its extra pairs are exactly the finished degree's update the stopped
                // run never runs.
                assert!(
                    stopped_stats.pairs_created < full_stats.pairs_created,
                    "{N} variables, {workers} workers: the stopped run skips the finished \
                     degree's pair update ({} vs {})",
                    stopped_stats.pairs_created,
                    full_stats.pairs_created
                );
            }
        }
    }

    /// At eight variables the stop degree leaves higher-degree pairs queued, so the check runs
    /// before the pair update; at six the stop degree consumes the queue, so the loop's check
    /// fires after it. Both keep the full run's basis.
    #[test]
    fn coprime_stop_keeps_the_basis_before_or_after_the_final_update() {
        stop_keeps_the_basis::<6>(false);
        stop_keeps_the_basis::<8>(true);
    }
}
