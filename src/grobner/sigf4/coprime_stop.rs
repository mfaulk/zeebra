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

use super::{divides, gcd_is_one, mask, Engine};
use crate::{poly::MonomialOrder, FiniteField, Monomial};

pub(super) struct CoprimeStop {
    enabled: bool,
    /// The engine's new-lead count at the last check.
    checked: usize,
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
/// the rule, and so the product count, of #946's census (`early_stop.rs`).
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
        fields::Zp32003,
        grobner::{
            f4::F4Options,
            sigf4::{dispatch::signature_options, SigF4Options},
        },
    };
    // The engine runs read the planted generator, which `external-runners` compiles.
    #[cfg(feature = "external-runners")]
    use crate::{
        fields::Zp31,
        grobner::{
            benchmark_systems::{eco, katsura},
            sigf4::{sig_f4_reported, SigF4Statistics},
        },
        KnownOrder, MultivariatePolynomial,
    };

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    /// The engine with the switch on, against the same engine with it off.
    #[cfg(feature = "external-runners")]
    fn both<const N: usize, F: KnownOrder>(
        system: &[MultivariatePolynomial<N, F>],
    ) -> (SigF4Statistics, SigF4Statistics) {
        let run = |coprime_stop| {
            let options =
                SigF4Options::default().configured(|o| o.tuning.coprime_stop = coprime_stop);
            let (basis, stats) = sig_f4_reported(system, GREVLEX, &options);
            (basis.expect("the engine finishes"), stats)
        };
        let (off, off_stats) = run(false);
        let (on, on_stats) = run(true);
        assert_eq!(on, off, "the reduced basis moved");
        assert!(!off_stats.coprime_stop && off_stats.coprime_stop_checks == 0);
        (off_stats, on_stats)
    }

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

    /// Katsura, Eco and square dense MQ have no coprime tail (#946): the switch changes nothing.
    #[cfg(feature = "external-runners")]
    #[test]
    fn coprime_stop_never_fires_on_the_controls() {
        for (off, on) in [
            both(&katsura::<6, Zp32003>()),
            both(&katsura::<7, Zp32003>()),
            both(&eco::<7, Zp32003>()),
            both(&dense_mq::<7, Zp32003>(7, 1)),
        ] {
            assert!(!on.coprime_stop);
            assert_eq!(on.coefficient_products, off.coefficient_products);
            assert_eq!(on.batches, off.batches);
        }
    }

    /// `external::corpus::dense_mq_shaped`, the generator of #946's and #1030's rows: `m` dense
    /// quadrics in `N` variables, the constant planted at a seeded point.
    #[cfg(feature = "external-runners")]
    fn dense_mq<const N: usize, F: KnownOrder>(
        m: usize,
        seed: u64,
    ) -> Vec<MultivariatePolynomial<N, F>> {
        let p = F::characteristic_u128().expect("a prime field") as u64;
        let instance =
            crate::grobner::external::corpus::dense_mq_shaped(N, m, 1000, seed, p, GREVLEX, true);
        let names: [&str; N] = std::array::from_fn(|i| instance.variables[i].as_str());
        instance
            .system
            .iter()
            .map(|g| MultivariatePolynomial::parse(g, names).expect("a generator parses"))
            .collect()
    }

    /// On planted overdetermined dense MQ the leads collapse to the `N` variables a degree before
    /// the run ends. The stop fires there, the check reduces only the inputs, and the elimination
    /// after it is gone. #946's census at `27dcac03` counted the check's products, 10,608 at
    /// 12×24 and 14,196 at 13×26, and 57.0% and 72.8% of the products after it.
    #[cfg(feature = "external-runners")]
    #[test]
    fn coprime_stop_fires_on_planted_dense_mq() {
        let (off, on) = both(&dense_mq::<12, Zp32003>(24, 1));
        assert!(on.coprime_stop);
        assert_eq!(
            (on.coprime_stop_checks, on.coprime_stop_products),
            (1, 10_608)
        );
        assert_eq!(on.batches + 1, off.batches);
        assert!(on.coefficient_products * 100 < off.coefficient_products * 45);
    }

    #[cfg(feature = "external-runners")]
    #[test]
    fn coprime_stop_fires_on_planted_dense_mq_13x26() {
        let (off, on) = both(&dense_mq::<13, Zp32003>(26, 1));
        assert!(on.coprime_stop);
        assert_eq!(
            (on.coprime_stop_checks, on.coprime_stop_products),
            (1, 14_196)
        );
        assert!(on.coefficient_products * 100 < off.coefficient_products * 30);
    }

    /// The same family over GF(31), #946's 12×24 row at its small field (56.9% after).
    #[cfg(feature = "external-runners")]
    #[test]
    fn coprime_stop_fires_on_planted_dense_mq_over_gf31() {
        let (off, on) = both(&dense_mq::<12, Zp31>(24, 1));
        assert!(on.coprime_stop);
        assert!(on.coefficient_products * 100 < off.coefficient_products * 45);
    }
}
