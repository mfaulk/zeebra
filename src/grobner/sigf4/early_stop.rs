//! #946's census: at each finished signature degree, could the run have stopped because the
//! elements already form a Gröbner basis, and what would detecting that have cost? Read offline
//! from a finished run's elements (`docs/research/sigf4-early-stop-census.md`); no engine decision
//! reads it.
//!
//! Two sound criteria. The *chain bound* needs no reduction: with every signature of degree `d` or
//! less finished, each S-polynomial of signature degree at most `d` has a representation below its
//! lcm, and Buchberger's chain criterion may deduce the rest. The *side check* reduces the
//! S-polynomials the criteria leave, without regard to signatures.

use std::{
    cmp::Ordering,
    collections::{BinaryHeap, HashMap, HashSet},
};

use super::signature::{divides, mask};
use crate::{poly::MonomialOrder, FiniteField, Monomial, MultivariatePolynomial};

/// No signature certifies a pair: the plain Buchberger reading.
const UNCERTIFIED: u64 = u64::MAX / 4;

/// What is left of one generating set's pairs after the product, chain and signature criteria.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Obligations {
    /// `C(elements, 2)`, and their distinct lcms.
    pub pairs: u64,
    pub lcms: u64,
    /// The pairs neither coprime nor certified by a finished signature, and their distinct lcms:
    /// the only ones a check at this degree has to look at.
    pub uncertified: u64,
    pub uncertified_lcms: u64,
    /// The uncertified lcms a check examines before it meets an open one and gives up, or all of
    /// them, highest signature degree first. Each examination scans every element's lead mask.
    pub examined_lcms: u64,
    /// The least signature degree at which these elements would be proved a Gröbner basis: no
    /// S-polynomial is left under any choice of chains, and every input is finished. 0 over the
    /// plain reading, where it has no meaning.
    pub chain_bound: u64,
    /// The highest degree of an lcm the product and chain criteria alone leave: F5B's `d_B`, which
    /// bounds an engine that batches by lcm degree. Not sound against signature degrees.
    pub lcm_bound: u64,
    /// The S-polynomials left, one pair each: every other pair follows from them.
    pub open: Vec<(u32, u32)>,
}

/// S-polynomials reduced to zero, or not, by the essential elements alone.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SideCheck {
    pub s_polynomials: usize,
    pub inputs: usize,
    /// Those whose remainder was not zero, so the elements are not a Gröbner basis.
    pub nonzero: usize,
    /// Reducer terms past the lead, the engine's `coefficient_products` unit.
    pub products: u64,
    pub steps: u64,
    /// The check passed its product limit and stopped: the counts are lower bounds.
    pub capped: bool,
}

/// The run at one finished degree, before the next batch.
#[derive(Clone, Debug, Default)]
pub struct FinishedDegree {
    /// Every signature of at most this degree is finished.
    pub degree: u64,
    /// Batches run so far.
    pub batches: usize,
    pub elements: usize,
    pub essential: usize,
    /// The minimal leads are the final basis's.
    pub leads_complete: bool,
    pub obligations: Obligations,
    /// The open obligations reduced, at degrees whose leads are complete.
    pub side: Option<SideCheck>,
}

#[derive(Clone, Debug, Default)]
pub struct EarlyStop {
    pub degrees: Vec<FinishedDegree>,
    /// Roune–Stillman B.4's check at the first moment it can succeed: the essential elements alone,
    /// by the product and chain criteria, and the inputs.
    pub plain: Obligations,
    pub plain_check: SideCheck,
}

/// One basis element as the census reads it.
pub(super) struct Item<'a, const N: usize, F: FiniteField> {
    pub(super) lead: Monomial<N>,
    pub(super) signature_degree: u64,
    pub(super) born: usize,
    pub(super) polynomial: &'a MultivariatePolynomial<N, F>,
}

/// The pairs of `ids` the criteria leave once every signature of at most `degree` is finished.
///
/// An S-polynomial at lcm `L` is settled when its two leads are joined, among the elements whose
/// lead divides `L`, by pairs that are (a) of an lcm strictly dividing `L`, settled at that lcm;
/// (b) coprime; or (c) of signature degree at most `degree`. Under (a), two leads are adjacent
/// exactly when some variable of `L` has a lower exponent in both, so one bit set per lead finds
/// the components; any pair across two components has lcm `L`.
fn obligations<const N: usize>(
    leads: &[Monomial<N>],
    excess: &[u64],
    ids: &[u32],
    degree: u64,
) -> Obligations {
    assert!(N <= 64, "one bit per variable");
    let mut out = Obligations::default();
    let masks: Vec<u64> = ids.iter().map(|&i| mask(&leads[i as usize])).collect();
    let mut lcms: HashSet<Monomial<N>> = HashSet::new();
    let mut uncertified: HashMap<Monomial<N>, u64> = HashMap::new();
    for (k, &i) in ids.iter().enumerate() {
        for &j in &ids[..k] {
            out.pairs += 1;
            let (a, b) = (&leads[i as usize], &leads[j as usize]);
            let l = Monomial::lcm(a, b);
            lcms.insert(l);
            let excess = excess[i as usize].max(excess[j as usize]);
            if l.degree() + excess > degree && l.degree() < a.degree() + b.degree() {
                out.uncertified += 1;
                let top = uncertified.entry(l).or_default();
                *top = (*top).max(l.degree() + excess);
            }
        }
    }
    out.lcms = lcms.len() as u64;
    out.uncertified_lcms = uncertified.len() as u64;
    out.examined_lcms = out.uncertified_lcms;
    let mut lcms: Vec<(u64, Monomial<N>)> = lcms
        .into_iter()
        .map(|l| (uncertified.get(&l).copied().unwrap_or(0), l))
        .collect();
    lcms.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.exponents().cmp(b.1.exponents())));
    // A component: the variables below `L` in some member, its member of least excess.
    let mut components: Vec<(u64, u64, u32)> = Vec::new();
    // Per unitary divisor of `L` (each exponent 0 or `L`'s): its missing variables, its component
    // at the end.
    let mut unitary: Vec<(u64, u32)> = Vec::new();
    for (at_lcm, (_, l)) in lcms.iter().enumerate() {
        components.clear();
        unitary.clear();
        let lm = mask(l);
        let support = bits(l, |_, e| e > 0);
        for (&i, &m) in ids.iter().zip(&masks) {
            let lead = &leads[i as usize];
            if m & !lm != 0 || !divides(lead, l) {
                continue;
            }
            let below = bits(l, |v, e| lead.exponents()[v] < e);
            let zero = bits(l, |v, e| e > 0 && lead.exponents()[v] == 0);
            if below == zero {
                unitary.push((below, i));
            }
            let mut merged = (below, excess[i as usize], i);
            components.retain(|c| {
                let joined = c.0 & below != 0;
                if joined {
                    merged.0 |= c.0;
                    if (c.1, c.2) < (merged.1, merged.2) {
                        (merged.1, merged.2) = (c.1, c.2);
                    }
                }
                !joined
            });
            components.push(merged);
        }
        if components.len() < 2 {
            continue;
        }
        // Coprime pairs join components: complementary unitary divisors. A lead equal to `L`, the
        // only one with nothing below, is coprime to a constant alone.
        for k in 0..unitary.len() {
            let (zero, _) = unitary[k];
            let other = support & !zero;
            if zero == 0 || other == 0 || !unitary[..k].iter().any(|u| u.0 == other) {
                continue;
            }
            let at = |b: u64, cs: &[(u64, u64, u32)]| cs.iter().position(|c| c.0 & b != 0);
            let (Some(a), Some(b)) = (at(zero, &components), at(other, &components)) else {
                continue;
            };
            if a != b {
                let gone = components.swap_remove(a.max(b));
                let kept = &mut components[a.min(b)];
                kept.0 |= gone.0;
                (kept.1, kept.2) = (kept.1, kept.2).min((gone.1, gone.2));
            }
        }
        if components.len() < 2 {
            continue;
        }
        components.sort_unstable_by_key(|c| (c.1, c.2));
        let at = l.degree();
        out.lcm_bound = out.lcm_bound.max(at);
        let last = components.last().expect("two components").1;
        if last < UNCERTIFIED {
            out.chain_bound = out.chain_bound.max(at + last);
        }
        // The pairs among components whose least excess fits under `degree` are certified.
        let hub = components[0];
        for c in &components[1..] {
            if at + c.1.max(hub.1) > degree {
                if out.open.is_empty() {
                    out.examined_lcms = at_lcm as u64 + 1;
                }
                out.open.push((hub.2, c.2));
            }
        }
    }
    out
}

fn bits<const N: usize>(l: &Monomial<N>, f: impl Fn(usize, u32) -> bool) -> u64 {
    l.exponents()
        .iter()
        .enumerate()
        .fold(0, |b, (v, &e)| b | (u64::from(f(v, e)) << v))
}

pub(super) struct Key<const N: usize>(pub(super) Monomial<N>, pub(super) MonomialOrder);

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

/// Top-reduction by a fixed set, the divisor with the fewest terms each time: a generous price for
/// the check. Elements are monic.
struct Reducer<const N: usize, F: FiniteField> {
    order: MonomialOrder,
    rows: Vec<ReducerRow<N, F>>,
    limit: u64,
    check: SideCheck,
}

/// A reducer: its lead's mask, its lead and its tail.
type ReducerRow<const N: usize, F> = (u64, Monomial<N>, Vec<(Monomial<N>, F)>);
type Accumulator<const N: usize, F> = (HashMap<Monomial<N>, F>, BinaryHeap<Key<N>>);

impl<const N: usize, F: FiniteField> Reducer<N, F> {
    fn new<'a>(
        order: MonomialOrder,
        limit: u64,
        elements: impl Iterator<Item = &'a MultivariatePolynomial<N, F>>,
    ) -> Self
    where
        F: 'a,
    {
        let mut rows: Vec<_> = elements
            .map(|p| {
                let lead = p.leading_monomial(order);
                (mask(&lead), lead, tail(p, &lead))
            })
            .collect();
        rows.sort_by(|a, b| a.2.len().cmp(&b.2.len()).then(order.cmp(&a.1, &b.1)));
        Self {
            order,
            rows,
            limit,
            check: SideCheck::default(),
        }
    }

    fn add(
        &self,
        acc: &mut Accumulator<N, F>,
        terms: &[(Monomial<N>, F)],
        mult: &Monomial<N>,
        scale: &F,
    ) {
        for (m, c) in terms {
            let m = *m * *mult;
            let value = *c * *scale;
            match acc.0.entry(m) {
                std::collections::hash_map::Entry::Occupied(mut e) => *e.get_mut() += value,
                std::collections::hash_map::Entry::Vacant(e) => {
                    e.insert(value);
                    acc.1.push(Key(m, self.order));
                }
            }
        }
    }

    /// Whether `acc` reduces to zero.
    fn zero(&mut self, mut acc: Accumulator<N, F>) -> bool {
        while let Some(Key(m, _)) = acc.1.pop() {
            let Some(c) = acc.0.remove(&m).filter(|c| !c.is_zero()) else {
                continue;
            };
            let mm = mask(&m);
            let Some(row) = self
                .rows
                .iter()
                .find(|(rm, lead, _)| rm & !mm == 0 && divides(lead, &m))
            else {
                return false;
            };
            let mult = m.checked_div(&row.1).expect("the lead divides");
            let minus = F::zero() - c;
            self.add(&mut acc, &row.2, &mult, &minus);
            self.check.products += row.2.len() as u64;
            self.check.steps += 1;
            if self.check.products > self.limit {
                self.check.capped = true;
                return true;
            }
        }
        true
    }

    fn s_polynomial(&mut self, f: &MultivariatePolynomial<N, F>, g: &MultivariatePolynomial<N, F>) {
        if self.check.capped {
            return;
        }
        let (lf, lg) = (
            f.leading_monomial(self.order),
            g.leading_monomial(self.order),
        );
        let l = Monomial::lcm(&lf, &lg);
        let mut acc = (HashMap::new(), BinaryHeap::new());
        let (u, v) = (
            l.checked_div(&lf).expect("lcm"),
            l.checked_div(&lg).expect("lcm"),
        );
        self.add(&mut acc, &tail(f, &lf), &u, &F::one());
        self.add(&mut acc, &tail(g, &lg), &v, &(F::zero() - F::one()));
        self.check.s_polynomials += 1;
        let zero = self.zero(acc);
        self.check.nonzero += usize::from(!zero);
    }

    fn input(&mut self, f: &MultivariatePolynomial<N, F>) {
        if self.check.capped {
            return;
        }
        let mut acc = (HashMap::new(), BinaryHeap::new());
        let terms: Vec<_> = f.terms().iter().map(|(m, c)| (*m, *c)).collect();
        self.add(&mut acc, &terms, &Monomial::one(), &F::one());
        self.check.inputs += 1;
        let zero = self.zero(acc);
        self.check.nonzero += usize::from(!zero);
    }
}

pub(super) fn tail<const N: usize, F: FiniteField>(
    p: &MultivariatePolynomial<N, F>,
    lead: &Monomial<N>,
) -> Vec<(Monomial<N>, F)> {
    p.terms()
        .iter()
        .filter(|(m, _)| *m != lead)
        .map(|(m, c)| (*m, *c))
        .collect()
}

/// Whether each of the first `count` items is essential among them: no other lead divides its
/// lead, the earlier winning between equal ones.
pub(super) fn essential<const N: usize>(leads: &[Monomial<N>]) -> Vec<u32> {
    let masks: Vec<u64> = leads.iter().map(mask).collect();
    (0..leads.len())
        .filter(|&i| {
            !(0..leads.len()).any(|k| {
                k != i
                    && masks[k] & !masks[i] == 0
                    && divides(&leads[k], &leads[i])
                    && (leads[k] != leads[i] || k < i)
            })
        })
        .map(|i| i as u32)
        .collect()
}

/// The census of a finished run: its elements in insertion order, its inputs and the signature
/// degree of each batch. `limit` caps each side check's products.
pub(super) fn census<const N: usize, F: FiniteField>(
    items: &[Item<'_, N, F>],
    inputs: &[MultivariatePolynomial<N, F>],
    batch_degrees: &[u64],
    order: MonomialOrder,
    limit: u64,
) -> EarlyStop {
    let mut out = EarlyStop::default();
    let leads: Vec<Monomial<N>> = items.iter().map(|e| e.lead).collect();
    // Schreyer: a signature's shifted degree is at least its element's lead degree.
    let excess: Vec<u64> = items
        .iter()
        .map(|e| {
            e.signature_degree
                .checked_sub(e.lead.degree())
                .expect("a run under Schreyer signatures")
        })
        .collect();
    // An input's signature is its own lead, and its batch must be finished before its element (or
    // the reduction of the input) is accounted for.
    let last_input = inputs
        .iter()
        .map(|f| f.leading_monomial(order).degree())
        .max()
        .unwrap_or(0);
    let last = essential(&leads);
    let mut check = Reducer::new(
        order,
        limit,
        last.iter().map(|&i| items[i as usize].polynomial),
    );
    for f in inputs {
        check.input(f);
    }
    out.plain = obligations(&leads, &vec![UNCERTIFIED; leads.len()], &last, 0);
    for &(i, j) in &out.plain.open {
        check.s_polynomial(items[i as usize].polynomial, items[j as usize].polynomial);
    }
    out.plain_check = check.check;
    for (b, &degree) in batch_degrees.iter().enumerate() {
        // Batches with no target are not listed: every degree below the next batch's is finished.
        let finished = match batch_degrees.get(b + 1) {
            Some(&next) if next == degree => continue,
            Some(&next) => next - 1,
            None => degree,
        };
        let elements = items.iter().take_while(|e| e.born <= b).count();
        let now = essential(&leads[..elements]);
        let ids: Vec<u32> = (0..elements as u32).collect();
        let mut open = obligations(&leads, &excess, &ids, finished);
        open.chain_bound = open.chain_bound.max(last_input);
        let complete = now == last;
        let side = complete.then(|| {
            let mut check = Reducer::new(
                order,
                limit,
                now.iter().map(|&i| items[i as usize].polynomial),
            );
            for &(i, j) in &open.open {
                check.s_polynomial(items[i as usize].polynomial, items[j as usize].polynomial);
            }
            check.check
        });
        out.degrees.push(FinishedDegree {
            degree: finished,
            batches: b + 1,
            elements,
            essential: now.len(),
            leads_complete: complete,
            obligations: open,
            side,
        });
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::Zp32003,
        grobner::{
            benchmark_systems::{cyclic, eco, katsura, noon},
            sigf4::{sig_f4_reported, SigF4Options},
        },
    };

    const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    fn m(e: [u32; 3]) -> Monomial<3> {
        Monomial::new(&e)
    }

    /// The minimal syzygies of three known monomial ideals, coprime pairs excluded.
    #[test]
    fn plain_obligations_of_small_monomial_ideals() {
        let open = |leads: &[Monomial<3>]| {
            let ids: Vec<u32> = (0..leads.len() as u32).collect();
            obligations(leads, &vec![UNCERTIFIED; leads.len()], &ids, 0).open
        };
        assert_eq!(open(&[m([1, 1, 0]), m([0, 1, 1]), m([1, 0, 1])]).len(), 2);
        assert_eq!(open(&[m([2, 0, 0]), m([0, 2, 0]), m([0, 0, 2])]).len(), 0);
        // x^2, xy, y^2: the coprime pair follows from the other two, which are both needed.
        let chain = open(&[m([2, 0, 0]), m([1, 1, 0]), m([0, 2, 0])]);
        assert_eq!(chain, vec![(1, 2), (0, 1)]);
    }

    /// A pair is certified once its signature degree is finished, and a dominated element needs
    /// one pair at its own lead.
    #[test]
    fn signatures_settle_pairs_by_degree() {
        let leads = [m([2, 0, 0]), m([1, 1, 0]), m([1, 1, 1])];
        let excess = [0, 1, 0];
        let at = |d| obligations(&leads, &excess, &[0, 1, 2], d);
        // x^2y: degree 3 + 1. xyz: degree 3 + 1. x^2yz is connected through xyz's proper divisors.
        assert_eq!(at(3).open.len(), 2);
        assert_eq!(at(4).open.len(), 0);
        assert_eq!((at(3).chain_bound, at(3).lcm_bound), (4, 3));
    }

    /// On real runs: no chain-bound stop precedes the last essential element, the side check passes
    /// wherever the leads are complete, and the plain check agrees.
    fn check<const N: usize>(system: &[MultivariatePolynomial<N, Zp32003>]) {
        let options = SigF4Options {
            research: crate::grobner::sigf4::SignatureResearch {
                early_stop: Some(u64::MAX),
                ..(SigF4Options::default()).research
            },
            ..SigF4Options::default()
        };
        let (result, stats) = sig_f4_reported(system, ORDER, &options);
        let reduced = result.expect("finishes").len();
        let census = stats.usage.early_stop.as_ref().expect("asked for");
        assert_eq!(census.plain_check.nonzero, 0);
        assert_eq!(census.plain_check.inputs, system.len());
        let last = census.degrees.last().expect("one degree");
        assert!(last.leads_complete);
        assert_eq!(last.essential, reduced);
        assert_eq!(last.batches, stats.usage.batches.len());
        for d in &census.degrees {
            let o = &d.obligations;
            let stops = o.chain_bound <= d.degree;
            assert!(o.open.is_empty() || !stops);
            assert!(o.open.len() as u64 <= o.uncertified);
            assert!(o.uncertified_lcms <= o.uncertified && o.uncertified <= o.pairs);
            assert!(o.examined_lcms <= o.uncertified_lcms);
            assert!(o.lcm_bound <= o.chain_bound);
            assert!(!stops || d.leads_complete, "unsound stop: {d:?}");
            assert!(d.side.as_ref().is_none_or(|s| s.nonzero == 0));
        }
    }

    #[test]
    fn census_is_sound_on_small_systems() {
        check(&cyclic::<5, Zp32003>());
        check(&cyclic::<6, Zp32003>());
        check(&katsura::<6, Zp32003>());
        check(&eco::<7, Zp32003>());
        check(&noon::<5, Zp32003>());
    }

    /// An incomplete set is caught by the side check.
    #[test]
    fn side_check_rejects_an_incomplete_basis() {
        let system = noon::<4, Zp32003>();
        let leads: Vec<_> = system.iter().map(|p| p.leading_monomial(ORDER)).collect();
        let ids = essential(&leads);
        let mut check = Reducer::new(ORDER, u64::MAX, ids.iter().map(|&i| &system[i as usize]));
        for (i, j) in obligations(&leads, &[UNCERTIFIED; 4], &ids, 0).open {
            check.s_polynomial(&system[i as usize], &system[j as usize]);
        }
        assert!(check.check.nonzero > 0);
    }
}
