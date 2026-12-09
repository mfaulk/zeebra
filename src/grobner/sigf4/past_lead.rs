//! #1292's count: what the elements dominated at birth would have become had their reduction gone
//! on past the lead where signatures stopped it. Read offline from a finished run's elements
//! (`docs/research/blocked-lead-census.md`); no engine decision reads it.
//!
//! Each such element is top-reduced by the elements its batch could have offered, without regard to
//! signatures. A remainder is then reduced again with the earlier remainders' help, which separates
//! a lead the plain route would gain from one it already had.

use std::collections::{hash_map::Entry, BinaryHeap};

use super::{
    early_stop::{essential, tail, Item, Key},
    signature::{divides, mask},
};
use crate::{
    poly::{MonomialMap, MonomialOrder},
    FiniteField, Monomial,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// Zero by the elements alone.
    Zero,
    /// Zero once the remainders of earlier rows may reduce too: they already gave its lead.
    Redundant,
    /// A lead no element available and no earlier remainder divides.
    New {
        /// The lead is one of the finished run's minimal leads.
        essential: bool,
        /// The run later gives an element exactly this lead.
        repeated: bool,
        /// Batches until the run has an element whose lead divides it.
        ahead: usize,
    },
    /// The row passed its product limit and was left.
    Capped,
}

/// One element dominated by the end of the batch that made it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PastLead {
    /// Insertion index, as in [`super::usage::UsageReport::elements`].
    pub element: usize,
    pub outcome: Outcome,
    /// Reducer terms past the lead, the engine's `coefficient_products` unit, over both passes.
    pub products: u64,
    pub steps: u64,
}

type Terms<const N: usize, F> = Vec<(Monomial<N>, F)>;

struct Row<const N: usize, F: FiniteField> {
    mask: u64,
    lead: Monomial<N>,
    born: usize,
    index: usize,
    tail: Terms<N, F>,
}

#[derive(Clone, Copy, Default)]
struct Cost {
    products: u64,
    steps: u64,
}

/// Top-reduces `terms` by the rows `admits` lets in, the divisor with the fewest terms each time.
/// The remainder is monic with its lead first, empty for zero; `None` past `limit` products.
fn reduce<'a, const N: usize, F: FiniteField + 'a>(
    terms: Terms<N, F>,
    rows: impl Iterator<Item = &'a Row<N, F>> + Clone,
    admits: impl Fn(&Row<N, F>) -> bool,
    order: MonomialOrder,
    limit: u64,
    cost: &mut Cost,
) -> Option<Terms<N, F>> {
    let mut heap: BinaryHeap<Key<N>> = terms.iter().map(|t| Key(t.0, order)).collect();
    let mut sum: MonomialMap<N, F> = terms.into_iter().collect();
    while let Some(Key(m, _)) = heap.pop() {
        let Some(c) = sum.remove(&m).filter(|c| !c.is_zero()) else {
            continue;
        };
        let mm = mask(&m);
        let best = rows
            .clone()
            .filter(|r| r.mask & !mm == 0 && divides(&r.lead, &m) && admits(r))
            .min_by_key(|r| r.tail.len());
        let Some(row) = best else {
            let inverse = c.inverse();
            let rest = sum.into_iter().filter(|(_, c)| !c.is_zero());
            return Some(
                std::iter::once((m, F::one()))
                    .chain(rest.map(|(m, c)| (m, c * inverse)))
                    .collect(),
            );
        };
        let by = m.checked_div(&row.lead).expect("the lead divides");
        for (t, value) in &row.tail {
            let (t, value) = (*t * by, *value * c);
            match sum.entry(t) {
                Entry::Occupied(mut e) => *e.get_mut() -= value,
                Entry::Vacant(e) => {
                    e.insert(F::zero() - value);
                    heap.push(Key(t, order));
                }
            }
        }
        cost.products += row.tail.len() as u64;
        cost.steps += 1;
        if cost.products > limit {
            return None;
        }
    }
    Some(Vec::new())
}

/// The census of a finished run's elements, in insertion order. `dominated` holds the batch in which
/// another lead first divided each one's. `limit` caps each row's products.
pub(super) fn census<const N: usize, F: FiniteField>(
    items: &[Item<'_, N, F>],
    dominated: &[Option<usize>],
    order: MonomialOrder,
    limit: u64,
) -> Vec<PastLead> {
    let rows: Vec<Row<N, F>> = items
        .iter()
        .enumerate()
        .map(|(index, e)| Row {
            mask: mask(&e.lead),
            lead: e.lead,
            born: e.born,
            index,
            tail: tail(e.polynomial, &e.lead),
        })
        .collect();
    let mut blocked: Vec<usize> = (0..items.len())
        .filter(|&i| dominated[i] == Some(items[i].born))
        .collect();
    // Batch by batch, least lead first, the earlier of equal leads first.
    blocked.sort_by(|&a, &b| {
        let (a, b) = (&rows[a], &rows[b]);
        (a.born.cmp(&b.born))
            .then(order.cmp(&a.lead, &b.lead))
            .then(a.index.cmp(&b.index))
    });

    let leads: Vec<Monomial<N>> = items.iter().map(|e| e.lead).collect();
    let minimal: Vec<Monomial<N>> = essential(&leads)
        .into_iter()
        .map(|i| leads[i as usize])
        .collect();
    let mut gained: Vec<Row<N, F>> = Vec::new();
    let mut out = Vec::with_capacity(blocked.len());
    for element in blocked {
        let own = &rows[element];
        let born = own.born;
        let mut cost = Cost::default();
        let terms = std::iter::once((own.lead, F::one()))
            .chain(own.tail.iter().copied())
            .collect();
        // By the elements of the row's own batch and earlier ones. Only an equal lead can make two
        // rows reduce each other, and there the earlier reduces the later.
        let alone = |r: &Row<N, F>| r.born <= born && (r.lead != own.lead || r.index < element);
        let rest = reduce(terms, rows.iter(), alone, order, limit, &mut cost);
        let admits = |r: &Row<N, F>| r.born <= born;
        let rest = match rest {
            Some(rest) if rest.is_empty() => Some(Err(Outcome::Zero)),
            Some(rest) => {
                let all = rows.iter().chain(&gained);
                reduce(rest, all, admits, order, limit, &mut cost).map(Ok)
            }
            None => None,
        };
        let outcome = match rest {
            None => Outcome::Capped,
            Some(Err(zero)) => zero,
            Some(Ok(rest)) if rest.is_empty() => Outcome::Redundant,
            Some(Ok(mut rest)) => {
                let lead = rest.remove(0).0;
                let later = || items.iter().filter(|e| e.born > born);
                let covered = later().filter(|e| divides(&e.lead, &lead));
                let at = covered.map(|e| e.born).min();
                gained.push(Row {
                    mask: mask(&lead),
                    lead,
                    born,
                    index: element,
                    tail: rest,
                });
                Outcome::New {
                    essential: minimal.contains(&lead),
                    repeated: later().any(|e| e.lead == lead),
                    ahead: at.expect("the run ends with every lead of the ideal") - born,
                }
            }
        };
        out.push(PastLead {
            element,
            outcome,
            products: cost.products,
            steps: cost.steps,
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
            benchmark_systems::{cyclic, eco, katsura},
            sigf4::{sig_f4_reported, SigF4Options},
        },
        MultivariatePolynomial,
    };

    const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    const NEXT_BATCH: Outcome = Outcome::New {
        essential: true,
        repeated: true,
        ahead: 1,
    };

    fn run(elements: &[(&str, usize, Option<usize>)], limit: u64) -> Vec<PastLead> {
        let polynomials: Vec<MultivariatePolynomial<3, Zp32003>> = elements
            .iter()
            .map(|e| MultivariatePolynomial::parse(e.0, ["x", "y", "z"]).expect("parses"))
            .collect();
        let items: Vec<_> = elements
            .iter()
            .zip(&polynomials)
            .map(|(e, polynomial)| Item {
                lead: polynomial.leading_monomial(ORDER),
                signature_degree: 0,
                born: e.1,
                polynomial,
            })
            .collect();
        let dominated: Vec<_> = elements.iter().map(|e| e.2).collect();
        census(&items, &dominated, ORDER, limit)
    }

    /// `y(x - z)` is zero by `x - z`. `xy + y^2` leaves `y^2 + yz`, a lead batch 2 finds, and the
    /// next such row is zero only by that remainder.
    #[test]
    fn outcomes_of_a_known_basis() {
        let elements = [
            ("x - z", 0, None),
            ("x*y - y*z", 1, Some(1)),
            ("x*y + y^2", 1, Some(1)),
            ("x*y + y^2 + x - z", 1, Some(1)),
            ("y^2 + y*z", 2, None),
        ];
        let got: Vec<_> = run(&elements, u64::MAX)
            .iter()
            .map(|p| (p.element, p.outcome))
            .collect();
        assert_eq!(
            got,
            [(1, Outcome::Zero), (2, NEXT_BATCH), (3, Outcome::Redundant)]
        );
        assert!(run(&elements, 0)
            .iter()
            .all(|p| p.outcome == Outcome::Capped));
    }

    /// An element of a later batch never reduces, and of two equal leads only the later is reduced.
    #[test]
    fn only_available_elements_reduce() {
        let got = run(
            &[
                ("x^2 + z", 0, None),
                ("x^2 + y", 0, Some(0)),
                ("y - z", 1, None),
            ],
            u64::MAX,
        );
        let expected = PastLead {
            element: 1,
            outcome: NEXT_BATCH,
            products: 1,
            steps: 1,
        };
        assert_eq!(got, [expected]);
    }

    fn check<const N: usize>(system: &[MultivariatePolynomial<N, Zp32003>]) -> usize {
        let options = SigF4Options {
            research: crate::grobner::sigf4::SignatureResearch {
                past_lead: Some(u64::MAX),
                ..(SigF4Options::default()).research
            },
            ..SigF4Options::default()
        };
        let (result, stats) = sig_f4_reported(system, ORDER, &options);
        let plain = sig_f4_reported(system, ORDER, &SigF4Options::default());
        assert_eq!(result.expect("finishes"), plain.0.expect("finishes"));
        let rows = stats.usage.past_lead.as_ref().expect("asked for");
        let mut seen: Vec<_> = rows.iter().map(|r| r.element).collect();
        seen.sort_unstable();
        let elements = stats.usage.elements.iter().enumerate();
        let blocked: Vec<_> = elements
            .filter(|(_, e)| e.dominated_from == Some(e.born))
            .map(|(i, _)| i)
            .collect();
        assert_eq!(seen, blocked);
        assert!(rows
            .iter()
            .all(|r| r.steps > 0 && r.outcome != Outcome::Capped));
        rows.len()
    }

    #[test]
    fn census_covers_every_blocked_row() {
        assert!(check(&eco::<7, Zp32003>()) > 0);
        assert!(check(&cyclic::<6, Zp32003>()) > 0);
        check(&katsura::<6, Zp32003>());
    }
}
