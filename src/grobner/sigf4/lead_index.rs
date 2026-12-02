//! #1434: the reducer search's index over the signature basis's leads.
//!
//! A trie on the lead's exponent vector, one level per variable, each level's children sorted by
//! exponent. Every distinct lead keeps one element: the least sig-lead ratio among the elements
//! with that lead, the newest on a tie. A prefix that only one lead has ends in a leaf holding that
//! lead, and grows a level only when a second lead shares it. A query walks only the children whose
//! exponent is at most the query's at that level and whose subtree's mask floor, the `and` of
//! `mask(lead)` over the leads below, fits inside the query's mask: a prefix is left as soon as
//! any variable, at its level or below, rules out every lead under it. A leaf's remaining
//! exponents are compared directly.
//!
//! The answer is the one `engine::least_ratio` returns from a scan of the whole basis: the
//! least-ratio element whose lead divides the query, the newest on a tie. Keeping only one element
//! per lead loses nothing, because an element beaten inside its lead is beaten by the same rule in
//! any scan. Inserting never reorders the elements already kept: a new element's ratio rank moves
//! the others' ranks up together.

use std::cmp::Ordering;

use super::NONE;
use crate::{grobner::sigf4::signature::mask, Monomial};

/// Set in [`Child::next`] when it names a leaf and not a node.
const LEAF: u32 = 1 << 31;

/// One trie level's node: its children, ascending by exponent.
#[derive(Debug, Default)]
struct Node {
    children: Vec<Child>,
}

#[derive(Clone, Copy, Debug)]
struct Child {
    exponent: u32,
    /// The next level's node, or with [`LEAF`] set the one lead below.
    next: u32,
    /// `mask(lead)` and-ed over every lead below.
    floor: u64,
}

/// The only lead under its prefix, and the element kept for it.
#[derive(Clone, Copy, Debug)]
struct Leaf<const N: usize> {
    lead: Monomial<N>,
    element: u32,
}

#[derive(Debug)]
pub(super) struct LeadIndex<const N: usize> {
    nodes: Vec<Node>,
    leaves: Vec<Leaf<N>>,
}

impl<const N: usize> Default for LeadIndex<N> {
    fn default() -> Self {
        Self {
            nodes: vec![Node::default()],
            leaves: Vec::new(),
        }
    }
}

impl<const N: usize> LeadIndex<N> {
    /// Adds element `id` with lead `lead`. `cmp(a, b)` orders two elements by sig-lead ratio; `id`
    /// is newer than every element already in the index, so it replaces a kept element whose ratio
    /// is not less than its own.
    pub(super) fn insert(
        &mut self,
        lead: &Monomial<N>,
        id: u32,
        cmp: impl Fn(u32, u32) -> Ordering,
    ) {
        let lead_mask = mask(lead);
        let mut node = 0usize;
        for (level, &e) in lead.exponents().iter().enumerate() {
            let fresh = self.nodes.len();
            let children = &mut self.nodes[node].children;
            let at = children.partition_point(|c| c.exponent < e);
            let Some(child) = children.get_mut(at).filter(|c| c.exponent == e) else {
                children.insert(
                    at,
                    Child {
                        exponent: e,
                        next: LEAF | self.leaves.len() as u32,
                        floor: lead_mask,
                    },
                );
                self.leaves.push(Leaf {
                    lead: *lead,
                    element: id,
                });
                return;
            };
            if child.next & LEAF == 0 {
                child.floor &= lead_mask;
                node = child.next as usize;
                continue;
            }
            let kept = &mut self.leaves[(child.next & !LEAF) as usize];
            if kept.lead == *lead {
                if cmp(id, kept.element) != Ordering::Greater {
                    kept.element = id;
                }
                return;
            }
            // A second lead shares the prefix: the leaf moves one level down, under a new node.
            // Two distinct leads differ at a later level, so this is never the last one.
            let moved = Child {
                exponent: kept.lead.exponents()[level + 1],
                next: child.next,
                floor: child.floor,
            };
            child.floor &= lead_mask;
            child.next = fresh as u32;
            node = fresh;
            self.nodes.push(Node {
                children: vec![moved],
            });
        }
    }

    /// The least-ratio element whose lead divides `m`, the newest on a tie, or `NONE`; with the
    /// number of trie entries the query visited.
    pub(super) fn least_ratio(
        &self,
        m: &Monomial<N>,
        cmp: impl Fn(u32, u32) -> Ordering,
    ) -> (u32, u64) {
        let mut query = Query {
            nodes: &self.nodes,
            leaves: &self.leaves,
            bounds: m.exponents(),
            outside: !mask(m),
            best: NONE,
            visited: 0,
            cmp,
        };
        if N > 0 {
            query.walk(0, 0);
        }
        (query.best, query.visited)
    }
}

struct Query<'a, const N: usize, C> {
    nodes: &'a [Node],
    leaves: &'a [Leaf<N>],
    bounds: &'a [u32],
    /// `!mask(m)`: a subtree whose floor meets it holds no divisor of `m`.
    outside: u64,
    best: u32,
    visited: u64,
    cmp: C,
}

impl<const N: usize, C: Fn(u32, u32) -> Ordering> Query<'_, N, C> {
    fn walk(&mut self, node: u32, level: usize) {
        let bound = self.bounds[level];
        let nodes = self.nodes;
        for &Child {
            exponent,
            next,
            floor,
        } in &nodes[node as usize].children
        {
            if exponent > bound {
                break;
            }
            self.visited += 1;
            if floor & self.outside != 0 {
                continue;
            }
            if next & LEAF == 0 {
                self.walk(next, level + 1);
                continue;
            }
            let leaf = &self.leaves[(next & !LEAF) as usize];
            let below = level + 1;
            let divides = leaf.lead.exponents()[below..]
                .iter()
                .zip(&self.bounds[below..])
                .all(|(e, b)| e <= b);
            if divides
                && (self.best == NONE
                    || match (self.cmp)(leaf.element, self.best) {
                        Ordering::Less => true,
                        Ordering::Equal => leaf.element > self.best,
                        Ordering::Greater => false,
                    })
            {
                self.best = leaf.element;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::grobner::sigf4::signature::divides;

    /// A deterministic generator, so a failure reproduces without a crate dependency.
    struct Lcg(u64);
    impl Lcg {
        fn next(&mut self, below: u64) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (self.0 >> 33) % below
        }
    }

    fn monomial<const N: usize>(rng: &mut Lcg, top: u64) -> Monomial<N> {
        let e: Vec<u32> = (0..N).map(|_| rng.next(top + 1) as u32).collect();
        Monomial::new(&e)
    }

    /// The scan `engine::least_ratio` runs, over plain `(lead, rank)` pairs.
    fn scan<const N: usize>(leads: &[Monomial<N>], ranks: &[u32], m: &Monomial<N>) -> u32 {
        let mut best = NONE;
        for (id, lead) in leads.iter().enumerate() {
            let id = id as u32;
            if divides(lead, m) && (best == NONE || ranks[id as usize] <= ranks[best as usize]) {
                best = id;
            }
        }
        best
    }

    fn agree<const N: usize>(seed: u64, elements: usize, top: u64, distinct_ranks: u64) {
        let mut rng = Lcg(seed);
        let mut index = LeadIndex::<N>::default();
        let mut leads = Vec::new();
        let mut ranks: Vec<u32> = Vec::new();
        for id in 0..elements as u32 {
            let lead = monomial::<N>(&mut rng, top);
            // Ranks of earlier elements keep their order, as the engine's re-ranking does.
            let rank = rng.next(distinct_ranks) as u32;
            leads.push(lead);
            ranks.push(rank);
            let r = &ranks;
            index.insert(&lead, id, |a, b| r[a as usize].cmp(&r[b as usize]));
            for _ in 0..8 {
                let m = monomial::<N>(&mut rng, top + 1);
                let (got, visited) =
                    index.least_ratio(&m, |a, b| r[a as usize].cmp(&r[b as usize]));
                assert_eq!(
                    got,
                    scan(&leads, &ranks, &m),
                    "seed {seed}, element {id}, query {m:?}"
                );
                assert!(visited <= (N * leads.len()) as u64);
            }
        }
    }

    /// The index returns the scan's element when many elements tie on ratio.
    #[test]
    fn test_lead_index_matches_the_scan_with_many_ties() {
        for seed in 0..20 {
            agree::<3>(seed, 200, 3, 4);
        }
    }

    /// The index returns the scan's element when ratios are nearly all distinct.
    #[test]
    fn test_lead_index_matches_the_scan_with_distinct_ratios() {
        for seed in 0..10 {
            agree::<6>(seed, 300, 4, 1 << 30);
        }
    }

    /// The index returns the scan's element on sparse leads over many variables, where most
    /// prefixes hold one lead.
    #[test]
    fn test_lead_index_matches_the_scan_with_lone_prefixes() {
        for seed in 0..10 {
            agree::<10>(seed, 300, 1, 1 << 30);
        }
    }

    /// The index returns the scan's element with one variable, where the first level is the last.
    #[test]
    fn test_lead_index_matches_the_scan_with_one_variable() {
        for seed in 0..10 {
            agree::<1>(seed, 50, 10, 5);
        }
    }

    /// Of two elements with one lead and equal ratios the index keeps the newer.
    #[test]
    fn test_lead_index_keeps_the_newest_of_equal_leads_and_ratios() {
        let mut index = LeadIndex::<2>::default();
        let lead = Monomial::new(&[1, 2]);
        let cmp = |_: u32, _: u32| Ordering::Equal;
        index.insert(&lead, 0, cmp);
        index.insert(&lead, 1, cmp);
        assert_eq!(index.least_ratio(&Monomial::new(&[1, 2]), cmp).0, 1);
        assert_eq!(index.least_ratio(&Monomial::new(&[0, 2]), cmp).0, NONE);
    }

    /// A lead alone under its prefix is one entry however many variables follow, and a second
    /// lead sharing the prefix splits it only as far as the two agree.
    #[test]
    fn test_lead_index_holds_a_lone_prefix_in_one_entry() {
        let cmp = |a: u32, b: u32| a.cmp(&b);
        let mut index = LeadIndex::<6>::default();
        index.insert(&Monomial::new(&[1, 0, 2, 0, 0, 1]), 0, cmp);
        let all = Monomial::new(&[3, 3, 3, 3, 3, 3]);
        assert_eq!(index.least_ratio(&all, cmp), (0, 1));
        let short = Monomial::new(&[3, 3, 3, 3, 3, 0]);
        assert_eq!(index.least_ratio(&short, cmp).0, NONE);
        index.insert(&Monomial::new(&[1, 0, 2, 1, 0, 0]), 1, cmp);
        // Levels 0 to 2 are shared and the two leads part at level 3: three entries, then two.
        assert_eq!(index.least_ratio(&all, cmp), (0, 5));
        assert_eq!(index.least_ratio(&short, cmp).0, 1);
        let between = Monomial::new(&[1, 0, 2, 0, 5, 0]);
        assert_eq!(index.least_ratio(&between, cmp).0, NONE);
    }
}
