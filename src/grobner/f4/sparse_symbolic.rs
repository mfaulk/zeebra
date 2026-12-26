//! #1939: the serial symbolic closure on support lists, above 32 variables.
//!
//! A row term, its product with a multiplier, the interner's hash key and the divisor test all
//! read at most [`SLOTS`] `(variable, exponent)` entries instead of `N` exponents. The closure
//! processes the same monomials in the same order as `symbolic::close_over_rows`, so rows,
//! handles, columns and every counter are identical; full-width monomials are written only for
//! what [`Preprocessed`] hands on (one per column, row multiplier and covered lead). A monomial
//! that does not fit (more than [`SLOTS`] variables, or an exponent above `u16::MAX`) abandons the
//! attempt, and the caller reruns the batch on the full-width closure.

use std::{
    collections::{HashMap, HashSet},
    sync::atomic::{AtomicBool, Ordering::Relaxed},
};

use super::symbolic::{
    MonicBasis, MonomialHandle, MonomialSet, Preprocessed, PreprocessedRow, RowBudgetExceeded,
    RowKind, SymbolicCounts,
};
use crate::{poly::BuildMonomialHasher, FiniteField, Monomial};

/// Entries a sparse key holds: six reach every lcm of two AIR-chain leads (#2092's census).
pub(crate) const SLOTS: usize = 8;

/// The narrowest ring the sparse closure is installed in, as for `F4Pairs::sparse_leads`.
pub(crate) const MIN_VARIABLES: usize = 33;

/// A monomial as `variable << 16 | exponent` entries, variables ascending, zero-padded. Zero is
/// never an entry (an exponent is at least one), so equal monomials have equal keys.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub(crate) struct SparseKey([u32; SLOTS]);

impl SparseKey {
    /// The key of `monomial`, or `None` if it does not fit.
    pub(crate) fn of<const N: usize>(monomial: &Monomial<N>) -> Option<Self> {
        if N > 1 << 16 {
            return None;
        }
        let mut key = [0u32; SLOTS];
        let mut len = 0;
        for (variable, &exponent) in monomial.exponents().iter().enumerate() {
            if exponent == 0 {
                continue;
            }
            if len == SLOTS || exponent > u32::from(u16::MAX) {
                return None;
            }
            key[len] = (variable as u32) << 16 | exponent;
            len += 1;
        }
        Some(Self(key))
    }

    /// The full-width monomial.
    pub(crate) fn monomial<const N: usize>(&self) -> Monomial<N> {
        let mut exponents = [0u32; N];
        for &entry in self.entries() {
            exponents[(entry >> 16) as usize] = entry & 0xFFFF;
        }
        Monomial { exponents }
    }

    fn entries(&self) -> &[u32] {
        let len = self.0.iter().position(|&entry| entry == 0).unwrap_or(SLOTS);
        &self.0[..len]
    }

    /// The variables, folded onto 128 bits by index modulo 128, as `symbolic::folded_support`.
    pub(crate) fn folded(&self) -> u128 {
        self.entries()
            .iter()
            .fold(0, |mask, &entry| mask | 1u128 << ((entry >> 16) % 128))
    }

    /// `self * other`, or `None` if the product does not fit.
    pub(crate) fn mul(&self, other: &Self) -> Option<Self> {
        let (a, b) = (self.entries(), other.entries());
        let mut out = [0u32; SLOTS];
        let (mut i, mut j, mut len) = (0, 0, 0);
        while i < a.len() || j < b.len() {
            let entry = match (a.get(i), b.get(j)) {
                (Some(&x), Some(&y)) if x >> 16 == y >> 16 => {
                    i += 1;
                    j += 1;
                    let exponent = (x & 0xFFFF) + (y & 0xFFFF);
                    if exponent > u32::from(u16::MAX) {
                        return None;
                    }
                    (x & !0xFFFF) | exponent
                }
                (Some(&x), Some(&y)) if x < y => {
                    i += 1;
                    x
                }
                (Some(&x), None) => {
                    i += 1;
                    x
                }
                (_, Some(&y)) => {
                    j += 1;
                    y
                }
                (None, None) => unreachable!(),
            };
            if len == SLOTS {
                return None;
            }
            out[len] = entry;
            len += 1;
        }
        Some(Self(out))
    }

    /// `self / divisor` if `divisor` divides `self`.
    pub(crate) fn checked_div(&self, divisor: &Self) -> Option<Self> {
        let (a, b) = (self.entries(), divisor.entries());
        let mut out = [0u32; SLOTS];
        let (mut j, mut len) = (0, 0);
        for &x in a {
            match b.get(j) {
                Some(&y) if y >> 16 == x >> 16 => {
                    j += 1;
                    if y > x {
                        return None;
                    }
                    if y < x {
                        out[len] = x - (y & 0xFFFF);
                        len += 1;
                    }
                }
                Some(&y) if y < x => return None,
                _ => {
                    out[len] = x;
                    len += 1;
                }
            }
        }
        (j == b.len()).then_some(Self(out))
    }
}

/// Every basis element's terms as sparse keys, in the basis's own term order, with each lead's
/// folded support. Kept beside the elements by every append, as `MonicBasis`'s other indexes.
#[derive(Debug, Default)]
pub(crate) struct SparseTerms {
    keys: Vec<SparseKey>,
    /// `starts[i]..starts[i + 1]` are element `i`'s keys.
    starts: Vec<usize>,
    leads: Vec<u128>,
    /// Set when an element or a product did not fit; the index then serves nothing.
    overflowed: AtomicBool,
}

impl Clone for SparseTerms {
    fn clone(&self) -> Self {
        Self {
            keys: self.keys.clone(),
            starts: self.starts.clone(),
            leads: self.leads.clone(),
            overflowed: AtomicBool::new(self.overflowed.load(Relaxed)),
        }
    }
}

impl PartialEq for SparseTerms {
    fn eq(&self, other: &Self) -> bool {
        self.keys == other.keys
            && self.starts == other.starts
            && self.overflowed.load(Relaxed) == other.overflowed.load(Relaxed)
    }
}

impl Eq for SparseTerms {}

impl SparseTerms {
    pub(crate) fn new() -> Self {
        Self {
            starts: vec![0],
            ..Self::default()
        }
    }

    /// Elements indexed so far.
    pub(crate) fn len(&self) -> usize {
        self.starts.len() - 1
    }

    /// Index one more element, given its terms in order.
    pub(crate) fn push<'a, const N: usize>(
        &mut self,
        terms: impl Iterator<Item = &'a Monomial<N>>,
    ) {
        if self.overflowed.load(Relaxed) {
            self.starts.push(self.keys.len());
            self.leads.push(0);
            return;
        }
        let start = self.keys.len();
        for monomial in terms {
            let Some(key) = SparseKey::of(monomial) else {
                self.overflowed.store(true, Relaxed);
                break;
            };
            self.keys.push(key);
        }
        let lead = self.keys.get(start).map_or(0, SparseKey::folded);
        self.starts.push(self.keys.len());
        self.leads.push(lead);
    }

    /// Whether the index can serve a closure.
    pub(crate) fn usable(&self) -> bool {
        !self.overflowed.load(Relaxed)
    }

    fn terms(&self, element: usize) -> &[SparseKey] {
        &self.keys[self.starts[element]..self.starts[element + 1]]
    }

    /// Element `element`'s terms as keys, for `MonicBasis::check`.
    #[cfg(debug_assertions)]
    pub(crate) fn element_keys(&self, element: usize) -> &[SparseKey] {
        self.terms(element)
    }

    /// The first element, in index order, whose lead divides `query`, with the quotient: the
    /// first-applicable scan of `MonicBasis::find_divisor_with`, counted the same way.
    fn find_divisor(
        &self,
        query: &SparseKey,
        counts: &mut SymbolicCounts,
    ) -> Option<(usize, SparseKey)> {
        counts.divisor_queries += 1;
        let mask = query.folded();
        for (index, &lead) in self.leads.iter().enumerate() {
            counts.divisor_scan_steps += 1;
            if lead & !mask != 0 {
                #[cfg(feature = "research-wide-ring")]
                crate::grobner::wide_census::count(
                    crate::grobner::wide_census::Event::ReducerMaskDecided,
                    1,
                );
                continue;
            }
            #[cfg(feature = "research-wide-ring")]
            {
                use crate::grobner::wide_census::{count, Event};
                count(Event::ReducerTests, 1);
                let slots = query.entries().len() + self.terms(index)[0].entries().len();
                count(Event::ReducerSlots, slots);
            }
            if let Some(quotient) = query.checked_div(&self.terms(index)[0]) {
                return Some((index, quotient));
            }
        }
        None
    }
}

/// What a sparse closure came to.
pub(crate) enum Closure<const N: usize> {
    /// The closure, or the row budget's refusal, as the full-width closure would return it.
    Done(Result<Preprocessed<N>, RowBudgetExceeded>),
    /// A monomial did not fit: the seed rows and the covered seed, for the full-width closure.
    Overflow(Vec<PreprocessedRow<N>>, MonomialSet<N>),
}

/// `symbolic::close_over_rows` under first-applicable selection, without a divmask probe, a
/// reducer cache or a research reducer order, on `index`. The arguments are that function's.
pub(crate) fn close_over_rows<const N: usize, F: FiniteField>(
    basis: &MonicBasis<N, F>,
    index: &SparseTerms,
    mut rows: Vec<PreprocessedRow<N>>,
    mut covered: MonomialSet<N>,
    mut counts: SymbolicCounts,
    max_rows: usize,
) -> Closure<N> {
    debug_assert_eq!(index.len(), basis.len());
    let seeds = rows.len();
    let give_up = |mut rows: Vec<PreprocessedRow<N>>, covered: MonomialSet<N>| {
        index.overflowed.store(true, Relaxed);
        rows.truncate(seeds);
        Closure::Overflow(rows, covered)
    };
    let seeded: Option<HashSet<SparseKey, BuildMonomialHasher>> =
        covered.iter().map(SparseKey::of).collect();
    let Some(seeded) = seeded else {
        return give_up(rows, covered);
    };

    // `keys` is the arena in handle order. The full-width closure's queue holds exactly the
    // monomials admitted and not yet processed, in admission order, which is handle order: so the
    // queue is `keys[next..]`.
    let mut examined: HashMap<SparseKey, MonomialHandle, BuildMonomialHasher> = HashMap::default();
    let mut keys: Vec<SparseKey> = Vec::new();
    let mut term_handles: Vec<MonomialHandle> = Vec::new();
    let mut next = 0;
    let mut enqueue = |key: SparseKey, keys: &mut Vec<SparseKey>, counts: &mut SymbolicCounts| {
        counts.monomials_enqueued += 1;
        *examined.entry(key).or_insert_with(|| {
            let handle = MonomialHandle::try_from(keys.len())
                .expect("a batch holds fewer distinct monomials than a handle can name");
            keys.push(key);
            handle
        })
    };

    let seed: Option<Vec<(usize, SparseKey)>> = rows
        .iter()
        .map(|row| SparseKey::of(&row.multiplier).map(|key| (row.basis_index, key)))
        .collect();
    let Some(seed) = seed else {
        return give_up(rows, covered);
    };
    for (basis_index, multiplier) in seed {
        for term in index.terms(basis_index) {
            let Some(product) = term.mul(&multiplier) else {
                return give_up(rows, covered);
            };
            term_handles.push(enqueue(product, &mut keys, &mut counts));
        }
    }
    counts.max_pending_monomials = counts.max_pending_monomials.max(keys.len() - next);

    let mut reducer_leads: Vec<MonomialHandle> = Vec::new();
    while next < keys.len() {
        let key = keys[next];
        let handle = next as MonomialHandle;
        next += 1;
        if seeded.contains(&key) {
            continue;
        }
        let Some((basis_index, multiplier)) = index.find_divisor(&key, &mut counts) else {
            continue;
        };
        if rows.len() == max_rows {
            return Closure::Done(Err(RowBudgetExceeded { limit: max_rows }));
        }
        reducer_leads.push(handle);
        for term in index.terms(basis_index) {
            let Some(product) = term.mul(&multiplier) else {
                return give_up(rows, covered);
            };
            term_handles.push(enqueue(product, &mut keys, &mut counts));
        }
        counts.max_pending_monomials = counts.max_pending_monomials.max(keys.len() - next);
        rows.push(PreprocessedRow {
            multiplier: multiplier.monomial(),
            basis_index,
            kind: RowKind::Reducer,
        });
    }

    let monomials: Vec<Monomial<N>> = keys.iter().map(SparseKey::monomial).collect();
    #[cfg(feature = "research-wide-ring")]
    {
        use crate::grobner::wide_census::{dense, Site};
        dense(Site::SymbolicColumns, 1, &monomials);
        dense(
            Site::SymbolicReducers,
            1,
            rows[seeds..].iter().map(|r| &r.multiplier),
        );
        let leads = reducer_leads.iter().map(|&h| &monomials[h as usize]);
        dense(Site::SymbolicReducers, 1, leads);
    }
    covered.extend(reducer_leads.iter().map(|&h| monomials[h as usize]));
    Closure::Done(Ok(Preprocessed {
        rows,
        leading_monomials: covered,
        monomials,
        term_handles,
        counts,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn monomial<const N: usize>(entries: &[(usize, u32)]) -> Monomial<N> {
        let mut exponents = [0u32; N];
        for &(variable, exponent) in entries {
            exponents[variable] = exponent;
        }
        Monomial { exponents }
    }

    /// A key round-trips to its monomial, and a monomial too wide or too high has none.
    #[test]
    fn test_key_round_trips_and_refuses_what_does_not_fit() {
        let m = monomial::<70>(&[(0, 1), (33, 3), (69, 65535)]);
        assert_eq!(SparseKey::of(&m).unwrap().monomial::<70>(), m);
        assert_eq!(
            SparseKey::of(&Monomial::<70>::one())
                .unwrap()
                .monomial::<70>(),
            Monomial::one()
        );
        let wide: Vec<(usize, u32)> = (0..=SLOTS).map(|v| (v * 7, 1)).collect();
        assert!(SparseKey::of(&monomial::<70>(&wide)).is_none());
        assert!(SparseKey::of(&monomial::<70>(&[(5, 65536)])).is_none());
    }

    /// Products, quotients and folded supports agree with full-width arithmetic on random pairs.
    #[test]
    fn test_key_arithmetic_matches_full_width() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut draw = |bound: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state % bound
        };
        for _ in 0..2000 {
            let mut random = |slots: u64| {
                let entries: Vec<(usize, u32)> = (0..draw(slots + 1))
                    .map(|_| (draw(140) as usize, 1 + draw(4) as u32))
                    .collect();
                monomial::<140>(&entries)
            };
            let (a, b) = (random(4), random(4));
            let (ka, kb) = (SparseKey::of(&a).unwrap(), SparseKey::of(&b).unwrap());
            let product = &a * &b;
            assert_eq!(ka.mul(&kb), SparseKey::of(&product));
            assert_eq!(
                ka.checked_div(&kb).map(|q| q.monomial::<140>()),
                a.checked_div(&b)
            );
            let kp = SparseKey::of(&product).unwrap();
            assert_eq!(kp.checked_div(&kb).unwrap().monomial::<140>(), a);
            let folded = a
                .exponents()
                .iter()
                .enumerate()
                .fold(0u128, |m, (i, &e)| m | u128::from(e != 0) << (i % 128));
            assert_eq!(ka.folded(), folded);
        }
    }

    /// A product past the slots or past `u16::MAX` in one variable has no key.
    #[test]
    fn test_product_overflow_is_refused() {
        let a = SparseKey::of(&monomial::<40>(&[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)])).unwrap();
        let b = SparseKey::of(&monomial::<40>(&[(10, 1), (11, 1), (12, 1), (13, 1)])).unwrap();
        assert!(a.mul(&b).is_none());
        let c = SparseKey::of(&monomial::<40>(&[(7, 40000)])).unwrap();
        assert!(c.mul(&c).is_none());
    }
}
