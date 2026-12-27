//! Shared sorts, so that the standard library's sort is compiled once per element type.
//!
//! A comparator closure's type carries every generic parameter of the function it is written in. A
//! `sort_by` inside a function generic over `N` and `F` is therefore compiled again for each pair,
//! even when the elements are indices or monomials (#1546, `docs/research/sort-copies.md`). Each
//! function here has only the parameters its elements need. None takes a `dyn` comparator, so the
//! comparison is still inlined into the sort.

use crate::{Monomial, MonomialOrder};

/// Sorts ascending, keeping equal monomials in place. For input that arrives in runs.
pub(crate) fn sort_monomials_ascending<const N: usize>(
    monomials: &mut [Monomial<N>],
    order: MonomialOrder,
) {
    monomials.sort_by(|a, b| order.cmp(a, b));
}

/// Sorts distinct monomials descending.
pub(crate) fn sort_monomials_descending<const N: usize>(
    monomials: &mut [Monomial<N>],
    order: MonomialOrder,
) {
    monomials.sort_unstable_by(|a, b| order.cmp(b, a));
}

/// Sorts monomials descending, each carrying its handle. The monomials must be distinct.
pub(crate) fn sort_handles_descending<const N: usize>(
    monomials: &mut [(Monomial<N>, u32)],
    order: MonomialOrder,
) {
    monomials.sort_unstable_by(|a, b| {
        #[cfg(feature = "research-wide-ring")]
        crate::grobner::wide_census::dense(
            crate::grobner::wide_census::Site::ConstructionCompare,
            1,
            [&a.0, &b.0],
        );
        order.cmp(&b.0, &a.0)
    });
}

/// #1916: distinct `monomials` in descending order, each with the position it was given at. A
/// wide ring's columns are sorted on support keys ([`positions_descending_by_support`]) and
/// copied once; anywhere those decline, the pairs are sorted at full width as before.
pub(crate) fn columns_descending<const N: usize>(
    monomials: &[Monomial<N>],
    order: MonomialOrder,
) -> Vec<(Monomial<N>, u32)> {
    if N >= SUPPORT_MIN_VARIABLES {
        let references: Vec<&Monomial<N>> = monomials.iter().collect();
        if let Some(positions) = positions_descending_by_support(&references, order) {
            #[cfg(feature = "research-wide-ring")]
            {
                use crate::grobner::wide_census::{dense, Site};
                dense(Site::ConstructionCopy, 2, monomials);
            }
            return positions
                .into_iter()
                .map(|position| (monomials[position as usize], position))
                .collect();
        }
    }
    #[cfg(feature = "research-wide-ring")]
    {
        use crate::grobner::wide_census::{dense, Site};
        dense(Site::ConstructionCopy, 2, monomials);
    }
    let mut sorted: Vec<(Monomial<N>, u32)> = monomials.iter().copied().zip(0u32..).collect();
    sort_handles_descending(&mut sorted, order);
    sorted
}

/// The positions of `monomials` in descending order. The monomials must be distinct.
pub(crate) fn positions_descending<const N: usize>(
    monomials: &[Monomial<N>],
    order: MonomialOrder,
) -> Vec<u32> {
    let mut positions: Vec<u32> = (0..monomials.len() as u32).collect();
    positions.sort_unstable_by(|&a, &b| order.cmp(&monomials[b as usize], &monomials[a as usize]));
    positions
}

/// As [`positions_descending`], with each monomial's place in a lex, graded lex or grevlex order
/// packed into one `u128` when its exponents fit, so a comparison is one integer comparison: the
/// sort that prints a basis of millions of terms (#1800). Any other order, or exponents too wide
/// to pack, sorts as [`positions_descending`] does. The monomials must be distinct.
pub(crate) fn positions_descending_packed<const N: usize>(
    monomials: &[Monomial<N>],
    order: MonomialOrder,
) -> Vec<u32> {
    let graded = match order {
        MonomialOrder::Lexicographic => false,
        MonomialOrder::GradedLexicographic | MonomialOrder::GradedReverseLexicographic => true,
        _ => return positions_descending(monomials, order),
    };
    let width = |largest: u64| (u64::BITS - largest.leading_zeros()).max(1);
    let largest = monomials.iter().flat_map(|m| m.exponents()).max();
    let bits = width(largest.map_or(0, |&e| u64::from(e)));
    let degree_bits = if graded {
        width(monomials.iter().map(Monomial::degree).max().unwrap_or(0))
    } else {
        0
    };
    if (N as u64) * u64::from(bits) + u64::from(degree_bits) > 128 {
        return positions_descending(monomials, order);
    }
    let top = (1u128 << bits) - 1;
    let key = |monomial: &Monomial<N>| -> u128 {
        let exponents = monomial.exponents().iter().map(|&e| u128::from(e));
        let degree = u128::from(monomial.degree());
        match order {
            MonomialOrder::Lexicographic => exponents.fold(0, |key, e| key << bits | e),
            MonomialOrder::GradedLexicographic => exponents.fold(degree, |key, e| key << bits | e),
            // Equal degrees: the smaller exponent in the last variable that differs is larger.
            _ => exponents
                .rev()
                .fold(degree, |key, e| key << bits | (top - e)),
        }
    };
    let mut keyed: Vec<(u128, u32)> = monomials.iter().map(key).zip(0..).collect();
    keyed.sort_unstable_by_key(|&(key, _)| std::cmp::Reverse(key));
    keyed.into_iter().map(|(_, position)| position).collect()
}

/// Sorts a polynomial's terms descending by monomial.
pub(crate) fn sort_terms_descending<const N: usize, F>(
    terms: &mut [(Monomial<N>, F)],
    order: MonomialOrder,
) {
    terms.sort_by(|a, b| order.cmp(&b.0, &a.0));
}

/// #1941: [`sort_terms_descending`] that, under a graded order and at
/// [`INDEXED_MIN_VARIABLES`] or more variables, sums each term's degree once and sorts
/// `(degree, position)` keys on the degree and then the order's equal-degree tie-break, permuting
/// the terms once. The comparator sort sums both operands' `N` exponents on every comparison and
/// swaps `4N`-byte terms. The same total order, so the same result; any other order or a
/// narrower ring takes the comparator sort. The monomials must be distinct.
pub(crate) fn sort_terms_descending_indexed<const N: usize, F>(
    terms: &mut [(Monomial<N>, F)],
    order: MonomialOrder,
) {
    if N < INDEXED_MIN_VARIABLES || !sort_terms_descending_keyed(terms, order) {
        sort_terms_descending(terms, order);
    }
}

/// The narrowest ring at which [`sort_terms_descending_indexed`] and
/// [`largest_monomial_indexed`] take their keyed forms. At three variables the keyed sort only
/// breaks even with the comparator sort (`docs/research/1941-indexed-term-sort.md` §2).
pub(crate) const INDEXED_MIN_VARIABLES: usize = 4;

/// The keyed sort itself, at any width; `false`, with `terms` untouched, under an order that is
/// not graded.
fn sort_terms_descending_keyed<const N: usize, F>(
    terms: &mut [(Monomial<N>, F)],
    order: MonomialOrder,
) -> bool {
    let Some(tie) = equal_degree_tie::<N>(order) else {
        return false;
    };
    if terms.len() < 2 {
        return true;
    }
    assert!(u32::try_from(terms.len()).is_ok(), "too many terms to sort");
    let mut keys: Vec<(u64, u32)> = terms
        .iter()
        .map(|(monomial, _)| monomial.degree())
        .zip(0..)
        .collect();
    keys.sort_unstable_by(|&(da, a), &(db, b)| {
        db.cmp(&da)
            .then_with(|| tie(&terms[b as usize].0, &terms[a as usize].0))
    });
    let mut source: Vec<u32> = keys.into_iter().map(|(_, index)| index).collect();
    permute(terms, &mut source);
    true
}

/// The largest of `monomials` under `order`, `None` if there are none. Under a graded order and
/// at [`INDEXED_MIN_VARIABLES`] or more variables each monomial's degree is summed once, rather
/// than both operands' on every comparison (#1941).
pub(crate) fn largest_monomial_indexed<'a, const N: usize>(
    monomials: impl IntoIterator<Item = &'a Monomial<N>>,
    order: MonomialOrder,
) -> Option<&'a Monomial<N>> {
    match equal_degree_tie::<N>(order) {
        Some(tie) if N >= INDEXED_MIN_VARIABLES => largest_monomial_keyed(monomials, tie),
        _ => monomials.into_iter().max_by(|a, b| order.cmp(a, b)),
    }
}

fn largest_monomial_keyed<'a, const N: usize>(
    monomials: impl IntoIterator<Item = &'a Monomial<N>>,
    tie: fn(&Monomial<N>, &Monomial<N>) -> std::cmp::Ordering,
) -> Option<&'a Monomial<N>> {
    let mut monomials = monomials.into_iter();
    let first = monomials.next()?;
    let mut best = (first.degree(), first);
    for monomial in monomials {
        let degree = monomial.degree();
        if degree > best.0 || (degree == best.0 && tie(monomial, best.1).is_gt()) {
            best = (degree, monomial);
        }
    }
    Some(best.1)
}

/// How a graded order compares two monomials of equal degree, `None` under any other order.
fn equal_degree_tie<const N: usize>(
    order: MonomialOrder,
) -> Option<fn(&Monomial<N>, &Monomial<N>) -> std::cmp::Ordering> {
    match order {
        MonomialOrder::GradedLexicographic => Some(|a, b| a.exponents().cmp(b.exponents())),
        // The smaller exponent in the last variable that differs is the larger monomial.
        MonomialOrder::GradedReverseLexicographic => Some(|a, b| {
            a.exponents()
                .iter()
                .rev()
                .cmp(b.exponents().iter().rev())
                .reverse()
        }),
        _ => None,
    }
}

/// The narrowest ring at which [`positions_descending_by_support`] serves. Below it a monomial's
/// exponents are a few words and the keyed sort of #1941 compares them directly.
pub(crate) const SUPPORT_MIN_VARIABLES: usize = 32;

/// #2262: the positions of distinct `monomials` in descending order under a graded order at
/// [`SUPPORT_MIN_VARIABLES`] or more variables, from a sort on short keys: each monomial's
/// degree and its nonzero exponents as `(variable, exponent)` words, so a tie between equal
/// degrees reads the two supports and never the `N` exponents. `None` under any other order, in
/// a narrower ring, or once the list averages more than [`SUPPORT_MAX_MEAN`] nonzero exponents a
/// monomial, where the keys cost more than they save.
pub(crate) fn positions_descending_by_support<const N: usize>(
    monomials: &[&Monomial<N>],
    order: MonomialOrder,
) -> Option<Vec<u32>> {
    if N < SUPPORT_MIN_VARIABLES {
        return None;
    }
    positions_by_support_keys(monomials, order, SUPPORT_MAX_MEAN)
}

/// The largest mean number of nonzero exponents a monomial at which
/// [`positions_descending_by_support`] serves (`docs/research/2262-support-term-sort.md` §3).
pub(crate) const SUPPORT_MAX_MEAN: usize = 4;

/// [`positions_descending_by_support`] at any width, giving up once the keys hold more than
/// `max_mean` words a monomial.
fn positions_by_support_keys<const N: usize>(
    monomials: &[&Monomial<N>],
    order: MonomialOrder,
    max_mean: usize,
) -> Option<Vec<u32>> {
    // Words are laid out so that one lexicographic comparison of two word lists decides a tie.
    // Grevlex: variables descending, and the smaller list is the larger monomial (a nonzero
    // exponent, or a larger one, in the last variable that differs loses). Graded lex: variables
    // ascending with the variable complemented, and the larger list is the larger monomial.
    let reverse = match order {
        MonomialOrder::GradedReverseLexicographic => true,
        MonomialOrder::GradedLexicographic => false,
        _ => return None,
    };
    assert!(
        u32::try_from(monomials.len()).is_ok(),
        "too many terms to sort"
    );
    let budget = monomials.len().saturating_mul(max_mean);
    let mut words: Vec<u64> = Vec::new();
    let mut keys: Vec<(u64, u32, u32, u32)> = Vec::with_capacity(monomials.len());
    for (position, monomial) in monomials.iter().enumerate() {
        let start = words.len();
        let mut degree = 0u64;
        // `support` skips runs of zero exponents and yields the variables ascending.
        for (variable, exponent) in monomial.support() {
            degree += u64::from(exponent);
            words.push(if reverse {
                (variable as u64) << 32 | u64::from(exponent)
            } else {
                u64::from(u32::MAX - variable as u32) << 32 | u64::from(exponent)
            });
        }
        if reverse {
            words[start..].reverse();
        }
        if words.len() > budget {
            return None;
        }
        let start = u32::try_from(start).expect("too many nonzero exponents to sort");
        let len = words.len() as u32 - start;
        keys.push((degree, start, len, position as u32));
    }
    assert!(
        u32::try_from(words.len()).is_ok(),
        "too many nonzero exponents to sort"
    );
    let list = |start: u32, len: u32| &words[start as usize..(start + len) as usize];
    keys.sort_unstable_by(|&(da, sa, la, _), &(db, sb, lb, _)| {
        #[cfg(feature = "research-wide-ring")]
        crate::grobner::wide_census::count(crate::grobner::wide_census::Event::SortKeyCompares, 1);
        db.cmp(&da).then_with(|| {
            if reverse {
                list(sa, la).cmp(list(sb, lb))
            } else {
                list(sb, lb).cmp(list(sa, la))
            }
        })
    });
    Some(keys.into_iter().map(|key| key.3).collect())
}

/// Sorts `(index, value)` pairs by index. The indices must be distinct.
pub(crate) fn sort_entries<I: Copy + Ord, T>(entries: &mut [(I, T)]) {
    entries.sort_unstable_by_key(|entry| entry.0);
}

/// The positions of `keys` in ascending key order, equal keys in their given order.
pub(crate) fn positions_by_key(keys: &[(u8, usize)]) -> Vec<usize> {
    let mut positions: Vec<usize> = (0..keys.len()).collect();
    positions.sort_by_key(|&position| keys[position]);
    positions
}

/// Sorts `items` ascending by a monomial computed once for each, equal monomials in their given
/// order.
pub(crate) fn sort_by_monomial_ascending<const N: usize, T>(
    items: &mut [T],
    order: MonomialOrder,
    key: impl Fn(&T) -> Monomial<N>,
) {
    sort_by_monomial(items, order, key, sort_keys_ascending);
}

/// As [`sort_by_monomial_ascending`], descending. Equal monomials still keep their given order.
pub(crate) fn sort_by_monomial_descending<const N: usize, T>(
    items: &mut [T],
    order: MonomialOrder,
    key: impl Fn(&T) -> Monomial<N>,
) {
    sort_by_monomial(items, order, key, sort_keys_descending);
}

fn sort_keys_ascending<const N: usize>(keys: &mut [(Monomial<N>, u32)], order: MonomialOrder) {
    keys.sort_unstable_by(|a, b| order.cmp(&a.0, &b.0).then_with(|| a.1.cmp(&b.1)));
}

fn sort_keys_descending<const N: usize>(keys: &mut [(Monomial<N>, u32)], order: MonomialOrder) {
    keys.sort_unstable_by(|a, b| order.cmp(&b.0, &a.0).then_with(|| a.1.cmp(&b.1)));
}

fn sort_by_monomial<const N: usize, T>(
    items: &mut [T],
    order: MonomialOrder,
    key: impl Fn(&T) -> Monomial<N>,
    sort_keys: fn(&mut [(Monomial<N>, u32)], MonomialOrder),
) {
    if items.len() < 2 {
        return;
    }
    assert!(u32::try_from(items.len()).is_ok(), "too many items to sort");
    let mut keys: Vec<(Monomial<N>, u32)> = items.iter().map(key).zip(0..).collect();
    sort_keys(&mut keys, order);
    let mut source: Vec<u32> = keys.into_iter().map(|(_, index)| index).collect();
    permute(items, &mut source);
}

/// Moves `items[source[i]]` to position `i`, one cycle at a time. Overwrites `source`.
fn permute<T>(items: &mut [T], source: &mut [u32]) {
    for start in 0..source.len() {
        let mut position = start;
        loop {
            let from = source[position] as usize;
            source[position] = position as u32;
            if from == start {
                break;
            }
            items.swap(position, from);
            position = from;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, Rng, SeedableRng};

    const ORDERS: [MonomialOrder; 3] = [
        MonomialOrder::Lexicographic,
        MonomialOrder::GradedLexicographic,
        MonomialOrder::GradedReverseLexicographic,
    ];

    /// Monomials from a small box, so that long inputs repeat some.
    fn sample(rng: &mut StdRng, len: usize) -> Vec<Monomial<3>> {
        (0..len)
            .map(|_| Monomial::new(&[0; 3].map(|_: u32| rng.gen_range(0..5))))
            .collect()
    }

    fn distinct(mut monomials: Vec<Monomial<3>>) -> Vec<Monomial<3>> {
        let mut seen = std::collections::HashSet::new();
        monomials.retain(|m| seen.insert(*m));
        monomials
    }

    /// #1941: the indexed term sort orders distinct terms exactly as the comparator sort does at 3
    /// and 40 variables under every order, with mostly-equal degrees so the tie-break decides.
    #[test]
    fn test_the_indexed_term_sort_matches_the_comparator_sort() {
        fn check<const N: usize>(rng: &mut StdRng, order: MonomialOrder) {
            for len in [0, 1, 2, 3, 17, 64, 500] {
                let mut monomials: Vec<Monomial<N>> = (0..len)
                    .map(|_| {
                        Monomial::new(&[0; N].map(|_: u32| match rng.gen_range(0..8) {
                            0 => 1,
                            1 => 2,
                            _ => 0,
                        }))
                    })
                    .collect();
                let mut seen = std::collections::HashSet::new();
                monomials.retain(|m| seen.insert(*m));
                let terms: Vec<(Monomial<N>, u64)> = monomials.into_iter().zip(0..).collect();
                let mut expected = terms.clone();
                sort_terms_descending(&mut expected, order);
                let mut indexed = terms;
                sort_terms_descending_indexed(&mut indexed, order);
                assert_eq!(
                    indexed,
                    expected,
                    "{N} variables, {len} terms, {}",
                    order.name()
                );
            }
        }
        let mut rng = StdRng::seed_from_u64(1941);
        for order in ORDERS {
            check::<3>(&mut rng, order);
            check::<40>(&mut rng, order);
        }
    }

    /// #1916: the columns come out in the comparator sort's order with their handles, in a narrow
    /// ring, in wide ones where support keys serve, and under lex where they decline.
    #[test]
    fn test_columns_descending_match_the_comparator_sort() {
        fn check<const N: usize>(rng: &mut StdRng, order: MonomialOrder) {
            for len in [0, 1, 2, 17, 500] {
                let mut monomials: Vec<Monomial<N>> = (0..len)
                    .map(|_| {
                        let mut exponents = [0u32; N];
                        for _ in 0..rng.gen_range(0..4) {
                            exponents[rng.gen_range(0..N)] += rng.gen_range(1..3);
                        }
                        Monomial::new(&exponents)
                    })
                    .collect();
                let mut seen = std::collections::HashSet::new();
                monomials.retain(|m| seen.insert(*m));
                let mut expected: Vec<_> = monomials.iter().copied().zip(0u32..).collect();
                sort_handles_descending(&mut expected, order);
                assert_eq!(
                    columns_descending(&monomials, order),
                    expected,
                    "{N} variables, {len} columns, {}",
                    order.name()
                );
            }
        }
        let mut rng = StdRng::seed_from_u64(1916);
        for order in ORDERS {
            check::<3>(&mut rng, order);
            check::<40>(&mut rng, order);
            check::<300>(&mut rng, order);
        }
    }

    /// #2262: the support-keyed order is the comparator sort's order at 32, 40 and 300 variables
    /// under both graded orders, with low degrees so ties decide, and it declines lex and a
    /// narrower ring.
    #[test]
    fn test_the_support_order_matches_the_comparator_sort() {
        fn check<const N: usize>(rng: &mut StdRng, order: MonomialOrder) {
            for len in [0, 1, 2, 3, 17, 64, 500] {
                let mut monomials: Vec<Monomial<N>> = (0..len)
                    .map(|_| {
                        let mut exponents = [0u32; N];
                        for _ in 0..rng.gen_range(0..4) {
                            exponents[rng.gen_range(0..N)] += rng.gen_range(1..3);
                        }
                        Monomial::new(&exponents)
                    })
                    .collect();
                let mut seen = std::collections::HashSet::new();
                monomials.retain(|m| seen.insert(*m));
                let mut expected = monomials.clone();
                sort_monomials_descending(&mut expected, order);
                let references: Vec<&Monomial<N>> = monomials.iter().collect();
                let positions = positions_descending_by_support(&references, order)
                    .expect("a graded order in a wide ring");
                let sorted: Vec<Monomial<N>> =
                    positions.iter().map(|&p| monomials[p as usize]).collect();
                assert_eq!(
                    sorted,
                    expected,
                    "{N} variables, {len} terms, {}",
                    order.name()
                );
            }
        }
        let mut rng = StdRng::seed_from_u64(2262);
        for order in [
            MonomialOrder::GradedLexicographic,
            MonomialOrder::GradedReverseLexicographic,
        ] {
            check::<32>(&mut rng, order);
            check::<40>(&mut rng, order);
            check::<300>(&mut rng, order);
        }
        let one = Monomial::<40>::new(&[1; 40]);
        assert!(positions_descending_by_support(&[&one], MonomialOrder::Lexicographic).is_none());
        // Dense supports: past the mean the keys are declined.
        let dense: Vec<Monomial<40>> = (0..9u32)
            .map(|i| {
                let mut exponents = [0u32; 40];
                exponents[..5].fill(1 + i);
                Monomial::new(&exponents)
            })
            .collect();
        let dense: Vec<&Monomial<40>> = dense.iter().collect();
        assert!(
            positions_descending_by_support(&dense, MonomialOrder::GradedLexicographic).is_none()
        );
        let narrow = Monomial::<31>::new(&[1; 31]);
        assert!(
            positions_descending_by_support(&[&narrow], MonomialOrder::GradedLexicographic)
                .is_none()
        );
    }

    /// #1941: below the width gate the keyed sort still orders terms as the comparator sort
    /// does, so the gate changes speed only, and it declines lex with the terms untouched.
    #[test]
    fn test_the_keyed_term_sort_matches_the_comparator_sort_below_the_gate() {
        let mut rng = StdRng::seed_from_u64(19411);
        for order in ORDERS {
            for len in [0, 1, 2, 30, 120] {
                let terms: Vec<(Monomial<3>, u64)> = distinct(sample(&mut rng, len))
                    .into_iter()
                    .zip(0..)
                    .collect();
                let mut expected = terms.clone();
                sort_terms_descending(&mut expected, order);
                let mut keyed = terms.clone();
                let took = sort_terms_descending_keyed(&mut keyed, order);
                assert_eq!(took, order != MonomialOrder::Lexicographic);
                assert_eq!(
                    keyed,
                    if took { expected } else { terms },
                    "{}",
                    order.name()
                );
            }
        }
    }

    /// #1941: the indexed leading-monomial scan, and its keyed form below the gate, find the
    /// comparator's maximum at 3 and 40 variables under every order, and nothing in an empty set.
    #[test]
    fn test_the_indexed_largest_monomial_matches_the_comparator() {
        fn check<const N: usize>(rng: &mut StdRng, order: MonomialOrder) {
            for len in [1, 2, 9, 200] {
                let mut monomials: Vec<Monomial<N>> = (0..len)
                    .map(|_| Monomial::new(&[0; N].map(|_: u32| rng.gen_range(0..6) / 4)))
                    .collect();
                let mut seen = std::collections::HashSet::new();
                monomials.retain(|m| seen.insert(*m));
                let expected = monomials.iter().max_by(|a, b| order.cmp(a, b)).unwrap();
                let got = largest_monomial_indexed(monomials.iter(), order).unwrap();
                assert_eq!(got, expected, "{N}, {len} monomials, {}", order.name());
                if let Some(tie) = equal_degree_tie::<N>(order) {
                    let keyed = largest_monomial_keyed(monomials.iter(), tie).unwrap();
                    assert_eq!(keyed, expected, "{N}, {len} monomials, {}", order.name());
                }
            }
            assert!(largest_monomial_indexed(std::iter::empty::<&Monomial<N>>(), order).is_none());
        }
        let mut rng = StdRng::seed_from_u64(19410);
        for order in ORDERS {
            check::<3>(&mut rng, order);
            check::<40>(&mut rng, order);
        }
    }

    #[test]
    fn test_keyed_sorts_match_a_stable_sort_with_ties() {
        let mut rng = StdRng::seed_from_u64(1546);
        for order in ORDERS {
            for len in [0, 1, 2, 3, 20, 21, 64, 300] {
                let items: Vec<(Monomial<3>, usize)> =
                    sample(&mut rng, len).into_iter().zip(0..).collect();

                let (mut got, mut expected) = (items.clone(), items.clone());
                sort_by_monomial_ascending(&mut got, order, |item| item.0);
                expected.sort_by(|a, b| order.cmp(&a.0, &b.0));
                assert_eq!(got, expected, "ascending, {len} items, {}", order.name());

                let (mut got, mut expected) = (items.clone(), items);
                sort_by_monomial_descending(&mut got, order, |item| item.0);
                expected.sort_by(|a, b| order.cmp(&b.0, &a.0));
                assert_eq!(got, expected, "descending, {len} items, {}", order.name());
            }
        }
    }

    #[test]
    fn test_monomial_sorts_match_the_order() {
        let mut rng = StdRng::seed_from_u64(1547);
        for order in ORDERS {
            for len in [0, 1, 2, 30, 200] {
                let monomials = distinct(sample(&mut rng, len));
                let mut expected = monomials.clone();
                expected.sort_by(|a, b| order.cmp(b, a));

                let mut got = monomials.clone();
                sort_monomials_descending(&mut got, order);
                assert_eq!(got, expected);

                let positions = positions_descending(&monomials, order);
                let got: Vec<_> = positions.iter().map(|&p| monomials[p as usize]).collect();
                assert_eq!(got, expected);
                assert_eq!(positions_descending_packed(&monomials, order), positions);

                let carried: Vec<_> = positions
                    .iter()
                    .map(|&p| (monomials[p as usize], p))
                    .collect();
                let mut got: Vec<_> = monomials.iter().copied().zip(0u32..).collect();
                sort_handles_descending(&mut got, order);
                assert_eq!(got, carried);
                let mut got: Vec<_> = monomials.iter().copied().zip(0u32..).collect();
                sort_terms_descending(&mut got, order);
                assert_eq!(got, carried);

                let mut got = monomials;
                sort_monomials_ascending(&mut got, order);
                expected.reverse();
                assert_eq!(got, expected);
            }
        }
    }

    #[test]
    fn test_index_sorts() {
        let mut entries = vec![(7usize, 'c'), (1, 'a'), (4, 'b')];
        sort_entries(&mut entries);
        assert_eq!(entries, [(1, 'a'), (4, 'b'), (7, 'c')]);
        assert_eq!(
            positions_by_key(&[(1, 0), (0, 9), (1, 0), (0, 2), (0, 9)]),
            [3, 1, 4, 0, 2]
        );
        assert!(positions_by_key(&[]).is_empty());
    }

    /// #1800: the packed keys order as the order does, at the widest exponents that still pack,
    /// past them (the fallback), and at fourteen variables.
    #[test]
    fn test_packed_positions_match_the_order_at_every_width() {
        let mut rng = StdRng::seed_from_u64(1800);
        for order in ORDERS {
            for largest in [1u32, 2, 255, 256, 65_535, 1 << 20, u32::MAX] {
                let mut monomials: Vec<Monomial<14>> = (0..200)
                    .map(|_| {
                        Monomial::new(&[0; 14].map(|_: u32| match rng.gen_range(0..4) {
                            0 => largest,
                            1 => 0,
                            _ => rng.gen_range(0..=largest.min(3)),
                        }))
                    })
                    .collect();
                let mut seen = std::collections::HashSet::new();
                monomials.retain(|m| seen.insert(*m));
                assert_eq!(
                    positions_descending_packed(&monomials, order),
                    positions_descending(&monomials, order),
                    "{} with exponents to {largest}",
                    order.name()
                );
            }
        }
    }
}
