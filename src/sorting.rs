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
    monomials.sort_unstable_by(|a, b| order.cmp(&b.0, &a.0));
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

/// Sorts a polynomial's terms descending by monomial. The monomials must be distinct.
pub(crate) fn sort_terms_descending<const N: usize, F>(
    terms: &mut [(Monomial<N>, F)],
    order: MonomialOrder,
) {
    if !sort_terms_descending_keyed(terms, order) {
        terms.sort_unstable_by(|a, b| order.cmp(&b.0, &a.0));
    }
}

/// #1941: under a graded order, sorts `terms` descending by computing each term's degree once,
/// sorting positions on (degree, the order's equal-degree tie-break) and permuting once. The
/// comparator sort sums both operands' exponents on every comparison and moves whole terms; at
/// 612 variables that was most of preparing the AIR chain's basis
/// (`docs/research/1941-keyed-term-sort.md`). The order produced is the same, since the key is
/// the order's own definition. Returns `false`, sorting nothing, under any other order.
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

/// The largest of `monomials` under `order`, `None` if there are none. Under a graded order each
/// monomial's degree is summed once, rather than both operands' on every comparison (#1941).
pub(crate) fn largest_monomial<'a, const N: usize>(
    monomials: impl IntoIterator<Item = &'a Monomial<N>>,
    order: MonomialOrder,
) -> Option<&'a Monomial<N>> {
    let mut monomials = monomials.into_iter();
    let Some(tie) = equal_degree_tie::<N>(order) else {
        return monomials.max_by(|a, b| order.cmp(a, b));
    };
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

    /// #1941: the degree-keyed index sort orders terms exactly as the comparator sort does, at
    /// 3 and 40 variables, with many equal degrees (exponents 0 to 2, mostly zero) so that the
    /// tie-break carries most comparisons, under every order it takes and one it declines.
    #[test]
    fn test_the_keyed_term_sort_matches_the_comparator_sort() {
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
                expected.sort_by(|a, b| order.cmp(&b.0, &a.0));

                let mut keyed = terms.clone();
                let took = sort_terms_descending_keyed(&mut keyed, order);
                assert_eq!(took, order != MonomialOrder::Lexicographic);
                if took {
                    assert_eq!(keyed, expected, "{N} variables, {len} terms, {}", order.name());
                }
                let mut shipped = terms;
                sort_terms_descending(&mut shipped, order);
                assert_eq!(shipped, expected, "{N} variables, {len} terms, {}", order.name());
            }
        }
        let mut rng = StdRng::seed_from_u64(1941);
        for order in ORDERS {
            check::<3>(&mut rng, order);
            check::<40>(&mut rng, order);
        }
    }

    /// #1941: the degree-keyed leading-term scan finds the comparator's maximum.
    #[test]
    fn test_the_keyed_leading_term_matches_the_comparator() {
        let mut rng = StdRng::seed_from_u64(19410);
        for order in ORDERS {
            for len in [1, 2, 9, 200] {
                let mut monomials: Vec<Monomial<40>> = (0..len)
                    .map(|_| Monomial::new(&[0; 40].map(|_: u32| rng.gen_range(0..6) / 4)))
                    .collect();
                let mut seen = std::collections::HashSet::new();
                monomials.retain(|m| seen.insert(*m));
                let expected = monomials.iter().max_by(|a, b| order.cmp(a, b)).unwrap();
                let got = largest_monomial(monomials.iter(), order).unwrap();
                assert_eq!(got, expected, "{len} monomials, {}", order.name());
            }
        }
        assert!(largest_monomial(std::iter::empty::<&Monomial<40>>(), ORDERS[2]).is_none());
    }

    /// #1941 crossover read (temporary): comparator sort against the keyed sort, and the
    /// comparator scan against `largest_monomial`, across widths. Run with
    /// `cargo test --release --lib sorting::tests::crossover -- --ignored --nocapture`.
    #[test]
    #[ignore]
    fn crossover() {
        fn read<const N: usize>(order: MonomialOrder, terms: usize, support: usize) {
            let mut rng = StdRng::seed_from_u64(1941 + N as u64);
            let polys: Vec<Vec<(Monomial<N>, u64)>> = (0..64)
                .map(|_| {
                    let mut seen = std::collections::HashSet::new();
                    let mut out = Vec::new();
                    while out.len() < terms {
                        let mut e = [0u32; N];
                        for _ in 0..rng.gen_range(0..=support) {
                            e[rng.gen_range(0..N)] += 1;
                        }
                        let m = Monomial::new(&e);
                        if seen.insert(m) {
                            out.push((m, out.len() as u64));
                        }
                    }
                    out
                })
                .collect();
            let time = |f: &dyn Fn(&mut Vec<(Monomial<N>, u64)>)| {
                let mut best = f64::MAX;
                for _ in 0..7 {
                    let mut work = polys.clone();
                    let t = std::time::Instant::now();
                    for p in work.iter_mut() {
                        f(p);
                    }
                    best = best.min(t.elapsed().as_secs_f64());
                    std::hint::black_box(&work);
                }
                best
            };
            let old = time(&|p| p.sort_by(|a, b| order.cmp(&b.0, &a.0)));
            let new = time(&|p| {
                sort_terms_descending_keyed(p, order);
            });
            let scan_old = time(&|p| {
                std::hint::black_box(p.iter().map(|t| &t.0).max_by(|a, b| order.cmp(a, b)));
            });
            let scan_new = time(&|p| {
                std::hint::black_box(largest_monomial(p.iter().map(|t| &t.0), order));
            });
            println!(
                "{{\"n\":{N},\"order\":\"{}\",\"terms\":{terms},\"support\":{support},\"sort_old_s\":{old:.6},\"sort_new_s\":{new:.6},\"sort_ratio\":{:.3},\"scan_old_s\":{scan_old:.6},\"scan_new_s\":{scan_new:.6},\"scan_ratio\":{:.3}}}",
                order.name(),
                old / new,
                scan_old / scan_new
            );
        }
        for order in [MonomialOrder::GradedReverseLexicographic, MonomialOrder::GradedLexicographic] {
            for (terms, support) in [(16, 2), (400, 3)] {
                read::<3>(order, terms.min(9), support);
                read::<6>(order, terms.min(27), support);
                read::<8>(order, terms, support);
                read::<11>(order, terms, support);
                read::<16>(order, terms, support);
                read::<24>(order, terms, support);
                read::<32>(order, terms, support);
                read::<48>(order, terms, support);
                read::<64>(order, terms, support);
                read::<128>(order, terms, support);
                read::<314>(order, terms, support);
                read::<612>(order, terms, support);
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
