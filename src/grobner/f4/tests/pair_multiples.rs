use super::*;

/// The two halves of every pair in `pairs`, as `(basis_index, multiplier)` identities.
fn seed_identities<const N: usize>(
    preprocessed: &Preprocessed<N>,
) -> Vec<(usize, crate::Monomial<N>)> {
    preprocessed
        .rows
        .iter()
        .filter(|row| {
            matches!(
                row.kind,
                super::super::symbolic::RowKind::PairComponent { .. }
            )
        })
        .map(|row| (row.basis_index, row.multiplier))
        .collect()
}

/// `Distinct` keeps one copy of each repeated pair multiple and leaves the columns, the leads and
/// every distinct seed identity exactly as `Every` has them.
#[test]
fn test_distinct_pair_multiples_drop_only_identical_seeds() {
    use super::super::{symbolic::symbolic_preprocessing_seeded, PairMultiples, ReducerSelection};

    let order = MonomialOrder::GradedReverseLexicographic;
    let input = system(&["x^2 + y", "x*y + z", "y^2 + x"]);
    let basis = MonicBasis::new(&input, order);
    let a = CriticalPair::new(&input, 0, 1, order);
    let b = CriticalPair::new(&input, 0, 2, order);
    let pairs = [a.clone(), a, b];
    let run = |multiples| {
        symbolic_preprocessing_seeded(
            &basis,
            &pairs,
            usize::MAX,
            ReducerSelection::FirstApplicable,
            &mut ReducerCache::disabled(),
            multiples,
        )
        .unwrap()
    };
    let every = run(PairMultiples::Every);
    let distinct = run(PairMultiples::Distinct);

    let every_seeds = seed_identities(&every);
    let distinct_seeds = seed_identities(&distinct);
    assert_eq!(every_seeds.len(), 2 * pairs.len());
    let unique: HashSet<_> = every_seeds.iter().cloned().collect();
    assert_eq!(distinct_seeds.len(), unique.len());
    assert_eq!(
        distinct_seeds.iter().cloned().collect::<HashSet<_>>(),
        unique
    );
    assert_eq!(
        distinct.counts.pair_multiples_removed,
        every_seeds.len() - unique.len()
    );
    assert_eq!(every.counts.pair_multiples_removed, 0);
    assert_eq!(distinct.monomials, every.monomials);
    assert_eq!(
        distinct.leading_monomials.iter().collect::<HashSet<_>>(),
        every.leading_monomials.iter().collect::<HashSet<_>>()
    );
}

/// Equal leading monomials from different basis elements are distinct identities and both stay.
#[test]
fn test_distinct_pair_multiples_keep_equal_leads_from_different_elements() {
    use super::super::{symbolic::symbolic_preprocessing_seeded, PairMultiples, ReducerSelection};

    let order = MonomialOrder::GradedReverseLexicographic;
    let input = system(&["x^2 + y", "x^2 + z", "x*y + 1"]);
    let basis = MonicBasis::new(&input, order);
    let pairs = [
        CriticalPair::new(&input, 0, 1, order),
        CriticalPair::new(&input, 1, 2, order),
    ];
    let distinct = symbolic_preprocessing_seeded(
        &basis,
        &pairs,
        usize::MAX,
        ReducerSelection::FirstApplicable,
        &mut ReducerCache::disabled(),
        PairMultiples::Distinct,
    )
    .unwrap();
    let seeds = seed_identities(&distinct);
    assert_eq!(seeds.len(), 4, "{seeds:?}");
    assert_eq!(distinct.counts.pair_multiples_removed, 0);
}

/// The row budget counts retained rows only, and refuses exactly one row short of the need.
#[test]
fn test_distinct_pair_multiples_respect_the_exact_row_budget() {
    use super::super::{symbolic::symbolic_preprocessing_seeded, PairMultiples, ReducerSelection};

    let order = MonomialOrder::Lexicographic;
    let input = system(&["x^2 + y", "x*y + z", "y^2 + x"]);
    let basis = MonicBasis::new(&input, order);
    let pair = CriticalPair::new(&input, 0, 1, order);
    let pairs = [pair.clone(), pair];
    let run = |max_rows| {
        symbolic_preprocessing_seeded(
            &basis,
            &pairs,
            max_rows,
            ReducerSelection::FirstApplicable,
            &mut ReducerCache::disabled(),
            PairMultiples::Distinct,
        )
    };
    let needed = run(usize::MAX).unwrap().rows.len();
    assert!(run(needed).is_ok());
    assert!(run(needed - 1).is_err());
}

/// Pair-multiple deduplication is on by default and off in the frozen baseline.
#[test]
fn test_pair_multiples_default_is_distinct_and_baseline_is_every() {
    use super::super::PairMultiples;

    assert_eq!(
        F4Options::conventional().pairs.pair_multiples,
        PairMultiples::Distinct
    );
    assert_eq!(
        F4Options::conventional().pairs.pair_multiples,
        PairMultiples::Distinct
    );
    assert_eq!(
        F4Options::baseline().pairs.pair_multiples,
        PairMultiples::Every
    );
}

/// Deduplicating pair multiples leaves the reduced basis unchanged, removes rows on the benchmark
/// families, and reports what it removed; `Every` removes nothing.
#[test]
fn test_pair_multiple_deduplication_preserves_the_basis_and_removes_rows() {
    use super::super::PairMultiples;
    type G = Zp2147483647;

    fn check<const N: usize>(name: &str, f: &[MultivariatePolynomial<N, G>]) -> usize {
        let mut removed = 0;
        for order in ALL_ORDERS {
            let run = |pair_multiples| {
                f4_with_options(
                    f,
                    order,
                    &F4Options {
                        pairs: F4Pairs {
                            pair_multiples,
                            ..F4Pairs::default()
                        },
                        ..F4Options::conventional()
                    },
                )
                .expect("within limits")
            };
            let (every, every_stats) = run(PairMultiples::Every);
            let (distinct, distinct_stats) = run(PairMultiples::Distinct);
            assert_eq!(distinct, every, "{name} under {}", order.name());
            assert_eq!(every_stats.pair_multiples_removed, 0);
            assert!(
                distinct_stats.max_matrix_rows <= every_stats.max_matrix_rows,
                "{name}"
            );
            removed += distinct_stats.pair_multiples_removed;
        }
        removed
    }
    let removed = check("katsura-5", &katsura::<5, G>()) + check("cyclic-5", &cyclic::<5, G>());
    assert!(removed > 0, "no duplicate pair multiple was ever removed");
}
