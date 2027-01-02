use super::*;
use crate::{
    fields::{Gf13Pow4, Zp2},
    grobner::{f4::checkpoint::f4_resumable, Gf2Elimination, ParallelForward, ParallelSymbolic},
};

// #2177 and #1941: both options change how terms reach the monic basis and never which basis is
// returned, so every system here must come back identical with them on, off, and combined.

/// The four combinations of `ordered_row_insert` and `indexed_term_sort` on top of `base`.
fn combinations(base: &F4Options) -> Vec<F4Options> {
    [(false, false), (true, false), (false, true), (true, true)]
        .into_iter()
        .map(|(ordered, indexed)| F4Options {
            reduction: F4Reduction {
                ordered_row_insert: ordered,
                indexed_term_sort: indexed,
                ..base.reduction
            },
            ..base.clone()
        })
        .collect()
}

/// Conventional F4 on one worker, or on eight for both the forward pass and the closure.
fn conventional_on(workers: usize) -> F4Options {
    let options = F4Options::conventional();
    if workers == 1 {
        return options;
    }
    F4Options {
        parallel: F4Parallel {
            forward: ParallelForward::Forced { workers },
            symbolic: ParallelSymbolic::Auto {
                max_workers: workers,
            },
        },
        ..options
    }
}

/// Every combination returns the off-off basis, at one and eight workers, under every order.
fn check_agrees<const N: usize, K: FiniteField>(
    system: &[MultivariatePolynomial<N, K>],
    orders: &[MonomialOrder],
    base: &F4Options,
) {
    for &order in orders {
        for workers in [1, 8] {
            let base = F4Options {
                parallel: conventional_on(workers).parallel,
                ..base.clone()
            };
            let all = combinations(&base);
            let (expected, off) = f4_with_options(system, order, &all[0]).expect("within limits");
            for options in &all[1..] {
                let (basis, statistics) =
                    f4_with_options(system, order, options).expect("within limits");
                let label = (order.name(), workers, options.reduction.ordered_row_insert);
                assert_eq!(basis, expected, "{label:?}");
                assert_eq!(statistics.elements_added, off.elements_added, "{label:?}");
                assert_eq!(statistics.inserted_terms, off.inserted_terms, "{label:?}");
                assert_eq!(statistics.max_terms, off.max_terms, "{label:?}");
                assert_eq!(statistics.peak_basis_elements, off.peak_basis_elements);
            }
        }
    }
}

/// A sparse chain over `W` variables with three-variable quadratic leads, like the AIR rows'.
fn wide_chain<const W: usize>() -> Vec<MultivariatePolynomial<W, Zp2147483647>> {
    let monomial = |pairs: &[(usize, u32)]| {
        let mut exponents = [0u32; W];
        for &(index, exponent) in pairs {
            exponents[index] += exponent;
        }
        Monomial::<W>::new(&exponents)
    };
    let c = |value: u64| Zp2147483647::new(value);
    let mut system: Vec<_> = (0..4)
        .map(|i| {
            MultivariatePolynomial::new(&[
                (monomial(&[(i, 2)]), c(1)),
                (monomial(&[((i + 1) % 4, 1), ((i + 2) % 4, 1)]), c(1)),
                (monomial(&[(i + 4, 1)]), c(3)),
                (Monomial::one(), c(i as u64 + 1)),
            ])
        })
        .collect();
    for j in 4..W {
        system.push(MultivariatePolynomial::new(&[
            (monomial(&[(j, 1)]), c(1)),
            (monomial(&[(j % 4, 1), ((j + 1) % 4, 1)]), c(2)),
            (Monomial::one(), c(j as u64)),
        ]));
    }
    system
}

/// #2177/#1941: narrow benchmark systems over a 31-bit prime, a small prime and an extension
/// field return the same basis, statistics and counts with the options on, off and combined.
#[test]
fn test_ordered_insert_and_indexed_sort_keep_narrow_bases() {
    let graded = [
        MonomialOrder::GradedReverseLexicographic,
        MonomialOrder::GradedLexicographic,
    ];
    let base = F4Options::conventional();
    check_agrees(&katsura::<5, Zp2147483647>(), &graded, &base);
    check_agrees(&cyclic::<5, Zp2147483647>(), &graded, &base);
    check_agrees(&katsura::<4, Zp7>(), &ALL_ORDERS, &base);
    check_agrees(&katsura::<4, Gf13Pow4>(), &ALL_ORDERS, &base);
    let point: Vec<Zp541> = (0..8).map(|i| Zp541::new(3 * i + 2)).collect();
    check_agrees(&planted::<8, Zp541>(&point), &graded, &base);
}

/// #2177/#1941: wide sparse chains at 40 and 64 variables, where the support mask is installed,
/// return the same basis with the options on, off and combined.
#[test]
fn test_ordered_insert_and_indexed_sort_keep_wide_bases() {
    let orders = [
        MonomialOrder::GradedReverseLexicographic,
        MonomialOrder::Lexicographic,
    ];
    check_agrees(&wide_chain::<40>(), &orders, &F4Options::conventional());
    check_agrees(
        &wide_chain::<64>(),
        &orders[..1],
        &F4Options::conventional(),
    );
}

/// #2262: wide sparse chains at 40 and 64 variables, and a dense quadratic control at 34, return
/// the same basis and statistics with the support-keyed setup sort on, with the indexed sort on
/// and off beneath it, under a graded order (where it serves) and under lex (where it declines).
#[test]
fn test_the_support_term_sort_keeps_the_basis() {
    fn check<const N: usize, K: FiniteField>(
        system: &[MultivariatePolynomial<N, K>],
        orders: &[MonomialOrder],
    ) {
        for &order in orders {
            for indexed in [false, true] {
                let with = |support: bool| F4Options {
                    reduction: F4Reduction {
                        indexed_term_sort: indexed,
                        support_term_sort: support,
                        ..F4Options::conventional().reduction
                    },
                    ..F4Options::conventional()
                };
                let (expected, off) = f4_with_options(system, order, &with(false)).expect("fits");
                let (basis, on) = f4_with_options(system, order, &with(true)).expect("fits");
                assert_eq!(basis, expected, "{} {indexed}", order.name());
                assert_eq!(on.batches, off.batches);
            }
        }
    }
    let orders = [
        MonomialOrder::GradedReverseLexicographic,
        MonomialOrder::GradedLexicographic,
        MonomialOrder::Lexicographic,
    ];
    check(&wide_chain::<40>(), &orders);
    check(&wide_chain::<64>(), &orders[..1]);
    // Dense: one generator with every monomial of degree at most two in 34 variables, beside
    // enough linear forms that the basis is small.
    let monomial = |pairs: &[usize]| {
        let mut exponents = [0u32; 34];
        for &index in pairs {
            exponents[index] += 1;
        }
        Monomial::<34>::new(&exponents)
    };
    let mut coefficient = 1u64;
    let mut next = || {
        coefficient = (coefficient * 7 + 3) % 1_000_003;
        Zp541::new(coefficient % 540 + 1)
    };
    let mut dense = vec![(Monomial::one(), next())];
    for i in 0..34 {
        dense.push((monomial(&[i]), next()));
        for j in i..34 {
            dense.push((monomial(&[i, j]), next()));
        }
    }
    let mut system = vec![MultivariatePolynomial::new(&dense)];
    system.extend((1..34).map(|i| {
        MultivariatePolynomial::new(&[
            (monomial(&[i]), Zp541::new(1)),
            (monomial(&[0]), Zp541::new(i as u64 + 1)),
        ])
    }));
    check(&system, &orders[..2]);
}

/// #2262, #2277: the option is on at every preset but the baseline, and clearing the field is
/// the way back.
#[test]
fn test_the_support_term_sort_is_on_at_every_preset_but_the_baseline() {
    for options in [
        F4Options::recommended(),
        F4Options::conventional(),
        F4Options::default(),
    ] {
        assert!(options.reduction.support_term_sort);
    }
    assert!(!F4Options::baseline().reduction.support_term_sort);
    let cleared = F4Options::default().configured(|options| {
        options.reduction.support_term_sort = false;
    });
    assert!(!cleared.reduction.support_term_sort);
}

/// #2177: over GF(2), where packed batches hand back polynomials and generic batches ordered
/// rows into the same run, the basis is the same under every packing rule.
#[test]
fn test_ordered_insert_keeps_the_basis_when_packed_and_generic_batches_mix() {
    let point: Vec<Zp2> = (0..10).map(|i| Zp2::new(i % 3 % 2)).collect();
    let system = planted::<10, Zp2>(&point);
    for rule in [
        Gf2Elimination::Generic,
        Gf2Elimination::Auto,
        Gf2Elimination::Packed,
    ] {
        let base = F4Options {
            reduction: F4Reduction {
                gf2_elimination: rule,
                ..F4Options::conventional().reduction
            },
            ..F4Options::conventional()
        };
        check_agrees(&system, &ALL_ORDERS, &base);
    }
}

/// #2177: a run stopped at every batch boundary and mid-batch with ordered rows on writes a
/// checkpoint of the same size as with them off, and resuming it reaches the same basis.
#[test]
fn test_ordered_insert_checkpoints_resume_to_the_same_basis() {
    let system = katsura::<4, Zp2147483647>();
    let order = MonomialOrder::GradedReverseLexicographic;
    let all = combinations(&F4Options::conventional());
    let (off, on) = (&all[0], &all[1]);
    let (expected, full) = f4_with_options(&system, order, off).expect("within limits");
    let stop = |options: &F4Options, limits: F4Limits| {
        let short = F4Options {
            limits,
            ..options.clone()
        };
        match f4_resumable(&system, order, &short, None).0 {
            Err(crate::grobner::f4::checkpoint::ResumableError::Stopped { checkpoint, .. }) => {
                checkpoint
            }
            other => panic!("expected a resumable stop, got {other:?}"),
        }
    };
    let mut limits: Vec<F4Limits> = (1..full.batches)
        .map(|batches| F4Limits {
            max_batches: Some(batches),
            ..off.limits
        })
        .collect();
    limits.extend((1..4).map(|extra| F4Limits {
        max_basis_elements: Some(system.len() + extra),
        ..off.limits
    }));
    for limit in limits {
        let (stopped_off, stopped_on) = (stop(off, limit), stop(on, limit));
        assert_eq!(stopped_on.basis_len(), stopped_off.basis_len(), "{limit:?}");
        let resumed = f4_resumable(&system, order, on, Some(&stopped_on)).0;
        assert_eq!(resumed.expect("resumes"), expected, "{limit:?}");
    }
}

/// #1916: the leads no other lead divides, the last of equal leads kept, are the ones the
/// quadratic full-width scan keeps, at a narrow width and at one the support mask folds.
#[test]
fn test_undivided_leads_match_the_full_width_scan() {
    fn reference<const N: usize>(leads: &[Monomial<N>]) -> Vec<bool> {
        let mut keep = vec![true; leads.len()];
        for i in 0..leads.len() {
            for j in 0..leads.len() {
                if i != j && keep[j] && crate::grobner::pairs::divides(&leads[j], &leads[i]) {
                    keep[i] = false;
                    break;
                }
            }
        }
        keep
    }
    fn check<const N: usize>(seed: u64) {
        let mut state = seed;
        let mut draw = |bound: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state % bound
        };
        for _ in 0..40 {
            let leads: Vec<Monomial<N>> = (0..1 + draw(60))
                .map(|_| {
                    let mut exponents = [0u32; N];
                    for _ in 0..1 + draw(3) {
                        // Five variables, so leads repeat and divide one another.
                        exponents[draw(N as u64) as usize % 5 * (N / 5).max(1) % N] +=
                            1 + draw(2) as u32;
                    }
                    Monomial::new(&exponents)
                })
                .collect();
            assert_eq!(
                crate::grobner::pairs::undivided_leads(&leads),
                reference(&leads)
            );
        }
    }
    check::<3>(0x9e37_79b9_7f4a_7c15);
    check::<140>(0xd1b5_4a32_d192_ed03);
    // Variables 2 and 130 fold onto one mask bit.
    let folded = [
        Monomial::<140>::univariate(2, 1),
        Monomial::<140>::univariate(130, 1),
        Monomial::<140>::univariate(2, 2),
        Monomial::<140>::univariate(2, 1),
    ];
    assert_eq!(
        crate::grobner::pairs::undivided_leads(&folded),
        [false, true, false, true]
    );
}

/// #1916: the setup run on a team of four, and on more workers than elements, returns the
/// serial setup's generators and monic basis, with every sort and both graded orders.
#[test]
fn test_the_team_setup_matches_the_serial_setup() {
    type Wide = MultivariatePolynomial<40, Zp2147483647>;
    let system: Vec<Wide> = (0..23usize)
        .map(|i| {
            let terms: Vec<(Monomial<40>, Zp2147483647)> = (0..=i % 7)
                .map(|j| {
                    let mut exponents = [0u32; 40];
                    exponents[(3 * i + 5 * j) % 40] += 1;
                    exponents[(i + 11 * j + 1) % 40] += 1 + (j as u32 % 2);
                    let coefficient = Zp2147483647::new((7 * i + 3 * j + 2) as u64);
                    (Monomial::new(&exponents), coefficient)
                })
                .collect();
            Wide::new(&terms)
        })
        .chain([Wide::zero()])
        .collect();
    for order in [
        MonomialOrder::GradedReverseLexicographic,
        MonomialOrder::GradedLexicographic,
        MonomialOrder::Lexicographic,
    ] {
        for indexed in [false, true] {
            let serial =
                super::super::normalized_generators_on(&system, order, indexed, 1, &|| false)
                    .expect("never stopped");
            for workers in [4, 64] {
                let team = super::super::normalized_generators_on(
                    &system,
                    order,
                    indexed,
                    workers,
                    &|| false,
                )
                .expect("never stopped");
                assert_eq!(team, serial, "{} at {workers} workers", order.name());
                for support in [false, true] {
                    let expected =
                        MonicBasis::new_timed(&serial, order, indexed, support, false, 1).0;
                    let built =
                        MonicBasis::new_timed(&serial, order, indexed, support, false, workers).0;
                    assert_eq!(built, expected, "{} at {workers} workers", order.name());
                }
            }
            assert!(
                super::super::normalized_generators_on(&system, order, indexed, 4, &|| true)
                    .is_none(),
                "a stop is honoured on a team"
            );
        }
    }
}

/// #2754: under lex `F4Reduction::minimal_reducers` is inert, the same basis and statistics: there a
/// `G_min` reducer's tail multiplied this chain's closure past 20,000 rows.
#[test]
fn test_minimal_reducers_are_inert_under_lex() {
    let lex = |reducers: bool| {
        let mut options = F4Options::conventional();
        options.reduction.minimal_reducers = reducers;
        f4_with_options(&wide_chain::<40>(), MonomialOrder::Lexicographic, &options)
            .expect("within limits")
    };
    assert_eq!(lex(true), lex(false));
}
