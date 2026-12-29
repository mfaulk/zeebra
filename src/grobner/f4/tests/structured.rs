use super::*;

// ---------------------------------------------------------------------------------------------
// M16-A: structured elimination.
// ---------------------------------------------------------------------------------------------

/// Structured and unstructured elimination produce the same new leading monomials, the same rank,
/// and the same span, on every batch of every corpus system under every order.
///
/// Replayed through `trace_batches`, so the matrices are the ones F4 really builds. Not exact
/// equality of the candidate *polynomials*: a row echelon form is not unique, and both paths
/// echelonize the same rows in different orders, so a pivot row can differ in the pivot columns to
/// the right of its own. What cannot differ is the set of pivot columns — it is determined by the
/// column ranks alone — and therefore the new leading monomials, nor the row space. Those are what
/// candidate extraction reads and what the next batch sees, and the uniqueness of a reduced
/// Gröbner basis turns them into the identical final answer.
#[test]
fn test_structured_elimination_agrees_batch_by_batch() {
    use crate::grobner::{f4::reduce_batch, trace_batches, ReductionStrategy};

    let unstructured = F4Options::baseline();
    let structured = F4Options {
        reduction: F4Reduction {
            strategy: ReductionStrategy::Structured,
            ..F4Reduction::baseline()
        },
        ..F4Options::baseline()
    };

    for order in ALL_ORDERS {
        for strings in corpus() {
            let generators = system(&strings);
            let (_, _, trace) =
                trace_batches(&generators, order, &unstructured).expect("within limits");

            for (index, batch) in trace.batches().iter().enumerate() {
                let context = format!("{:?} under {}: batch {}", strings, order.name(), index);
                let reference = reduce_batch(&batch.basis, &batch.pairs, order, &unstructured)
                    .expect("within limits");
                let actual = reduce_batch(&batch.basis, &batch.pairs, order, &structured)
                    .expect("within limits");

                let leads = |candidates: &[MultivariatePolynomial<3, F>]| -> Vec<_> {
                    candidates
                        .iter()
                        .map(|p| p.leading_monomial(order))
                        .collect()
                };
                assert_eq!(
                    leads(&actual.candidates),
                    leads(&reference.candidates),
                    "{}: different new leading monomials",
                    context
                );
                assert_eq!(
                    actual.statistics.elimination.rank, reference.statistics.elimination.rank,
                    "{}: different rank",
                    context
                );
                assert_eq!(
                    actual.statistics.elimination.zero_rows,
                    reference.statistics.elimination.zero_rows,
                    "{}: different dependencies",
                    context
                );

                // The two candidate sets span the same space over the batch's basis, each way
                // round, which is what makes the difference between them a change of
                // representation rather than of content.
                let basis_polynomials: Vec<MultivariatePolynomial<3, F>> = (0..batch.basis.len())
                    .map(|element| {
                        batch
                            .basis
                            .shifted_polynomial(element, &crate::Monomial::new(&[0, 0, 0]))
                    })
                    .collect();
                for (left, right) in [
                    (&actual.candidates, &reference.candidates),
                    (&reference.candidates, &actual.candidates),
                ] {
                    let mut modulus = basis_polynomials.clone();
                    modulus.extend(right.iter().cloned());
                    for candidate in left {
                        assert!(
                            candidate.normal_form(&modulus, order).is_zero(),
                            "{}: {} is not in the other path's span",
                            context,
                            candidate
                        );
                    }
                }

                assert_eq!(
                    actual.statistics.free_pivots, actual.statistics.reducer_rows,
                    "{}: the whole reducer block should have been free",
                    context
                );
                assert_eq!(
                    reference.statistics.free_pivots, 0,
                    "{}: the unstructured path reports no free pivot",
                    context
                );
            }
        }
    }
}

/// The same batch-by-batch agreement on the benchmark families, where the polynomials do diverge.
///
/// The three-variable corpus is small enough that the two echelon forms often coincide; these
/// instances are where they do not, so this is the test that would catch a structured path whose
/// candidates were wrong rather than merely differently represented.
#[test]
fn test_structured_elimination_agrees_batch_by_batch_on_the_benchmark_families() {
    use crate::grobner::{f4::reduce_batch, trace_batches, ReductionStrategy};
    type G = Zp2147483647;

    fn check<const N: usize>(
        name: &str,
        generators: &[MultivariatePolynomial<N, G>],
        order: MonomialOrder,
    ) {
        let unstructured = F4Options::baseline();
        let structured = F4Options {
            reduction: F4Reduction {
                strategy: ReductionStrategy::Structured,
                ..F4Reduction::baseline()
            },
            ..F4Options::baseline()
        };
        let (_, _, trace) = trace_batches(generators, order, &unstructured).expect("within limits");

        for (index, batch) in trace.batches().iter().enumerate() {
            let reference = reduce_batch(&batch.basis, &batch.pairs, order, &unstructured)
                .expect("within limits");
            let actual = reduce_batch(&batch.basis, &batch.pairs, order, &structured)
                .expect("within limits");

            let leads = |candidates: &[MultivariatePolynomial<N, G>]| -> Vec<_> {
                candidates
                    .iter()
                    .map(|p| p.leading_monomial(order))
                    .collect()
            };
            assert_eq!(
                leads(&actual.candidates),
                leads(&reference.candidates),
                "{} under {}: batch {}",
                name,
                order.name(),
                index
            );
            assert_eq!(
                actual.statistics.elimination.rank,
                reference.statistics.elimination.rank,
                "{} under {}: batch {}",
                name,
                order.name(),
                index
            );
        }
    }

    for order in ALL_ORDERS {
        check("cyclic-4", &cyclic::<4, G>(), order);
        check("katsura-4", &katsura::<4, G>(), order);
        check("katsura-5", &katsura::<5, G>(), order);
    }
}

/// `reduce_batch_rows` returns the same basis as the echelon route, on the corpus and in every
/// order.
///
/// The flag changes each batch's candidates — their tails are reduced — so this is not a tautology
/// the way a flag that only reorders work would be. What makes the bases equal anyway is that a
/// reduced Gröbner basis is determined by its leading monomials, which is the same argument
/// `interreduce_by_matrix` rests on.
#[test]
fn test_reducing_batch_rows_returns_the_same_basis_on_the_corpus() {
    // Named explicitly rather than taken from `default()`, which carries `reduce_batch_rows: true`
    // since #575 — a control inherited from the default would be the same arm twice.
    let echelon = F4Options {
        reduction: F4Reduction {
            reduce_batch_rows: false,
            ..F4Reduction::conventional()
        },
        ..F4Options::conventional()
    };
    let reduced = F4Options {
        reduction: F4Reduction {
            reduce_batch_rows: true,
            ..F4Reduction::conventional()
        },
        ..F4Options::conventional()
    };
    for order in ALL_ORDERS {
        for strings in corpus() {
            let f = system(&strings);
            let (expected, _) = f4_with_options(&f, order, &echelon).expect("within limits");
            let (actual, _) = f4_with_options(&f, order, &reduced).expect("within limits");
            assert_eq!(actual, expected, "{:?} under {}", strings, order.name());
        }
    }
}

/// The same equality on the benchmark families, which is where the two row forms actually diverge.
///
/// The three-variable corpus is small enough that a batch's echelon form is often already reduced;
/// these instances are where it is not, so this is the test that would catch a back-substitution
/// that corrupted a candidate rather than merely normalizing it. The final assertion pins that the
/// sweep reached such a batch, so the agreement cannot be vacuous.
#[test]
fn test_reducing_batch_rows_agrees_on_the_benchmark_families() {
    use crate::grobner::f4::reduce_batch;
    type G = Zp2147483647;

    // Named explicitly rather than taken from `default()`, which carries `reduce_batch_rows: true`
    // since #575 — a control inherited from the default would be the same arm twice.
    let echelon = F4Options {
        reduction: F4Reduction {
            reduce_batch_rows: false,
            ordered_row_insert: false,
            ..F4Reduction::conventional()
        },
        ..F4Options::conventional()
    };
    let reduced = F4Options {
        reduction: F4Reduction {
            reduce_batch_rows: true,
            ordered_row_insert: false,
            ..F4Reduction::conventional()
        },
        ..F4Options::conventional()
    };
    let mut tails_differed = 0usize;

    fn check<const N: usize>(
        name: &str,
        generators: &[MultivariatePolynomial<N, G>],
        order: MonomialOrder,
        echelon: &F4Options,
        reduced: &F4Options,
        tails_differed: &mut usize,
    ) {
        use crate::grobner::trace_batches;

        let (expected, _) = f4_with_options(generators, order, echelon).expect("within limits");
        let (actual, _) = f4_with_options(generators, order, reduced).expect("within limits");
        assert_eq!(actual, expected, "{} under {}", name, order.name());

        // Batch by batch: the selection must match exactly, and the tails are allowed to differ.
        let (_, _, trace) = trace_batches(generators, order, echelon).expect("within limits");
        for (index, batch) in trace.batches().iter().enumerate() {
            let left =
                reduce_batch(&batch.basis, &batch.pairs, order, echelon).expect("within limits");
            let right =
                reduce_batch(&batch.basis, &batch.pairs, order, reduced).expect("within limits");
            let leads = |candidates: &[MultivariatePolynomial<N, G>]| -> Vec<_> {
                candidates
                    .iter()
                    .map(|p| p.leading_monomial(order))
                    .collect()
            };
            assert_eq!(
                leads(&right.candidates),
                leads(&left.candidates),
                "{} under {}: batch {}",
                name,
                order.name(),
                index
            );
            if left.candidates != right.candidates {
                *tails_differed += 1;
            }
        }
    }

    for order in ALL_ORDERS {
        check(
            "cyclic-4",
            &cyclic::<4, G>(),
            order,
            &echelon,
            &reduced,
            &mut tails_differed,
        );
        check(
            "katsura-4",
            &katsura::<4, G>(),
            order,
            &echelon,
            &reduced,
            &mut tails_differed,
        );
        check(
            "katsura-5",
            &katsura::<5, G>(),
            order,
            &echelon,
            &reduced,
            &mut tails_differed,
        );
    }

    assert!(
        tails_differed > 0,
        "no batch in the sweep had a candidate whose tail the reduced form changed, so the \
         agreement above is vacuous and the families need to be larger"
    );
}

/// Structured elimination returns the baseline's basis on the benchmark systems, in every order.
#[test]
fn test_structured_elimination_agrees_on_the_benchmark_systems() {
    use crate::grobner::ReductionStrategy;
    type G = Zp2147483647;

    fn check<const N: usize>(
        name: &str,
        generators: &[MultivariatePolynomial<N, G>],
        order: MonomialOrder,
    ) {
        let (expected, _) =
            f4_with_options(generators, order, &F4Options::baseline()).expect("within limits");
        let (actual, statistics) = f4_with_options(
            generators,
            order,
            &F4Options {
                reduction: F4Reduction {
                    strategy: ReductionStrategy::Structured,
                    ..F4Reduction::baseline()
                },
                ..F4Options::baseline()
            },
        )
        .expect("within limits");

        assert_eq!(actual, expected, "{} under {}", name, order.name());
        assert_eq!(
            statistics.structured_batches,
            statistics.batches,
            "{} under {}: every batch should have taken the structured path",
            name,
            order.name()
        );
        assert!(
            statistics.free_pivots > 0,
            "{} under {}: no pivot was taken for free",
            name,
            order.name()
        );
    }

    for order in ALL_ORDERS {
        check("cyclic-4", &cyclic::<4, G>(), order);
        check("katsura-4", &katsura::<4, G>(), order);
        check("katsura-5", &katsura::<5, G>(), order);
    }
}

/// Structured elimination agrees with Buchberger, with a one-pair batch, and on degenerate input.
#[test]
fn test_structured_elimination_on_degenerate_batches() {
    use crate::grobner::ReductionStrategy;

    let cases: Vec<Vec<&str>> = vec![
        // No reducer row at all: the two halves cover their own lcm and nothing else reduces.
        vec!["x^2 + y", "x^2 + z"],
        // Reduces entirely to zero: relatively prime leading monomials.
        vec!["x^2 - 1", "y^3 - 1"],
        // Several pairs sharing an lcm.
        vec!["x^2 + y", "x^2 + z", "x^2 + y + z"],
        // Many reducer rows.
        vec!["x^3 - y", "x^2 - z", "x - y*z", "y^2 - 1"],
    ];

    for order in ALL_ORDERS {
        for strings in &cases {
            let generators = system(strings);
            let expected = buchberger(&generators, order);

            for max_pairs_per_batch in [None, Some(1), Some(2)] {
                let options = F4Options {
                    reduction: F4Reduction {
                        strategy: ReductionStrategy::Structured,
                        ..F4Reduction::baseline()
                    },
                    pairs: F4Pairs {
                        max_pairs_per_batch,
                        ..F4Pairs::baseline()
                    },
                    ..F4Options::baseline()
                };
                let (actual, _) =
                    f4_with_options(&generators, order, &options).expect("within limits");
                assert_eq!(
                    actual,
                    expected,
                    "{:?} under {} with {:?} pairs per batch",
                    strings,
                    order.name(),
                    max_pairs_per_batch
                );
            }
        }
    }
}

/// Every resource limit is still refused on the structured path, and reported as its own error.
#[test]
fn test_structured_elimination_enforces_the_budgets() {
    use crate::grobner::ReductionStrategy;

    let order = MonomialOrder::Lexicographic;
    let generators = system(&["x^3 - y", "x^2 - z", "x - y*z", "y^2 - 1"]);
    let structured = F4Options {
        reduction: F4Reduction {
            strategy: ReductionStrategy::Structured,
            ..F4Reduction::baseline()
        },
        ..F4Options::baseline()
    };

    assert!(matches!(
        f4_with_options(
            &generators,
            order,
            &F4Options {
                limits: F4Limits {
                    max_matrix_rows: 1,
                    ..structured.limits
                },
                ..structured.clone()
            }
        ),
        Err(F4Error::TooManyRows { limit: 1 })
    ));
    assert!(matches!(
        f4_with_options(
            &generators,
            order,
            &F4Options {
                limits: F4Limits {
                    max_matrix_columns: 1,
                    ..structured.limits
                },
                ..structured.clone()
            }
        ),
        Err(F4Error::TooManyColumns { limit: 1 })
    ));
    assert!(matches!(
        f4_with_options(
            &generators,
            order,
            &F4Options {
                limits: F4Limits {
                    max_live_nonzeros: 1,
                    ..structured.limits
                },
                ..structured.clone()
            }
        ),
        Err(F4Error::TooManyNonzeros { limit: 1, .. })
    ));
    assert!(f4_with_options(&generators, order, &structured).is_ok());

    // The byte budget, which is a different error from the entry budget even though both are
    // crossed by the same matrix.
    assert!(matches!(
        f4_with_options(
            &generators,
            order,
            &F4Options {
                limits: F4Limits {
                    max_live_bytes: 16,
                    ..structured.limits
                },
                ..structured.clone()
            }
        ),
        Err(F4Error::TooManyLiveBytes { limit: 16, .. })
    ));

    // #322, end to end: raising the entry budget while the byte budget stays tight must not
    // produce a refusal that names the entry budget. The caller who did this on a six-variable
    // corpus row was told "over the limit of 200000000" while the real ceiling was `max_live_bytes
    // / 16`, and the message pointed away from the cause.
    match f4_with_options(
        &generators,
        order,
        &F4Options {
            limits: F4Limits {
                max_live_nonzeros: 200_000_000,
                max_live_bytes: 16,
                ..structured.limits
            },
            ..structured.clone()
        },
    ) {
        Err(F4Error::TooManyLiveBytes { limit, .. }) => assert_eq!(limit, 16),
        other => panic!("expected the byte budget to be named, got {:?}", other),
    }
}

/// One entry budget admits 2.5x the memory over BN254 as over a 64-bit field; the byte budget does
/// not. M20-C.
///
/// The whole of the defect this limit exists for. The same system over two field widths performs
/// identical arithmetic and reaches an identical entry count — so an entry budget cannot
/// distinguish 320 MB from 800 MB, and the figures below are what it fails to see.
#[test]
fn test_the_byte_budget_is_what_makes_a_budget_mean_the_same_at_every_field_width() {
    use crate::fields::{Bn254Fr, Zp18446744073709551557};
    use std::mem::size_of;

    type Narrow = Zp18446744073709551557;

    let order = MonomialOrder::GradedReverseLexicographic;
    let unbounded = F4Options {
        limits: F4Limits {
            max_live_bytes: usize::MAX,
            ..F4Limits::default()
        },
        ..F4Options::conventional()
    };

    let (_, narrow) =
        f4_with_options(&katsura::<5, Narrow>(), order, &unbounded).expect("within limits");
    let (_, wide) =
        f4_with_options(&katsura::<5, Bn254Fr>(), order, &unbounded).expect("within limits");

    // Identical computations: the entry counts agree exactly, which is what makes the byte figures
    // comparable and the entry budget blind.
    assert_eq!(narrow.max_live_nonzeros, wide.max_live_nonzeros);
    assert!(narrow.max_live_nonzeros > 0);
    assert_eq!(narrow.bytes_per_entry, 16);
    assert_eq!(wide.bytes_per_entry, 40);
    assert_eq!(
        wide.peak_live_bytes() * 2,
        narrow.peak_live_bytes() * 5,
        "a wide entry is 2.5 narrow ones"
    );

    // A byte budget sized for the narrow computation's requirement admits it and refuses the
    // wide one. The requirement, not the peak: candidate finishing reserves against the same
    // allowance, and on katsura-5 its reservation is the larger of the two.
    let budget = F4Options {
        limits: F4Limits {
            max_live_bytes: narrow.live_entry_requirement() * narrow.bytes_per_entry,
            ..F4Limits::default()
        },
        ..F4Options::conventional()
    };
    assert!(f4_with_options(&katsura::<5, Narrow>(), order, &budget).is_ok());
    assert!(matches!(
        f4_with_options(&katsura::<5, Bn254Fr>(), order, &budget),
        Err(F4Error::TooManyLiveBytes { .. })
    ));

    // The entry budget at that same requirement admits both, because it cannot tell them apart.
    // This is the behaviour that was wrong, asserted so that it is not mistaken for the fix.
    let entries_only = F4Options {
        limits: F4Limits {
            max_live_nonzeros: narrow.live_entry_requirement(),
            max_live_bytes: usize::MAX,
            ..F4Limits::default()
        },
        ..F4Options::conventional()
    };
    assert!(f4_with_options(&katsura::<5, Narrow>(), order, &entries_only).is_ok());
    assert!(f4_with_options(&katsura::<5, Bn254Fr>(), order, &entries_only).is_ok());

    // The dense buffer the adaptive backend allocates is one row wide and is reported, not
    // budgeted — and it scales with the field width too.
    assert!(wide.max_dense_buffer_bytes >= size_of::<Bn254Fr>());
    assert_eq!(
        wide.max_dense_buffer_bytes,
        4 * narrow.max_dense_buffer_bytes
    );
    assert!(wide.max_estimated_bytes >= wide.peak_live_bytes());
}

/// `f4_reported` keeps the counters on the error path, where `f4_with_options` drops them. M21-C.
#[test]
fn test_reported_statistics_survive_a_crossed_budget() {
    let order = MonomialOrder::GradedReverseLexicographic;
    let system = katsura::<6, Zp2147483647>();

    // Enough batches to do real work, not enough to finish.
    let options = F4Options {
        limits: F4Limits {
            max_batches: Some(2),
            ..F4Limits::default()
        },
        ..F4Options::conventional()
    };

    let (result, statistics) = f4_reported(&system, order, &options);
    assert_eq!(result.unwrap_err(), F4Error::TooManyBatches { limit: 2 });

    // The whole point: the work done before the refusal is reported rather than lost.
    assert_eq!(statistics.batches, 2);
    assert!(statistics.max_matrix_rows > 0);
    assert!(statistics.max_matrix_columns > 0);
    assert!(statistics.max_live_nonzeros > 0);
    assert_eq!(statistics.bytes_per_entry, 16);
    assert_eq!(
        statistics.peak_live_bytes(),
        statistics.max_live_nonzeros * 16
    );

    // And `f4_with_options` reports none of it, which is why this entry point exists.
    assert!(f4_with_options(&system, order, &options).is_err());

    // The same options that succeed give the same statistics through either entry point, so the
    // diagnostic path is not a second implementation of the main loop.
    let unlimited = F4Options::conventional();
    let (reported_basis, reported) = f4_reported(&system, order, &unlimited);
    let (observed_basis, observed) =
        f4_with_options(&system, order, &unlimited).expect("within limits");
    assert_eq!(reported_basis.expect("within limits"), observed_basis);
    assert_eq!(reported, observed);
}

/// A crossed budget never yields a basis, whichever entry point asked. M21-C.
///
/// The hazard the plan names: a partial basis returned as though it were finished. It is
/// structurally impossible here — the basis and the error occupy the same `Result`, so there is no
/// value to hand back — and this pins that rather than trusting it.
#[test]
fn test_a_crossed_budget_yields_no_basis() {
    let order = MonomialOrder::GradedReverseLexicographic;
    let system = katsura::<6, Zp2147483647>();

    for options in [
        F4Options {
            limits: F4Limits {
                max_batches: Some(1),
                ..F4Limits::default()
            },
            ..F4Options::conventional()
        },
        F4Options {
            limits: F4Limits {
                max_live_nonzeros: 1,
                ..F4Limits::default()
            },
            ..F4Options::conventional()
        },
        F4Options {
            limits: F4Limits {
                max_live_bytes: 16,
                ..F4Limits::default()
            },
            ..F4Options::conventional()
        },
        F4Options {
            limits: F4Limits {
                max_matrix_rows: 1,
                ..F4Limits::default()
            },
            ..F4Options::conventional()
        },
    ] {
        let (result, statistics) = f4_reported(&system, order, &options);
        assert!(result.is_err(), "{:?} should not have finished", options);
        // Statistics are still structurally sound: nothing claims more than it did.
        assert!(statistics.elements_added <= statistics.pairs_reduced + system.len());
    }
}

/// A computation that builds no matrix still reports the field's entry size.
#[test]
fn test_bytes_per_entry_is_reported_without_a_matrix() {
    let order = MonomialOrder::GradedReverseLexicographic;
    let (basis, statistics) = f4_with_options::<3, F>(&[], order, &F4Options::conventional())
        .expect("the zero ideal is not a failure");
    assert!(basis.is_empty());
    assert_eq!(statistics.batches, 0);
    assert_eq!(statistics.bytes_per_entry, 16);
    assert_eq!(statistics.peak_live_bytes(), 0);
}

/// #1423: taking the first pair row at each lead no reducer holds as a pivot before the rest leaves
/// every batch's candidates unchanged, coefficient for coefficient, and spends fewer row operations.
///
/// The candidates are the reduced echelon form of one row space on the columns no input row leads,
/// which is unique, so reordering the pair rows may change only the work. The sweep must reach a
/// batch whose work it changed, or the agreement is vacuous.
#[test]
fn test_promoting_first_returns_the_same_candidates_batch_by_batch() {
    use crate::grobner::{f4::reduce_batch, trace_batches, ParallelForward};
    type G = Zp2147483647;

    let shipped = F4Options {
        parallel: F4Parallel {
            forward: ParallelForward::Serial,
            ..F4Parallel::default()
        },
        ..F4Options::conventional()
    };
    let promoted = F4Options {
        reduction: F4Reduction {
            promote_first: true,
            ..shipped.reduction
        },
        ..shipped.clone()
    };
    let mut operations = [0usize; 2];

    fn check<const N: usize>(
        name: &str,
        generators: &[MultivariatePolynomial<N, G>],
        order: MonomialOrder,
        shipped: &F4Options,
        promoted: &F4Options,
        operations: &mut [usize; 2],
    ) {
        let (expected, _) = f4_with_options(generators, order, shipped).expect("within limits");
        let (actual, _) = f4_with_options(generators, order, promoted).expect("within limits");
        assert_eq!(actual, expected, "{} under {}", name, order.name());

        let (_, _, trace) = trace_batches(generators, order, shipped).expect("within limits");
        for (index, batch) in trace.batches().iter().enumerate() {
            let left =
                reduce_batch(&batch.basis, &batch.pairs, order, shipped).expect("within limits");
            let right =
                reduce_batch(&batch.basis, &batch.pairs, order, promoted).expect("within limits");
            assert_eq!(
                right.candidates,
                left.candidates,
                "{} under {}: batch {}",
                name,
                order.name(),
                index
            );
            operations[0] += left.statistics.elimination.row_operations;
            operations[1] += right.statistics.elimination.row_operations;
        }
    }

    for order in ALL_ORDERS {
        check(
            "cyclic-5",
            &cyclic::<5, G>(),
            order,
            &shipped,
            &promoted,
            &mut operations,
        );
        check(
            "katsura-6",
            &katsura::<6, G>(),
            order,
            &shipped,
            &promoted,
            &mut operations,
        );
    }
    assert!(
        operations[1] < operations[0],
        "promoting first did not reduce the row operations ({operations:?}), so the sweep never \
         reached a batch it reorders"
    );
}

/// #1818: `uncounted_forward` leaves every batch's candidates and elimination statistics, and the
/// basis, exactly as they are with the switch off, at a 31-bit, a 64-bit and a 4-limb prime.
#[test]
fn test_uncounted_forward_changes_no_batch_and_no_statistic() {
    use crate::{
        fields::{Bn254Fr, Mersenne31, Zp18446744069414584321},
        grobner::{benchmark_systems::cyclic, f4::reduce_batch, trace_batches, ParallelForward},
    };

    fn check<const N: usize, G: FiniteField>(generators: &[MultivariatePolynomial<N, G>]) {
        let off = F4Options {
            parallel: F4Parallel {
                forward: ParallelForward::Serial,
                ..F4Parallel::default()
            },
            reduction: F4Reduction {
                uncounted_forward: false,
                ..F4Reduction::conventional()
            },
            ..F4Options::conventional()
        };
        let on = F4Options {
            reduction: F4Reduction {
                uncounted_forward: true,
                ..off.reduction
            },
            ..off.clone()
        };
        assert!(
            F4Options::conventional().reduction.uncounted_forward,
            "on at the preset"
        );
        let order = MonomialOrder::GradedReverseLexicographic;
        let (expected, _) = f4_with_options(generators, order, &off).expect("within limits");
        let (actual, _) = f4_with_options(generators, order, &on).expect("within limits");
        assert_eq!(actual, expected);
        let (_, _, trace) = trace_batches(generators, order, &off).expect("within limits");
        for (index, batch) in trace.batches().iter().enumerate() {
            let left = reduce_batch(&batch.basis, &batch.pairs, order, &off).expect("in limits");
            let right = reduce_batch(&batch.basis, &batch.pairs, order, &on).expect("in limits");
            assert_eq!(right.candidates, left.candidates, "batch {index}");
            assert_eq!(
                right.statistics.elimination, left.statistics.elimination,
                "batch {index}"
            );
        }
    }

    check(&katsura::<5, Mersenne31>());
    check(&cyclic::<5, Mersenne31>());
    check(&katsura::<5, Zp18446744069414584321>());
    check(&katsura::<4, Bn254Fr>());
}
