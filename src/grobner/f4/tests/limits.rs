use super::*;

/// Statistics are internally consistent, and account for every pair.
#[test]
fn test_statistics_are_consistent() {
    for order in ALL_ORDERS {
        let (basis, statistics) =
            f4_with_options(&katsura::<4, F>(), order, &F4Options::conventional())
                .expect("within limits");

        assert_eq!(
            statistics.pairs_considered,
            statistics.pairs_eliminated_by_product_criterion + statistics.pairs_reduced,
            "{}: every pair is either eliminated or reduced",
            order.name()
        );
        assert!(statistics.pairs_considered > 0, "{}", order.name());
        assert!(statistics.batches > 0, "{}", order.name());
        assert!(
            statistics.batches <= statistics.pairs_reduced,
            "{}: a batch holds at least one pair",
            order.name()
        );
        assert!(
            statistics.empty_batches <= statistics.batches,
            "{}",
            order.name()
        );
        assert!(
            basis.len() <= statistics.elements_added + katsura::<4, F>().len(),
            "{}: the basis cannot exceed what went in plus what was added",
            order.name()
        );
        // Every matrix the computation built fits inside the recorded maxima.
        assert!(statistics.max_matrix_rows > 0, "{}", order.name());
        assert!(statistics.max_matrix_columns > 0, "{}", order.name());
        assert!(
            statistics.max_live_nonzeros >= statistics.total_final_nonzeros / statistics.batches,
            "{}",
            order.name()
        );
    }
}

/// Zero reductions are concentrated into empty batches, which is the saving F4 exists for.
///
/// On katsura-5 under grevlex Buchberger reduces 49 S-polynomials and 39 of them give zero. F4
/// sees the same systems' worth of cancellation but pays for it in far fewer matrices.
#[test]
fn test_f4_absorbs_zero_reductions_into_fewer_matrices() {
    use crate::grobner::buchberger_with_statistics;

    let order = MonomialOrder::GradedReverseLexicographic;
    let f = katsura::<5, F>();

    let (_, classical) = buchberger_with_statistics(&f, order);
    let (_, f4_statistics) = f4_with_options(&f, order, &F4Options::conventional()).unwrap();

    assert!(classical.zero_reductions > 0, "the premise needs checking");
    assert!(
        f4_statistics.batches < classical.pairs_reduced,
        "F4 built {} matrices for {} reductions, so it batched nothing",
        f4_statistics.batches,
        classical.pairs_reduced
    );
}

/// Each overall resource limit is reported as its own error.
#[test]
fn test_resource_limits_are_reported() {
    let order = MonomialOrder::Lexicographic;
    let f = katsura::<4, F>();

    assert!(matches!(
        f4_with_options(
            &f,
            order,
            &F4Options {
                limits: F4Limits {
                    max_batches: Some(1),
                    ..F4Limits::default()
                },
                ..F4Options::conventional()
            }
        ),
        Err(F4Error::TooManyBatches { limit: 1 })
    ));

    assert!(matches!(
        f4_with_options(
            &f,
            order,
            &F4Options {
                limits: F4Limits {
                    max_basis_elements: Some(1),
                    ..F4Limits::default()
                },
                ..F4Options::conventional()
            }
        ),
        Err(F4Error::TooManyBasisElements { limit: 1, .. })
    ));

    assert!(matches!(
        f4_with_options(
            &f,
            order,
            &F4Options {
                limits: F4Limits {
                    max_matrix_rows: 1,
                    ..F4Limits::default()
                },
                ..F4Options::conventional()
            }
        ),
        Err(F4Error::TooManyRows { limit: 1, .. })
    ));

    assert!(matches!(
        f4_with_options(
            &f,
            order,
            &F4Options {
                limits: F4Limits {
                    max_live_nonzeros: 1,
                    ..F4Limits::default()
                },
                ..F4Options::conventional()
            }
        ),
        Err(F4Error::TooManyNonzeros { limit: 1, .. })
    ));

    // The same input succeeds under the defaults, so each failure is the limit and not the system.
    assert!(f4(&f, order).is_ok());
}

/// The basis-size limit applies to the generators supplied, not only to what F4 appends.
///
/// Regression test: the check lived only after a candidate was appended, so a system whose initial
/// basis already exceeded the limit returned successfully as long as no candidate was ever
/// produced. `<x, y>` under a limit of one is exactly that case — its only critical pair is
/// eliminated by the product criterion, so nothing is appended and nothing used to be checked —
/// and it returned the two-element basis `[x, y]`.
#[test]
fn test_basis_size_limit_covers_the_initial_generators() {
    for order in ALL_ORDERS {
        let f = system(&["x", "y"]);
        let options = F4Options {
            limits: F4Limits {
                max_basis_elements: Some(1),
                ..F4Limits::default()
            },
            ..F4Options::conventional()
        };
        assert_eq!(
            f4_with_options(&f, order, &options),
            Err(F4Error::TooManyBasisElements {
                elements: 2,
                limit: 1
            }),
            "{}",
            order.name()
        );

        // The same system is fine at a limit that covers it, and the basis really is the one the
        // limit was being compared against.
        let options = F4Options {
            limits: F4Limits {
                max_basis_elements: Some(2),
                ..F4Limits::default()
            },
            ..F4Options::conventional()
        };
        let (basis, _) = f4_with_options(&f, order, &options).expect("within limits");
        assert_eq!(basis, buchberger(&f, order), "{}", order.name());
        assert_eq!(basis.len(), 2);
    }
}

/// Duplicate and zero generators are normalized away before the basis size is judged.
#[test]
fn test_basis_size_limit_is_applied_after_normalization() {
    let order = MonomialOrder::Lexicographic;
    let zero = MultivariatePolynomial::<3, F>::zero();
    // Five generators, but only two survive deduplication and zero removal.
    let f = vec![
        parse("x"),
        parse("x"),
        zero.clone(),
        parse("y"),
        parse("3*y"),
    ];
    let options = F4Options {
        limits: F4Limits {
            max_basis_elements: Some(2),
            ..F4Limits::default()
        },
        ..F4Options::conventional()
    };
    assert!(
        f4_with_options(&f, order, &options).is_ok(),
        "the limit should see the normalized basis, not the raw input"
    );
}

/// The batch limit counts matrices actually built, not passes over the queue.
///
/// Regression test: the check sat at the top of the loop, before the product criterion ran, so a
/// limit of zero rejected any system with pending pairs even when every pair would be eliminated
/// without constructing a matrix. `{x^2 - 1, y^3 - 1, z^2 - 1}` has pairwise relatively prime
/// leading monomials, so it needs no matrices at all and must succeed at a limit of zero.
#[test]
fn test_batch_limit_counts_matrices_not_passes() {
    for order in ALL_ORDERS {
        let f = system(&["x^2 - 1", "y^3 - 1", "z^2 - 1"]);

        // Asserted for both configurations, because *which* criterion discards these pairs
        // depends on the configuration while the consequence — no matrix is built — does not.
        // Under the baseline, Buchberger's first criterion discards them after they are selected,
        // so `pairs_eliminated_by_product_criterion` counts them. Under the default,
        // Gebauer-Möller's criterion F discards them at insertion time and they are counted under
        // `criteria.gebauer_moller`; `product` deliberately keeps meaning what the preceding
        // milestone measured, so it stays zero. Either way `batches` is zero.
        for (label, base) in [
            ("baseline", F4Options::baseline()),
            ("default", F4Options::conventional()),
        ] {
            let options = F4Options {
                limits: F4Limits {
                    max_batches: Some(0),
                    ..base.limits
                },
                ..base
            };
            let (basis, statistics) = f4_with_options(&f, order, &options)
                .expect("a system needing no matrices should not need a batch budget");
            assert_eq!(statistics.batches, 0, "{} {}", order.name(), label);
            assert!(
                statistics.criteria.total() >= 3,
                "{} {}: the three pairs were not discarded",
                order.name(),
                label
            );
            assert_eq!(basis, buchberger(&f, order), "{} {}", order.name(), label);

            // A system that does need a matrix still hits the limit.
            let needs_a_matrix = system(&["x^2 + y", "x^2 + z"]);
            assert_eq!(
                f4_with_options(&needs_a_matrix, order, &options),
                Err(F4Error::TooManyBatches { limit: 0 }),
                "{} {}",
                order.name(),
                label
            );
        }

        // And under the baseline specifically, it really is the product criterion.
        let options = F4Options {
            limits: F4Limits {
                max_batches: Some(0),
                ..F4Limits::baseline()
            },
            ..F4Options::baseline()
        };
        let (_, statistics) = f4_with_options(&f, order, &options).expect("no matrices needed");
        assert!(
            statistics.pairs_eliminated_by_product_criterion >= 3,
            "{}",
            order.name()
        );
    }
}

/// An unsatisfiable batch size is an error, not a panic from inside the queue.
#[test]
fn test_zero_pairs_per_batch_is_rejected() {
    let order = MonomialOrder::Lexicographic;
    let options = F4Options {
        pairs: F4Pairs {
            max_pairs_per_batch: Some(0),
            ..F4Pairs::default()
        },
        ..F4Options::conventional()
    };
    assert!(matches!(
        f4_with_options(&katsura::<4, F>(), order, &options),
        Err(F4Error::InvalidOptions { .. })
    ));
    // Rejected before any work, so even the degenerate inputs report it rather than succeeding.
    assert!(matches!(
        f4_with_options(&system(&["x"]), order, &options),
        Err(F4Error::InvalidOptions { .. })
    ));
}

/// A limit that is never reached does not change the result.
#[test]
fn test_generous_limits_change_nothing() {
    let order = MonomialOrder::GradedReverseLexicographic;
    let f = katsura::<4, F>();
    let (expected, _) = f4_with_options(&f, order, &F4Options::conventional()).unwrap();

    let options = F4Options {
        limits: F4Limits {
            max_batches: Some(10_000),
            max_basis_elements: Some(10_000),
            max_matrix_rows: 10_000,
            max_matrix_columns: 10_000,
            max_live_nonzeros: 10_000_000,
            ..F4Limits::default()
        },
        pairs: F4Pairs {
            max_pairs_per_batch: Some(10_000),
            ..F4Pairs::default()
        },
        ..F4Options::conventional()
    };
    assert_eq!(f4_with_options(&f, order, &options).unwrap().0, expected);
}
