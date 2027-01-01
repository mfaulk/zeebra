use super::*;

// ---------------------------------------------------------------------------------------------
// The M16 option surface.
//
// A reduced Gröbner basis is unique for a given ideal and order, so every strategy selectable
// through `F4Options` is required to return the *identical* sequence of polynomials. These tests
// are what makes four concurrent optimization workstreams safe: whichever one changes what a
// configuration does, the configuration still has to agree with the baseline.
// ---------------------------------------------------------------------------------------------

/// Every configuration of the option surface returns the baseline's basis exactly.
///
/// Stated over the whole cross product rather than one option at a time, so that a pair of
/// optimizations which are each correct alone and wrong together is caught here rather than during
/// integration.
#[test]
fn test_every_configuration_agrees_with_the_baseline() {
    use crate::{
        grobner::{CacheMode, PairCriteria, ReducerSelection, ReductionStrategy},
        linalg::Backend,
    };

    let systems: Vec<Vec<MultivariatePolynomial<3, F>>> = vec![
        system(&["x^2 + y", "x^2 + z"]),
        system(&["x*z - y^2", "x^3 - z^2"]),
        system(&["x^3 - y", "x^2 - z", "x - y*z", "y^2 - 1"]),
        system(&["x^2 + y + 1", "y^2 + z + 2", "z^2 + x + 3"]),
    ];

    for order in ALL_ORDERS {
        for f in &systems {
            let (expected, _) =
                f4_with_options(f, order, &F4Options::baseline()).expect("within limits");

            for elimination in [Backend::Sparse, Backend::Dense, Backend::Adaptive] {
                for reduction in [
                    ReductionStrategy::Unstructured,
                    ReductionStrategy::Structured,
                ] {
                    for reducer_selection in ReducerSelection::ALL {
                        for reducer_cache in [CacheMode::Off, CacheMode::Count] {
                            for criteria in [
                                PairCriteria::NONE,
                                PairCriteria::PRODUCT_ONLY,
                                PairCriteria::ALL,
                            ] {
                                for pair_multiples in [
                                    super::super::PairMultiples::Every,
                                    super::super::PairMultiples::Distinct,
                                ] {
                                    let options = F4Options {
                                        reduction: F4Reduction {
                                            elimination,
                                            strategy: reduction,
                                            reducer_selection,
                                            reducer_cache,
                                            ..F4Reduction::baseline()
                                        },
                                        pairs: F4Pairs {
                                            criteria,
                                            pair_multiples,
                                            ..F4Pairs::baseline()
                                        },
                                        ..F4Options::baseline()
                                    };
                                    let (actual, _) =
                                        f4_with_options(f, order, &options).expect("within limits");
                                    assert_eq!(
                                        actual,
                                        expected,
                                        "{} under {:?}/{:?}/{:?}/{:?}/{:?}/{:?}",
                                        order.name(),
                                        elimination,
                                        reduction,
                                        reducer_selection,
                                        reducer_cache,
                                        criteria,
                                        pair_multiples
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// A criterion is sound exactly when enabling it does not change the basis.
///
/// Checked on the benchmark families, over all three orders, against `PairCriteria::NONE` — which
/// reduces every pair and so cannot be wrong for having discarded one. This is the test an unsound
/// chain criterion has to fail.
#[test]
fn test_pair_criteria_do_not_change_the_basis() {
    use crate::grobner::{buchberger_with_criteria, PairCriteria};
    type G = Zp2147483647;

    for order in ALL_ORDERS {
        let katsura4 = katsura::<4, G>();
        let cyclic4 = cyclic::<4, G>();

        for (name, f) in [("katsura-4", &katsura4), ("cyclic-4", &cyclic4)] {
            let reference = F4Options {
                pairs: F4Pairs {
                    criteria: PairCriteria::NONE,
                    ..F4Pairs::baseline()
                },
                ..F4Options::baseline()
            };
            let (expected, _) = f4_with_options(f, order, &reference).expect("within limits");

            for criteria in [PairCriteria::PRODUCT_ONLY, PairCriteria::ALL] {
                let options = F4Options {
                    pairs: F4Pairs {
                        criteria,
                        ..F4Pairs::baseline()
                    },
                    ..F4Options::baseline()
                };
                let (actual, _) = f4_with_options(f, order, &options).expect("within limits");
                assert_eq!(
                    actual,
                    expected,
                    "{} under {} with {:?}",
                    name,
                    order.name(),
                    criteria
                );

                // And the same for classical Buchberger, which shares the criteria.
                let (classical, _) = buchberger_with_criteria(f, order, &criteria);
                assert_eq!(
                    classical,
                    expected,
                    "{} under {} with {:?}: Buchberger disagrees",
                    name,
                    order.name(),
                    criteria
                );
            }
        }
    }
}

/// Stage measurement is off by default and records nothing; on, it records stages within the total.
#[test]
fn test_stage_measurement() {
    type G = Zp2147483647;
    let f = katsura::<5, G>();
    let order = MonomialOrder::GradedReverseLexicographic;

    let (_, off) = f4_with_options(&f, order, &F4Options::baseline()).expect("within limits");
    assert_eq!(
        off.stages,
        Default::default(),
        "the default path has no timing"
    );
    assert_eq!(off.total, std::time::Duration::ZERO);
    assert_eq!(off.stage_coverage(), 0.0);

    let options = F4Options {
        diagnostics: F4Diagnostics {
            measure_stages: true,
            ..F4Diagnostics::baseline()
        },
        ..F4Options::baseline()
    };
    let (_, on) = f4_with_options(&f, order, &options).expect("within limits");
    assert!(on.total > std::time::Duration::ZERO, "nothing was timed");
    assert!(
        on.stages.sum() > std::time::Duration::ZERO,
        "no stage was timed"
    );
    assert!(
        on.stages.sum() <= on.total,
        "the stages {:?} exceed the total {:?}",
        on.stages.sum(),
        on.total
    );
    assert!(on.stage_coverage() > 0.0 && on.stage_coverage() <= 1.0);
}

/// The measured stages cover more than half of an F4 run's wall, in the best of five runs.
#[test]
#[ignore = "wall-clock ratio; CI runs this explicitly in ci-release"]
fn test_stages_cover_the_bulk_of_an_f4_run() {
    type G = Zp2147483647;
    let f = katsura::<7, G>();
    let order = MonomialOrder::GradedReverseLexicographic;
    let options = F4Options {
        diagnostics: F4Diagnostics {
            measure_stages: true,
            ..F4Diagnostics::baseline()
        },
        ..F4Options::baseline()
    };
    let best = (0..5)
        .map(|_| {
            let (_, on) = f4_with_options(&f, order, &options).expect("within limits");
            on.stage_coverage()
        })
        .fold(0.0_f64, f64::max);
    // A wall-clock ratio, so it stays out of PR CI (#1887); the best of several runs on a longer
    // instance bounds what one descheduling can take away. The stages are the bulk of an F4
    // computation; if they were not, the breakdown would be measuring the wrong thing.
    assert!(
        best > 0.5,
        "the stages account for at most {:.0}% of the total",
        best * 100.0
    );
}

/// #1935: the call outside the named stages is split into setup, selection, the selection's
/// criteria, the pair update and the basis insert. The split is zero unless stages are measured,
/// fits inside what the named stages leave, and the pair update's counts do not depend on it.
#[test]
fn test_the_remainder_is_split_by_stage() {
    type G = Zp2147483647;
    let f = katsura::<6, G>();
    let order = MonomialOrder::GradedReverseLexicographic;
    let criteria = F4Options {
        pairs: F4Pairs {
            criteria: crate::grobner::PairCriteria::ALL,
            ..F4Options::baseline().pairs
        },
        ..F4Options::baseline()
    };

    let (_, off) = f4_with_options(&f, order, &criteria).expect("within limits");
    assert_eq!(off.signature_stages, Default::default());

    let options = F4Options {
        diagnostics: F4Diagnostics {
            measure_stages: true,
            ..F4Diagnostics::baseline()
        },
        ..criteria
    };
    let (_, on) = f4_with_options(&f, order, &options).expect("within limits");
    let split = on.signature_stages;
    for (name, clock) in [
        ("setup", split.setup),
        ("selection", split.selection),
        ("pairs", split.pairs),
        ("update", split.update),
    ] {
        assert!(clock > std::time::Duration::ZERO, "{name} was not timed");
    }
    assert_eq!(split.extraction, std::time::Duration::ZERO);
    // #1941: the generators' term sorts are a timed part of setup.
    assert!(split.setup_sort > std::time::Duration::ZERO && split.setup_sort <= split.setup);
    assert!(
        on.stages.sum() + split.sum() <= on.total,
        "the named stages {:?} and the split {:?} exceed the total {:?}",
        on.stages.sum(),
        split.sum(),
        on.total
    );

    assert!(on.pair_update.updates > 0 && on.pair_update.lcms > 0);
    assert_eq!(on.pair_update, off.pair_update);
    assert_eq!(on.inserted_terms, off.inserted_terms);
    assert!(on.inserted_terms > 0);
}

/// Construction's three-way split is populated when stages are measured, and is bounded by the
/// stage it refines rather than adding to it.
#[test]
fn test_the_construction_split_refines_its_stage() {
    type G = Zp2147483647;
    let order = MonomialOrder::Lexicographic;
    let f = katsura::<5, G>();

    let off = f4_with_options(&f, order, &F4Options::baseline())
        .expect("within limits")
        .1;
    assert_eq!(
        off.stages.construction_split,
        Default::default(),
        "the default path has no construction timing"
    );

    let (_, on) = f4_with_options(
        &f,
        order,
        &F4Options {
            diagnostics: F4Diagnostics {
                measure_stages: true,
                ..F4Diagnostics::baseline()
            },
            ..F4Options::baseline()
        },
    )
    .expect("within limits");
    let split = on.stages.construction_split;
    assert!(
        split.total() > std::time::Duration::ZERO,
        "no construction phase was timed"
    );
    // The split is laps taken strictly inside `build_measured`, which the stage's own lap encloses.
    assert!(
        split.total() <= on.stages.construction,
        "the split {:?} exceeds the stage {:?}",
        split.total(),
        on.stages.construction
    );
    // `sum` must not double-count: the split refines `construction` rather than extending it.
    assert!(on.stages.sum() <= on.total);
    assert!((0.0..=1.0).contains(&split.handout_share()));
}

/// Measuring the stages does not change the basis.
#[test]
fn test_stage_measurement_does_not_change_the_result() {
    type G = Zp2147483647;
    for order in ALL_ORDERS {
        let f = cyclic::<4, G>();
        let (plain, _) = f4_with_options(&f, order, &F4Options::baseline()).expect("within limits");
        let (timed, _) = f4_with_options(
            &f,
            order,
            &F4Options {
                diagnostics: F4Diagnostics {
                    measure_stages: true,
                    ..F4Diagnostics::baseline()
                },
                ..F4Options::baseline()
            },
        )
        .expect("within limits");
        assert_eq!(plain, timed, "{}", order.name());
    }
}

/// The counting cache mode measures repetition without changing the computation.
///
/// This is the measurement that decides whether a reducer cache is worth building: if the
/// repetition rate is low, caching has nothing to serve. The assertion here is only that counting
/// is free of side effects — what the rate actually *is* is a measurement, not an invariant.
#[test]
fn test_counting_the_reducer_cache_changes_nothing() {
    use crate::grobner::CacheMode;
    type G = Zp2147483647;

    for order in ALL_ORDERS {
        let f = katsura::<5, G>();
        let (plain, plain_statistics) =
            f4_with_options(&f, order, &F4Options::baseline()).expect("within limits");
        assert_eq!(
            plain_statistics.reducer_rows_reused,
            0,
            "{}: nothing is recorded when the cache is off",
            order.name()
        );

        let (counted, counted_statistics) = f4_with_options(
            &f,
            order,
            &F4Options {
                reduction: F4Reduction {
                    reducer_cache: CacheMode::Count,
                    ..F4Reduction::baseline()
                },
                ..F4Options::baseline()
            },
        )
        .expect("within limits");

        assert_eq!(plain, counted, "{}", order.name());
        assert_eq!(
            plain_statistics.reducer_rows,
            counted_statistics.reducer_rows,
            "{}: counting changed the matrices",
            order.name()
        );
        assert!(
            counted_statistics.reducer_rows_reused <= counted_statistics.reducer_rows,
            "{}: more reuse than there were reducer rows",
            order.name()
        );
    }
}

/// Divisor lookups are counted, and the scan really is linear in the basis size.
///
/// The counter exists to make "divisor lookup is a linear scan" a measurement rather than a claim,
/// and to give an index something to beat. More than one step per query on a basis of several
/// elements is what a scan looks like.
#[test]
fn test_divisor_lookups_are_counted() {
    type G = Zp2147483647;
    let order = MonomialOrder::GradedReverseLexicographic;
    let (_, statistics) =
        f4_with_options(&katsura::<5, G>(), order, &F4Options::baseline()).expect("within limits");

    assert!(statistics.divisor_queries > 0, "no lookup was counted");
    assert!(
        statistics.divisor_scan_steps >= statistics.divisor_queries,
        "a lookup cannot examine fewer than one element"
    );
    assert!(
        statistics.divisor_scan_steps_per_query() > 1.0,
        "a linear scan over a basis of several elements averages more than one step, got {:.2}",
        statistics.divisor_scan_steps_per_query()
    );
}

/// Elimination backend choice does not change the basis, over the whole corpus and all orders.
///
/// `test_every_configuration_agrees_with_the_baseline` covers the option surface on four systems;
/// this covers the backend alone on everything, because the backend is the one option that
/// rewrites the matrix rather than selecting which matrix is built, and the matrices the corpus
/// produces are the ones whose shapes differ most.
#[test]
fn test_elimination_backend_does_not_change_the_basis() {
    use crate::linalg::Backend;

    for order in ALL_ORDERS {
        for strings in corpus() {
            let f = system(&strings);
            let (expected, _) =
                f4_with_options(&f, order, &F4Options::baseline()).expect("within limits");

            for elimination in [Backend::Dense, Backend::Adaptive] {
                let options = F4Options {
                    reduction: F4Reduction {
                        elimination,
                        ..F4Reduction::baseline()
                    },
                    ..F4Options::baseline()
                };
                let (actual, _) = f4_with_options(&f, order, &options).expect("within limits");
                assert_eq!(
                    actual,
                    expected,
                    "{:?} changed the basis of {:?} under {}",
                    elimination,
                    strings,
                    order.name()
                );
            }
        }
    }
}

/// Every backend returns the baseline's basis on the benchmark systems, over all three orders.
///
/// Larger than the corpus and with far more batches, so the matrices reach the shapes where a
/// representation change could plausibly drift: katsura-5 grevlex peaks in the thousands of
/// columns, and cyclic-4 lex is the one that fills in most.
#[test]
fn test_every_backend_agrees_on_the_benchmark_systems() {
    use crate::linalg::Backend;

    type G = Zp2147483647;

    for order in ALL_ORDERS {
        let katsura_expected = f4_with_options(&katsura::<5, G>(), order, &F4Options::baseline())
            .expect("within limits")
            .0;
        let cyclic_expected = f4_with_options(&cyclic::<4, G>(), order, &F4Options::baseline())
            .expect("within limits")
            .0;

        for elimination in [Backend::Dense, Backend::Adaptive] {
            let options = F4Options {
                reduction: F4Reduction {
                    elimination,
                    ..F4Reduction::baseline()
                },
                ..F4Options::baseline()
            };
            assert_eq!(
                f4_with_options(&katsura::<5, G>(), order, &options)
                    .expect("within limits")
                    .0,
                katsura_expected,
                "katsura-5 under {:?}/{}",
                elimination,
                order.name()
            );
            assert_eq!(
                f4_with_options(&cyclic::<4, G>(), order, &options)
                    .expect("within limits")
                    .0,
                cyclic_expected,
                "cyclic-4 under {:?}/{}",
                elimination,
                order.name()
            );
        }
    }
}

/// Every backend reports the identical elimination statistics on real F4 batches.
///
/// The counters are what the budget and the fill-in measurements are read off, so a backend that
/// agreed on the basis while counting differently would make `max_live_nonzeros` mean one thing
/// under one representation and another under the next.
#[test]
fn test_every_backend_reports_the_same_elimination_statistics() {
    use crate::{
        grobner::{f4::macaulay::MacaulayMatrix, trace_batches},
        linalg::{row_echelon_with, Backend},
    };

    type G = Zp2147483647;
    let options = F4Options::baseline();

    for order in ALL_ORDERS {
        let (_, _, trace) =
            trace_batches(&katsura::<5, G>(), order, &options).expect("within limits");

        for batch in trace.batches() {
            let Some(preprocessed) = crate::grobner::f4::symbolic::symbolic_preprocessing_with(
                &batch.basis,
                &batch.pairs,
                options.limits.max_matrix_rows,
                options.reduction.reducer_selection,
                &mut crate::grobner::f4::symbolic::ReducerCache::disabled(),
            )
            .ok() else {
                continue;
            };
            let built = MacaulayMatrix::build(&batch.basis, &preprocessed, order);
            let original = built.matrix().clone();

            let mut reference = original.clone();
            let expected = row_echelon_with(Backend::Sparse, &mut reference, usize::MAX)
                .expect("unbounded cannot fail");

            for backend in [Backend::Dense, Backend::Adaptive] {
                let mut matrix = original.clone();
                let statistics = row_echelon_with(backend, &mut matrix, usize::MAX)
                    .expect("unbounded cannot fail");
                assert_eq!(matrix, reference, "{:?} under {}", backend, order.name());
                assert_eq!(statistics, expected, "{:?} under {}", backend, order.name());
            }
        }
    }
}

/// #1937: the reducer search's support mask (`F4Reduction::reducer_support_mask`) returns the
/// same basis on and off at 40 variables, where it is installed, under conventional F4.
#[test]
fn test_the_reducer_support_mask_keeps_the_basis() {
    const W: usize = 40;
    type G = Zp2147483647;
    let monomial = |pairs: &[(usize, u32)]| {
        let mut exponents = [0u32; W];
        for &(index, exponent) in pairs {
            exponents[index] += exponent;
        }
        Monomial::<W>::new(&exponents)
    };
    let c = |value: u64| G::new(value);
    let mut system: Vec<MultivariatePolynomial<W, G>> = (0..4)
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
            (monomial(&[(j % 4, 1)]), c(2)),
            (Monomial::one(), c(j as u64)),
        ]));
    }
    let order = MonomialOrder::GradedReverseLexicographic;
    let with = |mask: bool| {
        let options = F4Options {
            reduction: F4Reduction {
                reducer_support_mask: mask,
                ..F4Options::conventional().reduction
            },
            ..F4Options::conventional()
        };
        f4_with_options(&system, order, &options).expect("within limits")
    };
    let (on, statistics) = with(true);
    let (off, _) = with(false);
    assert_eq!(on, off);
    assert!(statistics.divisor_queries > 0);
}

/// #1939: `F4Pairs::sparse_leads` returns the same reduced basis, reduces the same pairs and
/// discards the same ones by every criterion, on narrow and wide systems over three fields, and
/// changes the update only above 32 variables.
#[test]
fn test_sparse_pair_leads_keep_the_basis_and_the_pairs() {
    use crate::{
        fields::Zp541,
        grobner::benchmark_systems::{cyclic, katsura},
    };

    fn agree<const N: usize, G: FiniteField>(system: &[MultivariatePolynomial<N, G>], name: &str) {
        let order = MonomialOrder::GradedReverseLexicographic;
        let with = |sparse_leads: bool| {
            let options = F4Options {
                pairs: F4Pairs {
                    sparse_leads,
                    // #2754: the pair set is compared, which `G_min` can change.
                    minimal_pairs: false,
                    ..F4Options::conventional().pairs
                },
                ..F4Options::conventional()
            };
            f4_with_options(system, order, &options).expect("within limits")
        };
        let ((on, on_stats), (off, off_stats)) = (with(true), with(false));
        assert_eq!(on, off, "{name}");
        assert_eq!(on_stats.criteria, off_stats.criteria, "{name}");
        assert_eq!(on_stats.pairs_reduced, off_stats.pairs_reduced, "{name}");
        assert_eq!(on_stats.batches, off_stats.batches, "{name}");
        assert_eq!(
            on_stats.pair_update.pairs_inserted, off_stats.pair_update.pairs_inserted,
            "{name}"
        );
        // Above 32 variables the update forms a full-width lcm only for a stored pair; at 32 or
        // fewer the option is inert and the update forms one per older element, as without it.
        let expected = if N > 32 {
            on_stats.pair_update.pairs_inserted
        } else {
            off_stats.pair_update.lcms
        };
        assert_eq!(on_stats.pair_update.lcms, expected, "{name}");
    }

    agree(&katsura::<5, Zp2147483647>(), "katsura-5 mod 2^31-1");
    agree(&katsura::<5, Zp541>(), "katsura-5 mod 541");
    agree(&cyclic::<5, Zp2147483647>(), "cyclic-5 mod 2^31-1");
    agree(&cyclic::<4, Zp7>(), "cyclic-4 mod 7");

    // A wide chain: x_j = x_{j-4} * x_{j-3} + j over 2^31 - 1 and over 541, which forms many
    // pairs with three-variable leads, in 40 and in 140 variables (past the folded mask).
    fn chain<const W: usize, G: FiniteField>() -> Vec<MultivariatePolynomial<W, G>> {
        let monomial = |pairs: &[(usize, u32)]| {
            let mut exponents = [0u32; W];
            for &(index, exponent) in pairs {
                exponents[index] += exponent;
            }
            Monomial::<W>::new(&exponents)
        };
        let c = |value: u64| (0..value).fold(G::zero(), |sum, _| sum + G::one());
        let mut system: Vec<MultivariatePolynomial<W, G>> = (0..4)
            .map(|i| {
                MultivariatePolynomial::new(&[
                    (monomial(&[(i, 2)]), c(1)),
                    (monomial(&[((i + 1) % 4, 1), ((i + 2) % 4, 1)]), c(1)),
                    (Monomial::one(), c(i as u64 + 1)),
                ])
            })
            .collect();
        for j in 4..W {
            system.push(MultivariatePolynomial::new(&[
                (monomial(&[(j, 1), (j - 4, 1)]), c(1)),
                (monomial(&[(j - 3, 1), (j - 1, 1)]), c(2)),
                (monomial(&[(j, 1)]), c(1)),
                (Monomial::one(), c(j as u64)),
            ]));
        }
        system
    }
    agree(&chain::<40, Zp2147483647>(), "chain-40 mod 2^31-1");
    agree(&chain::<40, Zp541>(), "chain-40 mod 541");
    agree(&chain::<140, Zp2147483647>(), "chain-140 mod 2^31-1");
}

/// #1939: `F4Reduction::sparse_symbolic` returns the same reduced basis and the same statistics,
/// counters included, on narrow systems (where it is inert) and on wide chains over two fields,
/// and a system whose monomials outgrow the support slots falls back without changing either.
#[test]
fn test_sparse_symbolic_keeps_the_basis_and_the_counters() {
    use crate::{
        fields::Zp541,
        grobner::benchmark_systems::{cyclic, katsura},
    };

    fn agree<const N: usize, G: FiniteField>(system: &[MultivariatePolynomial<N, G>], name: &str) {
        let order = MonomialOrder::GradedReverseLexicographic;
        // #2754: the counters are compared, which a `G_min` reducer search can change.
        let with = |sparse_symbolic: bool| {
            let mut options = F4Options::conventional();
            options.reduction.sparse_symbolic = sparse_symbolic;
            options.reduction.minimal_reducers = false;
            f4_with_options(system, order, &options).expect("within limits")
        };
        let ((on, on_stats), (off, off_stats)) = (with(true), with(false));
        assert_eq!(on, off, "{name}");
        assert_eq!(on_stats, off_stats, "{name}");
        // Under a parallel closure the sparse closure takes the batches it serves.
        let mut options = F4Options::conventional();
        options.parallel.symbolic = crate::grobner::ParallelSymbolic::Auto { max_workers: 4 };
        options.reduction.sparse_symbolic = true;
        options.reduction.minimal_reducers = false;
        let (team, team_stats) = f4_with_options(system, order, &options).expect("within limits");
        assert_eq!(team, off, "{name}, parallel closure");
        assert_eq!(
            team_stats.common, off_stats.common,
            "{name}, parallel closure"
        );
    }

    fn monomial<const W: usize>(pairs: &[(usize, u32)]) -> Monomial<W> {
        let mut exponents = [0u32; W];
        for &(index, exponent) in pairs {
            exponents[index] += exponent;
        }
        Monomial::<W>::new(&exponents)
    }
    fn c<G: FiniteField>(value: u64) -> G {
        (0..value).fold(G::zero(), |sum, _| sum + G::one())
    }
    // x_j = x_{j-4} * x_{j-3} + j, with three-variable leads, as the sparse-leads test.
    fn chain<const W: usize, G: FiniteField>() -> Vec<MultivariatePolynomial<W, G>> {
        let mut system: Vec<MultivariatePolynomial<W, G>> = (0..4)
            .map(|i| {
                MultivariatePolynomial::new(&[
                    (monomial(&[(i, 2)]), c(1)),
                    (monomial(&[((i + 1) % 4, 1), ((i + 2) % 4, 1)]), c(1)),
                    (Monomial::one(), c(i as u64 + 1)),
                ])
            })
            .collect();
        for j in 4..W {
            system.push(MultivariatePolynomial::new(&[
                (monomial(&[(j, 1), (j - 4, 1)]), c(1)),
                (monomial(&[(j - 3, 1), (j - 1, 1)]), c(2)),
                (monomial(&[(j, 1)]), c(1)),
                (Monomial::one(), c(j as u64)),
            ]));
        }
        system
    }
    // Terms in nine variables: the slots overflow, and the run falls back to full width.
    fn wide_terms<const W: usize, G: FiniteField>() -> Vec<MultivariatePolynomial<W, G>> {
        (0..4)
            .map(|i| {
                let spread: Vec<(usize, u32)> = (0..9).map(|k| ((i + 3 * k) % W, 1)).collect();
                MultivariatePolynomial::new(&[
                    (monomial(&[(i, 4)]), c(1)),
                    (monomial(&spread), c(2)),
                    (monomial(&[(i + 1, 1)]), c(3)),
                ])
            })
            .collect()
    }

    agree(&katsura::<5, Zp2147483647>(), "katsura-5 mod 2^31-1");
    agree(&cyclic::<4, Zp7>(), "cyclic-4 mod 7");
    agree(&chain::<40, Zp2147483647>(), "chain-40 mod 2^31-1");
    agree(&chain::<40, Zp541>(), "chain-40 mod 541");
    agree(&chain::<140, Zp2147483647>(), "chain-140 mod 2^31-1");
    agree(
        &wide_terms::<36, Zp541>(),
        "nine-variable terms in 36 variables",
    );
}

/// #2522: `F4Reduction::sparse_basis_terms` returns the same reduced basis and the same statistics
/// on narrow systems (inert), on wide chains over two fields and with a parallel closure, on a
/// system whose input terms do not fit a key (set up at full width), and on one whose products
/// outgrow the keys mid-run (moved to full width there).
#[test]
fn test_sparse_basis_terms_keeps_the_basis_and_the_counters() {
    use crate::{
        fields::Zp541,
        grobner::benchmark_systems::{cyclic, katsura},
    };

    fn agree<const N: usize, G: FiniteField>(system: &[MultivariatePolynomial<N, G>], name: &str) {
        for order in [
            MonomialOrder::GradedReverseLexicographic,
            MonomialOrder::GradedLexicographic,
        ] {
            let with = |sparse_basis_terms: bool, workers: usize| {
                let mut options = F4Options::conventional();
                options.reduction.sparse_basis_terms = sparse_basis_terms;
                options.parallel.symbolic = crate::grobner::ParallelSymbolic::Auto {
                    max_workers: workers,
                };
                f4_with_options(system, order, &options).expect("within limits")
            };
            let (off, off_stats) = with(false, 1);
            let (on, on_stats) = with(true, 1);
            assert_eq!(on, off, "{name}, {order:?}");
            assert_eq!(on_stats, off_stats, "{name}, {order:?}");
            // As in the sparse-symbolic test, a team's work counters are compared.
            let (team, team_stats) = with(true, 4);
            assert_eq!(team, off, "{name}, {order:?}, a team");
            assert_eq!(
                team_stats.common, off_stats.common,
                "{name}, {order:?}, a team"
            );
        }
    }

    fn monomial<const W: usize>(pairs: &[(usize, u32)]) -> Monomial<W> {
        let mut exponents = [0u32; W];
        for &(index, exponent) in pairs {
            exponents[index] += exponent;
        }
        Monomial::<W>::new(&exponents)
    }
    fn c<G: FiniteField>(value: u64) -> G {
        (0..value).fold(G::zero(), |sum, _| sum + G::one())
    }
    // x_j = x_{j-4} * x_{j-3} + j, with three-variable leads, as the sparse-symbolic test, its
    // first four generators scaled by 3 so that setup has to make them monic; a repeated
    // generator and a zero one, which setup drops.
    fn chain<const W: usize, G: FiniteField>() -> Vec<MultivariatePolynomial<W, G>> {
        let mut system: Vec<MultivariatePolynomial<W, G>> = (0..4)
            .map(|i| {
                MultivariatePolynomial::new(&[
                    (monomial(&[(i, 2)]), c(3)),
                    (monomial(&[((i + 1) % 4, 1), ((i + 2) % 4, 1)]), c(3)),
                    (Monomial::one(), c(3 * (i as u64 + 1))),
                ])
            })
            .collect();
        for j in 4..W {
            system.push(MultivariatePolynomial::new(&[
                (monomial(&[(j, 1), (j - 4, 1)]), c(1)),
                (monomial(&[(j - 3, 1), (j - 1, 1)]), c(2)),
                (monomial(&[(j, 1)]), c(1)),
                (Monomial::one(), c(j as u64)),
            ]));
        }
        system.push(system[5].clone());
        system.push(MultivariatePolynomial::zero());
        system
    }
    // Terms in nine variables: no key holds them.
    fn wide_terms<const W: usize, G: FiniteField>() -> Vec<MultivariatePolynomial<W, G>> {
        (0..4)
            .map(|i| {
                let spread: Vec<(usize, u32)> = (0..9).map(|k| ((i + 3 * k) % W, 1)).collect();
                MultivariatePolynomial::new(&[
                    (monomial(&[(i, 4)]), c(1)),
                    (monomial(&spread), c(2)),
                    (monomial(&[(i + 1, 1)]), c(3)),
                ])
            })
            .collect()
    }
    // Four-variable leads that overlap three apart and six-variable tails: every term fits a key,
    // and a reducer multiple of a tail does not.
    fn outgrown<const W: usize, G: FiniteField>() -> Vec<MultivariatePolynomial<W, G>> {
        (0..4)
            .map(|k| {
                let i = 3 * k;
                let tail: Vec<(usize, u32)> = (0..6).map(|t| (i + 14 + t, 1)).collect();
                MultivariatePolynomial::new(&[
                    (
                        monomial(&[(i, 3), (i + 1, 1), (i + 2, 1), (i + 3, 1)]),
                        c(1),
                    ),
                    (monomial(&tail), c(k as u64 + 2)),
                    (monomial(&[(i + 1, 1)]), c(1)),
                ])
            })
            .collect()
    }

    agree(&katsura::<5, Zp2147483647>(), "katsura-5 mod 2^31-1");
    agree(&cyclic::<4, Zp7>(), "cyclic-4 mod 7");
    agree(&chain::<40, Zp2147483647>(), "chain-40 mod 2^31-1");
    agree(&chain::<40, Zp541>(), "chain-40 mod 541");
    agree(&chain::<140, Zp2147483647>(), "chain-140 mod 2^31-1");
    agree(
        &wide_terms::<36, Zp541>(),
        "nine-variable terms in 36 variables",
    );
    agree(
        &outgrown::<36, Zp541>(),
        "products past eight variables in 36",
    );
}

/// #2754: `F4Pairs::minimal_pairs` and `F4Reduction::minimal_reducers`, alone and together,
/// return the same reduced basis; on narrow systems they are inert, and on wide chains over two
/// fields the pair update visits fewer older leads and a reducer query scans fewer leads. The lex
/// case is `ordered_insert::test_minimal_reducers_are_inert_under_lex`.
#[test]
fn test_minimal_basis_keeps_the_basis_and_shortens_the_scans() {
    use crate::{
        fields::Zp541,
        grobner::benchmark_systems::{cyclic, katsura},
    };

    fn agree<const N: usize, G: FiniteField>(system: &[MultivariatePolynomial<N, G>], name: &str) {
        let order = MonomialOrder::GradedReverseLexicographic;
        let with = |pairs: bool, reducers: bool| {
            let mut options = F4Options::conventional();
            options.pairs.minimal_pairs = pairs;
            options.reduction.minimal_reducers = reducers;
            f4_with_options(system, order, &options).expect("within limits")
        };
        let (off, off_stats) = with(false, false);
        for (pairs, reducers) in [(true, false), (false, true), (true, true)] {
            let (on, on_stats) = with(pairs, reducers);
            let arm = format!("{name}, pairs {pairs}, reducers {reducers}");
            assert_eq!(on, off, "{arm}");
            if N <= 32 {
                assert_eq!(on_stats, off_stats, "{arm}");
                continue;
            }
            if pairs {
                assert!(
                    on_stats.pair_update.candidates < off_stats.pair_update.candidates,
                    "{arm}: {:?} against {:?}",
                    on_stats.pair_update,
                    off_stats.pair_update
                );
            }
            if reducers {
                assert!(
                    on_stats.divisor_scan_steps_per_query()
                        < off_stats.divisor_scan_steps_per_query(),
                    "{arm}: {} against {} steps a query",
                    on_stats.divisor_scan_steps_per_query(),
                    off_stats.divisor_scan_steps_per_query()
                );
            }
        }
    }

    fn monomial<const W: usize>(pairs: &[(usize, u32)]) -> Monomial<W> {
        let mut exponents = [0u32; W];
        for &(index, exponent) in pairs {
            exponents[index] += exponent;
        }
        Monomial::<W>::new(&exponents)
    }
    fn c<G: FiniteField>(value: u64) -> G {
        (0..value).fold(G::zero(), |sum, _| sum + G::one())
    }
    // x_j = x_{j-4} * x_{j-3} + j, with three-variable leads, as the sparse-symbolic test.
    fn chain<const W: usize, G: FiniteField>() -> Vec<MultivariatePolynomial<W, G>> {
        let mut system: Vec<MultivariatePolynomial<W, G>> = (0..4)
            .map(|i| {
                MultivariatePolynomial::new(&[
                    (monomial(&[(i, 2)]), c(1)),
                    (monomial(&[((i + 1) % 4, 1), ((i + 2) % 4, 1)]), c(1)),
                    (Monomial::one(), c(i as u64 + 1)),
                ])
            })
            .collect();
        for j in 4..W {
            system.push(MultivariatePolynomial::new(&[
                (monomial(&[(j, 1), (j - 4, 1)]), c(1)),
                (monomial(&[(j - 3, 1), (j - 1, 1)]), c(2)),
                (monomial(&[(j, 1)]), c(1)),
                (Monomial::one(), c(j as u64)),
            ]));
        }
        system
    }

    agree(&katsura::<5, Zp2147483647>(), "katsura-5 mod 2^31-1");
    agree(&cyclic::<5, Zp541>(), "cyclic-5 mod 541");
    agree(&chain::<40, Zp2147483647>(), "chain-40 mod 2^31-1");
    agree(&chain::<40, Zp541>(), "chain-40 mod 541");
    agree(&chain::<140, Zp2147483647>(), "chain-140 mod 2^31-1");
}

/// #2244: the four package-D options are on at `recommended`, `conventional` and the default, and
/// off at `baseline`.
#[test]
fn test_package_d_options_are_on_at_the_conventional_presets() {
    for (name, options) in [
        ("recommended", F4Options::recommended()),
        ("conventional", F4Options::conventional()),
        ("default", F4Options::default()),
    ] {
        assert!(options.pairs.sparse_leads, "{name}");
        assert!(options.reduction.ordered_row_insert, "{name}");
        assert!(options.reduction.indexed_term_sort, "{name}");
        assert!(options.reduction.sparse_symbolic, "{name}");
    }
    let baseline = F4Options::baseline();
    assert!(!baseline.pairs.sparse_leads);
    assert!(!baseline.reduction.ordered_row_insert);
    assert!(!baseline.reduction.indexed_term_sort);
    assert!(!baseline.reduction.sparse_symbolic);
}
