use super::*;

/// Certification runs when asked, passes on every corpus system, and is reported with its cost.
#[test]
fn test_certification_runs_and_passes() {
    use crate::grobner::HilbertSelection;

    for order in ALL_ORDERS {
        for strings in corpus() {
            let f = system(&strings);
            for hilbert in [
                HilbertSelection::Off,
                HilbertSelection::CertifiedLimited { slack: 0 },
                HilbertSelection::Deferred { slack: 0 },
            ] {
                let (_, statistics) = f4_with_options(
                    &f,
                    order,
                    &F4Options {
                        pairs: F4Pairs {
                            hilbert,
                            ..F4Pairs::default()
                        },
                        verification: F4Verification {
                            certify: true,
                            ..F4Verification::default()
                        },
                        ..F4Options::conventional()
                    },
                )
                .expect("certification must pass");
                let report = statistics
                    .certification
                    .expect("certify was on, so a report is required");
                assert!(
                    report.is_complete(),
                    "{:?} under {} with {}: {:?}",
                    strings,
                    order.name(),
                    hilbert.name(),
                    report
                );
            }
        }
    }
}

/// The count route (#1080) returns the identical reduced basis on every corpus system, under every
/// order and criteria set, and refuses an order that is not degree compatible.
#[test]
fn test_certified_zeros_returns_the_same_basis() {
    use crate::grobner::{CountRefusal, CountRoute, HilbertSelection, PairCriteria};

    let mut routes = HashSet::new();
    for order in ALL_ORDERS {
        for strings in corpus() {
            let f = system(&strings);
            let expected = f4_with_options(&f, order, &F4Options::baseline())
                .expect("within limits")
                .0;
            for slack in [0, 3] {
                for criteria in [PairCriteria::PRODUCT_ONLY, PairCriteria::ALL] {
                    let hilbert = HilbertSelection::CertifiedZeros { slack };
                    let (actual, statistics) = f4_with_options(
                        &f,
                        order,
                        &F4Options {
                            pairs: F4Pairs {
                                hilbert,
                                criteria,
                                ..F4Pairs::baseline()
                            },
                            ..F4Options::baseline()
                        },
                    )
                    .expect("within limits");
                    assert_eq!(
                        actual,
                        expected,
                        "{:?} under {} with {} and {:?}: {:?}",
                        strings,
                        order.name(),
                        hilbert.name(),
                        criteria,
                        statistics.hilbert
                    );
                    let route = statistics.hilbert.count_route;
                    if order == MonomialOrder::Lexicographic {
                        assert_eq!(route, CountRoute::Refused(CountRefusal::Order));
                    }
                    assert_ne!(route, CountRoute::Unused);
                    routes.insert(std::mem::discriminant(&route));
                }
            }
        }
    }
    // The corpus exercises refusal, completion and fallback alike.
    assert!(routes.len() >= 3, "{} route outcomes", routes.len());
}

/// A dense homogeneous square quadratic system, deterministic in `seed`.
fn dense_homogeneous_quadratics<const N: usize, G: FiniteField>(
    seed: u64,
) -> Vec<MultivariatePolynomial<N, G>> {
    let mut state = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    let mut next = move || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) % 30_000 + 1
    };
    (0..N)
        .map(|_| {
            let mut terms = Vec::new();
            for i in 0..N {
                for j in i..N {
                    let mut exponents = [0u32; N];
                    exponents[i] += 1;
                    exponents[j] += 1;
                    terms.push((Monomial::new(&exponents), G::new(next())));
                }
            }
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// On inputs the certificate covers, the route certifies, drops pairs unreduced, completes at a
/// zero count, and returns the deterministic basis.
#[test]
fn test_certified_zeros_skips_work_where_it_applies() {
    use crate::grobner::{CountRoute, HilbertSelection};
    type G = Zp2147483647;

    fn check<const N: usize>(label: &str, system: Vec<MultivariatePolynomial<N, G>>) {
        let order = MonomialOrder::GradedReverseLexicographic;
        // The comparison plain run has the homogeneous stop off (#2497): the count route and the
        // stop end a homogeneous run at the same zero, so against a plain run that stops there
        // too a slack generous enough to never cap would show no savings.
        let (expected, plain) = f4_with_options(
            &system,
            order,
            &F4Options {
                pairs: F4Pairs {
                    homogeneous_stop: false,
                    ..F4Pairs::recommended()
                },
                ..F4Options::conventional()
            },
        )
        .expect("within limits");
        for slack in [0, 4, 1_000_000] {
            let (actual, statistics) = f4_with_options(
                &system,
                order,
                &F4Options {
                    pairs: F4Pairs {
                        hilbert: HilbertSelection::CertifiedZeros { slack },
                        ..F4Pairs::default()
                    },
                    ..F4Options::conventional()
                },
            )
            .expect("within limits");
            let counts = statistics.hilbert;
            assert_eq!(actual, expected, "{label}, slack {slack}: {counts:?}");
            assert!(
                matches!(counts.count_route, CountRoute::Completed { .. }),
                "{label}, slack {slack}: {counts:?}"
            );
            assert!(counts.degrees_certified > 0, "{label}: {counts:?}");
            assert!(counts.pairs_certified_zero > 0, "{label}: {counts:?}");
            assert!(
                statistics.pairs_reduced < plain.pairs_reduced,
                "{label}, slack {slack}: reduced {} pairs against {}",
                statistics.pairs_reduced,
                plain.pairs_reduced
            );
        }
    }
    check("katsura-6", katsura::<6, G>());
    check(
        "dense homogeneous MQ n=5",
        dense_homogeneous_quadratics::<5, G>(1),
    );
    check(
        "dense homogeneous MQ n=6",
        dense_homogeneous_quadratics::<6, G>(2),
    );
}

/// Where the certificate does not apply, the route turns itself off and the basis is unchanged:
/// Cyclic's and Eco's top forms are not regular, and `(x² + y, x²)` falls to `y` in its first
/// batch (note §4.1).
#[test]
fn test_certified_zeros_falls_back_where_it_does_not() {
    use crate::grobner::{benchmark_systems::eco, CountDisabled, CountRoute, HilbertSelection};
    type G = Zp2147483647;
    let order = MonomialOrder::GradedReverseLexicographic;
    let options = F4Options {
        pairs: F4Pairs {
            hilbert: HilbertSelection::CertifiedZeros { slack: 0 },
            ..F4Pairs::default()
        },
        ..F4Options::conventional()
    };

    fn same<const N: usize>(
        system: &[MultivariatePolynomial<N, G>],
        options: &F4Options,
    ) -> crate::grobner::HilbertCounts {
        let order = MonomialOrder::GradedReverseLexicographic;
        let expected = f4(system, order).expect("within limits");
        let (actual, statistics) = f4_with_options(system, order, options).expect("within limits");
        assert_eq!(actual, expected, "{:?}", statistics.hilbert);
        statistics.hilbert
    }

    for counts in [
        same(&cyclic::<5, G>(), &options),
        same(&cyclic::<6, G>(), &options),
        same(&eco::<6, G>(), &options),
        same(&eco::<7, G>(), &options),
    ] {
        assert!(
            matches!(counts.count_route, CountRoute::Disabled { .. }),
            "{counts:?}"
        );
    }

    let x2 = Monomial::<2>::new(&[2, 0]);
    let y = Monomial::<2>::new(&[0, 1]);
    let hidden = [
        MultivariatePolynomial::<2, G>::new(&[(x2, G::new(1)), (y, G::new(1))]),
        MultivariatePolynomial::<2, G>::new(&[(x2, G::new(1))]),
    ];
    let counts = same(&hidden, &options);
    assert_eq!(
        counts.count_route,
        CountRoute::Disabled {
            degree: 2,
            reason: CountDisabled::Fell
        }
    );
    assert_eq!(counts.pairs_certified_zero, 0);
    let basis = f4_with_options(&hidden, order, &options).unwrap().0;
    assert_eq!(basis.len(), 2, "(x², y)");
}

/// `M` dense affine quadratics in `N` variables, deterministic in `seed`. With `planted`, the
/// constant terms are shifted so that a random point is a common zero.
fn dense_affine_quadratics<const N: usize, const M: usize, G: FiniteField>(
    seed: u64,
    planted: bool,
) -> Vec<MultivariatePolynomial<N, G>> {
    let mut state = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    let mut next = move || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) % 30_000 + 1
    };
    let mut monomials = vec![[0u32; N]];
    for i in 0..N {
        let mut linear = [0u32; N];
        linear[i] = 1;
        monomials.push(linear);
        for j in i..N {
            let mut quadratic = linear;
            quadratic[j] += 1;
            monomials.push(quadratic);
        }
    }
    let point: Vec<G> = (0..N).map(|_| G::new(next())).collect();
    (0..M)
        .map(|_| {
            let terms: Vec<(Monomial<N>, G)> = monomials
                .iter()
                .map(|e| (Monomial::new(e), G::new(next())))
                .collect();
            let f = MultivariatePolynomial::new(&terms);
            if planted {
                let at = f.eval(&point);
                f - MultivariatePolynomial::new(&[(Monomial::new(&[0; N]), at)])
            } else {
                f
            }
        })
        .collect()
}

/// Affine input that is not square (#1088). A certified degree's drops are final on any affine
/// input with no fall so far (note §4.4), so the route runs on overdetermined and underdetermined
/// systems, drops pairs there, and returns the deterministic basis.
#[test]
fn test_certified_zeros_drops_on_affine_input_that_is_not_square() {
    use crate::grobner::{CountRoute, HilbertSelection};
    type G = Zp2147483647;

    fn check<const N: usize, const M: usize>(seed: u64, planted: bool, drops: bool) {
        let system = dense_affine_quadratics::<N, M, G>(seed, planted);
        let label = format!("n={N} m={M} seed {seed} planted {planted}");
        let order = MonomialOrder::GradedReverseLexicographic;
        let (expected, plain) =
            f4_with_options(&system, order, &F4Options::conventional()).expect("within limits");
        for slack in [0, 4] {
            let (actual, statistics) = f4_with_options(
                &system,
                order,
                &F4Options {
                    pairs: F4Pairs {
                        hilbert: HilbertSelection::CertifiedZeros { slack },
                        ..F4Pairs::default()
                    },
                    ..F4Options::conventional()
                },
            )
            .expect("within limits");
            let counts = statistics.hilbert;
            assert_eq!(actual, expected, "{label}, slack {slack}: {counts:?}");
            assert!(
                !matches!(counts.count_route, CountRoute::Refused(_)),
                "{label}: {counts:?}"
            );
            if drops {
                assert!(counts.pairs_certified_zero > 0, "{label}: {counts:?}");
                assert!(
                    statistics.pairs_reduced < plain.pairs_reduced,
                    "{label}, slack {slack}: reduced {} pairs against {}",
                    statistics.pairs_reduced,
                    plain.pairs_reduced
                );
            }
        }
    }
    for seed in 0..3 {
        for planted in [false, true] {
            // Overdetermined, zero at degree 4: nothing to drop, since quadratics have no zero
            // reductions below the Koszul syzygies of degree 4. The zero count turns the route off.
            check::<5, 6>(seed, planted, false);
            check::<6, 8>(seed, planted, false);
            // Overdetermined with `S(4) > 0`, so degree 4 drops before the count reaches zero.
            check::<7, 8>(seed, planted, true);
            check::<8, 10>(seed, planted, true);
            // Underdetermined: `S` never reaches zero.
            check::<5, 3>(seed, planted, true);
        }
    }
}

/// Certification is reported, and its cost is visible, on an instance where it is not negligible.
#[test]
fn test_certification_cost_is_reported() {
    type G = Zp2147483647;
    let order = MonomialOrder::GradedReverseLexicographic;

    let (_, plain) = f4_with_options(
        &katsura::<6, G>(),
        order,
        &F4Options {
            diagnostics: F4Diagnostics {
                measure_stages: true,
                ..F4Diagnostics::default()
            },
            ..F4Options::conventional()
        },
    )
    .expect("within limits");
    assert!(
        plain.certification.is_none(),
        "certification was not asked for"
    );

    let (_, certified) = f4_with_options(
        &katsura::<6, G>(),
        order,
        &F4Options {
            diagnostics: F4Diagnostics {
                measure_stages: true,
                ..F4Diagnostics::default()
            },
            verification: F4Verification {
                certify: true,
                ..F4Verification::default()
            },
            ..F4Options::conventional()
        },
    )
    .expect("within limits");
    let report = certified.certification.expect("a report");
    assert!(report.is_complete());
    assert!(report.s_polynomials_checked > 0);
    assert!(
        report.generators_checked > 0,
        "the generators must be checked, not only the criterion"
    );
}

/// A zero certification budget under `certify` is a time stop carrying the check's progress, not
/// `CertificationFailed`, at one worker and at many, in two fields.
#[test]
fn test_a_certification_budget_stops_as_time_not_rejection() {
    use crate::grobner::{f4_reported, CertificationStage, StopKind};
    use std::time::Duration;

    fn check<G: crate::FiniteField>() {
        let order = MonomialOrder::GradedReverseLexicographic;
        let system = cyclic::<4, G>();
        for options in [F4Options::baseline(), F4Options::conventional()] {
            let options = F4Options {
                verification: F4Verification {
                    certify: true,
                    max_certify_time: Some(Duration::ZERO),
                    ..options.verification
                },
                ..options
            };
            let (result, statistics) = f4_reported(&system, order, &options);
            let Err(error @ F4Error::CertificationTimeBudgetExceeded { progress }) = result else {
                panic!("a zero certification budget must stop the check, not {result:?}");
            };
            assert_eq!(error.stop_kind(), StopKind::Time);
            assert_eq!(error.limit_name(), "max_certify_time");
            assert_eq!(progress.stage, CertificationStage::Generators);
            assert_eq!(progress.generators_checked, 0);
            assert!(
                statistics.certification.is_none(),
                "a stop must leave no report that could be read as a verdict"
            );
        }
    }
    check::<Zp2147483647>();
    check::<Zp541>();
}

/// An ample certification budget returns the same basis and a complete report, and the
/// computation's own `max_wall_time` is not charged for the check.
#[test]
fn test_an_ample_certification_budget_changes_nothing() {
    use std::time::Duration;

    fn check<G: crate::FiniteField>() {
        let order = MonomialOrder::GradedReverseLexicographic;
        let system = cyclic::<4, G>();
        let unbudgeted = f4_with_options(
            &system,
            order,
            &F4Options {
                verification: F4Verification {
                    certify: true,
                    ..F4Verification::default()
                },
                ..F4Options::conventional()
            },
        )
        .expect("certifies");
        let budgeted = f4_with_options(
            &system,
            order,
            &F4Options {
                verification: F4Verification {
                    certify: true,
                    max_certify_time: Some(Duration::from_secs(3600)),
                    ..F4Verification::default()
                },
                limits: F4Limits {
                    max_wall_time: Some(Duration::from_secs(3600)),
                    ..F4Limits::default()
                },
                ..F4Options::conventional()
            },
        )
        .expect("an hour is ample for both clocks");
        assert_eq!(budgeted.0, unbudgeted.0);
        let report = budgeted.1.certification.expect("certify was on");
        assert!(report.is_complete());
        assert_eq!(
            report.s_polynomials_checked,
            unbudgeted
                .1
                .certification
                .expect("certify was on")
                .s_polynomials_checked
        );
    }
    check::<Zp2147483647>();
    check::<Zp541>();
}
