use super::*;

/// `mq-random-10`'s live-entry peak sits far under the default cap, which it used to cross — #490.
///
/// #322 recorded this instance stopping at **20 000 277** live entries against the 20 000 000
/// cap — over by 0.0014%, one of three workloads whose refusal was a coincidence rather than a
/// policy. #575's defaults changed the computation underneath that: with each batch left reduced
/// the matrices are smaller, and the peak is now **3 933 045**, a factor of 5.1 under the cap.
///
/// So the question #490 asks of this workload is answered and the answer is that there is no
/// longer anything to answer: the cap does not bind here at any of the three settings below, and
/// raising it would change nothing. Asserted rather than recorded in prose because the figure is
/// exact — a live-entry count is a counter, identical on any machine and under any load — and
/// because a default that moved it back would otherwise be invisible.
///
/// `#[ignore]` for cost, not for confidence: three runs of a five-second instance is minutes in a
/// debug build, and `docs/research/f4-resource-scaling.md` §14 carries the figure.
#[test]
#[ignore]
#[cfg(feature = "external-runners")]
fn test_mq_random_10_no_longer_approaches_the_live_entry_cap() {
    use crate::grobner::external::corpus::{instance, REFERENCE_CHARACTERISTIC};
    type G = Zp2147483647;
    let built = instance(
        "mq-random-10",
        REFERENCE_CHARACTERISTIC,
        MonomialOrder::GradedReverseLexicographic,
    )
    .expect("a corpus rung");
    let names: Vec<&str> = built.variables.iter().map(String::as_str).collect();
    let mut compiled = [""; 10];
    compiled.copy_from_slice(&names[..10]);
    let system: Vec<MultivariatePolynomial<10, G>> = built
        .system
        .iter()
        .map(|t| MultivariatePolynomial::parse(t, compiled).expect("renders"))
        .collect();

    // Three caps spanning the default and the 25 000 000 that #490's 400 MB would buy. The peak is
    // a property of the computation, so all three must agree — a peak that moved with the cap
    // would mean the budget was shaping the work rather than bounding it.
    for entries in [20_000_000usize, 25_000_000, 64_000_000] {
        let options = F4Options::conventional().with_live_entries::<G>(entries);
        let (result, statistics) =
            f4_reported(&system, MonomialOrder::GradedReverseLexicographic, &options);
        assert!(
            result.is_ok(),
            "the default cap no longer binds on this instance, so no setting of it should refuse"
        );
        assert_eq!(
            statistics.max_live_nonzeros, 3_933_045,
            "the peak is the computation's, not the cap's, at cap {entries}"
        );
    }
}

// Public random MQ construction reports the same exact demand through entry and byte budgets.
#[test]
#[cfg(feature = "external-runners")]
fn test_public_mq_refusal_reports_full_construction_demand() {
    use crate::grobner::{external::corpus::random_mq_instance, f4::build_batch_matrix};

    let order = MonomialOrder::GradedReverseLexicographic;
    let instance = random_mq_instance(20, 0, 2147483647, order);
    let variables = std::array::from_fn(|i| instance.variables[i].as_str());
    let system: Vec<MultivariatePolynomial<20, Zp2147483647>> = instance
        .system
        .iter()
        .map(|p| MultivariatePolynomial::parse(p, variables).unwrap())
        .collect();
    let basis = MonicBasis::new(&system, order);
    let pairs = [CriticalPair::new(&system, 0, 1, order)];
    let options = F4Options::conventional();
    let full = build_batch_matrix(
        &basis,
        &pairs,
        order,
        &options,
        &mut ReducerCache::new(options.reduction.reducer_cache),
    )
    .unwrap();
    let demand = full.matrix.nonzeros();
    assert!(demand > 4);
    for limit in [1, demand / 2, demand - 1] {
        let capped = options.clone().with_live_entries::<Zp2147483647>(limit);
        let error = build_batch_matrix(
            &basis,
            &pairs,
            order,
            &capped,
            &mut ReducerCache::new(capped.reduction.reducer_cache),
        )
        .unwrap_err();
        assert_eq!(
            error,
            F4Error::TooManyNonzeros {
                nonzeros: demand,
                limit
            }
        );
        let byte_limit = limit * F4Options::bytes_per_entry::<Zp2147483647>();
        let capped = F4Options {
            limits: F4Limits {
                max_live_bytes: byte_limit,
                ..options.limits
            },
            ..options.clone()
        };
        let error = build_batch_matrix(
            &basis,
            &pairs,
            order,
            &capped,
            &mut ReducerCache::new(capped.reduction.reducer_cache),
        )
        .unwrap_err();
        assert_eq!(
            error,
            F4Error::TooManyLiveBytes {
                bytes: demand * F4Options::bytes_per_entry::<Zp2147483647>(),
                limit: byte_limit
            }
        );
    }
}

// Candidate-only batches preserve the full regression basis, admit the historical cap and refuse a binding cap.
#[test]
#[ignore = "large resource regression; CI runs this explicitly in ci-release"]
fn test_reduced_batches_complete_the_measured_live_budget_regression() {
    type G = PrimeFieldElement64<65537>;
    let text = include_str!("../test-data/anemoi17-cico-n5-fcico.system");
    let mut lines = text.lines();
    let names: Vec<_> = lines.next().unwrap().split(',').collect();
    let variables: [&str; 10] = names.try_into().unwrap();
    assert_eq!(lines.next(), Some("65537"));
    let polynomials = lines.collect::<Vec<_>>().join("\n");
    let system: Vec<MultivariatePolynomial<10, G>> = polynomials
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|p| MultivariatePolynomial::parse(p, variables).unwrap())
        .collect();
    let order = MonomialOrder::GradedReverseLexicographic;
    // Peaks are pinned on the serial route: a parallel batch reports its workers' reservations,
    // which depend on thread timing (#752), so its peak is an upper bound that varies by run.
    let serial = F4Options {
        parallel: F4Parallel {
            forward: crate::grobner::f4::ParallelForward::Serial,
            ..F4Parallel::default()
        },
        ..F4Options::conventional()
    };
    let (basis, stats) = f4_reported(&system, order, &serial);
    let basis = basis.expect("the default must admit the measured reduced-row workload");
    assert_eq!(basis.len(), 109);
    assert!(stats.max_live_nonzeros < 20_000_000);
    assert!(stats.candidate_reduction.targets > 0);
    let mut canonical: Vec<_> = basis.iter().map(ToString::to_string).collect();
    canonical.sort();
    assert_eq!(
        crate::util::sha256_hex(canonical.join("\n").as_bytes()),
        "0e3f388bb4c88285a2f6f77c4b4b7d31d86d7ed315cfdd9359cf073b1e342512"
    );
    for options in [F4Options::conventional(), serial.clone()] {
        let options = options.with_live_entries::<G>(20_000_000);
        let (result, capped_stats) = f4_reported(&system, order, &options);
        let capped_basis =
            result.expect("candidate-only output must admit the formerly binding cap");
        assert_eq!(capped_basis, basis);
        if options.parallel.forward == crate::grobner::f4::ParallelForward::Serial {
            assert_eq!(capped_stats.max_live_nonzeros, stats.max_live_nonzeros);
        } else {
            assert!(capped_stats.parallel_forward.batches > 0);
        }
    }

    let binding_cap = stats.max_live_nonzeros - 1;
    let options = serial.with_live_entries::<G>(binding_cap);
    let (result, _) = f4_reported(&system, order, &options);
    assert!(matches!(
        result,
        Err(F4Error::TooManyNonzeros { limit, nonzeros })
            if limit == binding_cap && nonzeros > limit
    ));
}

/// A run budgeted at its own `live_entry_requirement` is admitted under both pair-multiple
/// policies, and the requirement never understates the reported elimination peak.
#[test]
fn test_a_run_budgeted_at_its_live_entry_requirement_is_admitted() {
    use super::super::PairMultiples;
    type Narrow = crate::fields::Zp18446744073709551557;

    let order = MonomialOrder::GradedReverseLexicographic;
    for pair_multiples in [PairMultiples::Every, PairMultiples::Distinct] {
        for cap in [None, Some(16)] {
            let options = F4Options {
                pairs: F4Pairs {
                    pair_multiples,
                    max_pairs_per_batch: cap,
                    ..F4Pairs::default()
                },
                ..F4Options::conventional()
            };
            let system = katsura::<5, Narrow>();
            let (_, measured) = f4_with_options(&system, order, &options).expect("within limits");
            let requirement = measured.live_entry_requirement();
            assert!(requirement >= measured.max_live_nonzeros);
            let budgeted = options.clone().with_live_entries::<Narrow>(requirement);
            assert!(
                f4_with_options(&system, order, &budgeted).is_ok(),
                "{pair_multiples:?}, cap {cap:?}: refused at its own requirement {requirement}"
            );
        }
    }
}

/// A katsura-5 run budgeted at its own requirement reports its live budget as fully used, so the
/// pressure report sees the candidate-finishing reservation that binds above the peak (#840).
#[test]
fn test_pressure_at_the_live_entry_requirement_is_full() {
    use super::super::PairMultiples;
    type Narrow = crate::fields::Zp18446744073709551557;

    let order = MonomialOrder::GradedReverseLexicographic;
    let options = F4Options {
        pairs: F4Pairs {
            pair_multiples: PairMultiples::Distinct,
            ..F4Pairs::default()
        },
        ..F4Options::conventional()
    };
    let system = katsura::<5, Narrow>();
    let (_, measured) = f4_with_options(&system, order, &options).expect("within limits");
    let requirement = measured.live_entry_requirement();
    let budgeted = options.with_live_entries::<Narrow>(requirement);
    let (_, statistics) = f4_with_options(&system, order, &budgeted).expect("admitted");

    let live = statistics
        .budget_pressure(&budgeted)
        .into_iter()
        .find(|approach| approach.budget == "max_live_nonzeros")
        .expect("the entry budget binds over a 64-bit field");
    assert_eq!(live.observed, requirement);
    assert_eq!(live.allowance, requirement);
}
