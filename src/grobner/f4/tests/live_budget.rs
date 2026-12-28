use super::*;

// Candidate-only batches preserve the full regression basis, admit the historical cap and refuse a binding cap.
#[test]
#[ignore = "large resource regression; CI runs this explicitly in ci-release"]
fn test_reduced_batches_complete_the_measured_live_budget_regression() {
    type G = PrimeFieldElement64<65537>;
    let text = include_str!("../test-data/gf65537-10v-live-budget.system");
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
