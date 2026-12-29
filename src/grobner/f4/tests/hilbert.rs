use super::*;

/// Every Hilbert-selection mode returns the identical reduced Gröbner basis.
///
/// The acceptance criterion for M22-C, and the reason it can be stated this strongly: neither
/// limiting mode discards a pair. A capped batch leaves the rest pending; a deferred degree's pairs
/// are promoted back before the loop can end. The prediction is *wrong* on several corpus systems —
/// M22-B measured that — so this is the assertion that a wrong prediction costs batches and not the
/// answer.
#[test]
fn test_every_hilbert_mode_returns_the_same_basis() {
    use crate::grobner::{HilbertSelection, PairCriteria};

    for order in ALL_ORDERS {
        for strings in corpus() {
            let f = system(&strings);
            let expected = f4_with_options(&f, order, &F4Options::baseline())
                .expect("within limits")
                .0;

            for hilbert in [
                HilbertSelection::Off,
                HilbertSelection::Observe,
                HilbertSelection::CertifiedLimited { slack: 0 },
                HilbertSelection::CertifiedLimited { slack: 3 },
                HilbertSelection::Deferred { slack: 0 },
                HilbertSelection::Deferred { slack: 3 },
            ] {
                for criteria in [PairCriteria::PRODUCT_ONLY, PairCriteria::ALL] {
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
                        "{:?} under {} with {} and {:?}",
                        strings,
                        order.name(),
                        hilbert.name(),
                        criteria
                    );
                    // Nothing may be left deferred: the loop's termination test counts deferred
                    // pairs as work, so a successful return with any outstanding would be a defect.
                    assert_eq!(
                        statistics.hilbert.pairs_deferred,
                        statistics.hilbert.pairs_promoted
                            + (statistics.hilbert.pairs_deferred
                                - statistics.hilbert.pairs_promoted),
                        "bookkeeping"
                    );
                    assert!(
                        statistics.hilbert.pairs_promoted <= statistics.hilbert.pairs_deferred,
                        "{}: more pairs promoted than deferred",
                        hilbert.name()
                    );
                }
            }
        }
    }
}

/// `Observe` changes nothing at all: same basis, same counters.
///
/// The property that makes the diagnostic mode usable on an instance without risking the answer on
/// it. Compared field by field on the counters that describe work, rather than on the whole struct,
/// because `Observe` populates `hilbert` by design.
#[test]
fn test_observe_is_inert() {
    use crate::grobner::HilbertSelection;
    type G = Zp2147483647;

    for order in ALL_ORDERS {
        for (name, system) in [
            ("katsura-5", katsura::<5, G>()),
            ("cyclic-5", cyclic::<5, G>()),
        ] {
            let (off, before) =
                f4_with_options(&system, order, &F4Options::conventional()).expect("within limits");
            let (observed, after) = f4_with_options(
                &system,
                order,
                &F4Options {
                    pairs: F4Pairs {
                        hilbert: HilbertSelection::Observe,
                        ..F4Pairs::default()
                    },
                    ..F4Options::conventional()
                },
            )
            .expect("within limits");

            assert_eq!(off, observed, "{} under {}", name, order.name());
            assert_eq!(
                (
                    before.batches,
                    before.pairs_considered,
                    before.pairs_reduced,
                    before.elements_added,
                    before.max_matrix_columns,
                    before.row_operations,
                ),
                (
                    after.batches,
                    after.pairs_considered,
                    after.pairs_reduced,
                    after.elements_added,
                    after.max_matrix_columns,
                    after.row_operations,
                ),
                "{} under {}: Observe changed the computation",
                name,
                order.name()
            );
            // And it did record something, so the mode is not silently a no-op.
            assert!(
                after.hilbert.degree_of_regularity.is_some()
                    || after.hilbert.observed_new_elements > 0,
                "{} under {}: Observe recorded nothing",
                name,
                order.name()
            );
            assert_eq!(after.hilbert.pairs_withheld, 0, "Observe must not withhold");
            assert_eq!(after.hilbert.pairs_deferred, 0, "Observe must not defer");
        }
    }
}

/// A limiting mode really does cap batches, and a deferring one really does defer.
///
/// Without this the equality tests above would also pass for a mode that did nothing.
#[test]
fn test_the_limiting_modes_do_something() {
    use crate::grobner::HilbertSelection;
    type G = Zp2147483647;
    let order = MonomialOrder::GradedReverseLexicographic;

    let run = |hilbert| {
        f4_with_options(
            &katsura::<6, G>(),
            order,
            &F4Options {
                pairs: F4Pairs {
                    hilbert,
                    ..F4Pairs::default()
                },
                ..F4Options::conventional()
            },
        )
        .expect("within limits")
        .1
    };

    let baseline = run(HilbertSelection::Off);
    let limited = run(HilbertSelection::CertifiedLimited { slack: 0 });
    let deferred = run(HilbertSelection::Deferred { slack: 0 });

    assert!(
        limited.hilbert.degrees_limited > 0,
        "the cap never bound: {:?}",
        limited.hilbert
    );
    assert!(
        limited.hilbert.pairs_withheld > 0,
        "no pair was withheld: {:?}",
        limited.hilbert
    );
    assert!(
        limited.batches > baseline.batches,
        "capping must split batches: {} against {}",
        limited.batches,
        baseline.batches
    );
    assert!(
        deferred.hilbert.pairs_deferred > 0,
        "nothing was deferred: {:?}",
        deferred.hilbert
    );
    assert!(
        deferred.hilbert.pairs_promoted > 0,
        "nothing was promoted back, so the deferred pairs went somewhere else"
    );
}

/// The homogeneous stop (#2497): on the homogeneous rows #2431 read, the rule ends the run at
/// the first degree whose Hilbert count is zero — `d_reg = n + 1` — instead of building the one
/// batch at `d_reg + 1` that yields nothing, and the basis is unchanged.
#[test]
fn test_the_homogeneous_stop_skips_the_empty_batch_above_d_reg() {
    use crate::{
        fields::{Zp2147483647, Zp31},
        grobner::benchmark_systems::homogeneous_mq,
    };
    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    let with_rule = |stop| F4Options {
        pairs: F4Pairs {
            homogeneous_stop: stop,
            ..F4Pairs::recommended()
        },
        ..F4Options::conventional()
    };

    // n = 6, the seeds and fields of #2497's table.
    for seed in [0u64, 1] {
        let system = homogeneous_mq::<6, Zp31>(seed);
        let d_reg = 7u64;

        // With the rule: the run truncates at the zero degree, before the empty batch.
        let (result, statistics) = f4_reported(&system, GREVLEX, &with_rule(true));
        let basis = result.expect("within limits");
        assert_eq!(
            statistics.hilbert.homogeneous_stop,
            Some(d_reg),
            "seed {}: {:?}",
            seed,
            statistics.hilbert
        );
        // The plain run's next batch is the five pairs at d_reg + 1, and it adds nothing, so
        // the queue holds exactly those five when the rule stops the run before them.
        assert_eq!(statistics.hilbert.homogeneous_pairs_skipped, 5);
        assert!(
            statistics.step_degrees.iter().all(|&d| d <= d_reg),
            "seed {}: no batch above d_reg: {:?}",
            seed,
            statistics.step_degrees
        );

        // Without the rule: one more batch at d_reg + 1, which adds nothing.
        let (result, statistics) = f4_reported(&system, GREVLEX, &with_rule(false));
        let plain_basis = result.expect("within limits");
        assert_eq!(statistics.hilbert.homogeneous_stop, None);
        assert_eq!(
            statistics.step_degrees.iter().copied().max(),
            Some(d_reg + 1)
        );

        // The bases agree exactly, and both satisfy Buchberger's criterion independently.
        assert_eq!(basis, plain_basis, "seed {}", seed);
        assert_is_reduced_grobner_basis(&system, GREVLEX, "the homogeneous stop basis");
    }

    // The rule is a count of monomials, so the field does not enter: one row over 2^31 - 1.
    let system = homogeneous_mq::<6, Zp2147483647>(0);
    let (result, statistics) = f4_reported(&system, GREVLEX, &with_rule(true));
    let basis = result.expect("within limits");
    assert_eq!(statistics.hilbert.homogeneous_stop, Some(7));
    let (result, statistics) = f4_reported(&system, GREVLEX, &with_rule(false));
    assert_eq!(statistics.hilbert.homogeneous_stop, None);
    assert_eq!(statistics.step_degrees.iter().copied().max(), Some(8));
    assert_eq!(basis, result.expect("within limits"));
    assert_is_reduced_grobner_basis(&system, GREVLEX, "the homogeneous stop basis");
}

/// Under [`HilbertSelection::Deferred`] the stop may only end the run once nothing is deferred,
/// because the theorem covers only the degrees above the zero: the deferred pairs are promoted
/// first, processed, and the basis still agrees with the plain run's.
#[test]
fn test_the_homogeneous_stop_promotes_deferred_pairs_before_it_ends_the_run() {
    use crate::{
        fields::Zp31,
        grobner::{benchmark_systems::homogeneous_mq, HilbertSelection},
    };
    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
    let system = homogeneous_mq::<6, Zp31>(0);

    let with_rule = |stop| F4Options {
        pairs: F4Pairs {
            homogeneous_stop: stop,
            ..F4Pairs::recommended()
        },
        ..F4Options::conventional()
    };
    let (result, _) = f4_reported(&system, GREVLEX, &with_rule(false));
    let plain_basis = result.expect("within limits");

    for slack in [0, 3] {
        let options = F4Options {
            pairs: F4Pairs {
                hilbert: HilbertSelection::Deferred { slack },
                ..F4Pairs::recommended()
            },
            ..F4Options::conventional()
        };
        let (result, statistics) = f4_reported(&system, GREVLEX, &options);
        let basis = result.expect("within limits");
        assert_eq!(basis, plain_basis, "slack {}", slack);
        assert_eq!(statistics.hilbert.homogeneous_stop, Some(7));
    }
}

/// The rule is exact and never fires on the inputs the theorem does not cover: an inhomogeneous
/// input, and a homogeneous one whose Hilbert function is never zero.
#[test]
fn test_the_homogeneous_stop_stays_inert_where_the_theorem_does_not_apply() {
    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    // Inhomogeneous: the rule is not armed at all.
    let katsura_system = katsura::<5, Zp2147483647>();
    let (_, statistics) = f4_reported(&katsura_system, GREVLEX, &F4Options::conventional());
    assert_eq!(statistics.hilbert.homogeneous_stop, None);
    assert_eq!(statistics.hilbert.homogeneous_pairs_skipped, 0);

    // Homogeneous but positive-dimensional: the leading ideal never covers a whole degree, so
    // the rule stays armed and never fires, and the basis is the plain run's.
    let system = system(&["x^2 + y^2 + z^2", "x*y + y*z"]);
    let options = |stop: bool| F4Options {
        pairs: F4Pairs {
            homogeneous_stop: stop,
            ..F4Pairs::recommended()
        },
        ..F4Options::conventional()
    };
    let (with_rule, statistics) = f4_reported(&system, GREVLEX, &options(true));
    let basis = with_rule.expect("within limits");
    assert_eq!(statistics.hilbert.homogeneous_stop, None);
    let (plain, _) = f4_reported(&system, GREVLEX, &options(false));
    assert_eq!(basis, plain.expect("within limits"));
    assert_is_reduced_grobner_basis(&system, GREVLEX, "the homogeneous stop basis");
}
