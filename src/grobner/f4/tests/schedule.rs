use super::*;

/// Every pair schedule returns the identical reduced Gröbner basis, on the correctness corpus and
/// under every monomial order and every criterion combination.
///
/// The acceptance criterion for M22-A. A schedule is not a criterion: it discards nothing, so it
/// cannot change the answer. That has to be asserted against the criteria as well as alone, because
/// the chain criterion's soundness argument refers to which pairs have been *processed*, and a
/// schedule changes the order in which they are.
#[test]
fn test_every_schedule_returns_the_same_basis() {
    use crate::grobner::{PairCriteria, PairSchedule};

    for order in ALL_ORDERS {
        for strings in corpus() {
            let f = system(&strings);
            for criteria in [
                PairCriteria::NONE,
                PairCriteria::PRODUCT_ONLY,
                PairCriteria::ALL,
            ] {
                let expected = f4_with_options(
                    &f,
                    order,
                    &F4Options {
                        pairs: F4Pairs {
                            criteria,
                            schedule: PairSchedule::DegreeThenLcm,
                            ..F4Pairs::baseline()
                        },
                        ..F4Options::baseline()
                    },
                )
                .expect("within limits")
                .0;

                for schedule in PairSchedule::ALL {
                    let actual = f4_with_options(
                        &f,
                        order,
                        &F4Options {
                            pairs: F4Pairs {
                                criteria,
                                schedule,
                                ..F4Pairs::baseline()
                            },
                            ..F4Options::baseline()
                        },
                    )
                    .expect("within limits")
                    .0;
                    assert_eq!(
                        actual,
                        expected,
                        "{:?} under {} with {:?} and {}",
                        strings,
                        order.name(),
                        criteria,
                        schedule.name()
                    );
                }
            }
        }
    }
}

/// Every schedule agrees on the benchmark families, including under a batch cap.
///
/// The cap is the case that matters: without one, a batch is the whole degree whatever the schedule
/// chose, so the batch *sets* are identical. With one, the schedule decides which pairs of a degree
/// share a matrix — so the candidates differ, the trajectory differs, and the *basis* still must
/// not.
#[test]
fn test_every_schedule_agrees_under_a_batch_cap() {
    use crate::grobner::PairSchedule;
    type G = Zp2147483647;

    for order in ALL_ORDERS {
        for cap in [None, Some(1), Some(4)] {
            for (name, system) in [
                ("katsura-4", katsura::<4, G>()),
                ("cyclic-4", cyclic::<4, G>()),
            ] {
                let expected = f4_with_options(
                    &system,
                    order,
                    &F4Options {
                        pairs: F4Pairs {
                            max_pairs_per_batch: cap,
                            ..F4Pairs::default()
                        },
                        ..F4Options::conventional()
                    },
                )
                .expect("within limits")
                .0;

                for schedule in PairSchedule::ALL {
                    let (basis, statistics) = f4_with_options(
                        &system,
                        order,
                        &F4Options {
                            pairs: F4Pairs {
                                max_pairs_per_batch: cap,
                                schedule,
                                ..F4Pairs::default()
                            },
                            ..F4Options::conventional()
                        },
                    )
                    .expect("within limits");
                    assert_eq!(
                        basis,
                        expected,
                        "{} under {} at cap {:?} with {}",
                        name,
                        order.name(),
                        cap,
                        schedule.name()
                    );
                    assert!(statistics.pairs_reduced > 0);
                }
            }
        }
    }
}

/// What a schedule can and cannot change, measured rather than assumed.
///
/// Uncapped, a batch is every pending pair of its degree, so the batch *sets* are identical whatever
/// the schedule — and since a matrix's row set is then identical too, so is its row space, so the
/// pivot columns and therefore the leading monomials of the new basis elements are identical. The
/// basis grows the same way, the queue evolves the same way, and `batches` and `pairs_reduced` come
/// out equal.
///
/// **It does not follow that the computation is identical.** Row echelon form depends on the order
/// the rows are taken in, so the candidates' *tails* differ, and a different tail is a different
/// set of monomials for the next batch's symbolic preprocessing to cover. On katsura-5 grevlex the
/// widest matrix is 146 columns under the baseline and 166 under `SmallMultiplier`, with every pair
/// and batch count identical. So a schedule is never inert, and a measurement of one has to be an
/// end-to-end measurement.
#[test]
fn test_what_an_uncapped_schedule_changes() {
    use crate::grobner::PairSchedule;
    type G = Zp2147483647;
    let order = MonomialOrder::GradedReverseLexicographic;

    let shape = |cap, schedule| {
        let (basis, statistics) = f4_with_options(
            &katsura::<5, G>(),
            order,
            &F4Options {
                pairs: F4Pairs {
                    max_pairs_per_batch: cap,
                    schedule,
                    ..F4Pairs::default()
                },
                reduction: F4Reduction {
                    // Echelon representatives explicitly. This test's subject is row order reaching
                    // later batches *through* them, and #575's `reduce_batch_rows` default normalizes
                    // a candidate's tail — which is the mechanism, so under it every schedule reaches
                    // the same widths and the measurement below has nothing to observe. That the
                    // default erases this effect is a finding about the default, not a reason to stop
                    // measuring the schedule.
                    reduce_batch_rows: false,
                    ..F4Reduction::conventional()
                },
                ..F4Options::conventional()
            },
        )
        .expect("within limits");
        (
            basis,
            statistics.batches,
            statistics.pairs_reduced,
            statistics.max_matrix_columns,
        )
    };

    let baseline = shape(None, PairSchedule::DegreeThenLcm);
    let mut widths = vec![baseline.3];
    for schedule in PairSchedule::ALL {
        let other = shape(None, schedule);
        assert_eq!(other.0, baseline.0, "{}: the basis moved", schedule.name());
        assert_eq!(
            (other.1, other.2),
            (baseline.1, baseline.2),
            "{}: an uncapped batch is the whole degree, so the counts must match",
            schedule.name()
        );
        widths.push(other.3);
    }
    // And at least one schedule did reach a different matrix width, through the echelon
    // representatives rather than through the pair sets.
    widths.dedup();
    assert!(
        widths.len() > 1,
        "no schedule changed the matrix width, so row order is not reaching later batches"
    );

    // Capped, the pair sets themselves differ, so a count moves too.
    assert_ne!(
        (
            shape(Some(2), PairSchedule::DegreeThenLcm).1,
            shape(Some(2), PairSchedule::DegreeThenLcm).3
        ),
        (
            shape(Some(2), PairSchedule::LargeMultiplierDegree).1,
            shape(Some(2), PairSchedule::LargeMultiplierDegree).3
        ),
        "a capped batch under two schedules took the same shape"
    );
}

/// Lower-degree relations occur, and the schedule goes straight back down to them.
///
/// M22-D's question, as a measurement rather than an argument. F4 selects the lowest pending degree
/// every time, so a relation that creates lower-degree pairs is acted on at the very next batch —
/// but "so it must be exploited" is a claim about the implementation, and this is the counter that
/// checks it.
#[test]
fn test_mutants_occur_and_the_schedule_returns_to_them() {
    type G = Zp2147483647;

    let mut any_mutants = false;
    let mut any_regression = false;
    let mut any_attributed = false;

    for order in ALL_ORDERS {
        for (name, statistics) in [
            (
                "katsura-5",
                f4_with_options(&katsura::<5, G>(), order, &F4Options::conventional())
                    .expect("within limits")
                    .1,
            ),
            (
                "katsura-6",
                f4_with_options(&katsura::<6, G>(), order, &F4Options::conventional())
                    .expect("within limits")
                    .1,
            ),
            (
                "cyclic-5",
                f4_with_options(&cyclic::<5, G>(), order, &F4Options::conventional())
                    .expect("within limits")
                    .1,
            ),
        ] {
            let context = format!("{} under {}", name, order.name());

            // A mutant is a relation below the degree of the batch that found it, so the gap is
            // positive exactly when one occurred.
            assert_eq!(
                statistics.mutant_elements > 0,
                statistics.batches_with_mutants > 0,
                "{}: the element and batch counts disagree",
                context
            );
            assert_eq!(
                statistics.batches_with_mutants > 0,
                statistics.max_mutant_degree_gap > 0,
                "{}: a batch with a mutant must have a positive degree gap",
                context
            );
            assert!(
                statistics.batches_with_mutants <= statistics.batches,
                "{}: more batches with mutants than batches",
                context
            );
            assert!(
                statistics.mutant_elements >= statistics.batches_with_mutants,
                "{}: fewer mutant elements than batches that produced one",
                context
            );
            assert!(
                statistics.regressions_after_mutants <= statistics.degree_regressions,
                "{}: attributed more regressions than occurred",
                context
            );
            assert_eq!(
                statistics.degree_regressions > 0,
                statistics.max_degree_drop > 0,
                "{}: a regression must have a positive drop",
                context
            );

            any_mutants |= statistics.mutant_elements > 0;
            any_regression |= statistics.degree_regressions > 0;
            any_attributed |= statistics.regressions_after_mutants > 0;
        }
    }

    assert!(any_mutants, "no instance produced a lower-degree relation");
    assert!(
        any_regression,
        "no instance ever returned to a lower degree, so nothing exploits a mutant"
    );
    assert!(
        any_attributed,
        "no regression followed a batch that produced a mutant, so the mechanism was never observed"
    );
}

/// The next batch is always at the lowest pending degree — which is why a mutant needs no
/// mechanism.
///
/// The structural half of M22-D's answer. `select_batch` takes the minimum degree available, so a
/// relation that creates a pair below the current degree is selected *next*, before any remaining
/// pair of the current degree. Asserted here on a live queue rather than inferred from the
/// selection code.
#[test]
fn test_a_lower_degree_pair_is_selected_before_the_current_degree_finishes() {
    use crate::grobner::{CriterionCounts, PairCriteria, PairQueue};
    use crate::Monomial;

    // Leading monomials x^3, y^3 — one pair, at degree six.
    let mut leads = vec![
        Monomial::<3>::new(&[3, 0, 0]),
        Monomial::<3>::new(&[0, 3, 0]),
    ];
    let mut counts = CriterionCounts::default();
    let mut queue = PairQueue::seeded_from_leads(&leads, &PairCriteria::NONE, &mut counts);
    assert_eq!(queue.next_degree(), Some(6));

    // Take it, then append a "mutant" of degree one, as a batch at degree six might.
    let batch = queue.select_batch(None);
    assert_eq!(batch.len(), 1);
    leads.push(Monomial::<3>::new(&[0, 0, 1]));
    queue.push_pairs_from_leads(&leads, 2, &PairCriteria::NONE, &mut counts);

    // Its pairs are at degree four, and that is what comes out next — with no mechanism asked for.
    assert_eq!(
        queue.next_degree(),
        Some(4),
        "the lowest pending degree must be the mutant's, not the batch's"
    );
    let next = queue.select_batch(None);
    assert!(
        next.iter().all(|pair| pair.degree == 4),
        "the next batch mixed degrees: {:?}",
        next.iter().map(|p| p.degree).collect::<Vec<_>>()
    );
}
