use super::*;

/// Degree profiling does not change the basis, on every system in the correctness corpus.
///
/// The acceptance criterion M22-0 rests on: instrumentation that altered the answer would make
/// every measurement taken with it unattributable.
#[test]
fn test_profiling_degrees_changes_nothing() {
    for order in ALL_ORDERS {
        for strings in corpus() {
            let f = system(&strings);
            let plain =
                f4_with_options(&f, order, &F4Options::conventional()).expect("within limits");
            let profiled = f4_with_options(
                &f,
                order,
                &F4Options {
                    diagnostics: F4Diagnostics {
                        profile_degrees: true,
                        ..F4Diagnostics::default()
                    },
                    ..F4Options::conventional()
                },
            )
            .expect("within limits");

            assert_eq!(plain.0, profiled.0, "{:?} under {}", strings, order.name());
            // And every counter the profile is built from is identical too, since the profile only
            // files existing numbers under a degree.
            assert_eq!(
                (
                    plain.1.pairs_considered,
                    plain.1.pairs_reduced,
                    plain.1.batches,
                    plain.1.candidate_rank_contribution,
                ),
                (
                    profiled.1.pairs_considered,
                    profiled.1.pairs_reduced,
                    profiled.1.batches,
                    profiled.1.candidate_rank_contribution,
                ),
                "{:?} under {}",
                strings,
                order.name()
            );
        }
    }
}

/// The per-degree records reconcile exactly with the whole-computation counters.
///
/// Every batch is filed under exactly one degree, so the sums have to agree. A profile that drops
/// or double-counts a batch would otherwise be invisible.
#[test]
fn test_the_degree_profile_reconciles_with_the_totals() {
    type G = Zp2147483647;
    let options = F4Options {
        diagnostics: F4Diagnostics {
            profile_degrees: true,
            ..F4Diagnostics::default()
        },
        ..F4Options::conventional()
    };

    for order in ALL_ORDERS {
        for (name, statistics) in [
            (
                "katsura-4",
                f4_with_options(&katsura::<4, G>(), order, &options)
                    .expect("within limits")
                    .1,
            ),
            (
                "cyclic-4",
                f4_with_options(&cyclic::<4, G>(), order, &options)
                    .expect("within limits")
                    .1,
            ),
        ] {
            let profile = &statistics.degrees;
            assert!(!profile.is_empty(), "{} under {}", name, order.name());

            let context = format!("{} under {}", name, order.name());
            assert_eq!(
                profile.iter().map(|d| d.batches).sum::<usize>(),
                statistics.batches,
                "{}: batches",
                context
            );
            assert_eq!(
                profile.iter().map(|d| d.pairs_considered).sum::<usize>(),
                statistics.pairs_considered,
                "{}: pairs considered",
                context
            );
            assert_eq!(
                profile.iter().map(|d| d.pairs_reduced).sum::<usize>(),
                statistics.pairs_reduced,
                "{}: pairs reduced",
                context
            );
            assert_eq!(
                profile.iter().map(|d| d.new_basis_elements).sum::<usize>(),
                statistics.elements_added,
                "{}: new basis elements",
                context
            );
            assert_eq!(
                profile.iter().map(|d| d.reducer_rows).sum::<usize>(),
                statistics.reducer_rows,
                "{}: reducer rows",
                context
            );
            assert_eq!(
                profile
                    .iter()
                    .map(|d| d.candidate_rank_contribution)
                    .sum::<usize>(),
                statistics.candidate_rank_contribution,
                "{}: candidate rank",
                context
            );
            assert_eq!(
                profile.iter().map(|d| d.max_matrix_rows).max().unwrap_or(0),
                statistics.max_matrix_rows,
                "{}: largest matrix",
                context
            );
            assert_eq!(
                profile.max_degree(),
                Some(statistics.max_pair_degree),
                "{}: the highest degree selected",
                context
            );

            // Selection-time rejections only: Gebauer-Moller acts at insertion and is deliberately
            // not attributed to a degree.
            assert_eq!(
                profile
                    .iter()
                    .map(|d| d.pairs_rejected_by_criteria)
                    .sum::<usize>(),
                statistics.criteria.product + statistics.criteria.chain,
                "{}: selection-time rejections",
                context
            );
        }
    }
}

/// A matrix's monomials reach at least the degree its pairs were selected at, and often beyond it.
///
/// The two quantities are reported separately because they are different: reducer multiples carry
/// monomials above the lcm that produced them. Neither is the solving degree.
#[test]
fn test_the_matrix_degree_is_at_least_the_selection_degree() {
    type G = Zp2147483647;
    let options = F4Options {
        diagnostics: F4Diagnostics {
            profile_degrees: true,
            ..F4Diagnostics::default()
        },
        ..F4Options::conventional()
    };

    for order in ALL_ORDERS {
        let (_, statistics) =
            f4_with_options(&katsura::<5, G>(), order, &options).expect("within limits");
        for degree in statistics.degrees.iter().filter(|d| d.batches > 0) {
            assert!(
                degree.max_column_degree >= degree.degree,
                "{}: a matrix at degree {} held no monomial of that degree",
                order.name(),
                degree.degree
            );
        }
        assert!(
            statistics.max_monomial_degree >= statistics.max_pair_degree,
            "{}: {} monomial degree against {} pair degree",
            order.name(),
            statistics.max_monomial_degree,
            statistics.max_pair_degree
        );
    }
}

/// A computation that runs out of room keeps the per-degree work it already completed.
///
/// `f4_reported` is the diagnostic entry point, and the degrees reached before the failure are the
/// most informative thing it can carry: they say *where* the computation became unaffordable.
#[test]
fn test_a_failed_computation_retains_its_degree_profile() {
    type G = Zp2147483647;
    let order = MonomialOrder::Lexicographic;

    // Large enough that several degrees complete before the budget bites.
    let budget = F4Options {
        limits: F4Limits {
            max_live_nonzeros: 4_000,
            ..F4Limits::default()
        },
        diagnostics: F4Diagnostics {
            profile_degrees: true,
            ..F4Diagnostics::default()
        },
        ..F4Options::conventional()
    };
    let (result, statistics) = f4_reported(&katsura::<6, G>(), order, &budget);

    assert!(
        result.is_err(),
        "the budget was meant to be crossed; statistics: {:?}",
        statistics.batches
    );
    assert!(
        !statistics.degrees.is_empty(),
        "the degrees completed before the failure were discarded"
    );
    let (peak_degree, peak) = statistics
        .degrees
        .peak_degree()
        .expect("a matrix was built before the failure");
    assert!(peak > 0);
    assert!(peak_degree >= 2);
    // And the lowest degree reached completed without incident.
    let first = statistics
        .degrees
        .iter()
        .next()
        .expect("at least one degree");
    assert!(first.batches > 0, "the first degree built no matrix");
}

/// Every batch's new basis elements are exactly the pivots in columns no input row led with.
///
/// `candidates = rank - |input leading monomials|`, asserted on real batches rather than on
/// constructed counters. This is the identity the rank attribution in `degrees` rests on, and it is
/// what makes "useful work" a measured quantity instead of an estimate.
#[test]
fn test_the_rank_attribution_identity_holds_on_real_batches() {
    use crate::grobner::{f4::reduce_batch, trace_batches};
    type G = Zp2147483647;

    for order in ALL_ORDERS {
        for (name, traced) in [
            (
                "katsura-4",
                trace_batches(&katsura::<4, G>(), order, &F4Options::conventional()),
            ),
            (
                "cyclic-4",
                trace_batches(&cyclic::<4, G>(), order, &F4Options::conventional()),
            ),
        ] {
            let (_, _, trace) = traced.expect("within limits");
            assert!(!trace.is_empty(), "{} traced nothing", name);

            for (index, batch) in trace.batches().iter().enumerate() {
                let outcome = reduce_batch(
                    &batch.basis,
                    &batch.pairs,
                    order,
                    &F4Options::conventional(),
                )
                .expect("within limits");
                let s = &outcome.statistics;

                assert_eq!(
                    s.candidates,
                    s.elimination.rank - s.input_leading_monomials,
                    "{} under {}, batch {}: candidates against rank {} and {} input leads",
                    name,
                    order.name(),
                    index,
                    s.elimination.rank,
                    s.input_leading_monomials
                );
                assert!(
                    s.elimination.rank >= s.reducer_rows,
                    "{} under {}, batch {}: rank {} below the {} reducer rows, which are independent",
                    name,
                    order.name(),
                    index,
                    s.elimination.rank,
                    s.reducer_rows
                );
                // Reducer rows never reduce to zero, so every dependency is a pair row.
                assert_eq!(
                    s.dependent_candidate_rows(),
                    s.elimination.zero_rows,
                    "{} under {}, batch {}",
                    name,
                    order.name(),
                    index
                );
            }
        }
    }
}

// === #442: the per-step degree sequence ===

/// One entry per batch that built a matrix, on every system and order.
#[test]
fn test_the_degree_sequence_has_one_entry_per_batch() {
    type G = Zp2147483647;
    macro_rules! check {
        ($name:expr, $system:expr) => {
            for order in ALL_ORDERS {
                let (_, statistics) = f4_with_options(&$system, order, &F4Options::conventional())
                    .expect("within limits");
                assert_eq!(
                    statistics.step_degrees.len(),
                    statistics.batches,
                    "{} under {}: {} step degrees against {} batches",
                    $name,
                    order.name(),
                    statistics.step_degrees.len(),
                    statistics.batches
                );
            }
        };
    }

    check!("katsura-4", katsura::<4, G>());
    check!("katsura-5", katsura::<5, G>());
    check!("cyclic-4", cyclic::<4, G>());
    check!("cyclic-5", cyclic::<5, G>());
}

/// `max_pair_degree` bounds the sequence's maximum, and on the corpus the two are equal.
///
/// The inequality is the invariant — `max_pair_degree` is accumulated over pairs as selected,
/// before the criteria run, so a selection every criterion discarded raises it without adding a
/// step. The equality is an observation about these systems, asserted so that a change which
/// starts producing fully-discarded top-degree selections is visible rather than silent.
#[test]
fn test_the_sequence_maximum_agrees_with_max_pair_degree() {
    type G = Zp2147483647;
    for order in ALL_ORDERS {
        let (_, statistics) =
            f4_with_options(&katsura::<5, G>(), order, &F4Options::conventional())
                .expect("within limits");
        let observed = statistics
            .observed_solving_degree()
            .expect("matrices were built");
        assert!(
            observed <= statistics.max_pair_degree,
            "{}: {observed} against {}",
            order.name(),
            statistics.max_pair_degree
        );
        assert_eq!(observed, statistics.max_pair_degree, "{}", order.name());
    }
}

/// The sequence agrees batch for batch with the independent per-degree profile.
///
/// The first of the two checks the issue asks for: the sequence tested against something other
/// than itself. [`DegreeProfile`](super::super::degrees::DegreeProfile) is a separate mechanism — keyed
/// *by* degree rather than by step, recorded at a different point in the loop, and gated on
/// `profile_degrees` — so the number of batches it files under each degree is a figure neither
/// recording derives from the other.
#[test]
fn test_the_sequence_agrees_with_the_per_degree_profile() {
    type G = Zp2147483647;
    let options = F4Options {
        diagnostics: F4Diagnostics {
            profile_degrees: true,
            ..F4Diagnostics::default()
        },
        ..F4Options::conventional()
    };

    for order in ALL_ORDERS {
        let (_, statistics) =
            f4_with_options(&katsura::<5, G>(), order, &options).expect("within limits");
        for degree in statistics.degrees.iter() {
            let steps = statistics
                .step_degrees
                .iter()
                .filter(|d| **d == degree.degree)
                .count();
            assert_eq!(
                steps,
                degree.batches,
                "{}: degree {} has {steps} steps against {} profiled batches",
                order.name(),
                degree.degree,
                degree.batches
            );
        }
    }
}

/// On a homogeneous ideal under a graded order every basis degree appears in the sequence.
///
/// The second check, and the one against mathematics rather than against another counter. Over a
/// homogeneous ideal every reduced-basis element is homogeneous, and one of degree `d` that is not
/// an input generator is the leading row of a matrix whose pairs had lcm degree `d` — so `d` must
/// appear in the sequence. The basis is independently checked against `buchberger` by this
/// module's other tests, which is what makes it an oracle here.
///
/// **The sequence may run past the basis's top degree, and does here.** F4 cannot know the basis
/// is complete until a degree yields nothing, so grlex selects a batch at degree five and emits
/// no element of degree five. That is why the relation asserted is containment and a bound, not
/// equality: the overshoot is the termination argument, not a miscount.
#[test]
fn test_a_homogeneous_ideal_reaches_its_basis_degree() {
    // x^2 + yz, y^2 + xz, z^2 + xy: homogeneous quadrics, so every basis element is homogeneous
    // and the input contributes nothing above degree two.
    let system = [parse("x^2 + y*z"), parse("y^2 + x*z"), parse("z^2 + x*y")];

    for order in [
        MonomialOrder::GradedLexicographic,
        MonomialOrder::GradedReverseLexicographic,
    ] {
        let (basis, statistics) =
            f4_with_options(&system, order, &F4Options::conventional()).expect("within limits");
        let basis_degree = basis
            .iter()
            .map(|f| f.leading_monomial(order).degree())
            .max()
            .expect("a nonempty basis");
        let observed = statistics
            .observed_solving_degree()
            .expect("matrices were built");
        assert!(
            basis_degree > 2,
            "{}: the test is vacuous if the basis adds nothing above the input",
            order.name()
        );
        assert!(
            statistics.step_degrees.contains(&basis_degree),
            "{}: a basis element of degree {basis_degree} with no step at that degree: {:?}",
            order.name(),
            statistics.step_degrees
        );
        assert!(
            observed >= basis_degree,
            "{}: the sequence stopped at {observed} with a basis element of degree {basis_degree}",
            order.name()
        );
    }
}

/// Descents in the sequence are exactly what `degree_regressions` counts them as, or fewer.
///
/// A degree-fall is invisible in a maximum, which is the whole reason for recording the sequence.
/// `degree_regressions` is counted per *selection*, so it can exceed the descents between steps —
/// never the other way round, which is the direction a miscount would show up in.
#[test]
fn test_descents_in_the_sequence_are_within_the_regression_count() {
    type G = Zp2147483647;
    for order in ALL_ORDERS {
        let (_, statistics) = f4_with_options(&cyclic::<5, G>(), order, &F4Options::conventional())
            .expect("within limits");
        let descents = statistics
            .step_degrees
            .windows(2)
            .filter(|pair| pair[1] < pair[0])
            .count();
        assert!(
            descents <= statistics.degree_regressions,
            "{}: {descents} descents against {} regressions",
            order.name(),
            statistics.degree_regressions
        );
    }
}

/// A computation that runs out of room keeps the degrees it reached before the failure.
#[test]
fn test_a_failed_computation_retains_its_degree_sequence() {
    type G = Zp2147483647;
    let options = F4Options {
        limits: F4Limits {
            max_batches: Some(3),
            ..F4Limits::default()
        },
        ..F4Options::conventional()
    };
    let (_, statistics) = f4_reported(&katsura::<5, G>(), MonomialOrder::Lexicographic, &options);
    assert_eq!(statistics.step_degrees.len(), statistics.batches);
    assert!(!statistics.step_degrees.is_empty(), "three batches ran");
}
