use super::*;

/// The matrix interreduction route falls back when its elimination would cross the live-entry
/// allowance, and the run still returns the right basis — #536.
///
/// The allowance is set from the pass's own measured high-water mark rather than from a constant,
/// and above the batch loop's own peak, so the refusal under test is the interreduction's and not a
/// batch's.
#[test]
fn test_the_matrix_interreduction_falls_back_on_its_elimination_working_set() {
    type G = Zp2147483647;
    let order = MonomialOrder::GradedReverseLexicographic;
    let system = katsura::<6, G>();

    // Echelon batches explicitly. This test's premise is an interreduction pass whose working set
    // dominates the batch loop's, and #575's `reduce_batch_rows` default removes the closure that
    // makes it large — under it the guard below correctly reports that the test would no longer be
    // about the interreduction. That the default shrinks this pass is #575's finding; this test is
    // about the budget seeing the pass's elimination, so it keeps the configuration that has one.
    let unbounded = F4Options {
        reduction: F4Reduction {
            interreduction: InterreductionRoute::Matrix,
            reduce_batch_rows: false,
            ..F4Reduction::conventional()
        },
        limits: F4Limits {
            max_live_nonzeros: usize::MAX,
            max_live_bytes: usize::MAX,
            ..F4Limits::default()
        },
        ..F4Options::conventional()
    };
    let (basis, statistics) =
        f4_with_options(&system, order, &unbounded).expect("katsura-6 completes");
    let matrix = statistics
        .interreduction_matrix
        .expect("the matrix route recorded its pass");
    assert!(
        matrix.peak_nonzeros > matrix.nonzeros,
        "elimination fills the matrix in: built {}, peak {}",
        matrix.nonzeros,
        matrix.peak_nonzeros
    );
    assert!(
        statistics.max_live_nonzeros < matrix.peak_nonzeros,
        "the batch loop's peak {} must sit under the interreduction's {} for this test to be \
         about the interreduction",
        statistics.max_live_nonzeros,
        matrix.peak_nonzeros
    );

    // One entry below what the pass needs. Everything else in the computation fits.
    let entries = matrix.peak_nonzeros - 1;
    let bounded = F4Options {
        reduction: F4Reduction {
            interreduction: InterreductionRoute::Matrix,
            reduce_batch_rows: false,
            ..F4Reduction::conventional()
        },
        limits: F4Limits {
            max_live_nonzeros: entries,
            max_live_bytes: entries * F4Options::bytes_per_entry::<G>(),
            ..F4Limits::default()
        },
        ..F4Options::conventional()
    };
    let (fallback, statistics) =
        f4_with_options(&system, order, &bounded).expect("the fallback completes the computation");
    let refused = statistics
        .interreduction_matrix
        .expect("a fallback is recorded");
    assert!(refused.fell_back, "the route fell back rather than running");
    assert_eq!(
        (refused.rows, refused.columns, refused.nonzeros),
        (matrix.rows, matrix.columns, matrix.nonzeros),
        "a fallback on the elimination records the matrix it refused"
    );
    match refused.refused_by {
        Some(MatrixRefusal::LiveEntries { nonzeros }) => assert!(
            nonzeros > entries,
            "the refusal names the count that crossed {entries}, got {nonzeros}"
        ),
        other => panic!("expected a live-entry refusal, got {other:?}"),
    }
    assert_eq!(
        fallback, basis,
        "the fallback is the division route over the same basis, so the answer is unchanged"
    );
}

/// The default interreduction route is `ByOrder`, and the default batch form is reduced — #575.
///
/// `interreduction_matrix` is recorded only on the matrix route, so its presence under a graded
/// order and absence under lex is the observable that says `ByOrder` is the default and resolving.
///
/// Both flags moved together because neither is worth much without the other. Measured on
/// `mq-random-10` as a five-engine board cohort, three reps an arm
/// (`docs/research/interreduction-cost.md` §3f):
///
/// | arm | mean | against Singular |
/// |---|---:|---|
/// | division + echelon, the old default | 27 536 ms | 3.74x behind |
/// | division + reduced | 5 954 ms | 1.24x ahead |
/// | matrix + echelon | 7 437 ms | parity |
/// | **ByOrder + reduced, the new default** | **4 696 ms** | **1.57x ahead** |
#[test]
fn test_the_defaults_are_by_order_and_reduced_batch_rows() {
    type G = Zp2147483647;
    let options = F4Options::conventional();
    assert!(
        options.reduction.reduce_batch_rows,
        "#575 made a reduced batch form the default"
    );
    assert_eq!(
        options.reduction.interreduction,
        InterreductionRoute::ByOrder
    );

    for order in [
        MonomialOrder::GradedReverseLexicographic,
        MonomialOrder::GradedLexicographic,
    ] {
        let (_, statistics) = f4_reported(&katsura::<4, G>(), order, &options);
        assert!(
            statistics.interreduction_matrix.is_some(),
            "the default divided under {}, where the matrix route is measured ahead",
            order.name()
        );
    }

    let (_, statistics) = f4_reported(&katsura::<4, G>(), MonomialOrder::Lexicographic, &options);
    assert!(
        statistics.interreduction_matrix.is_none(),
        "the default built a matrix under lex, which is a regression on every shape-position rung"
    );
}

/// `ByOrder` builds a matrix under the graded orders and divides under lex.
///
/// The order criterion lives in one function so the dispatch and anything reporting which route
/// will run cannot disagree; this checks the dispatch actually consults it.
#[test]
fn test_by_order_builds_a_matrix_under_the_graded_orders_only() {
    type G = Zp2147483647;
    let options = F4Options {
        reduction: F4Reduction {
            interreduction: InterreductionRoute::ByOrder,
            ..F4Reduction::conventional()
        },
        ..F4Options::conventional()
    };

    for order in [
        MonomialOrder::GradedReverseLexicographic,
        MonomialOrder::GradedLexicographic,
    ] {
        let (_, statistics) = f4_reported(&katsura::<4, G>(), order, &options);
        assert!(
            statistics.interreduction_matrix.is_some(),
            "ByOrder took the division route under {}",
            order.name()
        );
    }

    let (_, statistics) = f4_reported(&katsura::<4, G>(), MonomialOrder::Lexicographic, &options);
    assert!(
        statistics.interreduction_matrix.is_none(),
        "ByOrder built a matrix under lex, which #507 measured as a regression of up to 6.25x"
    );
}

/// Either route can still be demanded explicitly, whatever the order says.
#[test]
fn test_an_explicit_route_overrides_the_order() {
    type G = Zp2147483647;

    let (_, forced_matrix) = f4_reported(
        &katsura::<4, G>(),
        MonomialOrder::Lexicographic,
        &F4Options {
            reduction: F4Reduction {
                interreduction: InterreductionRoute::Matrix,
                ..F4Reduction::conventional()
            },
            ..F4Options::conventional()
        },
    );
    assert!(
        forced_matrix.interreduction_matrix.is_some(),
        "an explicit Matrix was overridden by the order"
    );

    let (_, forced_division) = f4_reported(
        &katsura::<4, G>(),
        MonomialOrder::GradedReverseLexicographic,
        &F4Options {
            reduction: F4Reduction {
                interreduction: InterreductionRoute::Division,
                ..F4Reduction::conventional()
            },
            ..F4Options::conventional()
        },
    );
    assert!(
        forced_division.interreduction_matrix.is_none(),
        "an explicit Division was overridden by the order"
    );
}

/// `tail_only_interreduction` returns the same reduced basis as the full echelon matrix route and
/// as division, under both batch-row configurations, and records its pass.
#[test]
fn test_tail_only_interreduction_matches_the_other_routes() {
    let order = MonomialOrder::GradedReverseLexicographic;
    let system = katsura::<6, Zp2147483647>();
    for reduce_batch_rows in [false, true] {
        let run = |interreduction, tail_only_interreduction| {
            f4_with_options(
                &system,
                order,
                &F4Options {
                    reduction: F4Reduction {
                        interreduction,
                        tail_only_interreduction,
                        reduce_batch_rows,
                        ..F4Reduction::conventional()
                    },
                    ..F4Options::conventional()
                },
            )
            .expect("katsura-6 completes")
        };
        let (division, _) = run(InterreductionRoute::Division, false);
        let (echelon, echelon_statistics) = run(InterreductionRoute::Matrix, false);
        let (tails, tails_statistics) = run(InterreductionRoute::Matrix, true);
        assert_eq!(tails, division, "reduce_batch_rows = {reduce_batch_rows}");
        assert_eq!(tails, echelon, "reduce_batch_rows = {reduce_batch_rows}");
        let tails_pass = tails_statistics
            .interreduction_matrix
            .expect("the tail-only pass is recorded");
        let echelon_pass = echelon_statistics
            .interreduction_matrix
            .expect("the echelon pass is recorded");
        assert!(!tails_pass.fell_back);
        assert_eq!(
            (tails_pass.rows, tails_pass.columns, tails_pass.nonzeros),
            (
                echelon_pass.rows,
                echelon_pass.columns,
                echelon_pass.nonzeros
            ),
            "both methods reduce the same matrix"
        );
    }
}
