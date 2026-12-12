use super::*;

/// `f4_observed_reported` keeps both the observer's view and the statistics of a refusal.
///
/// The two existing entry points each drop one of them: `f4_observed` returns `Err` with no
/// statistics, and `f4_reported` has no observer. A computation that is *expected* not to finish
/// needs both — the statistics to say how large the matrices got, and the observer to say how far
/// the batches got, since F4 has no cooperative time check for a supervisor to read.
#[test]
fn test_observed_and_reported_together() {
    use crate::grobner::f4::{f4_observed_reported, BatchObserver};
    use crate::grobner::pairs::CriticalPair;

    /// Records the selection degree of every batch it is shown.
    struct Watch(Vec<u64>);
    impl<const N: usize, G: FiniteField> BatchObserver<N, G> for Watch {
        fn batch(
            &mut self,
            _basis: &crate::grobner::f4::symbolic::MonicBasis<N, G>,
            pairs: &[CriticalPair<N>],
        ) {
            self.0
                .push(pairs.iter().map(|p| p.lcm.degree()).max().unwrap_or(0));
        }
    }

    let order = MonomialOrder::GradedReverseLexicographic;
    let system = katsura::<5, Zp2147483647>();

    // Completing: the basis is the one the ordinary entry point returns, and the observer saw
    // every batch the statistics counted.
    let mut watch = Watch(Vec::new());
    let (result, statistics) =
        f4_observed_reported(&system, order, &F4Options::conventional(), &mut watch);
    let basis = result.expect("katsura-5 completes");
    assert_eq!(basis, f4(&system, order).expect("the same system"));
    assert_eq!(watch.0.len(), statistics.batches);
    assert_eq!(
        watch.0.iter().max().copied(),
        Some(statistics.max_pair_degree),
        "the observer's highest selection degree is the reported one"
    );

    // Refusing: the statistics survive, which is the half `f4_observed` drops, and the observer
    // has seen one batch more than was reduced — the one the budget was crossed inside.
    let mut watch = Watch(Vec::new());
    let (result, statistics) = f4_observed_reported(
        &system,
        order,
        &F4Options {
            limits: F4Limits {
                max_matrix_columns: 40,
                ..F4Limits::default()
            },
            ..F4Options::conventional()
        },
        &mut watch,
    );
    assert!(matches!(result, Err(F4Error::TooManyColumns { limit: 40 })));
    assert_eq!(
        statistics.bytes_per_entry,
        F4Options::bytes_per_entry::<Zp2147483647>()
    );
    assert_eq!(
        watch.0.len(),
        statistics.batches + 1,
        "the crossing happened inside a batch the observer had already been shown"
    );
}

/// A zero time budget stops the computation, names the degree it reached, and keeps the counters.
///
/// Zero rather than a small duration so the test is not a race: the check is between batches, so
/// the first batch runs and the second is refused, whatever the machine's speed.
#[test]
fn test_a_time_budget_stops_with_the_degree_and_the_counters() {
    use crate::grobner::{f4_reported, StopKind};
    use std::time::Duration;

    let order = MonomialOrder::GradedReverseLexicographic;
    let system = katsura::<5, Zp2147483647>();
    let options = F4Options {
        limits: F4Limits {
            max_wall_time: Some(Duration::ZERO),
            ..F4Limits::default()
        },
        ..F4Options::conventional()
    };

    let (result, statistics) = f4_reported(&system, order, &options);
    let Err(F4Error::TimeBudgetExceeded {
        degree,
        elapsed_millis,
        budget_millis,
    }) = result
    else {
        panic!("a zero budget must stop the computation, not {:?}", result);
    };

    // The degree named is the one the refused batch was selected at, which is a real selection
    // degree and not a sentinel.
    assert!(degree >= 2, "{} is not a selection degree", degree);
    assert_eq!(budget_millis, 0);
    assert!(elapsed_millis >= budget_millis);

    // The group-B counters describe the batches that did run. This is the half an abandoned
    // worker thread cannot deliver, and the reason the stop is cooperative.
    assert_eq!(statistics.batches, 1, "exactly the first batch was reduced");
    assert!(statistics.max_matrix_rows > 0);
    assert!(statistics.max_matrix_columns > 0);
    assert!(statistics.max_live_nonzeros > 0);
    assert!(statistics.max_estimated_bytes > 0);
    assert!(statistics.pairs_reduced > 0);
    assert_eq!(
        statistics.bytes_per_entry,
        F4Options::bytes_per_entry::<Zp2147483647>()
    );

    // Type-level, not by name: a consumer that ranks resource stops cannot reach this one.
    let error = result.expect_err("already matched");
    assert_eq!(error.stop_kind(), StopKind::Time);
    assert_ne!(error.stop_kind(), StopKind::Resource);
    assert_eq!(error.limit_name(), "max_wall_time");
}

/// A budget is honored during final interreduction, which runs after the batch loop (#395).
///
/// Deterministic rather than a race, and the construction is the point: `x^2` and `y^2` have
/// coprime leading monomials, so the one critical pair dies to the product criterion, the batch
/// loop never runs a single iteration, and the batch-loop clock check is therefore never reached.
/// Before #395 interreduction was not checked at all, so a zero budget returned `Ok` here —
/// four fifths of `mq-random-10` sat in that unchecked stage.
#[test]
fn test_a_time_budget_stops_during_final_interreduction() {
    use crate::grobner::{f4_reported, StopKind};
    use std::time::Duration;

    let order = MonomialOrder::GradedReverseLexicographic;
    let vars = ["x", "y"];
    let system: Vec<MultivariatePolynomial<2, Zp2147483647>> = ["x^2", "y^2"]
        .iter()
        .map(|t| MultivariatePolynomial::parse(t, vars).expect("a bivariate polynomial"))
        .collect();
    let options = F4Options {
        limits: F4Limits {
            max_wall_time: Some(Duration::ZERO),
            ..F4Limits::default()
        },
        ..F4Options::conventional()
    };

    let (result, statistics) = f4_reported(&system, order, &options);
    let Err(F4Error::InterreductionTimeBudgetExceeded {
        elements_reduced,
        elements,
        elapsed_millis,
        budget_millis,
    }) = result
    else {
        panic!(
            "a zero budget must stop in interreduction, not {:?} after {} batches",
            result, statistics.batches
        );
    };

    // The batch loop genuinely never ran, which is what makes this a test of the other stage.
    assert_eq!(statistics.batches, 0, "the product criterion took the pair");
    assert_eq!(elements_reduced, 0, "stopped before paying for an element");
    assert_eq!(elements, 2, "and reports the work the stage had to do");
    assert_eq!(budget_millis, 0);
    assert!(elapsed_millis >= budget_millis);

    // Classified as a clock and never as a resource, exactly as the batch-loop stop is.
    let error = result.expect_err("already matched");
    assert_eq!(error.stop_kind(), StopKind::Time);
    assert_ne!(error.stop_kind(), StopKind::Resource);
    assert_eq!(error.limit_name(), "max_wall_time");
}

/// Every other stop is classified as a resource stop, a caller mistake, or a failed certification.
///
/// Guards the distinction the time stop rests on: if a resource variant were ever classified as
/// `Time`, or the time variant as `Resource`, a frontier would start comparing a wall clock
/// against an entry count.
#[test]
fn test_stop_kinds_keep_clocks_and_budgets_apart() {
    use crate::grobner::StopKind;

    for error in [
        F4Error::TooManyRows { limit: 1 },
        F4Error::TooManyColumns { limit: 1 },
        F4Error::TooManyNonzeros {
            nonzeros: 2,
            limit: 1,
        },
        F4Error::TooManyLiveBytes { bytes: 2, limit: 1 },
        F4Error::TooManyBatches { limit: 1 },
        F4Error::TooManyBasisElements {
            elements: 2,
            limit: 1,
        },
    ] {
        assert_eq!(error.stop_kind(), StopKind::Resource, "{:?}", error);
    }
    assert_eq!(
        F4Error::InvalidOptions { reason: "" }.stop_kind(),
        StopKind::Caller
    );
    assert_eq!(
        F4Error::CertificationFailed { reason: "" }.stop_kind(),
        StopKind::Certification
    );
    assert_eq!(
        F4Error::TimeBudgetExceeded {
            degree: 3,
            elapsed_millis: 10,
            budget_millis: 1,
        }
        .stop_kind(),
        StopKind::Time
    );
}

/// No time budget means no stop, and the default leaves one unset.
#[test]
fn test_no_time_budget_by_default() {
    assert_eq!(F4Options::conventional().limits.max_wall_time, None);

    let order = MonomialOrder::GradedReverseLexicographic;
    let system = katsura::<4, Zp2147483647>();
    let basis = f4(&system, order).expect("katsura-4 completes");
    let (result, _) = f4_reported(&system, order, &F4Options::conventional());
    assert_eq!(result.expect("the same system completes"), basis);
}

/// A budget the computation finishes within leaves the forward pass on workers, now watched
/// against it (#1867), returning the unbudgeted basis.
#[test]
fn test_a_budget_met_returns_the_same_basis_on_workers() {
    use crate::grobner::{ParallelForward, ParallelSymbolic};
    use std::time::Duration;

    let order = MonomialOrder::GradedReverseLexicographic;
    let system = katsura::<6, Zp2147483647>();
    for workers in [1, 2] {
        let unlimited = F4Options {
            parallel: F4Parallel {
                forward: ParallelForward::Forced { workers },
                symbolic: ParallelSymbolic::Serial,
            },
            ..F4Options::conventional()
        };
        let limited = F4Options {
            limits: F4Limits {
                max_wall_time: Some(Duration::from_secs(3600)),
                ..F4Limits::default()
            },
            ..unlimited.clone()
        };
        let (expected, _) = f4_reported(&system, order, &unlimited);
        let (result, statistics) = f4_reported(&system, order, &limited);
        assert!(statistics.parallel_forward.batches > 0, "{workers} workers");
        assert_eq!(
            result.expect("within the budget"),
            expected.expect("unbudgeted")
        );
    }
}

/// A budget that passes inside a batch's forward pass stops the batch there (#1867).
///
/// The forward pass was read only between batches, so a single long batch ran on past the budget:
/// conventional F4 at one worker ran 68 s under a 30 s budget on `bilinear-7x7-s3-d150`. Here an
/// observer holds the first degree-6 batch, whose forward pass takes tens of milliseconds even
/// optimized, until the budget is `LEAD` from passing, so the budget passes inside that pass. That
/// the batch does not complete is deterministic; the wall bound is generous for a loaded machine. A
/// budget the earlier batches already exhaust shows nothing, so it is doubled until the observer
/// holds the batch.
#[test]
fn test_a_budget_passing_inside_a_forward_pass_stops_the_batch() {
    use crate::grobner::{f4_observed_reported, ParallelForward, ParallelSymbolic};
    use rand::{prelude::StdRng, SeedableRng};
    use std::time::{Duration, Instant};

    const LEAD: Duration = Duration::from_millis(2);
    const SLACK: Duration = Duration::from_millis(100);

    /// Holds the first batch at `degree` or above until `until`, between construction and
    /// elimination, and records its index and selection degree.
    struct Hold {
        degree: u64,
        until: Instant,
        batches: usize,
        held: Option<(usize, u64)>,
    }
    impl<const N: usize, G: FiniteField> BatchObserver<N, G> for Hold {
        fn batch(&mut self, _basis: &MonicBasis<N, G>, pairs: &[CriticalPair<N>]) {
            let degree = pairs.iter().map(|pair| pair.degree).max().unwrap_or(0);
            if self.held.is_none() && degree >= self.degree {
                self.held = Some((self.batches, degree));
            }
            self.batches += 1;
        }
        fn matrix(&mut self, _matrix: &crate::grobner::f4::MacaulayMatrix<N, G>) {
            if self
                .held
                .is_some_and(|(index, _)| index + 1 == self.batches)
            {
                std::thread::sleep(self.until.saturating_duration_since(Instant::now()));
            }
        }
    }

    // Eight dense cubics in six variables: the batches grow with the degree, and the degree-6
    // ones are dense and several hundred rows by several hundred columns.
    let mut rng = StdRng::seed_from_u64(1);
    let mut monomials = vec![[0u32; 6]];
    for _ in 0..3 {
        let mut next = monomials.clone();
        for monomial in &monomials {
            for variable in 0..6 {
                let mut exponents = *monomial;
                exponents[variable] += 1;
                next.push(exponents);
            }
        }
        next.sort();
        next.dedup();
        monomials = next;
    }
    let system: Vec<MultivariatePolynomial<6, Zp2147483647>> = (0..8)
        .map(|_| {
            let terms: Vec<_> = monomials
                .iter()
                .map(|exponents| (Monomial::new(exponents), Zp2147483647::random(&mut rng)))
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect();

    for workers in [1, 2] {
        let mut budget = Duration::from_millis(50);
        loop {
            let options = F4Options {
                limits: F4Limits {
                    max_wall_time: Some(budget),
                    ..F4Limits::default()
                },
                parallel: F4Parallel {
                    forward: ParallelForward::Forced { workers },
                    symbolic: ParallelSymbolic::Serial,
                },
                ..F4Options::conventional()
            };
            let started = Instant::now();
            let mut hold = Hold {
                degree: 6,
                until: started + budget - LEAD,
                batches: 0,
                held: None,
            };
            let (result, statistics) = f4_observed_reported(
                &system,
                MonomialOrder::GradedReverseLexicographic,
                &options,
                &mut hold,
            );
            let elapsed = started.elapsed();
            // A budget the earlier batches exhausted refused the batch at its boundary.
            let Some((index, degree)) = hold.held else {
                assert!(budget < Duration::from_secs(20), "the batch was never held");
                budget *= 2;
                continue;
            };
            let Err(F4Error::TimeBudgetExceeded {
                degree: stopped_at, ..
            }) = result
            else {
                panic!("{workers} workers: {result:?}");
            };
            assert_eq!(stopped_at, degree, "{workers} workers");
            assert_eq!(
                statistics.batches, index,
                "{workers} workers: the held batch ran to completion past the budget"
            );
            assert!(
                elapsed <= budget + SLACK,
                "{workers} workers: {elapsed:?} under a budget of {budget:?}"
            );
            break;
        }
    }
}
