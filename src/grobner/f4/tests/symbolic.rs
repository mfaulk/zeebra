use super::*;

/// Symbolic preprocessing's monomial queue is counted, and its peak is below what it enqueued.
///
/// The counters the memory attribution rests on: `monomials_enqueued` is the pre-deduplication
/// total, so it must exceed the distinct monomials tested, and the queue's high-water mark must
/// not exceed what was ever put in it.
#[test]
fn test_the_monomial_queue_is_counted() {
    let order = MonomialOrder::GradedReverseLexicographic;
    let system = katsura::<5, Zp2147483647>();
    let (_, statistics) = f4_with_options(&system, order, &F4Options::conventional())
        .expect("katsura-5 completes under the default");

    assert!(statistics.monomials_enqueued > 0);
    assert!(statistics.max_pending_monomials > 0);
    assert!(
        statistics.max_pending_monomials <= statistics.monomials_enqueued,
        "the queue cannot hold more than was enqueued: {} > {}",
        statistics.max_pending_monomials,
        statistics.monomials_enqueued
    );
    assert!(
        statistics.monomials_enqueued > statistics.divisor_queries,
        "every term of every row is enqueued and only the distinct ones are tested: {} vs {}",
        statistics.monomials_enqueued,
        statistics.divisor_queries
    );
}

/// The pair queue's footprint and the basis's peak size are reported, and the heap holds the live
/// pairs plus whatever lazy deletion left behind.
#[test]
fn test_the_unbudgeted_structures_are_reported() {
    let order = MonomialOrder::GradedReverseLexicographic;
    let system = katsura::<5, Zp2147483647>();
    let (basis, statistics) = f4_with_options(&system, order, &F4Options::conventional())
        .expect("katsura-5 completes under the default");

    let footprint = statistics.peak_pair_queue;
    assert!(footprint.heap_entries > 0);
    assert!(footprint.heap_entries >= footprint.live);

    // The basis is largest at the end of the loop, before interreduction removes the redundant
    // elements, so the peak is at least what came out.
    assert!(statistics.peak_basis_elements >= basis.len());
    assert!(statistics.peak_basis_terms >= statistics.peak_basis_elements);
}

/// The pending monomial queue never holds more monomials than the matrix has columns.
///
/// A batch's columns are the distinct monomials across its rows, which is exactly the set of
/// monomials symbolic preprocessing ever offers to the queue. So a queue that holds only
/// *distinct* monomials is bounded by the column count, and therefore by
/// `F4Limits::max_matrix_columns`; a queue that holds every term of every row is bounded by
/// nothing a caller sets. This is the bound #305 is about, checked against the per-batch maxima
/// — `max_pending_monomials <= columns(b) <= max_matrix_columns` for every batch `b`, so the
/// maximum over batches obeys the same bound.
#[test]
fn test_the_monomial_queue_is_bounded_by_the_column_count() {
    let order = MonomialOrder::GradedReverseLexicographic;
    for (name, statistics) in [
        (
            "katsura-5",
            f4_with_options(
                &katsura::<5, Zp2147483647>(),
                order,
                &F4Options::conventional(),
            )
            .expect("katsura-5 completes under the default")
            .1,
        ),
        (
            "cyclic-5",
            f4_with_options(
                &cyclic::<5, Zp2147483647>(),
                order,
                &F4Options::conventional(),
            )
            .expect("cyclic-5 completes under the default")
            .1,
        ),
    ] {
        assert!(statistics.max_pending_monomials > 0, "{name}: no queue");
        assert!(
            statistics.max_pending_monomials <= statistics.max_matrix_columns,
            "{name}: the queue held {} monomials against {} columns — it is holding duplicates, \
             so no column budget bounds it",
            statistics.max_pending_monomials,
            statistics.max_matrix_columns
        );
    }
}

/// Checks the two queue disciplines against each other on every batch F4 actually selects.
///
/// Batches are taken from a real run rather than reconstructed, because a reconstructed main loop
/// would be a second algorithm to be wrong about. The observer sees the basis and the pairs with
/// the same arguments `reduce_batch_in` is about to pass, runs both disciplines, and records the
/// trajectory — selection degree, row count, column count — so that a mismatch names the batch.
struct ClosureEquivalence<const N: usize> {
    options: F4Options,
    /// Selection degree, rows and columns per batch, in the order F4 reduced them.
    trajectory: Vec<(u64, usize, usize)>,
    /// What differed, by batch index. Empty is the whole assertion.
    mismatches: Vec<String>,
}

impl<const N: usize> ClosureEquivalence<N> {
    fn new(options: F4Options) -> Self {
        Self {
            options,
            trajectory: Vec::new(),
            mismatches: Vec::new(),
        }
    }
}

/// The distinct monomials across a closure's rows, which is what the Macaulay matrix columns are.
fn column_set<const N: usize, F: FiniteField>(
    basis: &MonicBasis<N, F>,
    preprocessed: &Preprocessed<N>,
) -> HashSet<Monomial<N>> {
    preprocessed
        .rows
        .iter()
        .flat_map(|row| {
            basis
                .shifted_terms(row.basis_index, &row.multiplier)
                .map(|(monomial, _)| monomial)
                .collect::<Vec<_>>()
        })
        .collect()
}

impl<const N: usize, F: FiniteField> BatchObserver<N, F> for ClosureEquivalence<N> {
    fn batch(&mut self, basis: &MonicBasis<N, F>, pairs: &[CriticalPair<N>]) {
        let index = self.trajectory.len();
        let degree = pairs.iter().map(|pair| pair.degree).max().unwrap_or(0);

        let pushed = symbolic_preprocessing_with(
            basis,
            pairs,
            self.options.limits.max_matrix_rows,
            self.options.reduction.reducer_selection,
            &mut ReducerCache::new(self.options.reduction.reducer_cache),
        );
        let popped = symbolic_preprocessing_pop_deduplicated(
            basis,
            pairs,
            self.options.limits.max_matrix_rows,
            self.options.reduction.reducer_selection,
            &mut ReducerCache::new(self.options.reduction.reducer_cache),
        );

        let (pushed, popped) = match (pushed, popped) {
            (Ok(pushed), Ok(popped)) => (pushed, popped),
            (Err(left), Err(right)) if left == right => {
                self.trajectory.push((degree, left.limit, 0));
                return;
            }
            (left, right) => {
                self.mismatches.push(format!(
                    "batch {index} at degree {degree}: refusals differ, {left:?} against {right:?}"
                ));
                return;
            }
        };

        // Rows, element for element and in order: the claim is that the closure is the same
        // sequence, not merely the same set. Everything the matrix is made of follows from this.
        if pushed.rows != popped.rows {
            self.mismatches.push(format!(
                "batch {index} at degree {degree}: {} rows against {}, or the same count in a \
                 different order",
                pushed.rows.len(),
                popped.rows.len()
            ));
        }
        if pushed.leading_monomials != popped.leading_monomials {
            self.mismatches.push(format!(
                "batch {index} at degree {degree}: the covered sets differ, {} against {}",
                pushed.leading_monomials.len(),
                popped.leading_monomials.len()
            ));
        }

        let pushed_columns = column_set(basis, &pushed);
        let popped_columns = column_set(basis, &popped);
        if pushed_columns != popped_columns {
            self.mismatches.push(format!(
                "batch {index} at degree {degree}: the column sets differ, {} against {}",
                pushed_columns.len(),
                popped_columns.len()
            ));
        }

        // The work counters too, so that an equal closure found by unequal searching would still
        // be caught. The two memory counters are excluded on purpose: they are what changed.
        if pushed.counts.divisor_queries != popped.counts.divisor_queries
            || pushed.counts.divisor_scan_steps != popped.counts.divisor_scan_steps
            || pushed.counts.reducer_rows_reused != popped.counts.reducer_rows_reused
        {
            self.mismatches.push(format!(
                "batch {index} at degree {degree}: work counters differ, {:?} against {:?}",
                pushed.counts, popped.counts
            ));
        }

        // The bound #305 is about, per batch rather than over the run.
        assert!(
            pushed.counts.max_pending_monomials <= pushed_columns.len(),
            "batch {index} at degree {degree}: the queue held {} monomials against {} columns",
            pushed.counts.max_pending_monomials,
            pushed_columns.len()
        );

        self.trajectory
            .push((degree, pushed.rows.len(), pushed_columns.len()));
    }
}

/// Run `system` under `observer`, returning the trajectory once the batches agree.
fn closure_trajectory<const N: usize, F: FiniteField>(
    name: &str,
    system: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
) -> Vec<(u64, usize, usize)> {
    let options = F4Options::conventional();
    let mut observer = ClosureEquivalence::<N>::new(options.clone());
    let (basis, _) = f4_observed_reported(system, order, &options, &mut observer);
    basis.unwrap_or_else(|error| panic!("{name} completes under the default: {error:?}"));
    assert!(
        observer.mismatches.is_empty(),
        "{name}: push-time and pop-time deduplication disagree:\n{}",
        observer.mismatches.join("\n")
    );
    observer.trajectory
}

/// Deduplicating on push rather than on pop leaves the symbolic closure identical, batch by batch.
///
/// The memory win in #305 is only a win if the algorithm did not change, and the final reduced
/// basis is too weak a check: two different closures can reach the same basis by different
/// matrices. So this compares the two disciplines on every batch of every corpus system — rows
/// element for element and in order, the covered set, the column set, and the work counters —
/// and the selection-degree sequence follows, since an identical closure yields an identical
/// matrix, identical candidates and therefore an identical next selection.
#[test]
fn test_push_time_deduplication_preserves_the_closure() {
    let mut batches = 0;
    for order in ALL_ORDERS {
        for strings in corpus() {
            let system = system(&strings);
            batches +=
                closure_trajectory(&format!("{strings:?} under {order:?}"), &system, order).len();
        }
    }
    // A corpus whose systems all turned out to have no critical pairs would compare nothing and
    // pass, so the count is asserted rather than assumed.
    assert!(batches > 0, "no batch was observed across the corpus");
}

/// The same equivalence on the benchmark systems, whose batches are large enough to repeat
/// monomials heavily — which is the case the push-time test could plausibly reorder.
#[test]
fn test_push_time_deduplication_preserves_the_closure_on_the_benchmark_systems() {
    let order = MonomialOrder::GradedReverseLexicographic;

    let katsura = closure_trajectory("katsura-5", &katsura::<5, Zp2147483647>(), order);
    let cyclic = closure_trajectory("cyclic-5", &cyclic::<5, Zp2147483647>(), order);

    // The selection-degree sequence, stated rather than merely compared, so a change to batch
    // selection cannot pass by agreeing with itself.
    let degrees: Vec<u64> = katsura.iter().map(|(degree, _, _)| *degree).collect();
    assert!(
        degrees.windows(2).all(|pair| pair[0] <= pair[1]),
        "katsura-5's batches are selected by non-decreasing degree: {degrees:?}"
    );
    assert!(cyclic
        .iter()
        .all(|(_, rows, columns)| *rows > 0 && *columns > 0));
}

// === #827: level-synchronous parallel symbolic preprocessing ===

/// Every traced batch's level-parallel closure equals the serial closure, at every worker count.
#[cfg(feature = "research-work")]
#[test]
fn test_level_parallel_symbolic_preprocessing_matches_the_serial_closure() {
    use crate::grobner::f4::{
        observer::trace_batches, symbolic::symbolic_preprocessing_level_parallel,
    };
    type G = Zp2147483647;
    fn check<const N: usize>(name: &str, system: &[MultivariatePolynomial<N, G>]) -> usize {
        let options = F4Options::conventional();
        let mut compared = 0;
        for order in ALL_ORDERS {
            let (_, _, trace) = trace_batches(system, order, &options).expect("within limits");
            for (index, batch) in trace.batches().iter().enumerate() {
                let serial = symbolic_preprocessing_with(
                    &batch.basis,
                    &batch.pairs,
                    usize::MAX,
                    options.reduction.reducer_selection,
                    &mut ReducerCache::disabled(),
                )
                .unwrap();
                for workers in [1, 2, 5, 16] {
                    for min_frontier in [0, 64] {
                        let parallel = symbolic_preprocessing_level_parallel(
                            &batch.basis,
                            &batch.pairs,
                            options.reduction.reducer_selection,
                            workers,
                            min_frontier,
                        );
                        assert_eq!(
                            parallel, serial,
                            "{name} under {order:?}, batch {index}, {workers} workers, \
                             min frontier {min_frontier}"
                        );
                        compared += 1;
                    }
                }
            }
        }
        compared
    }
    let compared = check("katsura-6", &katsura::<6, G>()) + check("cyclic-5", &cyclic::<5, G>());
    assert!(compared > 0, "no batch was compared");
}

/// #860: both interning prototypes — serial canonical merge and sharded merge — equal the serial
/// closure under both seed policies, at every worker count, slice count and dispatch threshold,
/// counters included, and refuse a row budget exactly when the serial closure does.
#[cfg(feature = "research-work")]
#[test]
fn test_parallel_interning_matches_the_serial_closure() {
    use crate::grobner::f4::{
        observer::trace_batches,
        symbolic::symbolic_preprocessing_seeded,
        symbolic_intern::{symbolic_preprocessing_interned, InternConfig, Merge, Retain},
        PairMultiples,
    };
    type G = Zp2147483647;
    fn check<const N: usize>(name: &str, system: &[MultivariatePolynomial<N, G>]) -> usize {
        let options = F4Options::conventional();
        let mut compared = 0;
        for order in ALL_ORDERS {
            let (_, _, trace) = trace_batches(system, order, &options).expect("within limits");
            for (index, batch) in trace.batches().iter().enumerate() {
                for multiples in [PairMultiples::Every, PairMultiples::Distinct] {
                    let serial = |max_rows| {
                        symbolic_preprocessing_seeded(
                            &batch.basis,
                            &batch.pairs,
                            max_rows,
                            options.reduction.reducer_selection,
                            &mut ReducerCache::disabled(),
                            multiples,
                        )
                    };
                    let reference = serial(usize::MAX).unwrap();
                    let budgets = [usize::MAX, reference.rows.len(), reference.rows.len() / 2];
                    for merge in [Merge::Serial, Merge::Sharded] {
                        for (workers, slices) in [(1, 1), (2, 3), (5, 4), (16, 2)] {
                            for min_frontier in [0, 64] {
                                for &max_rows in &budgets {
                                    let config = InternConfig {
                                        workers,
                                        merge,
                                        min_frontier,
                                        slices_per_worker: slices,
                                        min_seed_rows: 0,
                                        retain: Retain::default(),
                                    };
                                    let (got, _) = symbolic_preprocessing_interned(
                                        &batch.basis,
                                        &batch.pairs,
                                        max_rows,
                                        options.reduction.reducer_selection,
                                        multiples,
                                        &config,
                                    );
                                    assert_eq!(
                                        got,
                                        serial(max_rows),
                                        "{name} under {order:?}, batch {index}, {multiples:?}, \
                                         {merge:?}, {workers} workers x {slices}, min frontier \
                                         {min_frontier}, budget {max_rows}"
                                    );
                                    compared += 1;
                                }
                            }
                        }
                    }
                }
            }
        }
        compared
    }
    let compared = check("katsura-6", &katsura::<6, G>()) + check("cyclic-5", &cyclic::<5, G>());
    assert!(compared > 0, "no batch was compared");
}

/// #871: once a run of batches has warmed the caller-owned interning scratch, running the same
/// batches again through it grows no buffer, rescans no slice and changes no capacity, under
/// either retention, and still equals the serial closure; only `Retain::Run` holds buffers
/// between batches.
#[cfg(feature = "research-work")]
#[test]
fn test_interning_scratch_is_not_reallocated_after_warm_up() {
    use crate::grobner::f4::{
        observer::trace_batches,
        symbolic::symbolic_preprocessing_seeded,
        symbolic_intern::{
            symbolic_preprocessing_interned_in, InternConfig, InternScratch, Limits, Merge, Retain,
        },
        PairMultiples,
    };
    type G = Zp2147483647;
    let options = F4Options::conventional();
    let order = MonomialOrder::GradedReverseLexicographic;
    let (_, _, trace) = trace_batches(&cyclic::<6, G>(), order, &options).expect("within limits");
    for (merge, retain) in [Merge::Serial, Merge::Sharded]
        .into_iter()
        .flat_map(|m| [(m, Retain::Batch), (m, Retain::Run)])
    {
        let merge_and_retain = (merge, retain);
        let config = InternConfig {
            workers: 4,
            merge,
            min_frontier: 0,
            slices_per_worker: 2,
            min_seed_rows: 0,
            retain,
        };
        let mut scratch = InternScratch::new();
        let pass = |scratch: &mut InternScratch<6>| {
            for batch in trace.batches() {
                let (got, _) = symbolic_preprocessing_interned_in(
                    &batch.basis,
                    &batch.pairs,
                    usize::MAX,
                    options.reduction.reducer_selection,
                    PairMultiples::Distinct,
                    &config,
                    scratch,
                    &Limits::none(),
                );
                let reference = symbolic_preprocessing_seeded(
                    &batch.basis,
                    &batch.pairs,
                    usize::MAX,
                    options.reduction.reducer_selection,
                    &mut ReducerCache::disabled(),
                    PairMultiples::Distinct,
                );
                assert_eq!(got.ok(), reference.ok(), "{merge_and_retain:?}");
            }
        };
        pass(&mut scratch);
        let (growths, rescans, capacities) =
            (scratch.growths(), scratch.rescans(), scratch.capacities());
        assert!(
            growths > 0 && rescans > 0,
            "{merge_and_retain:?}: the warm-up grew nothing"
        );
        pass(&mut scratch);
        assert_eq!(
            scratch.growths(),
            growths,
            "{merge_and_retain:?}: grew after warm-up"
        );
        assert_eq!(
            scratch.rescans(),
            rescans,
            "{merge_and_retain:?}: rescanned after warm-up"
        );
        assert_eq!(
            scratch.capacities(),
            capacities,
            "{merge_and_retain:?}: reallocated"
        );
        assert_eq!(
            scratch.holds_buffers(),
            retain == Retain::Run,
            "{merge_and_retain:?}: buffers outlived the batch"
        );
    }
}

/// #872: the parallel closure refuses a live-entry allowance one entry below the scratch it
/// charged, and with exactly that allowance returns the serial closure's result.
#[cfg(feature = "research-work")]
#[test]
fn test_parallel_interning_charges_its_scratch_to_the_live_entry_budget() {
    use crate::grobner::f4::{
        observer::trace_batches,
        symbolic::symbolic_preprocessing_seeded,
        symbolic_intern::{
            symbolic_preprocessing_interned_in, InternConfig, InternScratch, Limits, Merge,
            Refusal, Retain,
        },
        PairMultiples,
    };
    type G = Zp2147483647;
    let options = F4Options::conventional();
    let order = MonomialOrder::GradedReverseLexicographic;
    let (_, _, trace) = trace_batches(&katsura::<6, G>(), order, &options).expect("within limits");
    let config = InternConfig {
        workers: 4,
        merge: Merge::Serial,
        min_frontier: 0,
        slices_per_worker: 2,
        min_seed_rows: 0,
        retain: Retain::Batch,
    };
    let run = |batch: &crate::grobner::f4::observer::TracedBatch<6, G>, allowance| {
        symbolic_preprocessing_interned_in(
            &batch.basis,
            &batch.pairs,
            usize::MAX,
            options.reduction.reducer_selection,
            PairMultiples::Distinct,
            &config,
            &mut InternScratch::new(),
            &Limits {
                entry_allowance: allowance,
                bytes_per_entry: F4Options::bytes_per_entry::<G>(),
                stop: &|| false,
            },
        )
    };
    let mut charged_batches = 0;
    for (index, batch) in trace.batches().iter().enumerate() {
        let (_, report) = run(batch, usize::MAX);
        let charged = report.charged_entries;
        if report.serial_fallback {
            continue;
        }
        assert!(
            charged > 0,
            "batch {index}: a dispatched closure charged nothing"
        );
        charged_batches += 1;
        let (refused, _) = run(batch, charged - 1);
        assert_eq!(
            refused.unwrap_err(),
            Refusal::LiveEntries { entries: charged },
            "batch {index}"
        );
        let (admitted, _) = run(batch, charged);
        let reference = symbolic_preprocessing_seeded(
            &batch.basis,
            &batch.pairs,
            usize::MAX,
            options.reduction.reducer_selection,
            &mut ReducerCache::disabled(),
            PairMultiples::Distinct,
        );
        assert_eq!(admitted.ok(), reference.ok(), "batch {index}");
    }
    assert!(charged_batches > 0, "no batch reached the parallel closure");
}

/// #872: live F4 under a live-entry budget the shipping path meets, but below the interning
/// scratch, refuses with the entry-budget error; a budget covering both returns the shipping
/// basis.
#[cfg(feature = "research-work")]
#[test]
fn test_live_interning_trips_a_live_budget_the_shipping_path_meets() {
    use crate::grobner::f4::symbolic_intern::{with_live, InternConfig, Merge, Retain};
    type G = Zp2147483647;
    let system = katsura::<6, G>();
    let order = MonomialOrder::GradedReverseLexicographic;
    let config = InternConfig {
        workers: 16,
        merge: Merge::Serial,
        min_frontier: 0,
        slices_per_worker: 4,
        min_seed_rows: 0,
        retain: Retain::Batch,
    };
    let (shipping, stats) = super::super::f4_reported(&system, order, &F4Options::conventional());
    let shipping = shipping.unwrap();
    let peak = stats.max_live_nonzeros;
    let ((_, _), report) = with_live(config, || {
        super::super::f4_reported(&system, order, &F4Options::conventional())
    });
    let charged = report.charged_entries;
    assert!(
        charged > peak,
        "the fixture needs scratch ({charged}) above the shipping peak ({peak})"
    );
    let between = F4Options::conventional().with_live_entries::<G>(peak.max(charged - 1));
    let (ship, _) = super::super::f4_reported(&system, order, &between);
    assert_eq!(
        ship.unwrap(),
        shipping,
        "the shipping path meets the budget"
    );
    let ((tripped, _), _) = with_live(config, || {
        super::super::f4_reported(&system, order, &between)
    });
    assert_eq!(
        tripped.unwrap_err(),
        between.entry_budget_error::<G>(charged)
    );
    let both = F4Options::conventional().with_live_entries::<G>(charged.max(peak));
    let ((admitted, _), _) = with_live(config, || super::super::f4_reported(&system, order, &both));
    assert_eq!(admitted.unwrap(), shipping);
}

/// #872: a stop requested before a step returns from the parallel closure at that step
/// boundary, having run exactly the steps before it.
#[cfg(feature = "research-work")]
#[test]
fn test_parallel_interning_stops_at_a_step_boundary() {
    use crate::grobner::f4::{
        observer::trace_batches,
        symbolic_intern::{
            symbolic_preprocessing_interned_in, InternConfig, InternScratch, Limits, Merge,
            Refusal, Retain,
        },
        PairMultiples,
    };
    use std::cell::Cell;
    type G = Zp2147483647;
    let options = F4Options::conventional();
    let order = MonomialOrder::GradedReverseLexicographic;
    let (_, _, trace) = trace_batches(&katsura::<6, G>(), order, &options).expect("within limits");
    let config = InternConfig {
        workers: 4,
        merge: Merge::Serial,
        min_frontier: 0,
        slices_per_worker: 2,
        min_seed_rows: 0,
        retain: Retain::Batch,
    };
    let batch = trace
        .batches()
        .iter()
        .max_by_key(|b| b.pairs.len())
        .expect("batches");
    let run = |stop_at: usize| {
        let checks = Cell::new(0);
        let stop = || {
            checks.set(checks.get() + 1);
            checks.get() > stop_at
        };
        symbolic_preprocessing_interned_in(
            &batch.basis,
            &batch.pairs,
            usize::MAX,
            options.reduction.reducer_selection,
            PairMultiples::Distinct,
            &config,
            &mut InternScratch::new(),
            &Limits {
                entry_allowance: usize::MAX,
                bytes_per_entry: F4Options::bytes_per_entry::<G>(),
                stop: &stop,
            },
        )
    };
    let (complete, full) = run(usize::MAX);
    assert!(complete.is_ok() && full.steps > 2);
    for stop_at in [0, 1, full.steps / 2] {
        let (stopped, report) = run(stop_at);
        assert_eq!(stopped.unwrap_err(), Refusal::Stopped, "stop at {stop_at}");
        assert_eq!(
            report.steps, stop_at,
            "steps run before stopping at {stop_at}"
        );
    }
}

/// #872: live F4 with an observer that asks to stop returns `StoppedByObserver` from the first
/// step boundary of the first parallel batch, before any matrix is built.
#[cfg(feature = "research-work")]
#[test]
fn test_live_interning_honors_an_observer_stop_at_the_first_step() {
    use crate::grobner::f4::{
        observer::BatchObserver,
        symbolic_intern::{with_live, InternConfig, Merge, Retain},
        MacaulayMatrix, MonicBasis,
    };
    use crate::grobner::CriticalPair;
    type G = Zp2147483647;
    struct Stop {
        matrices: usize,
    }
    impl BatchObserver<6, G> for Stop {
        fn batch(&mut self, _: &MonicBasis<6, G>, _: &[CriticalPair<6>]) {}
        fn matrix(&mut self, _: &MacaulayMatrix<6, G>) {
            self.matrices += 1;
        }
        fn should_stop(&self) -> bool {
            true
        }
    }
    let config = InternConfig {
        workers: 4,
        merge: Merge::Serial,
        min_frontier: 0,
        slices_per_worker: 2,
        min_seed_rows: 0,
        retain: Retain::Batch,
    };
    let mut observer = Stop { matrices: 0 };
    let (result, report) = with_live(config, || {
        crate::grobner::f4::f4_observed(
            &katsura::<6, G>(),
            MonomialOrder::GradedReverseLexicographic,
            &F4Options::conventional(),
            &mut observer,
        )
    });
    assert_eq!(result.unwrap_err(), F4Error::StoppedByObserver);
    assert_eq!(observer.matrices, 0, "a matrix was built after the stop");
    assert_eq!(report.steps, 0, "a step ran after the stop");
}

/// #860: live F4 with either interning prototype in force returns the shipping basis and the
/// shipping symbolic counters, and the prototype actually served its batches.
#[cfg(feature = "research-work")]
#[test]
fn test_live_interning_prototypes_leave_f4_unchanged() {
    use crate::grobner::f4::symbolic_intern::{with_live, InternConfig, Merge, Retain};
    type G = Zp2147483647;
    let system = katsura::<6, G>();
    let order = MonomialOrder::GradedReverseLexicographic;
    let options = F4Options::conventional();
    let (basis, stats) = super::super::f4_reported(&system, order, &options);
    let basis = basis.unwrap();
    for merge in [Merge::Serial, Merge::Sharded] {
        let config = InternConfig {
            workers: 4,
            merge,
            min_frontier: 0,
            slices_per_worker: 2,
            min_seed_rows: 0,
            retain: Retain::default(),
        };
        let ((got, got_stats), report) = with_live(config, || {
            super::super::f4_reported(&system, order, &options)
        });
        assert_eq!(got.unwrap(), basis, "{merge:?}");
        assert_eq!(got_stats.monomials_enqueued, stats.monomials_enqueued);
        assert_eq!(got_stats.divisor_queries, stats.divisor_queries);
        assert!(report.steps > 0 && report.dispatched_steps > 0, "{merge:?}");
    }
}

/// The #859 level report accounts for every column once, every row term once, and parallel levels
/// only where a team was actually dispatched; the measured closure is the serial one.
#[cfg(feature = "research-work")]
#[test]
fn test_level_parallel_report_accounts_for_every_column_and_term() {
    use crate::grobner::f4::{
        observer::trace_batches, symbolic::symbolic_preprocessing_level_parallel_measured,
    };
    type G = Zp2147483647;
    let options = F4Options::conventional();
    let order = MonomialOrder::GradedReverseLexicographic;
    let (_, _, trace) = trace_batches(&katsura::<6, G>(), order, &options).expect("within limits");
    let mut dispatched = 0;
    for batch in trace.batches() {
        let serial = symbolic_preprocessing_with(
            &batch.basis,
            &batch.pairs,
            usize::MAX,
            options.reduction.reducer_selection,
            &mut ReducerCache::disabled(),
        )
        .unwrap();
        for (workers, min_frontier) in [(1, 0), (4, 0), (4, usize::MAX)] {
            let (parallel, report) = symbolic_preprocessing_level_parallel_measured(
                &batch.basis,
                &batch.pairs,
                options.reduction.reducer_selection,
                workers,
                min_frontier,
            );
            assert_eq!(parallel, serial);
            assert_eq!(report.frontier_monomials, serial.monomials.len());
            assert_eq!(
                report.terms_known + report.terms_interned + report.seed_terms,
                serial.term_handles.len()
            );
            assert!(report.max_frontier <= report.frontier_monomials);
            assert!(report.parallel_levels <= report.levels);
            if workers == 1 || min_frontier == usize::MAX {
                assert_eq!(report.parallel_levels, 0);
            }
            dispatched += report.parallel_levels;
        }
    }
    assert!(dispatched > 0, "no level ran on a worker team");
}

/// #861: the shipped parallel closure equals the serial closure on every batch — rows, columns,
/// handles and counters, and row-budget refusals — at 1, 4, 8 and 16 workers, with every step on
/// the team, none (the caller-alone path), or the production threshold deciding.
#[test]
fn test_parallel_symbolic_closure_matches_the_serial_closure_at_every_worker_count() {
    use crate::grobner::f4::{
        observer::trace_batches,
        symbolic::symbolic_preprocessing_seeded,
        symbolic_intern::{symbolic_preprocessing_interned, InternConfig, Merge, Retain},
        PairMultiples, ParallelSymbolic,
    };
    type G = Zp2147483647;
    fn check<const N: usize>(name: &str, system: &[MultivariatePolynomial<N, G>]) -> usize {
        let options = F4Options::conventional();
        let mut compared = 0;
        let order = MonomialOrder::GradedReverseLexicographic;
        let (_, _, trace) = trace_batches(system, order, &options).expect("within limits");
        for (index, batch) in trace.batches().iter().enumerate() {
            let multiples = PairMultiples::Distinct;
            let serial = |max_rows| {
                symbolic_preprocessing_seeded(
                    &batch.basis,
                    &batch.pairs,
                    max_rows,
                    options.reduction.reducer_selection,
                    &mut ReducerCache::disabled(),
                    multiples,
                )
            };
            let reference = serial(usize::MAX).unwrap();
            for max_rows in [usize::MAX, reference.rows.len() / 2] {
                for workers in [1, 4, 8, 16] {
                    for min_frontier in [0, ParallelSymbolic::min_frontier(workers), usize::MAX] {
                        let config = InternConfig {
                            workers,
                            merge: Merge::Serial,
                            min_frontier,
                            slices_per_worker: ParallelSymbolic::SLICES_PER_WORKER,
                            min_seed_rows: 0,
                            retain: Retain::Batch,
                        };
                        let (got, _) = symbolic_preprocessing_interned(
                            &batch.basis,
                            &batch.pairs,
                            max_rows,
                            options.reduction.reducer_selection,
                            multiples,
                            &config,
                        );
                        assert_eq!(
                            got,
                            serial(max_rows),
                            "{name}, batch {index}, {workers} workers, min frontier \
                             {min_frontier}, budget {max_rows}"
                        );
                        compared += 1;
                    }
                }
            }
        }
        compared
    }
    let compared = check("katsura-6", &katsura::<6, G>()) + check("cyclic-5", &cyclic::<5, G>());
    assert!(compared > 0, "no batch was compared");
}

/// #861: a batch none of whose steps reaches the frontier threshold runs on the caller alone,
/// starts no team and allocates no step scratch.
#[test]
fn test_parallel_symbolic_without_a_wide_step_starts_no_team_and_holds_no_scratch() {
    use crate::grobner::f4::{
        observer::trace_batches,
        symbolic_intern::{
            symbolic_preprocessing_interned_in, InternConfig, InternScratch, Limits, Merge, Retain,
        },
        PairMultiples,
    };
    type G = Zp2147483647;
    let options = F4Options::conventional();
    let order = MonomialOrder::GradedReverseLexicographic;
    let (_, _, trace) = trace_batches(&katsura::<6, G>(), order, &options).expect("within limits");
    let config = InternConfig {
        workers: 16,
        merge: Merge::Serial,
        min_frontier: usize::MAX,
        slices_per_worker: 4,
        min_seed_rows: 0,
        retain: Retain::Batch,
    };
    let mut scratch = InternScratch::new();
    for batch in trace.batches() {
        let (got, report) = symbolic_preprocessing_interned_in(
            &batch.basis,
            &batch.pairs,
            usize::MAX,
            options.reduction.reducer_selection,
            PairMultiples::Distinct,
            &config,
            &mut scratch,
            &Limits::none(),
        );
        assert!(got.is_ok());
        assert!(report.steps > 0);
        assert_eq!(report.dispatched_steps, 0);
        assert_eq!(report.spawn, std::time::Duration::ZERO);
        assert_eq!((report.scratch_bytes, report.charged_entries), (0, 0));
    }
}

/// #888: the report splits out the seed step and the caller-alone steps: all of `scan` is solo when
/// no step dispatches, none of it when every step does, and the seed step is timed either way.
#[test]
fn test_intern_report_times_the_seed_step_and_the_solo_steps() {
    use crate::grobner::f4::{
        observer::trace_batches,
        symbolic_intern::{
            symbolic_preprocessing_interned_in, InternConfig, InternScratch, Limits, Merge, Retain,
        },
        PairMultiples,
    };
    use std::time::Duration;
    type G = Zp2147483647;
    let options = F4Options::conventional();
    let order = MonomialOrder::GradedReverseLexicographic;
    let (_, _, trace) = trace_batches(&katsura::<6, G>(), order, &options).expect("within limits");
    for min_frontier in [usize::MAX, 1] {
        let config = InternConfig {
            workers: 4,
            merge: Merge::Serial,
            min_frontier,
            slices_per_worker: 4,
            min_seed_rows: 0,
            retain: Retain::Batch,
        };
        let mut scratch = InternScratch::new();
        for batch in trace.batches() {
            let (got, report) = symbolic_preprocessing_interned_in(
                &batch.basis,
                &batch.pairs,
                usize::MAX,
                options.reduction.reducer_selection,
                PairMultiples::Distinct,
                &config,
                &mut scratch,
                &Limits::none(),
            );
            assert!(got.is_ok());
            assert!(report.seed_step > Duration::ZERO);
            if min_frontier == usize::MAX {
                assert_eq!(report.solo, report.scan);
            } else {
                assert_eq!(report.solo, Duration::ZERO);
            }
        }
    }
}

/// #861: `ParallelSymbolic::Serial` and one worker take the serial closure, `Auto` asks for the
/// serial merge at the shipped threshold, and zero workers means the available parallelism.
#[test]
fn test_parallel_symbolic_configuration_selects_the_serial_fallback() {
    use crate::grobner::f4::{
        options::available_parallelism,
        symbolic_intern::{configured, Merge, Retain},
        ParallelSymbolic,
    };
    let with = |parallel_symbolic| F4Options {
        parallel: F4Parallel {
            symbolic: parallel_symbolic,
            ..F4Parallel::default()
        },
        ..F4Options::conventional()
    };
    assert_eq!(configured(&with(ParallelSymbolic::Serial)), None);
    assert_eq!(
        configured(&with(ParallelSymbolic::Auto { max_workers: 1 })),
        None
    );
    // The team is clamped to the CPUs this process may use (#886), so a runner with fewer than
    // sixteen gets fewer, and one with a single CPU takes the serial closure.
    let team = 16.min(available_parallelism());
    match configured(&with(ParallelSymbolic::Auto { max_workers: 16 })) {
        None => assert_eq!(team, 1),
        Some(config) => {
            assert_eq!(config.workers, team);
            assert_eq!(config.merge, Merge::Serial);
            assert_eq!(config.min_frontier, ParallelSymbolic::min_frontier(team));
            assert_eq!(config.retain, Retain::Batch);
        }
    }
    // Not #860's 256: one 256-wide Katsura-7 step cost 1.18x at 16 workers, and a team of 16 needs
    // 768, because a 512-wide Katsura-8 step still cost it 1.06x (#861). Smaller teams start at 512.
    for (workers, frontier) in [(2, 512), (4, 512), (8, 512), (16, 768), (32, 1536)] {
        assert_eq!(
            ParallelSymbolic::min_frontier(workers),
            frontier,
            "{workers} workers"
        );
    }
    assert_eq!(
        ParallelSymbolic::Auto { max_workers: 0 }.workers(),
        available_parallelism()
    );
    assert_eq!(
        F4Options::baseline().parallel.symbolic,
        ParallelSymbolic::Serial
    );
    assert_eq!(
        F4Options::conventional().parallel.symbolic,
        ParallelSymbolic::Auto { max_workers: 16 }
    );
}

/// #861: complete F4 under `ParallelSymbolic::Auto` returns the serial basis and the serial
/// symbolic counters at 1, 4, 8 and 16 workers, run to run, on a system with a step the team
/// scans; under a reducer cache it takes the serial closure and still agrees.
#[test]
fn test_parallel_symbolic_f4_is_identical_to_serial_across_worker_counts() {
    use crate::grobner::f4::{symbolic::CacheMode, ParallelSymbolic};
    type G = Zp2147483647;
    let order = MonomialOrder::GradedReverseLexicographic;
    // Katsura-8 has 512-wide steps, so a team of 4 or 8 runs (16 needs 768 and stays serial).
    for system in [katsura::<8, G>()] {
        let serial = F4Options {
            parallel: F4Parallel {
                symbolic: ParallelSymbolic::Serial,
                ..F4Parallel::default()
            },
            ..F4Options::conventional()
        };
        let (basis, stats) = f4_reported(&system, order, &serial);
        let basis = basis.unwrap();
        for workers in [1, 4, 8, 16] {
            for cache in [CacheMode::Off, CacheMode::Count] {
                let options = F4Options {
                    parallel: F4Parallel {
                        symbolic: ParallelSymbolic::Auto {
                            max_workers: workers,
                        },
                        ..F4Parallel::default()
                    },
                    reduction: F4Reduction {
                        reducer_cache: cache,
                        ..F4Reduction::conventional()
                    },
                    ..F4Options::conventional()
                };
                for _ in 0..2 {
                    let (got, got_stats) = f4_reported(&system, order, &options);
                    assert_eq!(got.unwrap(), basis, "{workers} workers, {cache:?}");
                    assert_eq!(got_stats.monomials_enqueued, stats.monomials_enqueued);
                    assert_eq!(got_stats.divisor_queries, stats.divisor_queries);
                    assert_eq!(got_stats.batches, stats.batches);
                }
            }
        }
    }
}

/// #1002: each batch's symbolic team and forward-elimination team are joined before the next one
/// starts, so complete F4 never has more than `workers` threads computing, even while a finished
/// team's threads are exiting. The calling thread is one of them, so at most `workers - 1` are
/// spawned: a caller that spawns a full team and then joins it is runnable beside all of it.
#[test]
fn test_parallel_f4_teams_never_exceed_the_worker_cap() {
    use crate::{
        grobner::f4::{ParallelForward, ParallelSymbolic},
        util::team::census::Census,
    };
    let order = MonomialOrder::GradedReverseLexicographic;
    // Katsura-8 has 512-wide steps, so a symbolic team of 4 runs beside the forced forward team.
    let system = katsura::<8, Zp2147483647>();
    let workers = 4;
    let options = F4Options {
        parallel: F4Parallel {
            symbolic: ParallelSymbolic::Auto {
                max_workers: workers,
            },
            forward: ParallelForward::Forced { workers },
        },
        ..F4Options::conventional()
    };
    let census = Census::arm(std::time::Duration::from_millis(20));
    f4_with_options(&system, order, &options).expect("katsura-8 completes");
    assert!(
        census.spawned() > 2 * workers,
        "{} spawned",
        census.spawned()
    );
    assert_eq!(census.live(), 0);
    assert!(census.peak() < workers, "peak {}", census.peak());
}

// === #1939: the serial closure on support lists ===

/// A wide random system: `count` generators of `terms` terms, each term in at most three of
/// `W` variables with exponents up to two, so leads collide on the folded mask past 128.
fn wide_random<const W: usize>(
    seed: u64,
    count: usize,
    terms: usize,
) -> Vec<MultivariatePolynomial<W, Zp2147483647>> {
    let mut state = seed | 1;
    let mut draw = move |bound: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state % bound
    };
    (0..count)
        .map(|_| {
            let terms: Vec<(Monomial<W>, Zp2147483647)> = (0..terms)
                .map(|_| {
                    let mut exponents = [0u32; W];
                    for _ in 0..1 + draw(3) {
                        exponents[draw(W as u64) as usize] += 1 + draw(2) as u32;
                    }
                    (Monomial::new(&exponents), Zp2147483647::new(1 + draw(1000)))
                })
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// `x_j = x_{j-4} * x_{j-3} + j` in `W` variables, with three-variable leads.
fn wide_chain<const W: usize>() -> Vec<MultivariatePolynomial<W, Zp2147483647>> {
    let monomial = |pairs: &[(usize, u32)]| {
        let mut exponents = [0u32; W];
        for &(index, exponent) in pairs {
            exponents[index] += exponent;
        }
        Monomial::<W>::new(&exponents)
    };
    let c = Zp2147483647::new;
    let mut system: Vec<MultivariatePolynomial<W, Zp2147483647>> = (0..4)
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

/// On every batch of wide systems under every order, the closure on support lists returns the
/// full-width closure's rows, columns, handles, covered set and counters, and the same refusal
/// under a row budget it crosses.
#[test]
fn test_the_sparse_closure_matches_the_full_width_closure() {
    fn check<const W: usize>(
        name: &str,
        system: &[MultivariatePolynomial<W, Zp2147483647>],
        orders: &[MonomialOrder],
    ) -> usize {
        let options = F4Options::conventional();
        let mut compared = 0;
        for &order in orders {
            let (_, _, trace) =
                crate::grobner::f4::observer::trace_batches(system, order, &options)
                    .expect("within limits");
            for (index, batch) in trace.batches().iter().enumerate() {
                let mut sparse = batch.basis.clone();
                sparse.index_sparse_terms();
                assert!(sparse.indexes_sparse_terms(), "{name}");
                let closure = |basis: &MonicBasis<W, Zp2147483647>, max_rows: usize| {
                    symbolic_preprocessing_with(
                        basis,
                        &batch.pairs,
                        max_rows,
                        options.reduction.reducer_selection,
                        &mut ReducerCache::disabled(),
                    )
                };
                let full = closure(&batch.basis, usize::MAX).expect("unbudgeted");
                assert_eq!(
                    closure(&sparse, usize::MAX).as_ref(),
                    Ok(&full),
                    "{name} under {order:?}, batch {index}"
                );
                let budget = full.rows.len() - 1;
                assert_eq!(
                    closure(&sparse, budget),
                    closure(&batch.basis, budget),
                    "{name} under {order:?}, batch {index}, budget {budget}"
                );
                compared += 1;
            }
        }
        compared
    }
    let graded = &ALL_ORDERS[1..];
    let compared = check("random-40", &wide_random::<40>(7, 4, 3), &ALL_ORDERS)
        + check("random-130", &wide_random::<130>(11, 4, 3), &ALL_ORDERS)
        + check("chain-40", &wide_chain::<40>(), graded)
        + check("chain-140", &wide_chain::<140>(), graded);
    assert!(compared > 20, "only {compared} batches compared");
}

/// At 32 variables or fewer the index is not installed, and a basis with a term in more variables
/// than the slots hold indexes nothing usable, so both keep the full-width closure.
#[test]
fn test_the_sparse_closure_is_gated() {
    let mut narrow = MonicBasis::new(
        &katsura::<5, Zp2147483647>(),
        MonomialOrder::GradedReverseLexicographic,
    );
    narrow.index_sparse_terms();
    assert!(!narrow.indexes_sparse_terms());

    let mut exponents = [0u32; 40];
    exponents[..9].fill(1);
    let wide = MultivariatePolynomial::new(&[
        (Monomial::<40>::new(&exponents), Zp2147483647::new(1)),
        (Monomial::one(), Zp2147483647::new(1)),
    ]);
    let mut basis = MonicBasis::new(&[wide], MonomialOrder::GradedReverseLexicographic);
    basis.index_sparse_terms();
    assert!(!basis.indexes_sparse_terms());
}

// === #2522: a basis that stores its terms as keys ===

/// The basis a full-width setup prepares from `system` made monic, zeros and duplicates dropped.
fn full_width_setup<const W: usize>(
    system: &[MultivariatePolynomial<W, Zp2147483647>],
    order: MonomialOrder,
) -> MonicBasis<W, Zp2147483647> {
    let mut monic: Vec<MultivariatePolynomial<W, Zp2147483647>> = Vec::new();
    for p in system.iter().filter(|p| !p.is_zero()) {
        let scaled = p.scale(&p.leading_coefficient(order).inverse());
        if !monic.contains(&scaled) {
            monic.push(scaled);
        }
    }
    MonicBasis::new(&monic, order)
}

/// Every element, coefficient run and polynomial of `sparse` is `full`'s, and `sparse` written
/// at full width is `full`.
fn assert_same_elements<const W: usize>(
    sparse: &MonicBasis<W, Zp2147483647>,
    full: &MonicBasis<W, Zp2147483647>,
    name: &str,
) {
    assert_eq!(sparse.len(), full.len(), "{name}");
    let mut spilled = sparse.clone();
    spilled.spill();
    for index in 0..full.len() {
        assert_eq!(
            sparse.leading_monomial(index),
            full.leading_monomial(index),
            "{name} {index}"
        );
        assert_eq!(
            sparse.term_count(index),
            full.term_count(index),
            "{name} {index}"
        );
        if let Some(coefficients) = sparse.stored_coefficients(index) {
            let expected: Vec<Zp2147483647> =
                full.element(index).terms.iter().map(|&(_, c)| c).collect();
            assert_eq!(coefficients, expected, "{name} {index}");
        }
        assert_eq!(
            sparse.polynomial(index),
            full.polynomial(index),
            "{name} {index}"
        );
        assert_eq!(
            spilled.element(index),
            full.element(index),
            "{name} {index}"
        );
        assert!(
            sparse.shifted_terms(index, &Monomial::one()).eq(full
                .element(index)
                .terms
                .iter()
                .copied()),
            "{name} {index}"
        );
    }
}

/// Setup on keys holds no full-width term, and prepares the elements a full-width setup would,
/// on one thread and on a team, under all three orders keys compare in.
#[test]
fn test_a_basis_set_up_on_keys_holds_no_full_width_term() {
    let mut chain = wide_chain::<40>();
    chain.push(chain[6].clone());
    chain.insert(2, MultivariatePolynomial::zero());
    let cases = [
        ("chain-40", chain),
        ("random-40", wide_random::<40>(7, 9, 5)),
    ];
    for (name, system) in cases {
        for order in ALL_ORDERS {
            let full = full_width_setup(&system, order);
            for workers in [1, 3] {
                let SparseSetup::Built(sparse) =
                    MonicBasis::from_generators_sparse(&system, order, workers, &|| false)
                else {
                    panic!("{name}: every term fits a key");
                };
                assert!(sparse.stores_sparse(), "{name}");
                assert_eq!(sparse.held_full_width_terms(), 0, "{name}");
                assert_same_elements(&sparse, &full, name);
            }
        }
    }
}

/// Setup on keys is refused in a narrow ring, under an order keys cannot compare in, and for a
/// term in more variables than a key holds, and is stopped when asked.
#[test]
fn test_setup_on_keys_is_refused_where_keys_do_not_serve() {
    let order = MonomialOrder::GradedReverseLexicographic;
    fn refused<const W: usize>(setup: SparseSetup<W, Zp2147483647>) -> bool {
        matches!(setup, SparseSetup::Refused)
    }
    let narrow = katsura::<5, Zp2147483647>();
    assert!(refused(MonicBasis::from_generators_sparse(
        &narrow,
        order,
        1,
        &|| false
    )));
    let chain = wide_chain::<40>();
    let weighted = MonomialOrder::weighted(&[2; 40], crate::WeightedTieBreak::Lexicographic)
        .expect("positive weights");
    assert!(refused(MonicBasis::from_generators_sparse(
        &chain,
        weighted,
        1,
        &|| false
    )));
    let mut exponents = [0u32; 40];
    exponents[..9].fill(1);
    let wide = MultivariatePolynomial::new(&[
        (Monomial::<40>::new(&exponents), Zp2147483647::new(1)),
        (Monomial::one(), Zp2147483647::new(1)),
    ]);
    assert!(refused(MonicBasis::from_generators_sparse(
        &[wide],
        order,
        1,
        &|| false
    )));
    assert!(matches!(
        MonicBasis::from_generators_sparse(&chain, order, 1, &|| true),
        SparseSetup::Stopped
    ));
}

/// Appending keys, ordered terms and polynomials to a basis on keys keeps it on keys and equal to
/// the full-width basis with the same appends, and a term no key holds moves it to full width.
#[test]
fn test_appends_keep_a_basis_on_keys_until_a_term_does_not_fit() {
    use crate::grobner::f4::sparse_symbolic::SparseKey;
    let order = MonomialOrder::GradedReverseLexicographic;
    let system = wide_chain::<40>();
    let SparseSetup::Built(sparse) =
        MonicBasis::from_generators_sparse(&system, order, 1, &|| false)
    else {
        panic!("every term fits a key");
    };
    let mut sparse = *sparse;
    let mut full = full_width_setup(&system, order);
    sparse.index_supports();
    full.index_supports();
    full.index_sparse_terms();

    let c = Zp2147483647::new;
    let monomial = |pairs: &[(usize, u32)]| {
        let mut exponents = [0u32; 40];
        for &(index, exponent) in pairs {
            exponents[index] += exponent;
        }
        Monomial::<40>::new(&exponents)
    };
    let terms = vec![
        (monomial(&[(30, 2), (31, 1)]), c(5)),
        (monomial(&[(2, 1)]), c(7)),
        (Monomial::one(), c(9)),
    ];
    let keys = terms
        .iter()
        .map(|(m, coefficient)| (SparseKey::of(m).unwrap(), *coefficient))
        .collect();
    sparse.push_sparse(keys);
    full.push_ordered(terms);
    let ordered = vec![(monomial(&[(33, 3)]), c(2)), (monomial(&[(1, 1)]), c(4))];
    sparse.push_ordered(ordered.clone());
    full.push_ordered(ordered);
    let polynomial = MultivariatePolynomial::new(&[
        (monomial(&[(35, 1), (36, 2)]), c(3)),
        (monomial(&[(0, 1)]), c(1)),
    ]);
    sparse.push(&polynomial, order);
    full.push(&polynomial, order);
    assert!(sparse.stores_sparse());
    assert_eq!(sparse.held_full_width_terms(), 0);
    assert_same_elements(&sparse, &full, "appended on keys");
    sparse.check();

    let mut exponents = [0u32; 40];
    exponents[20..29].fill(1);
    let too_wide = vec![
        (Monomial::<40>::new(&exponents), c(3)),
        (Monomial::one(), c(1)),
    ];
    sparse.push_ordered(too_wide.clone());
    full.push_ordered(too_wide);
    assert!(!sparse.stores_sparse());
    assert_same_elements(&sparse, &full, "after the move to full width");
    assert_eq!(sparse, full);
    sparse.check();
}
