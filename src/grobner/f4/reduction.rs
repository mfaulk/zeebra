//! Candidates have leading monomials absent from the input leading set; complete symbolic closure makes them top-irreducible.

use crate::grobner::team_idle::{self, Stage};
use std::mem::size_of;

use crate::{
    grobner::{
        f4::{
            batch_stop::{BatchStop, Step},
            macaulay::{BuildBudgetExceeded, MacaulayMatrix},
            observer::{BatchObserver, Ignore},
            options::{BatchOrder, F4Error, F4Options, ReductionStrategy},
            statistics::{BatchStatistics, StageClock, StageTimings},
            structured::{eliminate_to_in, BlockPlan, ForwardLane, RowForm},
            sparse_symbolic::SparseKey,
            symbolic::{
                symbolic_preprocessing_seeded_stoppable, ClosureHalt, MonicBasis, Preprocessed,
                ReducerCache, RowKind, SparseTerm,
            },
        },
        pairs::CriticalPair,
    },
    linalg::{echelon::Backend, Halt},
    poly::MonomialOrder,
    FiniteField, Monomial, MultivariatePolynomial,
};

/// What one batch produced.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BatchOutcome<const N: usize, F: FiniteField> {
    /// New basis elements, monic, sorted descending by leading monomial.
    ///
    /// Their leading monomials are distinct, and none is divisible by the leading monomial of a
    /// current basis element. They may still be redundant against each other; interreduction at
    /// the end of the computation deals with that.
    pub candidates: Vec<MultivariatePolynomial<N, F>>,

    /// Under [`F4Reduction::ordered_row_insert`], the generic path's candidates as their terms,
    /// strictly descending, in the same order and with the same contract as `candidates`, which
    /// is then empty. Empty otherwise.
    ///
    /// [`F4Reduction::ordered_row_insert`]: crate::grobner::F4Reduction::ordered_row_insert
    pub ordered_candidates: Vec<Vec<(Monomial<N>, F)>>,

    /// What the batch cost.
    pub statistics: BatchStatistics,

    /// #2522: against a basis that stores sparse keys, `ordered_candidates` as keys, which it then
    /// holds in place of them.
    pub(crate) sparse_candidates: Vec<Vec<SparseTerm<F>>>,
}

/// Reduce a batch of critical pairs, returning the new basis elements it yields.
///
/// `basis` must be the basis the pairs were built against, under `order`: a pair names basis
/// elements by index and carries the lcm of their leading monomials.
///
/// # Errors
/// Returns an [`F4Error`] if the matrix or its elimination exceeds a limit in `options`. The basis
/// is left untouched, so a caller may retry with a smaller batch.
///
/// Each budget is enforced while the resource it bounds is being consumed — rows as preprocessing
/// discovers them, columns as the monomial set grows, entries as rows are written and as
/// elimination fills them in — so a limit refuses the allocation rather than reporting it after
/// the fact. See [`F4Limits::max_live_nonzeros`] for what the entry budget does and does not
/// account for.
///
/// [`F4Limits::max_live_nonzeros`]: crate::grobner::F4Limits::max_live_nonzeros
pub fn reduce_batch<const N: usize, F: FiniteField>(
    basis: &MonicBasis<N, F>,
    pairs: &[CriticalPair<N>],
    order: MonomialOrder,
    options: &F4Options,
) -> Result<BatchOutcome<N, F>, F4Error> {
    reduce_batch_in(
        basis,
        pairs,
        order,
        options,
        &mut ReducerCache::new(options.reduction.reducer_cache),
    )
}

/// As [`reduce_batch`], consulting and populating state carried between batches.
///
/// `cache` is the whole of F4's cross-batch state. It is a parameter rather than something
/// ambient because it is the only thing that could make a batch's result depend on the batches
/// before it, and "the result is a function of the input and the options" has to stay checkable.
///
/// The main loop calls this; [`reduce_batch`] is the same thing with a cache of its own, for a
/// caller driving one batch in isolation.
///
/// # Errors
/// As [`reduce_batch`].
pub fn reduce_batch_in<const N: usize, F: FiniteField>(
    basis: &MonicBasis<N, F>,
    pairs: &[CriticalPair<N>],
    order: MonomialOrder,
    options: &F4Options,
    cache: &mut ReducerCache<N>,
) -> Result<BatchOutcome<N, F>, F4Error> {
    reduce_batch_observed_in(basis, pairs, order, options, cache, &mut Ignore)
}

/// What symbolic preprocessing and construction produced, before elimination.
///
/// Returned as a whole rather than as a matrix, because a caller that wants the matrix in order to
/// measure it also wants the two counts that describe its shape, and recomputing the reducer share
/// outside here would be a second definition of it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BuiltMatrix<const N: usize, F: FiniteField> {
    /// The matrix as built, with its rows in the order preprocessing produced them.
    pub matrix: MacaulayMatrix<N, F>,

    /// The rows' provenance and the leading monomials they cover.
    ///
    /// [`Preprocessed::monomials`] has been released: the columns are in the matrix, so nothing
    /// reads it, and holding it would inflate the working set a measurement is taken against.
    pub preprocessed: Preprocessed<N>,

    /// Of [`MacaulayMatrix::num_rows`], the rows that are reduction scaffolding rather than halves
    /// of a critical pair.
    pub reducer_rows: usize,
}

/// Symbolic preprocessing and matrix construction: the two stages that decide what the matrix is.
///
/// **The only construction site.** [`reduce_batch_in`] calls this, so a harness that builds a
/// matrix through it builds the matrix F4 builds — not a reconstruction that agrees today and
/// drifts when an option, a default or the reducer policy moves. `matrix_corpus.rs` asserts the
/// agreement against matrices captured out of a live run through
/// [`BatchObserver::matrix`], so a divergence fails a test
/// rather than quietly producing a number about the wrong matrix.
///
/// `cache` is the cross-batch state, and passing a fresh one is not neutral: under a
/// [`CacheMode`](super::symbolic::CacheMode) that is on, the rows a batch gets depend on what
/// earlier batches populated. Replaying batch *k* from an empty cache therefore need not reproduce
/// batch *k* of the run — which is why the corpus records the options each matrix came from.
///
/// # Errors
/// As [`reduce_batch`], for the two stages it covers.
pub fn build_batch_matrix<const N: usize, F: FiniteField>(
    basis: &MonicBasis<N, F>,
    pairs: &[CriticalPair<N>],
    order: MonomialOrder,
    options: &F4Options,
    cache: &mut ReducerCache<N>,
) -> Result<BuiltMatrix<N, F>, F4Error> {
    let mut clock = StageClock::new(false);
    let mut stages = StageTimings::default();
    build_batch_matrix_in(
        basis,
        pairs,
        order,
        options,
        cache,
        &mut clock,
        &mut stages,
        &|| false,
        &BatchStop::none(),
    )
}

/// As [`build_batch_matrix`], charging its stages to a clock the caller already started.
#[allow(clippy::too_many_arguments)]
fn build_batch_matrix_in<const N: usize, F: FiniteField>(
    basis: &MonicBasis<N, F>,
    pairs: &[CriticalPair<N>],
    order: MonomialOrder,
    options: &F4Options,
    cache: &mut ReducerCache<N>,
    clock: &mut StageClock,
    stages: &mut StageTimings,
    observer_stop: &dyn Fn() -> bool,
    stop: &BatchStop,
) -> Result<BuiltMatrix<N, F>, F4Error> {
    // Preprocessing bounds rows as it discovers them; construction checks the completed
    // symbolic layout before allocating coefficient rows. #2603: the serial closure reads the
    // batch's stop.
    let shipping = |cache: &mut ReducerCache<N>| {
        symbolic_preprocessing_seeded_stoppable(
            basis,
            pairs,
            options.limits.max_matrix_rows,
            options.reduction.reducer_selection,
            cache,
            options.pairs.pair_multiples,
            stop.at(Step::Symbolic),
        )
        .map_err(|halt| match halt {
            ClosureHalt::Rows(exceeded) => F4Error::TooManyRows {
                limit: exceeded.limit,
            },
            ClosureHalt::Stopped => stop.error(pairs),
        })
    };
    // #861: the parallel closure serves the batch under `options.parallel_symbolic` (or a
    // research override, #860); it honors the live-entry budget and `observer_stop` at its step
    // boundaries (#872).
    let idle_stage = team_idle::stage(Stage::F4Symbolic);
    let preprocessed = super::symbolic_intern::live(basis, pairs, options, cache, observer_stop)
        .unwrap_or_else(|| shipping(cache));
    let mut preprocessed = preprocessed?;
    stages.symbolic = clock.lap();
    team_idle::enter(Stage::F4Construction);

    let (matrix, construction_split) = MacaulayMatrix::build_measured(
        basis,
        &preprocessed,
        order,
        options.limits.max_matrix_columns,
        options.live_entry_allowance::<F>(),
        options.diagnostics.measure_stages,
    )
    .map_err(|exceeded| match exceeded {
        BuildBudgetExceeded::Columns { limit } => F4Error::TooManyColumns { limit },
        BuildBudgetExceeded::Nonzeros { nonzeros, .. } => options.entry_budget_error::<F>(nonzeros),
    })?;
    stages.construction = clock.lap();
    drop(idle_stage);
    stages.construction_split = construction_split;

    // The columns are in the matrix now, so the interned set has no reader left. Released here
    // rather than at the end of the batch, so that elimination's working set is not carrying it.
    preprocessed.release_monomials();

    let reducer_rows = preprocessed
        .rows
        .iter()
        .filter(|row| row.kind == RowKind::Reducer)
        .count();

    Ok(BuiltMatrix {
        matrix,
        preprocessed,
        reducer_rows,
    })
}

/// As [`reduce_batch_in`], handing the matrix to `observer` before elimination.
///
/// The main loop calls this, so an observer attached to a computation sees the real matrices. The
/// hook is defaulted to nothing and the function is generic over the observer, so the ordinary
/// path pays nothing for it.
///
/// # Errors
/// As [`reduce_batch`].
pub fn reduce_batch_observed_in<const N: usize, F: FiniteField, O: BatchObserver<N, F>>(
    basis: &MonicBasis<N, F>,
    pairs: &[CriticalPair<N>],
    order: MonomialOrder,
    options: &F4Options,
    cache: &mut ReducerCache<N>,
    observer: &mut O,
) -> Result<BatchOutcome<N, F>, F4Error> {
    let mut clock = StageClock::new(options.diagnostics.measure_stages);
    let mut stages = StageTimings::default();

    // The entry and byte budgets are collapsed to one entry allowance here, so that construction
    // and elimination are checked against a single number and cannot drift apart as either check
    // moves. Which budget produced it decides which error a crossing reports.
    let allowance = options.live_entry_allowance::<F>();
    // #2603: the batch's stop, read by its serial loops once the batch loop has armed the wall.
    let stop = BatchStop::armed();

    let BuiltMatrix {
        mut matrix,
        preprocessed,
        reducer_rows,
    } = build_batch_matrix_in(
        basis,
        pairs,
        order,
        options,
        cache,
        &mut clock,
        &mut stages,
        &|| observer.should_stop(),
        &stop,
    )?;

    // Before elimination, which is in place: an observer that took the matrix afterwards would
    // take the echelon form and call it the input.
    //
    // The lap is discarded, so whatever the observer spends is charged to no stage rather than to
    // elimination. On the shipping path the hook is `Ignore`'s empty body and the lap reads zero;
    // off it, a capture clones the matrix, and a stage table whose elimination column included
    // that clone would say the measurement cost belongs to the thing being measured.
    observer.matrix(&matrix);
    if observer.should_stop() {
        return Err(F4Error::StoppedByObserver);
    }
    clock.lap();
    let idle_stage = team_idle::stage(Stage::F4Elimination);

    // #1184: screening rewrites pair rows before any backend sees them, so every elimination
    // route below runs unchanged on the screened matrix. Its time is charged to elimination.
    let monte_carlo = options
        .verification
        .monte_carlo
        .map(|configuration| super::monte_carlo::screen(&mut matrix, &configuration))
        .unwrap_or_default();

    // #1423: a research option. Reordering pair rows changes the forward pass's work and never its
    // candidates, which are the reduced rows of one row space.
    if options.reduction.promote_first
        && options.reduction.strategy == ReductionStrategy::Structured
        && options.reduction.batch_order == BatchOrder::Forward
    {
        matrix.promote_first();
    }

    let rows = matrix.num_rows();
    let columns = matrix.num_columns();

    // What the chosen backend allocates on top of the sparse rows. Measured, not budgeted: under
    // `Backend::Dense` it is a function of the shape alone — which the row and column budgets
    // already bound — and charging it to `max_live_bytes` would make the default refuse
    // computations the entry budget admits, on katsura-7 among others.
    let dense_buffer_bytes = match options.reduction.elimination {
        Backend::Sparse => 0,
        Backend::Dense => rows.saturating_mul(columns).saturating_mul(size_of::<F>()),
        Backend::Adaptive => columns.saturating_mul(size_of::<F>()),
    };

    // The one elimination call site, so that a structured path and a dense backend can be chosen
    // independently of each other and neither has to touch the other's files.
    let structured = matches!(options.reduction.strategy, ReductionStrategy::Structured);
    let plan = match options.reduction.strategy {
        ReductionStrategy::Unstructured => BlockPlan::Baseline,
        ReductionStrategy::Structured => BlockPlan::ReducersFirstBlock,
    };
    let form = if options.reduction.reduce_batch_rows {
        RowForm::Reduced
    } else {
        RowForm::Echelon
    };
    #[cfg(feature = "research-work")]
    let _work_batch = crate::linalg::work::enabled().then(|| {
        crate::linalg::work::begin_batch(
            crate::linalg::work::MatrixWork {
                degree: pairs.iter().map(|pair| pair.degree).max().unwrap_or(0),
                pairs: pairs.len(),
                rows,
                columns,
                reducer_rows,
                initial_entries: matrix.nonzeros(),
                peak_sparse_live_entries: matrix.nonzeros(),
                peak_sparse_capacity_entries: matrix.matrix().entry_capacity(),
                sparse_entry_bytes: size_of::<(usize, F)>(),
                ..Default::default()
            },
            structured,
        )
    });
    let mut candidate_reduction = super::statistics::CandidateReductionStatistics::default();
    let mut packed_gf2 = super::statistics::PackedGf2Statistics::default();
    let mut parallel_forward = super::statistics::ParallelForwardStatistics::default();
    // Reduced rows are the only form whose candidates are unique, which is what lets the packed
    // route promise the generic route's answer; it is not offered for echelon output.
    let packed_eligible = structured
        && form == RowForm::Reduced
        && super::packed::characteristic_two::<F>()
        && options.reduction.gf2_elimination.selects_packed(
            rows,
            rows - reducer_rows,
            columns,
            matrix.nonzeros(),
        );
    let mut production = |matrix: &mut MacaulayMatrix<N, F>| -> Result<_, F4Error> {
        let mut split_clock = StageClock::new(options.diagnostics.measure_stages);
        let candidate_columns = |matrix: &MacaulayMatrix<N, F>| -> Vec<bool> {
            matrix
                .columns()
                .iter()
                .map(|monomial| !preprocessed.leading_monomials.contains(monomial))
                .collect()
        };
        use crate::linalg::dispatch::{select, Kernel, Request};

        if matches!(
            select::<F>(
                options.reduction.elimination,
                Request {
                    packed: packed_eligible,
                    ..Request::default()
                }
            ),
            Kernel::Packed
        ) {
            let selected = candidate_columns(matrix);
            let packed = match options.reduction.gf2_elimination {
                super::options::Gf2Elimination::FullWidth
                | super::options::Gf2Elimination::AutoFullWidth => super::packed::eliminate(
                    matrix,
                    &selected,
                    allowance,
                    options.limits.max_live_bytes,
                    stop.at(Step::Forward),
                ),
                _ => super::packed_residual::eliminate(
                    matrix,
                    &selected,
                    allowance,
                    options.limits.max_live_bytes,
                    stop.at(Step::Forward),
                ),
            };
            match packed {
                Ok(Some(packed)) => {
                    packed_gf2 = packed.statistics;
                    stages.forward = split_clock.lap();
                    return Ok(packed.block);
                }
                Ok(None) => packed_gf2.declined_batches = 1,
                Err(super::packed::Refusal::Entries(nonzeros)) => {
                    return Err(options.entry_budget_error::<F>(nonzeros))
                }
                Err(super::packed::Refusal::Bytes(bytes)) => {
                    return Err(F4Error::TooManyLiveBytes {
                        bytes,
                        limit: options.limits.max_live_bytes,
                    })
                }
                Err(super::packed::Refusal::Stopped) => return Err(stop.error(pairs)),
            }
        }
        // A stopped kernel abandons the batch with the batch loop's own time stop (#2603).
        let budget = |halt| match halt {
            Halt::Entries(nonzeros) => options.entry_budget_error::<F>(nonzeros),
            Halt::Stopped => stop.error(pairs),
        };
        if structured && options.reduction.batch_order == BatchOrder::FaugereLachartre {
            let selected = candidate_columns(matrix);
            let (block, report) = super::faugere_lachartre::eliminate(
                options.reduction.elimination,
                options.parallel.forward,
                options.reduction.fit_parallel_workers,
                matrix,
                &selected,
                form == RowForm::Reduced,
                allowance,
                &mut split_clock,
                &mut stages,
                &mut parallel_forward,
                stop.at(Step::Forward),
            )
            .map_err(budget)?;
            if form == RowForm::Reduced {
                candidate_reduction = super::statistics::CandidateReductionStatistics {
                    batches: 1,
                    targets: report.targets,
                    coefficient_products: report.products,
                    workspace_bytes: report.workspace_bytes,
                    reserved_entries: report.reserved_entries,
                    peak_sparse_capacity_entries: report.peak_capacity_entries,
                    fallback_batches: usize::from(report.fell_back),
                    ..Default::default()
                };
            }
            stages.backward = split_clock.lap();
            return Ok(block);
        }
        let parallel = super::parallel::forward(
            options.parallel.forward,
            options.reduction.fit_parallel_workers,
            plan,
            options.reduction.elimination,
            matrix,
            allowance,
            options.diagnostics.measure_stages,
            &mut parallel_forward,
        );
        let mut block = match parallel {
            // #1867: the batch loop's time stop, at the degree it reports between batches.
            Some(block) => block.map_err(|late| late.error(pairs))?,
            None => {
                let backend = options.reduction.elimination;
                let (backend, lane, wide) = match select::<F>(
                    backend,
                    Request {
                        lanes: options.forward_lanes(cache.lane_reuse),
                        wide: options.lanes.forward_wide(cache.lane_reuse),
                        ..Request::default()
                    },
                ) {
                    Kernel::Lane(lane) => (backend, Some(lane), None),
                    Kernel::Wide(wide) => (backend, None, Some(wide)),
                    Kernel::Field(backend) => (backend, None, None),
                    _ => unreachable!("only serial forward kernels were requested"),
                };
                let lane =
                    (lane.as_ref().map(ForwardLane::Word)).or(wide.as_ref().map(ForwardLane::Wide));
                eliminate_to_in(
                    plan,
                    RowForm::Echelon,
                    backend,
                    lane,
                    options.reduction.uncounted_forward,
                    matrix,
                    allowance,
                    stop.at(Step::Forward),
                )
                .map_err(budget)?
            }
        };
        cache.lane_reuse = Some((block.statistics.row_operations, matrix.matrix().num_rows()));
        stages.forward = split_clock.lap();
        team_idle::enter(Stage::F4Backward);
        if form == RowForm::Reduced {
            let has_candidates = matrix.matrix().rows().iter().any(|row| {
                row.leading_column().is_some_and(|column| {
                    !preprocessed
                        .leading_monomials
                        .contains(&matrix.columns()[column])
                })
            });
            let workspace_fits = super::candidate::workspace_bytes::<F>(matrix.num_columns())
                .is_some_and(|bytes| bytes <= super::candidate::WORKSPACE_LIMIT);
            let mut finishing_workers = 0;
            let finish = stop.at(Step::Finish);
            let (visits, report) = if has_candidates && !workspace_fits {
                super::candidate::full(
                    matrix.matrix_mut(),
                    allowance,
                    0,
                    &mut block.statistics,
                    finish,
                )
                .map_err(budget)?
            } else if has_candidates {
                let selected = candidate_columns(matrix);
                match super::parallel::finish(
                    options.parallel.forward,
                    options.reduction.elimination,
                    matrix.matrix_mut(),
                    &selected,
                    allowance,
                    &mut block.statistics,
                    finish,
                ) {
                    Some(finished) => {
                        let (visits, report, workers) = finished.map_err(budget)?;
                        finishing_workers = workers;
                        (visits, report)
                    }
                    None => super::candidate::finish_stoppable(
                        matrix.matrix_mut(),
                        &selected,
                        allowance,
                        super::candidate::WORKSPACE_LIMIT,
                        &mut block.statistics,
                        finish,
                    )
                    .map_err(budget)?,
                }
            } else {
                (0, super::candidate::Report::default())
            };
            block.back_substituted_rows = Some(visits);
            candidate_reduction = super::statistics::CandidateReductionStatistics {
                batches: 1,
                targets: report.targets,
                coefficient_products: report.products,
                workspace_bytes: report.workspace_bytes,
                reserved_entries: report.reserved_entries,
                peak_sparse_capacity_entries: report.peak_capacity_entries,
                fallback_batches: usize::from(report.fell_back),
                parallel_batches: usize::from(finishing_workers > 0),
                max_workers: finishing_workers,
            };
        }
        stages.backward = split_clock.lap();
        Ok(block)
    };
    #[cfg(feature = "research-work")]
    let replacement = observer
        .eliminate(&mut matrix, options)
        .map(|block| block.map_err(|nonzeros| options.entry_budget_error::<F>(nonzeros)));
    #[cfg(feature = "research-work")]
    let block = replacement.unwrap_or_else(|| production(&mut matrix));
    #[cfg(not(feature = "research-work"))]
    let block = production(&mut matrix);
    let block = block?;
    let elimination = block.statistics;
    #[cfg(feature = "research-work")]
    crate::linalg::work::finish_batch(&elimination);
    stages.elimination = clock.lap();
    team_idle::enter(Stage::F4Extraction);

    // A pivot in a column no input row led with is a relation the basis did not have.
    let new_rows = (0..matrix.num_rows()).filter_map(|index| {
        let column = matrix.matrix().row(index).leading_column()?;
        let monomial = matrix.columns()[column];
        (!preprocessed.leading_monomials.contains(&monomial)).then_some((column, index))
    });
    let mut candidates: Vec<MultivariatePolynomial<N, F>> = Vec::new();
    let mut ordered_candidates: Vec<Vec<(Monomial<N>, F)>> = Vec::new();
    let mut sparse_candidates: Vec<Vec<SparseTerm<F>>> = Vec::new();
    if options.reduction.ordered_row_insert {
        // #2177: columns descend under the order, so ascending leading columns are the
        // descending leading monomials the other branch sorts into.
        let mut rows: Vec<(usize, usize)> = new_rows.collect();
        rows.sort_unstable();
        // #2522: a basis that stores keys takes its new rows as keys, each column's read once.
        sparse_candidates = match basis.stores_sparse() {
            true => sparse_rows(&matrix, &rows).unwrap_or_default(),
            false => Vec::new(),
        };
        if sparse_candidates.is_empty() {
            ordered_candidates = rows
                .into_iter()
                .map(|(_, index)| matrix.row_terms(index))
                .collect();
        }
    } else {
        candidates = new_rows
            .map(|(_, index)| matrix.row_polynomial(index))
            .collect();
        // Echelon rows have distinct leading columns, so the leading monomials are distinct and
        // this is a total order on the candidates — which makes the output a function of the
        // input.
        crate::sorting::sort_by_monomial_descending(&mut candidates, order, |p| {
            p.leading_monomial(order)
        });
    }
    stages.extraction = clock.lap();
    drop(idle_stage);

    // The degree this batch worked at, and the degrees of what it produced. A relation below the
    // batch degree is a mutant: information arriving earlier than the schedule expected. Counted
    // unconditionally — one `degree()` call per candidate, and candidates are the rare row.
    let batch_degree = pairs.iter().map(|pair| pair.degree).max().unwrap_or(0);
    let mut min_candidate_degree = None;
    let mut max_candidate_degree = None;
    let mut candidates_below_batch_degree = 0;
    let degrees = candidates
        .iter()
        .map(|candidate| candidate.degree())
        .chain(
            ordered_candidates
                .iter()
                .map(|terms| terms_degree(terms, order)),
        )
        .chain(
            sparse_candidates
                .iter()
                .map(|terms| sparse_terms_degree(terms, order)),
        );
    for degree in degrees {
        min_candidate_degree = Some(min_candidate_degree.map_or(degree, |d: u64| d.min(degree)));
        max_candidate_degree = Some(max_candidate_degree.map_or(degree, |d: u64| d.max(degree)));
        if degree < batch_degree {
            candidates_below_batch_degree += 1;
        }
    }

    // One scan of the column vector, and only when asked for. The columns are the matrix's
    // monomials, so this is the degree the *matrix* reached rather than the degree it was selected
    // at — the two differ because reducer multiples can exceed the lcm.
    let max_column_degree = if options.diagnostics.profile_degrees {
        matrix
            .columns()
            .iter()
            .map(|monomial| monomial.degree())
            .max()
            .unwrap_or(0)
    } else {
        0
    };

    let statistics = BatchStatistics {
        monte_carlo,
        candidate_reduction,
        packed_gf2,
        parallel_forward,
        pairs: pairs.len(),
        rows,
        reducer_rows,
        columns,
        elimination,
        candidates: candidates.len() + ordered_candidates.len() + sparse_candidates.len(),
        bytes_per_entry: F4Options::bytes_per_entry::<F>(),
        dense_buffer_bytes,
        stages,
        reducer_rows_reused: preprocessed.counts.reducer_rows_reused,
        divisor_queries: preprocessed.counts.divisor_queries,
        divisor_scan_steps: preprocessed.counts.divisor_scan_steps,
        divmask_tests: preprocessed.counts.divmask_tests,
        divmask_negative: preprocessed.counts.divmask_negative,
        divmask_decided: preprocessed.counts.divmask_decided,
        support_decided: preprocessed.counts.support_decided,
        support_folded_decided: preprocessed.counts.support_folded_decided,
        monomials_enqueued: preprocessed.counts.monomials_enqueued,
        pair_multiples_removed: preprocessed.counts.pair_multiples_removed,
        max_pending_monomials: preprocessed.counts.max_pending_monomials,
        structured,
        // The unstructured path does not distinguish a pivot it found for free from one it worked
        // for, so this is zero there. Zero is the honest answer to "how many pivots did this
        // elimination know in advance", not a missing measurement.
        free_pivots: block.free_pivots,
        back_substituted_rows: block.back_substituted_rows,
        input_leading_monomials: preprocessed.leading_monomials.len(),
        batch_degree,
        min_candidate_degree,
        max_candidate_degree,
        candidates_below_batch_degree,
        max_column_degree,
    };

    Ok(BatchOutcome {
        candidates,
        ordered_candidates,
        statistics,
        sparse_candidates,
    })
}

/// #2522: `rows` (leading column, row index) as keys, each column's key formed the first time a
/// row reads it; `None` if one does not fit.
fn sparse_rows<const N: usize, F: FiniteField>(
    matrix: &MacaulayMatrix<N, F>,
    rows: &[(usize, usize)],
) -> Option<Vec<Vec<SparseTerm<F>>>> {
    let columns = matrix.columns();
    let mut keys: Vec<Option<SparseKey>> = vec![None; columns.len()];
    rows.iter()
        .map(|&(_, index)| {
            (matrix.matrix().row(index).entries().iter())
                .map(|&(column, coefficient)| {
                    let key = match keys[column] {
                        Some(key) => key,
                        None => *keys[column].insert(SparseKey::of(&columns[column])?),
                    };
                    Some((key, coefficient))
                })
                .collect()
        })
        .collect()
}

/// [`terms_degree`] of keys.
pub(crate) fn sparse_terms_degree<F>(terms: &[SparseTerm<F>], order: MonomialOrder) -> u64 {
    match order {
        MonomialOrder::GradedLexicographic | MonomialOrder::GradedReverseLexicographic => {
            terms.first().map_or(0, |(key, _)| key.degree())
        }
        _ => terms
            .iter()
            .map(|(key, _)| key.degree())
            .max()
            .unwrap_or(0),
    }
}

/// The total degree of descending `terms`, as [`MultivariatePolynomial::degree`] would read it:
/// the leading term's under a degree order, the largest otherwise.
pub(crate) fn terms_degree<const N: usize, F>(
    terms: &[(Monomial<N>, F)],
    order: MonomialOrder,
) -> u64 {
    match order {
        MonomialOrder::GradedLexicographic | MonomialOrder::GradedReverseLexicographic => {
            terms.first().map_or(0, |(monomial, _)| monomial.degree())
        }
        _ => terms
            .iter()
            .map(|(monomial, _)| monomial.degree())
            .max()
            .unwrap_or(0),
    }
}

#[cfg(test)]
mod tests {
    use super::reduce_batch;
    use crate::{
        grobner::{
            f4::{
                options::{F4Error, F4Limits, F4Options, F4Pairs, F4Reduction},
                symbolic::MonicBasis,
            },
            pairs::CriticalPair,
            s_polynomial,
        },
        poly::MonomialOrder,
        FiniteField, MultivariatePolynomial, One,
    };

    /// #2244: conventional F4 with the batch's candidates as polynomials, which these tests read;
    /// `ordered_row_insert`, on at the preset, leaves `BatchOutcome::candidates` empty on the
    /// generic path.
    fn conventional() -> F4Options {
        let mut options = F4Options::conventional();
        options.reduction.ordered_row_insert = false;
        options
    }

    use crate::fields::{Zp13, Zp2147483647, Zp7};

    type F = Zp13;
    const VARS: [&str; 3] = ["x", "y", "z"];
    const ALL_ORDERS: [MonomialOrder; 3] = [
        MonomialOrder::Lexicographic,
        MonomialOrder::GradedLexicographic,
        MonomialOrder::GradedReverseLexicographic,
    ];

    fn parse(s: &str) -> MultivariatePolynomial<3, F> {
        MultivariatePolynomial::parse(s, VARS).unwrap()
    }

    fn system(strings: &[&str]) -> Vec<MultivariatePolynomial<3, F>> {
        strings.iter().map(|s| parse(s)).collect()
    }

    /// The systems the row-form tests sweep, chosen to include ones whose batches carry reducible
    /// tails — a three-variable toy often has an echelon form that is already reduced, and a test
    /// built only on those would pass without exercising anything.
    const ROW_FORM_SYSTEMS: [&[&str]; 5] = [
        &["x^2 + y", "x^2 + z"],
        &["x^2 + y", "x^2 + z", "x^2 + y + z"],
        &["x^2*y + z", "y^2*z + x", "x*z^2 + y", "x*y*z - 1"],
        &["x^3 - y", "x^2 - z", "x - y*z", "y^2 - 1"],
        &["x*y + z^2", "x*z + y^2", "y*z + x^2", "x + y + z"],
    ];

    /// Every pair of a system, as one batch.
    fn all_pairs<const N: usize, G: FiniteField>(
        polynomials: &[MultivariatePolynomial<N, G>],
        order: MonomialOrder,
    ) -> Vec<CriticalPair<N>> {
        let mut pairs = Vec::new();
        for left in 0..polynomials.len() {
            for right in (left + 1)..polynomials.len() {
                pairs.push(CriticalPair::new(polynomials, left, right, order));
            }
        }
        pairs
    }

    fn candidate_contract<G: FiniteField>() {
        use crate::{
            grobner::f4::{
                structured::{eliminate_to, BlockPlan, RowForm},
                symbolic::ReducerCache,
                BatchOrder, ReductionStrategy,
            },
            linalg::Backend,
        };
        for order in ALL_ORDERS {
            for backend in [Backend::Sparse, Backend::Dense, Backend::Adaptive] {
                for reduction in [
                    ReductionStrategy::Structured,
                    ReductionStrategy::Unstructured,
                ] {
                    for (strings, batch_order) in ROW_FORM_SYSTEMS
                        .iter()
                        .flat_map(|s| BatchOrder::ALL.map(move |b| (s, b)))
                    {
                        let polynomials: Vec<_> = strings
                            .iter()
                            .map(|s| MultivariatePolynomial::<3, G>::parse(s, VARS).unwrap())
                            .collect();
                        let basis = MonicBasis::new(&polynomials, order);
                        let pairs = all_pairs(&polynomials, order);
                        let options = F4Options {
                            reduction: F4Reduction {
                                batch_order,
                                elimination: backend,
                                strategy: reduction,
                                ..conventional().reduction
                            },
                            ..conventional()
                        };
                        let actual = reduce_batch(&basis, &pairs, order, &options).unwrap();
                        let mut built = super::build_batch_matrix(
                            &basis,
                            &pairs,
                            order,
                            &options,
                            &mut ReducerCache::disabled(),
                        )
                        .unwrap();
                        let plan = if reduction == ReductionStrategy::Structured {
                            BlockPlan::ReducersFirstBlock
                        } else {
                            BlockPlan::Baseline
                        };
                        eliminate_to(
                            plan,
                            RowForm::Reduced,
                            backend,
                            &mut built.matrix,
                            usize::MAX,
                        )
                        .unwrap();
                        let mut expected: Vec<_> = (0..built.matrix.num_rows())
                            .filter_map(|index| {
                                let column = built.matrix.matrix().row(index).leading_column()?;
                                (!built
                                    .preprocessed
                                    .leading_monomials
                                    .contains(&built.matrix.columns()[column]))
                                .then(|| built.matrix.row_polynomial(index))
                            })
                            .collect();
                        expected.sort_by(|a, b| {
                            order.cmp(&b.leading_monomial(order), &a.leading_monomial(order))
                        });
                        assert_eq!(actual.candidates, expected, "{batch_order:?} {backend:?}");
                        assert_eq!(actual.statistics.candidate_reduction.batches, 1);
                        assert_eq!(
                            actual.statistics.candidate_reduction.targets,
                            expected.len()
                        );
                        assert_eq!(actual.statistics.candidate_reduction.fallback_batches, 0);
                    }
                }
            }
        }
    }

    // Production candidates, in either batch order, equal public full RREF across all orders, backends, prime and extension fields.
    #[test]
    fn candidate_output_contract_matches_full_rref() {
        use crate::fields::{Bn254Fr, Gf256, Zp18446744069414584321, Zp2};
        candidate_contract::<Zp13>();
        candidate_contract::<Zp2>();
        candidate_contract::<Gf256>();
        candidate_contract::<Zp18446744069414584321>();
        candidate_contract::<Bn254Fr>();
    }

    /// The textbook case: f = x^2 + y and g = x^2 + z, whose S-polynomial is y - z.
    ///
    /// The batch's one new relation is that S-polynomial, made monic. Under every order the
    /// leading monomial is y or z depending on how the order ranks them, so the candidate is
    /// y - z or z - y; both are the same relation up to a unit, and both are monic.
    #[test]
    fn test_hand_verifiable_batch() {
        for order in ALL_ORDERS {
            let polynomials = system(&["x^2 + y", "x^2 + z"]);
            let basis = MonicBasis::new(&polynomials, order);
            let pairs = all_pairs(&polynomials, order);

            let outcome =
                reduce_batch(&basis, &pairs, order, &conventional()).expect("within limits");

            assert_eq!(outcome.candidates.len(), 1, "{}", order.name());
            let candidate = &outcome.candidates[0];
            assert_eq!(candidate.leading_coefficient(order), F::ONE);
            // y - z up to sign, which is the S-polynomial of the pair up to a unit.
            let s = s_polynomial(&polynomials[0], &polynomials[1], order);
            let scaled = s.scale(&s.leading_coefficient(order).inverse());
            assert_eq!(*candidate, scaled, "{}", order.name());

            // Two rows, three columns, rank two, one zero row.
            assert_eq!(outcome.statistics.rows, 2, "{}", order.name());
            assert_eq!(outcome.statistics.columns, 3, "{}", order.name());
            assert_eq!(outcome.statistics.elimination.rank, 2, "{}", order.name());
        }
    }

    /// A batch whose rows are all dependent produces nothing, without failing.
    #[test]
    fn test_batch_that_reduces_entirely_to_zero() {
        for order in ALL_ORDERS {
            // x^2 - 1 and y^3 - 1 have relatively prime leading monomials, so their S-polynomial
            // reduces to zero modulo the two of them -- and the matrix must therefore find no new
            // pivot. The product criterion would skip this pair; reducing it anyway is the point.
            let polynomials = system(&["x^2 - 1", "y^3 - 1"]);
            let basis = MonicBasis::new(&polynomials, order);
            let pairs = all_pairs(&polynomials, order);

            let outcome =
                reduce_batch(&basis, &pairs, order, &conventional()).expect("within limits");
            assert!(
                outcome.candidates.is_empty(),
                "{}: expected no new relation, got {:?}",
                order.name(),
                outcome.candidates
            );
            // Something did cancel: the rank is below the row count.
            assert!(
                outcome.statistics.elimination.zero_rows > 0,
                "{}: nothing reduced to zero, so nothing was learned either",
                order.name()
            );
        }
    }

    /// A candidate's leading monomial is never divisible by a basis element's.
    ///
    /// This is the consequence of the closure invariant, and the property that makes candidate
    /// extraction sound: a pivot whose leading monomial were top-reducible would be a relation the
    /// basis already implied, dressed up as a new element.
    #[test]
    fn test_candidates_are_not_top_reducible() {
        let systems: Vec<Vec<&str>> = vec![
            vec!["x^2 + y", "x^2 + z"],
            vec!["x^2 - y", "x*y - 1"],
            vec!["x + y + z", "x*y + x*z + y*z", "x*y*z - 1"],
            vec!["x^2*y + x", "x*y^2 + y"],
            vec!["x^3 - 2*x*y", "x^2*y - 2*y^2 + x"],
            vec!["x*z - y^2", "x^3 - z^2"],
            vec!["x^3 - y", "x^2 - z", "x - y*z", "y^2 - 1"],
            vec!["x^2 + y^2 + z^2", "x*y + y*z"],
            vec!["x^2 + y + 1", "y^2 + z + 2", "z^2 + x + 3"],
        ];

        for order in ALL_ORDERS {
            for strings in &systems {
                let polynomials = system(strings);
                let basis = MonicBasis::new(&polynomials, order);
                let pairs = all_pairs(&polynomials, order);
                let outcome =
                    reduce_batch(&basis, &pairs, order, &conventional()).expect("within limits");

                for candidate in &outcome.candidates {
                    let monomial = candidate.leading_monomial(order);
                    assert!(
                        !basis.is_top_reducible(&monomial),
                        "{:?} under {}: candidate {} leads with a reducible monomial",
                        strings,
                        order.name(),
                        candidate
                    );
                }
            }
        }
    }

    /// Every candidate lies in the ideal generated by the batch's input.
    ///
    /// A candidate is a combination of the matrix rows, and every row is a monomial multiple of a
    /// basis element, so it belongs to the ideal by construction. Checked here against the
    /// independent `normal_form`: reducing a candidate modulo a Gröbner basis of the input must
    /// give zero. The input is not yet a Gröbner basis, so `buchberger` supplies one.
    #[test]
    fn test_candidates_lie_in_the_ideal() {
        use crate::grobner::buchberger;

        let systems: Vec<Vec<&str>> = vec![
            vec!["x^2 + y", "x^2 + z"],
            vec!["x^2 - y", "x*y - 1"],
            vec!["x + y + z", "x*y + x*z + y*z", "x*y*z - 1"],
            vec!["x^2*y + x", "x*y^2 + y"],
            vec!["x*z - y^2", "x^3 - z^2"],
            vec!["x^3 - y", "x^2 - z", "x - y*z", "y^2 - 1"],
        ];

        for order in ALL_ORDERS {
            for strings in &systems {
                let polynomials = system(strings);
                let reference = buchberger(&polynomials, order);
                let basis = MonicBasis::new(&polynomials, order);
                let pairs = all_pairs(&polynomials, order);
                let outcome =
                    reduce_batch(&basis, &pairs, order, &conventional()).expect("within limits");

                for candidate in &outcome.candidates {
                    assert!(
                        candidate.normal_form(&reference, order).is_zero(),
                        "{:?} under {}: candidate {} is not in the ideal",
                        strings,
                        order.name(),
                        candidate
                    );
                }
            }
        }
    }

    /// The batch resolves its own pairs: each selected S-polynomial reduces to zero modulo the
    /// basis augmented with the batch's output.
    ///
    /// This is the correctness requirement for a batch. It does not ask the candidates to match
    /// what one-pair-at-a-time reduction would produce — a batch may use relations found from its
    /// other pairs — only that the pairs it took responsibility for are now resolved.
    #[test]
    fn test_batch_resolves_its_pairs() {
        let systems: Vec<Vec<&str>> = vec![
            vec!["x^2 + y", "x^2 + z"],
            vec!["x^2 - y", "x*y - 1"],
            vec!["x + y + z", "x*y + x*z + y*z", "x*y*z - 1"],
            vec!["x^2*y + x", "x*y^2 + y"],
            vec!["x^3 - 2*x*y", "x^2*y - 2*y^2 + x"],
            vec!["x*z - y^2", "x^3 - z^2"],
            vec!["x^3 - y", "x^2 - z", "x - y*z", "y^2 - 1"],
            vec!["x^2 + y^2 + z^2", "x*y + y*z"],
            // Three generators sharing a leading monomial, so several pairs share an lcm.
            vec!["x^2 + y", "x^2 + z", "x^2 + y + z"],
        ];

        for order in ALL_ORDERS {
            for strings in &systems {
                let polynomials = system(strings);
                let basis = MonicBasis::new(&polynomials, order);
                let pairs = all_pairs(&polynomials, order);
                let outcome =
                    reduce_batch(&basis, &pairs, order, &conventional()).expect("within limits");

                let mut augmented = polynomials.clone();
                augmented.extend(outcome.candidates.iter().cloned());

                for pair in &pairs {
                    let s = s_polynomial(&polynomials[pair.left], &polynomials[pair.right], order);
                    assert!(
                        s.normal_form(&augmented, order).is_zero(),
                        "{:?} under {}: S({}, {}) is not resolved by the batch",
                        strings,
                        order.name(),
                        polynomials[pair.left],
                        polynomials[pair.right]
                    );
                }
            }
        }
    }

    /// A batch of several pairs resolves all of them, including linearly dependent rows.
    ///
    /// Three generators with the same leading monomial give three pairs whose six matrix rows span
    /// only a two-dimensional space of new relations, so the elimination has dependencies to find.
    /// Seeding every pair half keeps the six rows; seeding each distinct multiple once (#831)
    /// reaches the same candidates from three.
    #[test]
    fn test_batch_with_dependent_rows() {
        use crate::grobner::f4::PairMultiples;

        for order in ALL_ORDERS {
            let polynomials = system(&["x^2 + y", "x^2 + z", "x^2 + y + z"]);
            let basis = MonicBasis::new(&polynomials, order);
            let pairs = all_pairs(&polynomials, order);
            let run = |pair_multiples| {
                let options = F4Options {
                    pairs: F4Pairs {
                        pair_multiples,
                        ..F4Pairs::default()
                    },
                    ..conventional()
                };
                reduce_batch(&basis, &pairs, order, &options).expect("within limits")
            };
            let outcome = run(PairMultiples::Every);
            let distinct = run(PairMultiples::Distinct);
            assert_eq!(distinct.statistics.rows, 3, "{}", order.name());
            assert_eq!(distinct.candidates, outcome.candidates, "{}", order.name());

            assert_eq!(outcome.statistics.pairs, 3, "{}", order.name());
            assert_eq!(outcome.statistics.rows, 6, "{}", order.name());
            assert!(
                outcome.statistics.elimination.zero_rows > 0,
                "{}: six rows over three columns must be dependent",
                order.name()
            );
            // Candidates have distinct leading monomials, which echelon form guarantees.
            let mut leads: Vec<_> = outcome
                .candidates
                .iter()
                .map(|p| p.leading_monomial(order))
                .collect();
            let before = leads.len();
            leads.sort();
            leads.dedup();
            assert_eq!(leads.len(), before, "{}", order.name());
        }
    }

    /// Cancellation that depends on the characteristic is found over the field in question.
    ///
    /// The batch reduces `x^2 + 8y` against `x^2 + y`. Over GF(7) the coefficient 8 is 1, so the
    /// two rows are identical, the elimination finds a dependency, and there is no new relation.
    /// Over GF(2^31 - 1) they differ and the S-polynomial `7y` is a new relation. The same batch,
    /// the same code, two different answers — which is what a single-field test would not catch.
    #[test]
    fn test_characteristic_dependent_cancellation() {
        use crate::Monomial;
        let order = MonomialOrder::Lexicographic;

        fn outcome_over<G: FiniteField>(order: MonomialOrder) -> (usize, usize) {
            let x_squared = Monomial::<3>::new(&[2, 0, 0]);
            let y = Monomial::<3>::new(&[0, 1, 0]);
            let polynomials: Vec<MultivariatePolynomial<3, G>> = vec![
                MultivariatePolynomial::new(&[(x_squared, G::ONE), (y, G::new(8))]),
                MultivariatePolynomial::new(&[(x_squared, G::ONE), (y, G::ONE)]),
            ];
            let basis = MonicBasis::new(&polynomials, order);
            let pairs = vec![CriticalPair::new(&polynomials, 0, 1, order)];
            let outcome =
                reduce_batch(&basis, &pairs, order, &conventional()).expect("within limits");
            (
                outcome.candidates.len(),
                outcome.statistics.elimination.zero_rows,
            )
        }

        assert_eq!(
            outcome_over::<Zp7>(order),
            (0, 1),
            "over GF(7) the rows are identical"
        );
        assert_eq!(
            outcome_over::<Zp2147483647>(order),
            (1, 0),
            "over GF(2^31 - 1) they are independent"
        );
    }

    /// An empty batch produces nothing and costs nothing.
    #[test]
    fn test_empty_batch() {
        let order = MonomialOrder::Lexicographic;
        let basis = MonicBasis::new(&system(&["x^2 + y"]), order);
        let outcome = reduce_batch(&basis, &[], order, &conventional()).expect("within limits");
        assert!(outcome.candidates.is_empty());
        assert_eq!(outcome.statistics.rows, 0);
        assert_eq!(outcome.statistics.columns, 0);
    }

    /// Reduction is deterministic: the same batch gives the same candidates in the same order.
    #[test]
    fn test_reduction_is_deterministic() {
        for order in ALL_ORDERS {
            let polynomials = system(&["x^2*y + z", "y^2*z + x", "x*z^2 + y", "x*y*z - 1"]);
            let basis = MonicBasis::new(&polynomials, order);
            let pairs = all_pairs(&polynomials, order);

            let first = reduce_batch(&basis, &pairs, order, &conventional()).unwrap();
            for _ in 0..8 {
                assert_eq!(
                    reduce_batch(&basis, &pairs, order, &conventional()).unwrap(),
                    first,
                    "{}",
                    order.name()
                );
            }
        }
    }

    /// Candidates come out sorted descending by leading monomial.
    #[test]
    fn test_candidates_are_sorted() {
        for order in ALL_ORDERS {
            let polynomials = system(&["x^3 - y", "x^2 - z", "x - y*z", "y^2 - 1"]);
            let basis = MonicBasis::new(&polynomials, order);
            let pairs = all_pairs(&polynomials, order);
            let outcome = reduce_batch(&basis, &pairs, order, &conventional()).unwrap();

            for window in outcome.candidates.windows(2) {
                assert_eq!(
                    order.cmp(
                        &window[0].leading_monomial(order),
                        &window[1].leading_monomial(order)
                    ),
                    std::cmp::Ordering::Greater,
                    "{}: candidates are not sorted",
                    order.name()
                );
            }
        }
    }

    /// Each resource limit is reported as its own error, and the basis is untouched.
    #[test]
    fn test_resource_limits_are_reported() {
        let order = MonomialOrder::Lexicographic;
        let polynomials = system(&["x^3 - y", "x^2 - z", "x - y*z", "y^2 - 1"]);
        let basis = MonicBasis::new(&polynomials, order);
        let pairs = all_pairs(&polynomials, order);

        // A row limit of one cannot hold even a single pair's two halves.
        assert!(matches!(
            reduce_batch(
                &basis,
                &pairs,
                order,
                &F4Options {
                    limits: F4Limits {
                        max_matrix_rows: 1,
                        ..F4Limits::default()
                    },
                    ..conventional()
                }
            ),
            Err(F4Error::TooManyRows { limit: 1, .. })
        ));

        assert!(matches!(
            reduce_batch(
                &basis,
                &pairs,
                order,
                &F4Options {
                    limits: F4Limits {
                        max_matrix_columns: 1,
                        ..F4Limits::default()
                    },
                    ..conventional()
                }
            ),
            Err(F4Error::TooManyColumns { limit: 1, .. })
        ));

        assert!(matches!(
            reduce_batch(
                &basis,
                &pairs,
                order,
                &F4Options {
                    limits: F4Limits {
                        max_live_nonzeros: 1,
                        ..F4Limits::default()
                    },
                    ..conventional()
                }
            ),
            Err(F4Error::TooManyNonzeros { limit: 1, .. })
        ));

        // Generous limits succeed on the same input, so the failures are the limits and not the
        // batch.
        assert!(reduce_batch(&basis, &pairs, order, &conventional()).is_ok());
    }

    /// `reduce_batch_rows` cannot change which rows become candidates.
    ///
    /// Extraction keeps the rows whose leading column is not already a leading monomial of an
    /// input row, and back-substitution never changes a row's leading column — so the selection is
    /// the same either way. #477 called that an argument rather than a test; this is the test. What
    /// the flag *is* allowed to change is each candidate's tail, and the final assertion pins that
    /// the sweep actually reaches a case where it does, so the agreement above is not vacuous.
    #[test]
    fn test_the_row_form_does_not_change_candidate_selection() {
        let echelon = F4Options {
            reduction: F4Reduction {
                reduce_batch_rows: false,
                ..conventional().reduction
            },
            ..conventional()
        };
        let reduced = F4Options {
            reduction: F4Reduction {
                reduce_batch_rows: true,
                ..conventional().reduction
            },
            ..conventional()
        };

        let mut tails_differed = 0;
        for strings in ROW_FORM_SYSTEMS {
            for order in ALL_ORDERS {
                let polynomials = system(strings);
                let basis = MonicBasis::new(&polynomials, order);
                let pairs = all_pairs(&polynomials, order);

                let left = reduce_batch(&basis, &pairs, order, &echelon).expect("within limits");
                let right = reduce_batch(&basis, &pairs, order, &reduced).expect("within limits");

                let what = format!("{:?} under {}", strings, order.name());
                assert_eq!(
                    left.candidates.len(),
                    right.candidates.len(),
                    "candidate count: {}",
                    what
                );
                let leads = |outcome: &super::BatchOutcome<3, F>| -> Vec<_> {
                    outcome
                        .candidates
                        .iter()
                        .map(|c| c.leading_monomial(order))
                        .collect()
                };
                assert_eq!(leads(&left), leads(&right), "leading monomials: {}", what);

                // The statistic says which route ran, so a flag that silently did nothing would
                // make this test pass while measuring the same thing twice.
                assert_eq!(left.statistics.back_substituted_rows, None, "{}", what);
                assert!(
                    right.statistics.back_substituted_rows.is_some(),
                    "the reduced route did not report a back-substitution: {}",
                    what
                );

                if left.candidates != right.candidates {
                    tails_differed += 1;
                }
            }
        }
        assert!(
            tails_differed > 0,
            "no system in the sweep produced a candidate whose tail the reduced form changed, so \
             the agreement above is vacuous and the fixtures need to be harder"
        );
    }

    /// The reduced route's candidates are in normal form with respect to the batch's own pivots:
    /// no candidate's tail holds a monomial another candidate leads with.
    ///
    /// This is the property #477 wants and the one the echelon route does not have. Asserted
    /// against the echelon route on the same input, so a system where both happen to be reduced
    /// cannot make it look established.
    #[test]
    fn test_the_reduced_route_leaves_no_candidate_reducible_by_another() {
        let reduced = F4Options {
            reduction: F4Reduction {
                reduce_batch_rows: true,
                ..conventional().reduction
            },
            ..conventional()
        };

        for strings in ROW_FORM_SYSTEMS {
            for order in ALL_ORDERS {
                let polynomials = system(strings);
                let basis = MonicBasis::new(&polynomials, order);
                let pairs = all_pairs(&polynomials, order);
                let outcome = reduce_batch(&basis, &pairs, order, &reduced).expect("within limits");

                let leads: Vec<_> = outcome
                    .candidates
                    .iter()
                    .map(|c| c.leading_monomial(order))
                    .collect();
                for (index, candidate) in outcome.candidates.iter().enumerate() {
                    for monomial in candidate.terms().keys() {
                        if *monomial == leads[index] {
                            continue;
                        }
                        for (other, lead) in leads.iter().enumerate() {
                            if other == index {
                                continue;
                            }
                            assert_ne!(
                                monomial, lead,
                                "candidate {} carries candidate {}'s leading monomial: {:?} under {}",
                                index,
                                other,
                                strings,
                                order.name()
                            );
                        }
                    }
                }
            }
        }
    }
}
