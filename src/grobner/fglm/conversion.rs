//! FGLM: a zero-dimensional Gröbner basis under one order, converted to the lex basis.
//!
//! Monomials are visited in increasing lex order. Each one's residue class is either independent
//! of the target standard monomials accepted so far — and so becomes one of them — or dependent,
//! and the dependence is a polynomial in the ideal whose lex leading monomial is that monomial.
//! The dependent ones are the lex Gröbner basis.
//!
//! **The output needs no interreduction.** Each relation is monic, its leading monomial is the
//! candidate that produced it, and on completion the accepted monomials are exactly the lex
//! standard monomials of the ideal while the emitted leading monomials generate the lex initial
//! ideal. A standard monomial is by definition divisible by no element of the initial ideal, so no
//! non-leading term of any relation is divisible by any relation's leading monomial — which is
//! precisely what being reduced means. See `docs/MILESTONE-FGLM-SOLVING.md` §5.5.
//!
//! # References
//! * Faugère, Gianni, Lazard, Mora (1993), *Efficient Computation of Zero-dimensional Gröbner
//!   Bases by Change of Ordering*, J. Symbolic Computation 16(4), 329–344.

use std::{
    cmp::{Ordering, Reverse},
    collections::BinaryHeap,
};

use crate::{
    grobner::{
        f4::StageClock,
        fglm::{
            checkpoint::Session,
            dependence_team::{on_team, TeamStage},
            incremental_span::IncrementalSpan,
            multiplication::MultiplicationOperator,
            statistics::{FglmMemory, FglmStatistics},
            ConversionStrategy, FglmControl, FglmError, FglmOptions, FglmStage, QuotientAlgebra,
            QuotientStatistics, SAFE_POINT_STRIDE,
        },
        s_polynomial,
    },
    FiniteField, Monomial, MonomialOrder, MonomialSet, MultivariatePolynomial,
};

/// The target order. Not a parameter: the back-substitution that consumes the result is specific
/// to lex, so a `target_order` argument would be a promise this module does not keep.
const TARGET: MonomialOrder = MonomialOrder::Lexicographic;

/// A monomial ordered by the target order, so a `BinaryHeap` can be driven by it.
///
/// `Monomial` has no intrinsic order, and `MonomialOrder::cmp` is a method rather than an `Ord`
/// impl. Wrapped in `Reverse`, this turns the max-heap into the min-heap FGLM needs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ByTargetOrder<const N: usize>(Monomial<N>);

impl<const N: usize> Ord for ByTargetOrder<N> {
    fn cmp(&self, other: &Self) -> Ordering {
        TARGET.cmp(&self.0, &other.0)
    }
}

impl<const N: usize> PartialOrd for ByTargetOrder<N> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// How a candidate monomial's quotient vector is obtained.
///
/// Never by reducing a polynomial: `1` has a known vector, and every other candidate entered the
/// frontier as `x_i * t` for an accepted `t`, so one operator application gives its vector. This
/// is why the frontier carries more than a monomial.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Origin {
    /// The monomial 1.
    Identity,
    /// `x_variable` times the accepted monomial at `accepted`.
    Multiple { variable: usize, accepted: usize },
}

/// The reduced lex Gröbner basis of the ideal `source_basis` generates.
///
/// # Precondition
/// `source_basis` must be a Gröbner basis under `source_order`, and this is **not** verified.
///
/// **A violation gives a wrong basis, not an error.** The conversion works entirely inside the
/// quotient the source's leading monomials describe; if that is not `R/I` the walk still accepts
/// exactly as many monomials as that space has dimensions and still emits a consistent-looking
/// basis of the wrong ideal. Measured on eight non-Gröbner inputs, every one returned `Ok` with an
/// answer that disagreed with direct lex F4.
///
/// Use [`fglm_to_lex_checked`] for input of unknown provenance. Both engines in this crate satisfy
/// the precondition by construction, which is the case this entry point exists for — and
/// verification is not cheap enough to make the default: see [`fglm_to_lex_checked`].
///
/// # Errors
/// [`FglmError::PositiveDimensional`] if `R/I` is infinite-dimensional, a resource variant if a
/// limit in [`FglmOptions::default`] is crossed, or [`FglmError::NotAGrobnerBasis`] if the
/// precondition is violated in a way the conversion detects.
pub fn fglm_to_lex<const N: usize, F: FiniteField>(
    source_basis: &[MultivariatePolynomial<N, F>],
    source_order: MonomialOrder,
) -> Result<Vec<MultivariatePolynomial<N, F>>, FglmError> {
    fglm_to_lex_with_options(source_basis, source_order, &FglmOptions::default())
        .map(|(basis, _)| basis)
}

/// As [`fglm_to_lex`], under the given limits, additionally reporting the work performed.
pub fn fglm_to_lex_with_options<const N: usize, F: FiniteField>(
    source_basis: &[MultivariatePolynomial<N, F>],
    source_order: MonomialOrder,
    options: &FglmOptions,
) -> Result<(Vec<MultivariatePolynomial<N, F>>, FglmStatistics), FglmError> {
    let (result, statistics) = fglm_to_lex_with_control(
        source_basis,
        source_order,
        options,
        &FglmControl::unlimited(),
    );
    result.map(|basis| (basis, statistics))
}

/// As [`fglm_to_lex_with_options`], under a cooperative deadline and cancellation, returning the
/// statistics whether or not the conversion completed.
///
/// One `control` governs the whole conversion — enumeration, operator construction, every
/// Wiedemann attempt and the classical fallback — so a declined or failed Wiedemann attempt leaves
/// the fallback only what remains of the same deadline. The control is polled at the safe points
/// [`FglmStage`] lists; nothing between two of them is interrupted, so the overrun past a deadline
/// is bounded by the running stage's indivisible unit, not by zero.
///
/// A completed conversion returns the complete reduced lex basis, exactly as
/// [`fglm_to_lex_with_options`] would, with identical statistics. A stopped one returns
/// [`FglmError::DeadlineExceeded`] or [`FglmError::Cancelled`] naming the stage, never a partial
/// basis; [`FglmStatistics::stopped_at`] records the same stage, and the rest of the statistics
/// describe the stages that ran. Any other error is returned as it would be without a control, and
/// its statistics are likewise those of the stages that ran.
///
/// With [`FglmOptions::memory_ceiling`] set, the same safe points read the process's resident
/// size, and a read over the limit returns [`FglmError::MemoryCeilingExceeded`] naming the stage
/// (#1744). That check is armed on `control` by each conversion from its own options.
///
/// # Example
/// ```
/// use std::time::Duration;
/// use zeebra::{
///     fields::Zp2147483647 as F,
///     grobner::{f4, fglm_to_lex_with_control, FglmControl, FglmOptions},
///     MonomialOrder, MultivariatePolynomial,
/// };
///
/// let order = MonomialOrder::GradedReverseLexicographic;
/// let system: Vec<MultivariatePolynomial<2, F>> = ["x^2 - y", "y^3 - 1"]
///     .iter()
///     .map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap())
///     .collect();
/// let source = f4(&system, order).unwrap();
///
/// let control = FglmControl::unlimited().with_time_limit(Duration::from_secs(60));
/// let (result, statistics) =
///     fglm_to_lex_with_control(&source, order, &FglmOptions::default(), &control);
/// assert_eq!(result.unwrap().len(), statistics.target_basis_elements);
/// assert_eq!(statistics.stopped_at, None);
/// ```
pub fn fglm_to_lex_with_control<const N: usize, F: FiniteField>(
    source_basis: &[MultivariatePolynomial<N, F>],
    source_order: MonomialOrder,
    options: &FglmOptions,
    control: &FglmControl<'_>,
) -> (
    Result<Vec<MultivariatePolynomial<N, F>>, FglmError>,
    FglmStatistics,
) {
    convert_reported(source_basis, source_order, options, control, None)
}

/// [`fglm_to_lex_with_control`], capturing and resuming the Krylov sequence when `session` is set.
pub(super) fn convert_reported<const N: usize, F: FiniteField>(
    source_basis: &[MultivariatePolynomial<N, F>],
    source_order: MonomialOrder,
    options: &FglmOptions,
    control: &FglmControl<'_>,
    session: Option<&mut Session<'_, N, F>>,
) -> (
    Result<Vec<MultivariatePolynomial<N, F>>, FglmError>,
    FglmStatistics,
) {
    let mut statistics = FglmStatistics {
        source_basis_elements: source_basis.len(),
        ..FglmStatistics::default()
    };
    control.watch_resident(options.memory_ceiling);
    let result = convert(
        source_basis,
        source_order,
        options,
        control,
        &mut statistics,
        session,
    );
    if let Err(
        FglmError::DeadlineExceeded { stage }
        | FglmError::Cancelled { stage }
        | FglmError::MemoryCeilingExceeded { stage, .. },
    ) = result
    {
        statistics.stopped_at = Some(stage);
    }
    (result, statistics)
}

/// The conversion, leaving in `statistics` what each stage that ran did.
pub(super) fn convert<const N: usize, F: FiniteField>(
    source_basis: &[MultivariatePolynomial<N, F>],
    source_order: MonomialOrder,
    options: &FglmOptions,
    control: &FglmControl<'_>,
    statistics: &mut FglmStatistics,
    session: Option<&mut Session<'_, N, F>>,
) -> Result<Vec<MultivariatePolynomial<N, F>>, FglmError> {
    // The unit ideal needs no special case, which is worth saying because it looks as though it
    // should. Its quotient is the zero space, so `one()` is the empty vector, the empty vector is
    // dependent on the empty span with no coefficients, and the relation that produces is `1` —
    // the correct lex basis. The walk then stops, because a dependent candidate enqueues no
    // children. A branch was written for this and removed when it proved to be dead.
    //
    // `max_quotient_dimension` caps the classical walk only. A strategy that may attempt Wiedemann
    // enumerates up to what its linear workspace budget admits, and a quotient above the cap is
    // refused unless Wiedemann converts it (#1111).
    let cap_exceeded = FglmError::QuotientDimensionExceeded {
        limit: options.max_quotient_dimension,
    };
    let enumeration = FglmOptions {
        max_quotient_dimension: super::wiedemann::dimension_ceiling::<N, F>(options),
        ..*options
    };
    // A strategy that may convert by Wiedemann builds the one operator that route reads, and the
    // rest only if it falls back (#1233).
    let mut quotient_statistics = QuotientStatistics::default();
    let built = if options.conversion_strategy == ConversionStrategy::Classical || N == 0 {
        QuotientAlgebra::new_controlled_borrowing(
            source_basis,
            source_order,
            &enumeration,
            control,
            &mut quotient_statistics,
            None,
        )
    } else {
        QuotientAlgebra::new_controlled_borrowing(
            source_basis,
            source_order,
            &enumeration,
            control,
            &mut quotient_statistics,
            Some(N - 1),
        )
    };
    statistics.border = quotient_statistics.border;
    statistics.timings = quotient_statistics.timings;
    statistics.batches = quotient_statistics.batches;
    let mut algebra = built.map_err(|e| match e {
        FglmError::QuotientDimensionExceeded { .. } => cap_exceeded,
        e => e,
    })?;
    let dimension = algebra.dimension();
    statistics.quotient_dimension = dimension;
    record_operators(&algebra, statistics);

    let walk = StageClock::new(options.measure_stages);
    let attempted = super::wiedemann::try_conversion(
        &algebra,
        source_basis,
        options,
        control,
        statistics,
        session,
    );
    let scalar = walk.elapsed();
    if let Some(basis) = attempted.inspect_err(|_| statistics.timings.dependence = scalar)? {
        statistics.target_basis_elements = basis.len();
        statistics.timings.dependence = scalar;
        return Ok(basis);
    }
    if dimension > options.max_quotient_dimension {
        return Err(cap_exceeded);
    }

    if !algebra.is_complete() {
        let mut completion = QuotientStatistics::default();
        let completed =
            algebra.complete_controlled_in(source_basis, &enumeration, control, &mut completion);
        merge_construction(statistics, &completion);
        record_operators(&algebra, statistics);
        completed.inspect_err(|_| statistics.timings.dependence = scalar)?;
    }
    let walk = StageClock::new(options.measure_stages);

    // Every dense cell the dependence machinery needs at full rank: the span's two triangular
    // blocks — the rows' pivot-offset coordinates and their combinations — and the accepted
    // quotient vectors the walk retains. Checked before allocating, since the size is a function
    // of the dimension alone — not discovered as it fills.
    //
    // **M17 counted two of the three blocks and `max_span_entries` meant `2 * D^2`.** It now means
    // all three, and the span's own figure is smaller than it was twice over, so the limit
    // describes a different quantity than it did. That is M18-4's point and §8.1–§8.2 of
    // docs/MILESTONE-FGLM-SCALABILITY.md record both steps; `statistics.memory` reports each block
    // separately so any figure quoted against an older meaning can be recomputed.
    let (span_cells, accepted_cells, dense_bytes) = FglmMemory::dense_blocks_for::<F>(dimension)
        .ok_or(FglmError::SpanStorageExceeded {
            entries: usize::MAX,
            limit: options.max_span_entries,
        })?;
    let dense_cells =
        span_cells
            .checked_add(accepted_cells)
            .ok_or(FglmError::SpanStorageExceeded {
                entries: usize::MAX,
                limit: options.max_span_entries,
            })?;
    statistics.memory.span_cells = span_cells;
    statistics.memory.accepted_vector_cells = accepted_cells;
    statistics.memory.dense_block_bytes = dense_bytes;
    if dense_cells > options.max_span_entries {
        return Err(FglmError::SpanStorageExceeded {
            entries: dense_cells,
            limit: options.max_span_entries,
        });
    }
    // The same blocks in the unit that is allocated. Which of the two budgets binds is decided by
    // the field width and nothing else — a cell is 8 bytes over a 64-bit prime field and 32 over
    // BN254 — so the cell budget is checked first and this one refines it.
    if dense_bytes > options.max_span_bytes {
        return Err(FglmError::SpanBytesExceeded {
            bytes: dense_bytes,
            limit: options.max_span_bytes,
        });
    }

    // Safe point: a stop observed during or after a declined Wiedemann attempt keeps the fallback
    // from starting at all, rather than after it has allocated its blocks.
    if let Err(stop) = control.poll(FglmStage::ClassicalWalk) {
        statistics.timings.dependence = scalar + walk.elapsed();
        return Err(stop);
    }

    let operators: Vec<&MultiplicationOperator<F>> =
        (0..N).map(|variable| algebra.operator(variable)).collect();
    let workers = options.dependence_workers_at::<F>(dimension);
    on_team(&operators, dimension, workers, |team| {
        let stage = match team {
            Some(team) => Stage::Team(team),
            None => Stage::Serial {
                algebra: &algebra,
                span: IncrementalSpan::new(dimension),
                accepted: Vec::new(),
                vector: Vec::new(),
            },
        };
        classical_walk(&algebra, control, statistics, scalar, &walk, stage)
    })
}

/// The classical walk's dependence stage: the serial form, or the one on a team that
/// [`FglmOptions::dependence_workers_at`] asks for.
enum Stage<'a, 't, const N: usize, F: FiniteField> {
    Serial {
        algebra: &'a QuotientAlgebra<N, F>,
        span: IncrementalSpan<F>,
        /// The quotient vectors of the accepted monomials.
        accepted: Vec<Vec<F>>,
        /// The candidate under reduction.
        vector: Vec<F>,
    },
    Team(&'a mut TeamStage<'t, F>),
}

impl<const N: usize, F: FiniteField> Stage<'_, '_, N, F> {
    /// Takes the quotient vector of `origin`'s monomial as the candidate.
    fn form(&mut self, one: impl FnOnce() -> Vec<F>, origin: Origin) {
        match (self, origin) {
            (Self::Serial { vector, .. }, Origin::Identity) => *vector = one(),
            (
                Self::Serial {
                    algebra,
                    accepted,
                    vector,
                    ..
                },
                Origin::Multiple {
                    variable,
                    accepted: index,
                },
            ) => *vector = algebra.multiply_by_variable(variable, &accepted[index]),
            (Self::Team(team), Origin::Identity) => team.load(one()),
            (Self::Team(team), Origin::Multiple { variable, accepted }) => {
                team.multiply(variable, accepted);
            }
        }
    }

    /// Whether the candidate lies in the span of the accepted vectors.
    fn reduce(&mut self) -> bool {
        match self {
            // The register-based form: the walk runs this `D + |G|` times, and the
            // value-returning `reduce` would allocate a `D`-cell residue and an `r`-cell
            // combination on every one of them for data that lives until the next call.
            Self::Serial { span, vector, .. } => span.reduce_in_place(vector),
            Self::Team(team) => team.reduce(),
        }
    }

    /// Accepts the candidate the last [`Self::reduce`] found independent.
    fn accept(&mut self) {
        match self {
            Self::Serial {
                span,
                accepted,
                vector,
                ..
            } => {
                span.insert_scratch();
                accepted.push(std::mem::take(vector));
            }
            Self::Team(team) => team.accept(),
        }
    }

    fn with_span<T>(&self, read: impl FnOnce(&IncrementalSpan<F>) -> T) -> T {
        match self {
            Self::Serial { span, .. } => read(span),
            Self::Team(team) => team.with_span(read),
        }
    }
}

/// The walk over the target order's monomials, from the first candidate to the sorted relations.
fn classical_walk<const N: usize, F: FiniteField>(
    algebra: &QuotientAlgebra<N, F>,
    control: &FglmControl<'_>,
    statistics: &mut FglmStatistics,
    scalar: std::time::Duration,
    walk: &StageClock,
    mut stage: Stage<'_, '_, N, F>,
) -> Result<Vec<MultivariatePolynomial<N, F>>, FglmError> {
    let mut accepted_monomials: Vec<Monomial<N>> = Vec::new();
    let mut relations: Vec<MultivariatePolynomial<N, F>> = Vec::new();
    let mut leading: Vec<Monomial<N>> = Vec::new();

    let mut frontier: BinaryHeap<(Reverse<ByTargetOrder<N>>, Origin)> = BinaryHeap::new();
    let mut seen: MonomialSet<N> = MonomialSet::from_iter([Monomial::one()]);
    frontier.push((Reverse(ByTargetOrder(Monomial::one())), Origin::Identity));

    while let Some((Reverse(ByTargetOrder(monomial)), origin)) = frontier.pop() {
        // Safe point every `SAFE_POINT_STRIDE` candidates. The first was polled above.
        if statistics.candidates_considered % SAFE_POINT_STRIDE == SAFE_POINT_STRIDE - 1 {
            if let Err(stop) = control.poll(FglmStage::ClassicalWalk) {
                statistics.span_row_operations = stage.with_span(IncrementalSpan::row_operations);
                statistics.timings.dependence = scalar + walk.elapsed();
                return Err(stop);
            }
        }
        statistics.candidates_considered += 1;

        // The target staircase, as far as it is known. A multiple of an emitted leading monomial
        // is in the initial ideal, so it is neither a standard monomial nor the leading monomial
        // of a new relation.
        if leading.iter().any(|lm| monomial.checked_div(lm).is_some()) {
            statistics.candidates_pruned += 1;
            continue;
        }

        // The candidate's own vector is an allocation per candidate, and a dependent one builds
        // a polynomial; the dependence test itself allocates nothing on the serial stage.
        stage.form(|| algebra.one(), origin);
        if stage.reduce() {
            statistics.candidates_dependent += 1;
            relations.push(stage.with_span(|span| {
                relation(monomial, span.scratch_combination(), &accepted_monomials)
            }));
            leading.push(monomial);
        } else {
            statistics.candidates_independent += 1;
            stage.accept();
            let accepted = accepted_monomials.len();
            accepted_monomials.push(monomial);

            for variable in 0..N {
                let child = monomial * Monomial::univariate(variable, 1);
                if seen.insert(child) {
                    frontier.push((
                        Reverse(ByTargetOrder(child)),
                        Origin::Multiple { variable, accepted },
                    ));
                }
            }
        }
    }

    // FGLM's theorem: the accepted monomials are a basis of R/I under the target order, so there
    // are exactly D of them. An assertion of that invariant and **not** a validation of the input
    // — a non-Gröbner source reaches D accepted monomials just the same, over a quotient that is
    // not R/I, which is why `fglm_to_lex_checked` exists and why this is a `debug_assert`.
    debug_assert_eq!(
        accepted_monomials.len(),
        algebra.dimension(),
        "the walk accepted a number of monomials other than the quotient dimension"
    );

    // Sorted by leading monomial descending, the convention both Gröbner engines return, so that
    // a comparison against either is an equality of values rather than of sets.
    crate::sorting::sort_by_monomial_descending(&mut relations, TARGET, |p| {
        p.leading_monomial(TARGET)
    });

    statistics.target_basis_elements = relations.len();
    statistics.span_row_operations = stage.with_span(IncrementalSpan::row_operations);
    statistics.timings.dependence = scalar + walk.elapsed();
    Ok(relations)
}

/// As [`fglm_to_lex`], after verifying that the source really is a Gröbner basis.
///
/// Every S-polynomial of the source is reduced against it and must vanish — Buchberger's
/// criterion, applied with no pair-elimination criteria at all.
///
/// **This costs more than computing the basis did**, which is why it is a separate entry point
/// rather than the default. `cargo run --release --example fglm_conversion`, grevlex over
/// GF(2^31 - 1): verification runs at 0.6x the basis computation on the smallest instances and
/// 27x on katsura-7, where it takes 841 ms against a 30 ms basis and a 36 ms conversion. Making it
/// unconditional would cost an order of magnitude more than the conversion it protects.
///
/// # Errors
/// [`FglmError::NotAGrobnerBasis`] if the criterion fails, and otherwise as [`fglm_to_lex`].
pub fn fglm_to_lex_checked<const N: usize, F: FiniteField>(
    source_basis: &[MultivariatePolynomial<N, F>],
    source_order: MonomialOrder,
) -> Result<Vec<MultivariatePolynomial<N, F>>, FglmError> {
    if !is_grobner_basis(source_basis, source_order) {
        return Err(FglmError::NotAGrobnerBasis);
    }
    fglm_to_lex(source_basis, source_order)
}

/// Whether every S-polynomial of `basis` reduces to zero modulo it: Buchberger's criterion.
///
/// The definition, with no criteria applied, because this is a check and not a computation.
pub fn is_grobner_basis<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
) -> bool {
    let nonzero: Vec<&MultivariatePolynomial<N, F>> =
        basis.iter().filter(|p| !p.is_zero()).collect();

    for (i, f) in nonzero.iter().enumerate() {
        for g in nonzero.iter().skip(i + 1) {
            let s = s_polynomial(f, g, order);
            if !s.normal_form(basis, order).is_zero() {
                return false;
            }
        }
    }
    true
}

/// The operator figures of what `algebra` has built so far.
fn record_operators<const N: usize, F: FiniteField>(
    algebra: &QuotientAlgebra<N, F>,
    statistics: &mut FglmStatistics,
) {
    statistics.operators_built = algebra.operators_built();
    statistics.operator_entries = algebra.operator_entries();
    statistics.memory.operator_entries = statistics.operator_entries;
    statistics.memory.operator_cells = algebra.operator_cells();
    statistics.memory.operator_bytes = algebra.operator_bytes();
    statistics.memory.dense_columns = algebra.dense_columns();
}

/// Add what completing a partial algebra did to the construction's figures. The border's shape
/// was recorded by the first stage and is unchanged; only the work counters grow.
fn merge_construction(statistics: &mut FglmStatistics, completion: &QuotientStatistics) {
    statistics.border.normal_form_calls += completion.border.normal_form_calls;
    statistics.border.read_off_columns += completion.border.read_off_columns;
    let (t, c) = (&mut statistics.timings, &completion.timings);
    t.normal_forms += c.normal_forms;
    t.border_symbolic += c.border_symbolic;
    t.column_assembly += c.column_assembly;
    super::batch::accumulate(&mut statistics.batches, &completion.batches);
}

/// `monomial - sum_j coefficients[j] * accepted[j]`, the relation a dependence stands for.
///
/// Monic in `monomial` by construction, and `monomial` is its lex leading monomial because every
/// accepted monomial was taken off the frontier before it.
fn relation<const N: usize, F: FiniteField>(
    monomial: Monomial<N>,
    coefficients: &[F],
    accepted: &[Monomial<N>],
) -> MultivariatePolynomial<N, F> {
    let mut terms: Vec<(Monomial<N>, F)> = Vec::with_capacity(accepted.len() + 1);
    terms.push((monomial, F::one()));
    for (accepted_monomial, coefficient) in accepted.iter().zip(coefficients) {
        if !coefficient.is_zero() {
            terms.push((*accepted_monomial, F::zero() - *coefficient));
        }
    }
    MultivariatePolynomial::new(&terms)
}

#[cfg(test)]
mod tests {
    use super::{
        fglm_to_lex, fglm_to_lex_checked, fglm_to_lex_with_options, is_grobner_basis, TARGET,
    };
    use crate::{
        fields::{Bn254Fr, PrimeFieldElement64, Zp2147483647},
        grobner::{
            benchmark_systems::{cyclic, katsura, planted},
            buchberger, buchberger_with_criteria, f4,
            fglm::{
                ConversionRoute, ConversionStrategy, FglmError, FglmOptions, FglmStageTimings,
                OperatorConstruction, OperatorStorage,
            },
            reference::buchberger_reference,
            PairCriteria,
        },
        FiniteField, MonomialOrder, MultivariatePolynomial, One,
    };
    use std::{mem::size_of, time::Duration};

    type F = Zp2147483647;

    const SOURCE_ORDERS: [MonomialOrder; 3] = [
        MonomialOrder::GradedReverseLexicographic,
        MonomialOrder::GradedLexicographic,
        MonomialOrder::Lexicographic,
    ];

    /// Zero-dimensional two-variable systems, covering radical, nonradical, and inconsistent.
    const SYSTEMS: [&[&str]; 9] = [
        &["x^2", "y^2"],
        &["x^2 - y", "y^3 - 1"],
        &["x + y", "x*y - 1"],
        &["x^3 - 1", "y - x^2"],
        &["x^2 - 2*x + 1", "y - x"],
        &["x^4 - x", "y^2 - x"],
        &["x^2 + y^2 - 1", "x - y"],
        &["x^5 - 1", "y^3 - x"],
        &["x^2 + 1", "y^2 + 1"],
    ];

    fn parse<const N: usize>(
        system: &[&str],
        variables: [&str; N],
    ) -> Vec<MultivariatePolynomial<N, F>> {
        system
            .iter()
            .map(|s| MultivariatePolynomial::parse(s, variables).unwrap())
            .collect()
    }

    /// Every polynomial of `a` reduces to zero modulo `b`, i.e. `<a>` is contained in `<b>`.
    fn is_contained_in<const N: usize>(
        a: &[MultivariatePolynomial<N, F>],
        b: &[MultivariatePolynomial<N, F>],
        order: MonomialOrder,
    ) -> bool {
        a.iter().all(|p| p.normal_form(b, order).is_zero())
    }

    /// The FGLM lex basis equals the lex basis F4 computes directly.
    ///
    /// A reduced Gröbner basis is unique for an ideal and an order, and both are returned sorted
    /// by leading monomial descending, so this is an equality of values. It is the strongest
    /// single check available and it holds from every source order.
    #[test]
    fn test_the_conversion_agrees_with_direct_lex_f4() {
        for source_order in SOURCE_ORDERS {
            for system in SYSTEMS {
                let generators = parse(system, ["x", "y"]);
                let source = f4(&generators, source_order).expect("within limits");
                let converted = fglm_to_lex(&source, source_order).expect("convertible");
                let direct = f4(&generators, TARGET).expect("within limits");
                assert_eq!(
                    converted, direct,
                    "{:?} converted from {:?} disagrees with direct lex F4",
                    system, source_order
                );
            }
        }
    }

    /// It also equals what both Buchberger implementations compute directly.
    ///
    /// `buchberger_reference` is the textbook formulation with no pair criteria, kept as an
    /// oracle, so agreement with it is independent of every optimization F4 and the optimized
    /// classical engine share.
    #[test]
    fn test_the_conversion_agrees_with_both_buchberger_implementations() {
        let source_order = MonomialOrder::GradedReverseLexicographic;
        for system in SYSTEMS {
            let generators = parse(system, ["x", "y"]);
            let source = f4(&generators, source_order).expect("within limits");
            let converted = fglm_to_lex(&source, source_order).expect("convertible");

            assert_eq!(
                converted,
                buchberger(&generators, TARGET),
                "{:?} disagrees with the optimized classical engine",
                system
            );
            assert_eq!(
                converted,
                buchberger_reference(&generators, TARGET),
                "{:?} disagrees with the reference engine",
                system
            );
        }
    }

    /// The converted basis generates the same ideal, checked in both directions.
    ///
    /// Equality of reduced bases already implies this, but it is the property that matters and it
    /// is checked differently: by reduction rather than by comparison, so a shared bug in how both
    /// engines normalize could not hide it.
    #[test]
    fn test_the_conversion_preserves_the_ideal() {
        for source_order in SOURCE_ORDERS {
            for system in SYSTEMS {
                let generators = parse(system, ["x", "y"]);
                let source = f4(&generators, source_order).expect("within limits");
                let converted = fglm_to_lex(&source, source_order).expect("convertible");

                assert!(
                    is_contained_in(&source, &converted, TARGET),
                    "{:?}: the source is not inside the converted ideal",
                    system
                );
                assert!(
                    is_contained_in(&converted, &source, source_order),
                    "{:?}: the converted basis is not inside the source ideal",
                    system
                );
                // And the original generators, not only the source basis.
                assert!(
                    is_contained_in(&generators, &converted, TARGET),
                    "{:?}: a generator is not inside the converted ideal",
                    system
                );
            }
        }
    }

    /// The converted basis satisfies Buchberger's criterion under lex.
    ///
    /// Being a Gröbner basis is a property of the output alone, so this needs no second engine to
    /// compare against.
    #[test]
    fn test_the_converted_basis_is_a_grobner_basis() {
        for source_order in SOURCE_ORDERS {
            for system in SYSTEMS {
                let source = f4(&parse(system, ["x", "y"]), source_order).expect("within limits");
                let converted = fglm_to_lex(&source, source_order).expect("convertible");
                assert!(
                    is_grobner_basis(&converted, TARGET),
                    "{:?} converted from {:?} is not a Gröbner basis",
                    system,
                    source_order
                );
            }
        }
    }

    /// The converted basis is monic and reduced, with no interreduction pass.
    ///
    /// The claim in this module's header: every relation's leading coefficient is one, and no
    /// non-leading term of any relation is divisible by any relation's leading monomial.
    #[test]
    fn test_the_converted_basis_is_reduced_without_interreduction() {
        for source_order in SOURCE_ORDERS {
            for system in SYSTEMS {
                let source = f4(&parse(system, ["x", "y"]), source_order).expect("within limits");
                let converted = fglm_to_lex(&source, source_order).expect("convertible");
                let leading: Vec<_> = converted
                    .iter()
                    .map(|p| p.leading_monomial(TARGET))
                    .collect();

                for p in &converted {
                    assert_eq!(
                        p.leading_coefficient(TARGET),
                        F::one(),
                        "{} is not monic",
                        p
                    );
                    let own = p.leading_monomial(TARGET);
                    for monomial in p.terms().keys() {
                        if *monomial == own {
                            continue;
                        }
                        for lm in &leading {
                            assert!(
                                monomial.checked_div(lm).is_none(),
                                "{} of {} is divisible by the leading monomial {}",
                                monomial,
                                p,
                                lm
                            );
                        }
                    }
                }
            }
        }
    }

    /// `<x^2, y^2>` keeps its multiplicities: the lex basis is `{x^2, y^2}`, not `{x, y}`.
    ///
    /// The nonradical test the milestone turns on. Both ideals have the single zero (0, 0), so any
    /// check that compared solution sets would pass either. Committed as a literal rather than
    /// compared against another engine, because this is the case worth pinning by hand.
    #[test]
    fn test_a_nonradical_ideal_keeps_its_multiplicities() {
        let source_order = MonomialOrder::GradedReverseLexicographic;
        let source = f4(&parse(&["x^2", "y^2"], ["x", "y"]), source_order).expect("within limits");
        let converted = fglm_to_lex(&source, source_order).expect("convertible");

        let expected = parse(&["x^2", "y^2"], ["x", "y"]);
        assert_eq!(converted, expected);

        // Explicitly not the radical.
        let radical = parse(&["x", "y"], ["x", "y"]);
        assert_ne!(converted, radical);
    }

    /// `<(x-1)^2, y-x>` keeps its double root.
    #[test]
    fn test_a_double_root_survives_the_conversion() {
        let source_order = MonomialOrder::GradedReverseLexicographic;
        let generators = parse(&["x^2 - 2*x + 1", "y - x"], ["x", "y"]);
        let source = f4(&generators, source_order).expect("within limits");
        let converted = fglm_to_lex(&source, source_order).expect("convertible");

        // Quotient dimension two, so the basis cannot be the radical's {x - 1, y - 1}.
        let (_, statistics) =
            fglm_to_lex_with_options(&source, source_order, &FglmOptions::unbounded())
                .expect("convertible");
        assert_eq!(statistics.quotient_dimension, 2);
        assert_ne!(converted, parse(&["x - 1", "y - 1"], ["x", "y"]));
        assert_eq!(converted, f4(&generators, TARGET).expect("within limits"));
    }

    /// Hand-derived lex bases, committed as literals.
    ///
    /// `<x^2 - y, y^3 - 1>` is already a lex Gröbner basis: the leading monomials `x^2` and `y^3`
    /// are coprime, so Buchberger's product criterion discards the only pair and there is nothing
    /// to add. `<x^2, y^2>` is a monomial ideal and so is its own reduced basis under every order.
    ///
    /// These are derived by hand rather than taken from an external computer-algebra system. No
    /// such system was available here, so the milestone's "committed external reference" oracle
    /// remains outstanding — recorded in the milestone document rather than quietly skipped.
    #[test]
    fn test_hand_derived_lex_bases() {
        let source_order = MonomialOrder::GradedReverseLexicographic;

        let cases: [(&[&str], &[&str]); 2] = [
            (&["x^2 - y", "y^3 - 1"], &["x^2 - y", "y^3 - 1"]),
            (&["x^2", "y^2"], &["x^2", "y^2"]),
        ];
        for (system, expected) in cases {
            let source = f4(&parse(system, ["x", "y"]), source_order).expect("within limits");
            let converted = fglm_to_lex(&source, source_order).expect("convertible");
            assert_eq!(
                converted,
                parse(expected, ["x", "y"]),
                "{:?} did not convert to its hand-derived lex basis",
                system
            );
        }
    }

    /// The unit ideal converts to `{1}`.
    #[test]
    fn test_the_unit_ideal_converts_to_itself() {
        for source_order in SOURCE_ORDERS {
            let source =
                f4(&parse(&["x", "x - 1"], ["x", "y"]), source_order).expect("within limits");
            let (converted, statistics) =
                fglm_to_lex_with_options(&source, source_order, &FglmOptions::default())
                    .expect("convertible");
            assert_eq!(converted, vec![MultivariatePolynomial::<2, F>::one()]);
            assert_eq!(statistics.quotient_dimension, 0);
            assert_eq!(statistics.target_basis_elements, 1);
        }
    }

    /// A positive-dimensional ideal is rejected, cyclic-4 included.
    #[test]
    fn test_positive_dimensional_ideals_are_rejected() {
        for source_order in SOURCE_ORDERS {
            let curve = f4(&parse(&["x*y - 1"], ["x", "y"]), source_order).expect("within limits");
            assert_eq!(
                fglm_to_lex(&curve, source_order).unwrap_err(),
                FglmError::PositiveDimensional
            );

            let cyclic_4 = f4(&cyclic::<4, F>(), source_order).expect("within limits");
            assert_eq!(
                fglm_to_lex(&cyclic_4, source_order).unwrap_err(),
                FglmError::PositiveDimensional
            );
        }
    }

    /// Permuting the generators gives a byte-identical lex basis.
    #[test]
    fn test_the_result_does_not_depend_on_generator_order() {
        let source_order = MonomialOrder::GradedReverseLexicographic;
        let forwards = f4(&parse(&["x^3 - y", "y^2 - 1"], ["x", "y"]), source_order).unwrap();
        let backwards = f4(&parse(&["y^2 - 1", "x^3 - y"], ["x", "y"]), source_order).unwrap();
        assert_eq!(
            fglm_to_lex(&forwards, source_order).unwrap(),
            fglm_to_lex(&backwards, source_order).unwrap()
        );
    }

    /// The conversion agrees with direct lex F4 over several fields.
    #[test]
    fn test_the_conversion_agrees_over_several_fields() {
        fn check<const P: u64>() {
            type Vars = [&'static str; 2];
            const VARS: Vars = ["x", "y"];
            let source_order = MonomialOrder::GradedReverseLexicographic;
            for system in [
                ["x^2 - y", "y^3 - 1"],
                ["x^2", "y^2"],
                ["x + y", "x*y - 1"],
                ["x^2 + 1", "y - x"],
            ] {
                let generators: Vec<MultivariatePolynomial<2, PrimeFieldElement64<P>>> = system
                    .iter()
                    .map(|s| MultivariatePolynomial::parse(s, VARS).unwrap())
                    .collect();
                let source = f4(&generators, source_order).expect("within limits");
                let converted = super::fglm_to_lex(&source, source_order).expect("convertible");
                assert_eq!(
                    converted,
                    f4(&generators, MonomialOrder::Lexicographic).expect("within limits"),
                    "{:?} over GF({})",
                    system,
                    P
                );
            }
        }
        check::<7>();
        check::<13>();
        check::<65537>();
        check::<2147483647>();
    }

    /// The conversion agrees with direct lex F4 on the benchmark corpus.
    ///
    /// The instances the milestone exists for. katsura-6 is included because it is the one where
    /// the classical engine cannot produce a lex basis at all, so the conversion is compared
    /// against F4's.
    #[test]
    fn test_the_conversion_agrees_on_the_benchmark_corpus() {
        let source_order = MonomialOrder::GradedReverseLexicographic;

        macro_rules! check {
            ($system:expr, $name:literal) => {{
                let generators = $system;
                let source = f4(&generators, source_order).expect("within limits");
                let converted = fglm_to_lex(&source, source_order).expect("convertible");
                assert_eq!(
                    converted,
                    f4(&generators, TARGET).expect("within limits"),
                    "{} disagrees with direct lex F4",
                    $name
                );
            }};
        }

        check!(cyclic::<3, F>(), "cyclic-3");
        check!(katsura::<3, F>(), "katsura-3");
        check!(katsura::<4, F>(), "katsura-4");
        check!(katsura::<5, F>(), "katsura-5");
        check!(katsura::<6, F>(), "katsura-6");

        let point: Vec<F> = [3u64, 5, 7, 11].iter().map(|v| F::new(*v)).collect();
        check!(planted::<4, F>(&point), "planted-4");
    }

    /// Statistics add up: every candidate is pruned, accepted, or produces a relation.
    #[test]
    fn test_the_statistics_account_for_every_candidate() {
        let source_order = MonomialOrder::GradedReverseLexicographic;
        for system in SYSTEMS {
            let source = f4(&parse(system, ["x", "y"]), source_order).expect("within limits");
            let (basis, s) =
                fglm_to_lex_with_options(&source, source_order, &FglmOptions::unbounded())
                    .expect("convertible");

            assert_eq!(
                s.candidates_considered,
                s.candidates_pruned + s.candidates_independent + s.candidates_dependent,
                "{:?}: the candidate counts do not add up",
                system
            );
            assert_eq!(s.candidates_independent, s.quotient_dimension);
            assert_eq!(s.candidates_dependent, basis.len());
            assert_eq!(s.target_basis_elements, basis.len());
            assert_eq!(s.source_basis_elements, source.len());
            // At most 1 + N*D candidates ever enter the frontier.
            assert!(
                s.candidates_considered <= 1 + 2 * s.quotient_dimension,
                "{:?}: {} candidates exceeds the bound of {}",
                system,
                s.candidates_considered,
                1 + 2 * s.quotient_dimension
            );
        }
    }

    /// Every operator column is classified exactly once, as standard or as border.
    #[test]
    fn test_the_border_statistics_classify_every_column() {
        let source_order = MonomialOrder::GradedReverseLexicographic;
        for system in SYSTEMS {
            let source = f4(&parse(system, ["x", "y"]), source_order).expect("within limits");
            let (_, s) = fglm_to_lex_with_options(&source, source_order, &FglmOptions::unbounded())
                .expect("convertible");

            let border = s.border;
            assert_eq!(
                border.operator_columns,
                2 * s.quotient_dimension,
                "{:?}: N * D columns were not all seen",
                system
            );
            assert_eq!(
                border.standard_columns + border.border_columns,
                border.operator_columns,
                "{:?}: a column was neither standard nor on the border",
                system
            );
            assert!(
                border.distinct_border_monomials <= border.border_columns,
                "{:?}: more distinct border monomials than border columns",
                system
            );
            // The reference path reduces once per column, not once per monomial. That identity is
            // what M18-1 changes, and it is asserted here so the change is visible rather than
            // silent.
            assert_eq!(
                border.normal_form_calls, border.border_columns,
                "{:?}: the reference path reduces once per border column",
                system
            );
        }
    }

    /// Katsura-7's border really does repeat, which is the premise of deduplicating it.
    ///
    /// Asserted as a strict inequality on the system the milestone targets rather than as a
    /// universal claim: a staircase can perfectly well have no repeated border monomial at all.
    #[test]
    fn test_the_border_repeats_on_katsura_7() {
        let source_order = MonomialOrder::GradedReverseLexicographic;
        let source = f4(&katsura::<7, F>(), source_order).expect("within limits");
        let (_, s) = fglm_to_lex_with_options(&source, source_order, &FglmOptions::unbounded())
            .expect("convertible");

        assert_eq!(s.quotient_dimension, 64);
        assert!(
            s.border.distinct_border_monomials < s.border.border_columns,
            "{} distinct border monomials in {} border columns is no duplication",
            s.border.distinct_border_monomials,
            s.border.border_columns
        );
        assert!(
            s.border.repeated_border_columns() > 0,
            "no repeated border column"
        );
        assert!(s.border.duplication_rate().expect("a border") > 0.0);
    }

    /// The memory account names three dense blocks and the operators' own bytes.
    #[test]
    fn test_the_memory_account_covers_all_three_dense_blocks() {
        let source_order = MonomialOrder::GradedReverseLexicographic;
        let source = f4(&katsura::<6, F>(), source_order).expect("within limits");
        let (_, s) = fglm_to_lex_with_options(&source, source_order, &FglmOptions::unbounded())
            .expect("convertible");

        let d = s.quotient_dimension;
        assert_eq!(d, 32);
        assert_eq!(
            s.memory.span_cells,
            d * (d + 1),
            "two triangular blocks: offset coordinates and combinations"
        );
        assert_eq!(s.memory.accepted_vector_cells, d * d);
        assert_eq!(
            s.memory.dense_block_bytes,
            (s.memory.span_cells + s.memory.accepted_vector_cells) * size_of::<F>()
        );
        // The three blocks M17 priced at `3 * D^2`, now that both of the span's are triangular.
        assert!(
            s.memory.span_cells + s.memory.accepted_vector_cells < 3 * d * d,
            "the dense blocks should be under three squares"
        );
        assert_eq!(s.memory.operator_entries, s.operator_entries);
        assert!(
            s.memory.operator_bytes > s.operator_entries * size_of::<(usize, F)>(),
            "{} bytes does not cover {} entries plus a column spine",
            s.memory.operator_bytes,
            s.operator_entries
        );
        assert_eq!(
            s.estimated_bytes(),
            s.memory.operator_bytes + s.memory.dense_block_bytes
        );
    }

    /// Stage timings are zero unless asked for, and account for most of the conversion when asked.
    #[test]
    fn test_the_stage_timings_are_off_by_default() {
        let source_order = MonomialOrder::GradedReverseLexicographic;
        let source = f4(&katsura::<5, F>(), source_order).expect("within limits");

        let silent = FglmOptions::unbounded();
        let (_, s) = fglm_to_lex_with_options(&source, source_order, &silent).expect("convertible");
        assert_eq!(s.timings, FglmStageTimings::default());

        let mut measured = FglmOptions::unbounded();
        measured.measure_stages = true;
        let (_, s) =
            fglm_to_lex_with_options(&source, source_order, &measured).expect("convertible");
        assert!(s.timings.sum() > Duration::ZERO, "nothing was measured");
        assert!(
            s.timings.normal_forms > Duration::ZERO,
            "the border was reduced in no time at all"
        );
        assert!(
            s.timings.dependence > Duration::ZERO,
            "the lex walk took no time at all"
        );
        assert_eq!(
            s.timings.operator_construction(),
            s.timings.border_classification + s.timings.normal_forms + s.timings.column_assembly
        );
    }

    /// Measuring does not change the answer.
    #[test]
    fn test_measuring_does_not_change_the_result() {
        let source_order = MonomialOrder::GradedReverseLexicographic;
        for system in SYSTEMS {
            let source = f4(&parse(system, ["x", "y"]), source_order).expect("within limits");

            let mut measured = FglmOptions::unbounded();
            measured.measure_stages = true;
            let (with, with_statistics) =
                fglm_to_lex_with_options(&source, source_order, &measured).expect("convertible");
            let (without, without_statistics) =
                fglm_to_lex_with_options(&source, source_order, &FglmOptions::unbounded())
                    .expect("convertible");

            assert_eq!(with, without, "{:?}: measuring changed the basis", system);
            assert_eq!(
                with_statistics.border, without_statistics.border,
                "{:?}: measuring changed the counters",
                system
            );
        }
    }

    /// Every operator-construction strategy converts to the same lex basis.
    ///
    /// The end-to-end form of the equality `quotient_algebra.rs` asserts on the operators. Run over
    /// three orders, several fields, and the benchmark corpus, because a strategy that was wrong
    /// only at characteristic 2, or only on a staircase with a particular shape, would pass a
    /// narrower check.
    #[test]
    fn test_every_strategy_converts_to_the_same_basis() {
        const CONSTRUCTIONS: [OperatorConstruction; 3] = [
            OperatorConstruction::PerColumn,
            OperatorConstruction::DeduplicatedBorder,
            OperatorConstruction::BatchedBorder,
        ];
        const STORAGES: [OperatorStorage; 3] = [
            OperatorStorage::Sparse,
            OperatorStorage::Adaptive,
            OperatorStorage::Dense,
        ];

        fn check<const N: usize, const P: u64>(
            name: &str,
            system: &[MultivariatePolynomial<N, PrimeFieldElement64<P>>],
            source_order: MonomialOrder,
        ) {
            let source = f4(system, source_order).expect("within limits");

            // The cross product, not one axis at a time: a construction strategy and a storage
            // strategy could each be right alone and wrong together.
            let mut answers = Vec::new();
            for construction in CONSTRUCTIONS {
                for storage in STORAGES {
                    let options = FglmOptions::unbounded()
                        .with_operator_construction(construction)
                        .with_operator_storage(storage);
                    let (basis, statistics) =
                        fglm_to_lex_with_options(&source, source_order, &options)
                            .expect("convertible");
                    answers.push(((construction, storage), basis, statistics));
                }
            }

            let (_, reference, reference_statistics) = &answers[0];
            for (strategy, basis, statistics) in &answers[1..] {
                assert_eq!(
                    basis, reference,
                    "{} over GF({}) under {:?}: {:?} disagrees with the reference",
                    name, P, source_order, strategy
                );
                // The conversion downstream of the operators must be identical too, not merely
                // arrive at the same answer by a different route.
                assert_eq!(
                    statistics.span_row_operations, reference_statistics.span_row_operations,
                    "{} over GF({}): {:?} did different linear algebra",
                    name, P, strategy
                );
                // Nonzeros, which no strategy may change. Cells and bytes are expected to differ,
                // and are compared in `quotient_algebra.rs` instead.
                assert_eq!(
                    statistics.operator_entries, reference_statistics.operator_entries,
                    "{} over GF({}): {:?} found a different number of nonzeros",
                    name, P, strategy
                );
            }
        }

        for source_order in SOURCE_ORDERS {
            for system in SYSTEMS {
                let parsed: Vec<MultivariatePolynomial<2, F>> = parse(system, ["x", "y"]);
                check::<2, 2147483647>(system[0], &parsed, source_order);
            }
        }

        // The same systems at the small characteristics, where an implementation that assumed `2`
        // is invertible would go wrong.
        let grevlex = MonomialOrder::GradedReverseLexicographic;
        for system in [["x^2 - y", "y^3 - 1"], ["x + y", "x*y - 1"], ["x^2", "y^2"]] {
            let at =
                |variables: [&str; 2]| -> Vec<MultivariatePolynomial<2, PrimeFieldElement64<7>>> {
                    system
                        .iter()
                        .map(|s| MultivariatePolynomial::parse(s, variables).unwrap())
                        .collect()
                };
            check::<2, 7>(system[0], &at(["x", "y"]), grevlex);
        }

        check::<5, 2147483647>("katsura-5", &katsura::<5, F>(), grevlex);
        check::<6, 2147483647>("katsura-6", &katsura::<6, F>(), grevlex);
        check::<5, 2147483647>("cyclic-5", &cyclic::<5, F>(), grevlex);
        let point: Vec<F> = [3u64, 5, 7, 11, 13, 17]
            .iter()
            .map(|v| F::new(*v))
            .collect();
        check::<6, 2147483647>("planted-6", &planted::<6, F>(&point), grevlex);
    }

    /// Resource limits produce structured errors rather than partial bases.
    #[test]
    fn test_resource_limits_are_enforced() {
        let source_order = MonomialOrder::GradedReverseLexicographic;
        let source = f4(&katsura::<5, F>(), source_order).expect("within limits");

        let mut options = FglmOptions::unbounded();
        options.max_quotient_dimension = 8;
        assert_eq!(
            fglm_to_lex_with_options(&source, source_order, &options).unwrap_err(),
            FglmError::QuotientDimensionExceeded { limit: 8 }
        );

        let mut options = FglmOptions::unbounded();
        options.max_operator_entries = 4;
        assert!(matches!(
            fglm_to_lex_with_options(&source, source_order, &options).unwrap_err(),
            FglmError::OperatorStorageExceeded { .. }
        ));

        // D = 16, so the dependence machinery needs two 16 * 17 / 2 = 136 triangular blocks —
        // the rows' coordinates are stored from their pivot on — and 256 retained accepted
        // vectors: 528 in all. M17 budgeted 512, counting two square blocks and omitting the
        // accepted vectors; M18-4 counted 648, with a square coordinate block.
        let mut options = FglmOptions::unbounded();
        options.max_span_entries = 527;
        assert_eq!(
            fglm_to_lex_with_options(&source, source_order, &options).unwrap_err(),
            FglmError::SpanStorageExceeded {
                entries: 528,
                limit: 527
            }
        );
        options.max_span_entries = 528;
        assert!(fglm_to_lex_with_options(&source, source_order, &options).is_ok());

        // The same 528 cells in bytes. `F` is 8 bytes wide here, so the two budgets describe the
        // same blocks at a ratio this test can state exactly.
        let bytes = 528 * size_of::<F>();
        let mut options = FglmOptions::unbounded();
        options.max_span_bytes = bytes - 1;
        assert_eq!(
            fglm_to_lex_with_options(&source, source_order, &options).unwrap_err(),
            FglmError::SpanBytesExceeded {
                bytes,
                limit: bytes - 1
            }
        );
        options.max_span_bytes = bytes;
        assert!(fglm_to_lex_with_options(&source, source_order, &options).is_ok());
    }

    /// A two-variable chain whose last operator is a companion matrix: `D = 200`, Wiedemann-eligible.
    fn sparse_chain() -> Vec<MultivariatePolynomial<2, F>> {
        let order = MonomialOrder::GradedReverseLexicographic;
        f4(&parse(&["x - y^2", "y^200 - y - 1"], ["x", "y"]), order).expect("within limits")
    }

    /// The dimension cap bounds the classical walk only, not a Wiedemann conversion (#1111).
    ///
    /// The Wiedemann route needs `O(D)` workspace, so a cap derived from the classical walk's
    /// `O(D^2)` blocks refused every quotient it wins on before the adaptive rule was consulted.
    #[test]
    fn test_the_dimension_cap_does_not_refuse_a_wiedemann_conversion() {
        let order = MonomialOrder::GradedReverseLexicographic;
        let source = sparse_chain();
        let reference = fglm_to_lex_with_options(&source, order, &FglmOptions::unbounded())
            .expect("unbounded classical")
            .0;

        for strategy in [ConversionStrategy::Adaptive, ConversionStrategy::Wiedemann] {
            let options = FglmOptions {
                conversion_strategy: strategy,
                max_quotient_dimension: 64,
                ..FglmOptions::recommended()
            };
            let (basis, statistics) = fglm_to_lex_with_options(&source, order, &options)
                .unwrap_or_else(|e| panic!("{strategy:?} refused D = 200 under a cap of 64: {e}"));
            assert_eq!(statistics.quotient_dimension, 200);
            assert_eq!(statistics.conversion_route, ConversionRoute::Wiedemann);
            assert_eq!(basis, reference);
        }

        // The classical walk is still capped.
        let options = FglmOptions {
            conversion_strategy: ConversionStrategy::Classical,
            max_quotient_dimension: 64,
            ..FglmOptions::recommended()
        };
        assert_eq!(
            fglm_to_lex_with_options(&source, order, &options).unwrap_err(),
            FglmError::QuotientDimensionExceeded { limit: 64 }
        );
    }

    /// The Wiedemann route builds the last operator alone, and a fallback builds the rest (#1233).
    ///
    /// Katsura-6 is stable under grevlex, so the one operator is read off the basis with no normal
    /// form. Every route returns the classical walk's basis and reports the full operator figures
    /// whenever it walked.
    #[test]
    fn test_the_wiedemann_route_builds_only_the_last_operator() {
        let order = MonomialOrder::GradedReverseLexicographic;
        let source = f4(&katsura::<6, F>(), order).expect("within limits");
        let classical = FglmOptions {
            conversion_strategy: ConversionStrategy::Classical,
            ..FglmOptions::recommended()
        };
        let (reference, full) =
            fglm_to_lex_with_options(&source, order, &classical).expect("convertible");
        assert_eq!(full.operators_built, 6);
        assert_eq!(full.border.read_off_columns, 0);

        let wiedemann = FglmOptions {
            conversion_strategy: ConversionStrategy::Wiedemann,
            ..FglmOptions::recommended()
        };
        let (basis, statistics) =
            fglm_to_lex_with_options(&source, order, &wiedemann).expect("convertible");
        assert_eq!(statistics.conversion_route, ConversionRoute::Wiedemann);
        assert_eq!(basis, reference);
        assert_eq!(statistics.operators_built, 1);
        assert_eq!(statistics.border.normal_form_calls, 0);
        assert!(statistics.border.read_off_columns > 0);
        assert!(statistics.operator_entries < full.operator_entries);

        // D = 32 is below the adaptive rule's 128: declined, completed, walked.
        let (basis, statistics) =
            fglm_to_lex_with_options(&source, order, &FglmOptions::recommended())
                .expect("convertible");
        assert_eq!(statistics.conversion_route, ConversionRoute::Classical);
        assert_eq!(basis, reference);
        assert_eq!(statistics.operators_built, 6);
        assert_eq!(statistics.operator_entries, full.operator_entries);
        assert_eq!(statistics.span_row_operations, full.span_row_operations);
    }

    /// Above the cap, a quotient Wiedemann declines is refused rather than walked classically.
    ///
    /// Katsura-5's `D = 16` is below the adaptive rule's 128, so it declines; the classical walk
    /// would have fitted every other budget, and the cap must still refuse it.
    #[test]
    fn test_above_the_cap_a_declined_wiedemann_attempt_is_refused() {
        let order = MonomialOrder::GradedReverseLexicographic;
        let source = f4(&katsura::<5, F>(), order).expect("within limits");
        let options = FglmOptions {
            max_quotient_dimension: 8,
            ..FglmOptions::recommended()
        };
        assert_eq!(options.conversion_strategy, ConversionStrategy::Adaptive);
        assert_eq!(
            fglm_to_lex_with_options(&source, order, &options).unwrap_err(),
            FglmError::QuotientDimensionExceeded { limit: 8 }
        );
    }

    /// Above the cap, the span budgets bound enumeration at the Wiedemann workspace they admit.
    ///
    /// Two variables price `(D + 1) * (4 * 2 + 64)` cells: 14,472 at `D = 200`.
    #[test]
    fn test_above_the_cap_the_wiedemann_workspace_budget_binds() {
        let order = MonomialOrder::GradedReverseLexicographic;
        let source = sparse_chain();
        let mut options = FglmOptions {
            max_quotient_dimension: 64,
            max_span_entries: 14_471,
            ..FglmOptions::recommended()
        };
        assert_eq!(
            fglm_to_lex_with_options(&source, order, &options).unwrap_err(),
            FglmError::QuotientDimensionExceeded { limit: 64 }
        );
        options.max_span_entries = 14_472;
        let (_, statistics) = fglm_to_lex_with_options(&source, order, &options).unwrap();
        assert_eq!(statistics.conversion_route, ConversionRoute::Wiedemann);
        assert_eq!(statistics.memory.krylov_workspace_cells, 14_472);
    }

    /// Lifting one span budget takes effect; the other goes on binding in its own unit.
    ///
    /// The check #322's scope note asks for, and the answer is that FGLM does **not** have F4's
    /// trap. F4's `live_entry_allowance` is the `min` of two budgets which are numerically equal at
    /// the default, so raising one of them moves the effective limit by nothing. Here the two are
    /// separate comparisons against separate requirements — 528 cells and `528 * size_of::<F>()`
    /// bytes — so a 10x lift of the cell budget does exactly what it says, and the byte budget then
    /// refuses in bytes against its own limit. Neither refusal can name the budget the caller just
    /// raised.
    #[test]
    fn test_lifting_one_span_budget_leaves_the_other_binding_in_its_own_unit() {
        let order = MonomialOrder::GradedReverseLexicographic;
        let source = f4(&katsura::<5, F>(), order).expect("within limits");
        let bytes = 528 * size_of::<F>();

        // The cell budget lifted far past the requirement, the byte budget one short of it.
        let mut options = FglmOptions::unbounded();
        options.max_span_entries = 5_280;
        options.max_span_bytes = bytes - 1;
        assert_eq!(
            fglm_to_lex_with_options(&source, order, &options).unwrap_err(),
            FglmError::SpanBytesExceeded {
                bytes,
                limit: bytes - 1
            },
            "the lift of the cell budget must take effect, leaving the byte budget to refuse"
        );

        // And the other way round, so neither is the one that silently dominates.
        let mut options = FglmOptions::unbounded();
        options.max_span_bytes = bytes * 10;
        options.max_span_entries = 527;
        assert_eq!(
            fglm_to_lex_with_options(&source, order, &options).unwrap_err(),
            FglmError::SpanStorageExceeded {
                entries: 528,
                limit: 527
            }
        );

        // Both lifted together: nothing binds, which is what a half-done lift could not reach.
        options.max_span_entries = 5_280;
        assert!(fglm_to_lex_with_options(&source, order, &options).is_ok());
    }

    /// The span's cell budget alone admits four times the memory over BN254 as over a 64-bit field,
    /// and the byte budget is what makes the two widths cost the same.
    #[test]
    fn test_the_span_byte_budget_is_field_width_aware() {
        let order = MonomialOrder::GradedReverseLexicographic;

        // The same system over two field widths, so the only thing that differs is `size_of::<F>()`.
        let narrow = f4(&katsura::<5, F>(), order).expect("within limits");
        let wide = f4(&katsura::<5, Bn254Fr>(), order).expect("within limits");

        let cells = 528;
        assert_eq!(size_of::<Bn254Fr>(), 4 * size_of::<F>());

        // A byte budget sized for the narrow field admits it and refuses the wide one. A cell
        // budget cannot express that distinction at all: 528 cells is 528 cells either way.
        let mut options = FglmOptions::unbounded();
        options.max_span_bytes = cells * size_of::<F>();
        assert!(fglm_to_lex_with_options(&narrow, order, &options).is_ok());
        assert_eq!(
            fglm_to_lex_with_options(&wide, order, &options).unwrap_err(),
            FglmError::SpanBytesExceeded {
                bytes: cells * size_of::<Bn254Fr>(),
                limit: cells * size_of::<F>()
            }
        );

        // And the cells the two conversions report are identical, which is why a cell budget could
        // not have told them apart.
        options.max_span_bytes = usize::MAX;
        let (_, narrow_statistics) =
            fglm_to_lex_with_options(&narrow, order, &options).expect("within limits");
        let (_, wide_statistics) =
            fglm_to_lex_with_options(&wide, order, &options).expect("within limits");
        assert_eq!(
            narrow_statistics.memory.span_cells + narrow_statistics.memory.accepted_vector_cells,
            wide_statistics.memory.span_cells + wide_statistics.memory.accepted_vector_cells
        );
        assert_eq!(
            wide_statistics.memory.dense_block_bytes,
            4 * narrow_statistics.memory.dense_block_bytes
        );
    }

    /// `is_grobner_basis` accepts what the engines produce and rejects a non-basis.
    #[test]
    fn test_the_grobner_basis_check_discriminates() {
        let order = MonomialOrder::Lexicographic;
        let generators = parse(&["x^2 - y", "x*y - 1"], ["x", "y"]);

        // The generators alone are not a Gröbner basis: their S-polynomial does not reduce away.
        assert!(!is_grobner_basis(&generators, order));

        // What either engine returns is.
        assert!(is_grobner_basis(
            &f4(&generators, order).expect("within limits"),
            order
        ));
        assert!(is_grobner_basis(
            &buchberger_with_criteria(&generators, order, &PairCriteria::ALL).0,
            order
        ));
    }

    /// The checked entry point rejects a source that is not a Gröbner basis.
    ///
    /// The unchecked one is free to return a wrong answer on such input, which is exactly why the
    /// checked one exists.
    #[test]
    fn test_the_checked_entry_point_rejects_a_non_basis() {
        let source_order = MonomialOrder::GradedReverseLexicographic;
        let generators = parse(&["x^2 - y", "x*y - 1"], ["x", "y"]);
        assert!(!is_grobner_basis(&generators, source_order));
        assert_eq!(
            fglm_to_lex_checked(&generators, source_order).unwrap_err(),
            FglmError::NotAGrobnerBasis
        );

        // And accepts a real one, agreeing with the unchecked path.
        let source = f4(&generators, source_order).expect("within limits");
        assert_eq!(
            fglm_to_lex_checked(&source, source_order).expect("convertible"),
            fglm_to_lex(&source, source_order).expect("convertible")
        );
    }

    /// A non-Gröbner source gives a wrong basis from the unchecked path, and an error from the
    /// checked one.
    ///
    /// The hazard, recorded rather than described. Each input below has pure-power leading
    /// monomials in every variable, so it passes classification, and each generates an ideal whose
    /// real lex basis is something else. The unchecked conversion returns `Ok` on all of them.
    #[test]
    fn test_a_non_grobner_source_is_silently_wrong_unless_checked() {
        let source_order = MonomialOrder::GradedReverseLexicographic;
        let hazards: [&[&str]; 4] = [
            &["x^2 - y", "y^2 - x", "x*y"],
            &["x^2", "y^2", "x*y - 1"],
            &["x^3 - 1", "y^3 - 1", "x*y - 1"],
            &["x^4 - 1", "y^4 - 1", "x^2*y^2 - 1"],
        ];

        for system in hazards {
            let generators = parse(system, ["x", "y"]);
            assert!(
                !is_grobner_basis(&generators, source_order),
                "{:?} is a Gröbner basis after all, so it is not a hazard",
                system
            );

            // The unchecked path returns something, and that something is wrong.
            let unchecked = fglm_to_lex(&generators, source_order)
                .expect("the unchecked path does not detect this");
            let truth = f4(&generators, TARGET).expect("within limits");
            assert_ne!(
                unchecked, truth,
                "{:?} happened to convert correctly, which would make it a poor example",
                system
            );

            // The checked path refuses.
            assert_eq!(
                fglm_to_lex_checked(&generators, source_order).unwrap_err(),
                FglmError::NotAGrobnerBasis,
                "{:?} was not rejected",
                system
            );
        }
    }

    /// Converting a lex basis to lex returns it unchanged.
    ///
    /// The identity case. It exercises the whole pipeline — operators, frontier, span — and the
    /// answer is known without computing anything, so a conversion that merely echoed its input
    /// would be caught by every other test but not by this one, and vice versa.
    #[test]
    fn test_converting_a_lex_basis_is_the_identity() {
        for system in SYSTEMS {
            let source = f4(&parse(system, ["x", "y"]), TARGET).expect("within limits");
            assert_eq!(
                fglm_to_lex(&source, TARGET).expect("convertible"),
                source,
                "{:?} was changed by converting lex to lex",
                system
            );
        }
    }

    /// A three-variable system that is not in shape position.
    ///
    /// `<x^2 - 1, y^2 - 1, z - 1>` has four points and no coordinate separating them, so the lex
    /// basis is not triangular in the favourable sense and FGLM must not assume it is.
    #[test]
    fn test_a_system_not_in_shape_position() {
        let source_order = MonomialOrder::GradedReverseLexicographic;
        let generators = parse(&["x^2 - 1", "y^2 - 1", "z - 1"], ["x", "y", "z"]);
        let source = f4(&generators, source_order).expect("within limits");
        let (converted, statistics) =
            fglm_to_lex_with_options(&source, source_order, &FglmOptions::unbounded())
                .expect("convertible");

        assert_eq!(statistics.quotient_dimension, 4);
        assert_eq!(converted, f4(&generators, TARGET).expect("within limits"));
    }

    // #1779: with the dependence stage on a team, the lex basis and every counter are the serial
    // walk's at each team size; at the shipped gate these small quotients spawn nothing.
    #[test]
    fn test_the_dependence_stage_on_a_team_is_the_serial_walk() {
        use crate::grobner::{
            f4::options::available_parallelism,
            fglm::{
                wiedemann::{CellsPerWorker, CELLS_PER_WORKER},
                BorderBatch,
            },
        };
        use crate::util::team::census::Census;

        fn check<const N: usize>(name: &str, generators: &[MultivariatePolynomial<N, F>]) {
            let order = MonomialOrder::GradedReverseLexicographic;
            let source = f4(generators, order).expect("within limits");
            // One border-batch worker, so the census counts only the dependence stage's teams.
            let options = FglmOptions {
                conversion_strategy: ConversionStrategy::Classical,
                border_batch: BorderBatch::recommended().with_workers(1),
                ..FglmOptions::recommended()
            };
            let run = |workers: usize, cells_per_worker: usize| {
                let _gate = CellsPerWorker::set(cells_per_worker);
                let census = Census::arm(Duration::ZERO);
                let (lex, statistics) = fglm_to_lex_with_options(
                    &source,
                    order,
                    &options.with_dependence_workers(workers),
                )
                .expect("convertible");
                (lex, statistics, census.spawned())
            };
            let (serial, serial_statistics, spawned) = run(1, 1);
            assert_eq!(spawned, 0, "{name}");
            assert_eq!(
                serial,
                f4(generators, TARGET).expect("within limits"),
                "{name}"
            );
            for workers in [2, 3, 16] {
                let (lex, statistics, spawned) = run(workers, 1);
                assert_eq!(lex, serial, "{name}, {workers} workers");
                assert_eq!(statistics, serial_statistics, "{name}, {workers} workers");
                // #1845: one team for the call, not one a product.
                assert_eq!(
                    spawned,
                    workers.min(available_parallelism()) - 1,
                    "{name}, {workers} workers"
                );
            }
            let (lex, statistics, spawned) = run(16, CELLS_PER_WORKER);
            assert_eq!(
                (lex, statistics, spawned),
                (serial, serial_statistics, 0),
                "{name}"
            );
        }

        check("katsura-5", &katsura::<5, F>());
        check("cyclic-5", &cyclic::<5, F>());
        // Not in shape position, so the walk emits relations in more than the last variable.
        check(
            "not-shape",
            &parse(&["x^2 - 1", "y^2 - 1", "z - 1"], ["x", "y", "z"]),
        );
    }

    // #2374: under the size rule a walk below the rule's dimension spawns no team where a fixed
    // team of the same size spawns one, a walk at or above it spawns the fixed team's threads,
    // and the lex basis and the counters are the serial walk's either way.
    #[test]
    fn test_the_size_rule_gives_a_team_only_to_a_walk_of_its_dimension() {
        use crate::grobner::{
            f4::options::available_parallelism,
            fglm::{options::TeamDimension, wiedemann::CellsPerWorker, BorderBatch},
        };
        use crate::util::team::census::Census;

        let order = MonomialOrder::GradedReverseLexicographic;
        let source = f4(&katsura::<5, F>(), order).expect("within limits");
        let options = FglmOptions {
            conversion_strategy: ConversionStrategy::Classical,
            border_batch: BorderBatch::recommended().with_workers(1),
            ..FglmOptions::recommended()
        };
        // Every product passes the cells gate, so only the size rule can withhold the team.
        let _gate = CellsPerWorker::set(1);
        let run = |options: FglmOptions| {
            let census = Census::arm(Duration::ZERO);
            let (lex, statistics) =
                fglm_to_lex_with_options(&source, order, &options).expect("convertible");
            (lex, statistics, census.spawned())
        };
        let (serial, serial_statistics, spawned) = run(options);
        assert_eq!(spawned, 0);
        let dimension = serial_statistics.quotient_dimension;
        assert_eq!(dimension, 16);
        let team = 4.min(available_parallelism()) - 1;
        assert_eq!(run(options.with_dependence_workers(4)).2, team);

        let sized = options.with_sized_dependence_team(4);
        // The shipped dimension, and one above this quotient's: the calling thread alone.
        assert_eq!(
            run(sized),
            (serial.clone(), serial_statistics, 0),
            "shipped rule"
        );
        {
            let _rule = TeamDimension::set(dimension + 1);
            assert_eq!(run(sized), (serial.clone(), serial_statistics, 0));
        }
        let _rule = TeamDimension::set(dimension);
        assert_eq!(run(sized), (serial, serial_statistics, team));
    }

    // #1845: at 1, 2 and 8 dependence workers the classical walk and the routed conversion
    // return the default route's lex basis on every fixture, the walk on at most one team.
    #[test]
    fn test_the_dependence_team_returns_the_default_routes_basis() {
        use crate::grobner::{
            benchmark_systems::{eco, reimer},
            f4::options::available_parallelism,
            fglm::{
                wiedemann::{CellsPerWorker, CELLS_PER_WORKER},
                BorderBatch,
            },
        };
        use crate::util::team::census::Census;

        fn check<const N: usize>(name: &str, generators: &[MultivariatePolynomial<N, F>]) {
            let order = MonomialOrder::GradedReverseLexicographic;
            let source = f4(generators, order).expect("within limits");
            let (default, _) =
                fglm_to_lex_with_options(&source, order, &FglmOptions::recommended())
                    .expect("convertible");
            let routed = FglmOptions::recommended().conversion_strategy;
            for gate in [1, CELLS_PER_WORKER] {
                let _gate = CellsPerWorker::set(gate);
                for workers in [1, 2, 8] {
                    for strategy in [ConversionStrategy::Classical, routed] {
                        let options = FglmOptions {
                            conversion_strategy: strategy,
                            border_batch: BorderBatch::recommended().with_workers(1),
                            ..FglmOptions::recommended()
                        }
                        .with_dependence_workers(workers);
                        let census = Census::arm(Duration::ZERO);
                        let (lex, _) = fglm_to_lex_with_options(&source, order, &options)
                            .expect("convertible");
                        assert_eq!(lex, default, "{name}, {workers} workers, {strategy:?}");
                        if strategy == ConversionStrategy::Classical {
                            assert!(
                                census.spawned() < workers.min(available_parallelism()),
                                "{name}, {workers} workers spawned {}",
                                census.spawned()
                            );
                        }
                    }
                }
            }
        }

        check("katsura-4", &katsura::<4, F>());
        check("katsura-5", &katsura::<5, F>());
        check("katsura-6", &katsura::<6, F>());
        check("katsura-7", &katsura::<7, F>());
        check("cyclic-5", &cyclic::<5, F>());
        check("eco-5", &eco::<5, F>());
        check("reimer-3", &reimer::<3, F>());
        check(
            "planted",
            &planted::<3, F>(&[F::new(3), F::new(5), F::new(7)]),
        );
        check(
            "not-shape",
            &parse(&["x^2 - 1", "y^2 - 1", "z - 1"], ["x", "y", "z"]),
        );
        check("not-radical", &parse(&["x^2", "x*y", "y^3"], ["x", "y"]));
    }
}

/// Differential tests against lexicographic bases computed by Singular.
///
/// Separate from the module's own tests because the oracle is different in kind: everything there
/// compares Zeebra against Zeebra, which is strong but shares whatever this crate misunderstands.
/// Singular's `std` is Buchberger/slimgb lineage, so these are independent in algorithm.
#[cfg(test)]
mod singular_reference {
    use super::{fglm_to_lex_with_options, FglmOptions, TARGET};
    use crate::{
        fields::PrimeFieldElement64,
        grobner::{
            f4,
            fglm::{reference_bases, OperatorConstruction, OperatorStorage},
        },
        MonomialOrder, MultivariatePolynomial,
    };

    const SOURCE: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    /// Convert each reference system from grevlex and compare against Singular's lex basis.
    ///
    /// Both sides are the unique reduced lex basis of the ideal, so this is an equality of values
    /// once they are ordered the same way — Singular lists ascending by leading monomial and
    /// Zeebra descending.
    ///
    /// Run under every construction and storage strategy, not only the default: the strategies are
    /// asserted equal to each other elsewhere, and this asserts each one separately equal to
    /// *Singular*. Which strategy is the default changed in M18-5, and a reference comparison that
    /// only ever ran the default would have quietly stopped covering the other two.
    fn check<const N: usize, const P: u64>(cases: &[reference_bases::ReferenceBasis]) {
        type Poly<const N: usize, const P: u64> = MultivariatePolynomial<N, PrimeFieldElement64<P>>;

        assert!(
            !cases.is_empty(),
            "the reference table for this group is empty"
        );

        for case in cases {
            assert_eq!(case.prime, P, "{} is over the wrong field", case.name);
            let variables = <[&str; N]>::try_from(case.variables)
                .unwrap_or_else(|_| panic!("{} has the wrong variable count", case.name));

            let parse = |source: &str| -> Poly<N, P> {
                MultivariatePolynomial::parse(source, variables)
                    .unwrap_or_else(|e| panic!("{}: cannot parse {:?}: {}", case.name, source, e))
            };

            let system: Vec<Poly<N, P>> = case.system.iter().map(|s| parse(s)).collect();
            let mut expected: Vec<Poly<N, P>> = case.lex_basis.iter().map(|s| parse(s)).collect();

            let source = f4(&system, SOURCE).expect("within limits");

            expected.sort_by(|a, b| {
                TARGET.cmp(&b.leading_monomial(TARGET), &a.leading_monomial(TARGET))
            });

            for construction in [
                OperatorConstruction::PerColumn,
                OperatorConstruction::DeduplicatedBorder,
                OperatorConstruction::BatchedBorder,
            ] {
                for storage in [
                    OperatorStorage::Sparse,
                    OperatorStorage::Adaptive,
                    OperatorStorage::Dense,
                ] {
                    let options = FglmOptions::default()
                        .with_operator_construction(construction)
                        .with_operator_storage(storage);
                    let (converted, _) =
                        fglm_to_lex_with_options(&source, SOURCE, &options).expect("convertible");

                    assert_eq!(
                        converted, expected,
                        "{} over GF({}) under {:?} and {:?}: the conversion disagrees with \
                         Singular",
                        case.name, P, construction, storage
                    );
                }
            }
        }
    }

    /// Two-variable systems over GF(2^31 - 1), against Singular.
    #[test]
    fn test_two_variable_systems_agree_with_singular() {
        check::<2, 2147483647>(reference_bases::TWO_VARIABLE);
    }

    /// Three-variable systems over GF(2^31 - 1), against Singular.
    ///
    /// Includes cyclic-3, katsura-3, a system not in shape position, and a nonradical one.
    #[test]
    fn test_three_variable_systems_agree_with_singular() {
        check::<3, 2147483647>(reference_bases::THREE_VARIABLE);
    }

    /// Four-variable systems over GF(2^31 - 1), against Singular.
    ///
    /// katsura-4 and a planted system, the latter with a lex basis whose coefficients are large
    /// enough that agreeing on them by accident is not a possibility.
    #[test]
    fn test_four_variable_systems_agree_with_singular() {
        check::<4, 2147483647>(reference_bases::FOUR_VARIABLE);
    }

    /// The same algebra over GF(13) and GF(65537), against Singular.
    ///
    /// Singular's characteristic must be below 2^31, so it cannot check Zeebra at Goldilocks or
    /// above. The staircase and the quotient dimension are properties of the ideal rather than of
    /// the prime, so agreement here plus Zeebra's own cross-field agreement is what carries the
    /// external evidence to the fields Singular cannot reach. See §9.1 of the milestone document.
    #[test]
    fn test_smaller_fields_agree_with_singular() {
        check::<2, 13>(reference_bases::OVER_GF_13);
        check::<2, 65537>(reference_bases::OVER_GF_65537);
    }

    /// Every reference system gives the same quotient dimension at every prime it is stated over.
    ///
    /// The cross-field consistency the argument above rests on, checked rather than asserted: the
    /// four systems common to GF(13), GF(65537) and GF(2^31 - 1) must have identical quotient
    /// dimensions, since D is a property of the ideal's staircase.
    #[test]
    fn test_the_quotient_dimension_is_the_same_at_every_prime() {
        use crate::grobner::fglm::QuotientBasis;

        fn dimension<const P: u64>(system: &[&str]) -> usize {
            let polynomials: Vec<MultivariatePolynomial<2, PrimeFieldElement64<P>>> = system
                .iter()
                .map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap())
                .collect();
            let basis = f4(&polynomials, SOURCE).expect("within limits");
            QuotientBasis::new(&basis, SOURCE, usize::MAX)
                .expect("finite")
                .dimension()
        }

        for case in reference_bases::OVER_GF_13 {
            let small = dimension::<13>(case.system);
            let medium = dimension::<65537>(case.system);
            let large = dimension::<2147483647>(case.system);
            assert_eq!(
                (small, medium),
                (large, large),
                "{} has quotient dimension {} over GF(13), {} over GF(65537) and {} over \
                 GF(2^31 - 1)",
                case.name,
                small,
                medium,
                large
            );
        }
    }
}
