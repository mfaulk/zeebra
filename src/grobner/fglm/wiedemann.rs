//! Full-degree scalar recurrences yield candidates; operator evaluation certifies every relation.

use rand::{rngs::StdRng, SeedableRng};

use super::{
    checkpoint::{Krylov, Session},
    product_team::Products,
    shape::shape_relations_vanish_controlled,
    ConversionStrategy, DenseOperatorRule, FglmControl, FglmError, FglmOptions, FglmStage,
    FglmStatistics, OperatorConstruction, QuotientAlgebra, SAFE_POINT_STRIDE,
};
use crate::{
    berlekamp_massey, poly::PreparedDivisor, xgcd, FiniteField, Monomial, MonomialOrder,
    MultivariatePolynomial, Polynomial, UnivariatePolynomial,
};

/// The algorithm that returned a conversion result.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ConversionRoute {
    /// The complete lex monomial walk.
    #[default]
    Classical,
    /// Scalar Wiedemann with deterministically verified shape relations.
    Wiedemann,
}

/// Why the classical algorithm was used after considering scalar Wiedemann.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WiedemannFallback {
    /// Adaptive selection avoids quotients smaller than 128 dimensions.
    SmallQuotient,
    /// The last operator's stored cells plus unit columns exceed a quarter of a dense matrix.
    DenseOperator,
    /// The linear workspace allowance exceeds a cell or byte budget.
    WorkspaceBudget,
    /// No projection yielded a full-degree recurrence with invertible numerator.
    ///
    /// After one attempt, the last variable provably does not generate the quotient algebra: the
    /// projection's short recurrence annihilated 1, so `dim K[T]·1 < D` (#1264). After three, the
    /// projections may only have been unlucky; it is not a shape verdict either way.
    NonCyclicProjection,
    /// Reconstructed shape relations failed deterministic quotient-algebra evaluation.
    VerificationFailed,
}

/// Conservative allowance for moments, Krylov registers, polynomial arithmetic and verification.
/// Output polynomial maps and allocator overhead follow the classical budget's exclusions.
fn workspace_cells<const N: usize>(dimension: usize) -> Option<usize> {
    dimension
        .checked_add(1)?
        .checked_mul(N.checked_mul(4)?.checked_add(64)?)
}

/// The largest quotient dimension a conversion under `options` may enumerate.
///
/// `max_quotient_dimension` caps the classical walk, whose dense blocks are `O(D^2)`. A strategy
/// that may attempt Wiedemann can enumerate past it, up to the largest `D` whose linear workspace
/// allowance fits both span budgets — so the enumeration stays bounded by the budgets that bound
/// memory, and a quotient above the cap is only ever converted by Wiedemann (#1111).
pub(crate) fn dimension_ceiling<const N: usize, F: FiniteField>(options: &FglmOptions) -> usize {
    let cap = options.max_quotient_dimension;
    if options.conversion_strategy == ConversionStrategy::Classical || N == 0 {
        return cap;
    }
    let Some(per_dimension) = workspace_cells::<N>(0) else {
        return cap;
    };
    let cell_bytes = std::mem::size_of::<F>() + std::mem::size_of::<usize>();
    let rows = (options.max_span_entries / per_dimension)
        .min(options.max_span_bytes / cell_bytes / per_dimension);
    cap.max(rows.saturating_sub(1))
}

/// A Wiedemann conversion of `algebra`, `Ok(None)` if it was declined or every attempt failed, or
/// the stop `control` ordered at one of the attempts' safe points.
///
/// The control is the caller's and is not reset, so a classical fallback after `Ok(None)` polls
/// the same deadline this spent from.
///
/// A `session` holding a checkpoint starts inside the attempt it was taken in. The attempts before
/// it were rejected, so only their draws from the fixed seed are repeated.
pub(super) fn try_conversion<const N: usize, F: FiniteField>(
    algebra: &QuotientAlgebra<N, F>,
    source: &[MultivariatePolynomial<N, F>],
    options: &FglmOptions,
    control: &FglmControl<'_>,
    stats: &mut FglmStatistics,
    mut session: Option<&mut Session<'_, N, F>>,
) -> Result<Option<Vec<MultivariatePolynomial<N, F>>>, FglmError> {
    let d = algebra.dimension();
    if options.conversion_strategy == ConversionStrategy::Classical || N == 0 || d == 0 {
        return Ok(None);
    }
    if options.conversion_strategy == ConversionStrategy::Adaptive {
        if d < 128 {
            stats.wiedemann_fallback = Some(WiedemannFallback::SmallQuotient);
            return Ok(None);
        }
        let operator = algebra.operator(N - 1);
        let cost = operator
            .stored_cells()
            .saturating_add(operator.standard_columns());
        let declined = match options.dense_operator_rule {
            DenseOperatorRule::QuarterDense => cost > d.saturating_mul(d) / 4,
            DenseOperatorRule::OperationCount => operation_count_declines(
                d,
                N,
                cost,
                product_workers(options.wiedemann_workers, cost),
                border_workers(options),
            ),
        };
        if declined {
            stats.wiedemann_fallback = Some(WiedemannFallback::DenseOperator);
            return Ok(None);
        }
    }
    let Some((cells, bytes)) = workspace_cells::<N>(d)
        .and_then(|cells| {
            cells
                .checked_mul(std::mem::size_of::<F>() + std::mem::size_of::<usize>())
                .map(|b| (cells, b))
        })
        .filter(|(cells, bytes)| {
            *cells <= options.max_span_entries && *bytes <= options.max_span_bytes
        })
    else {
        stats.wiedemann_fallback = Some(WiedemannFallback::WorkspaceBudget);
        return Ok(None);
    };
    stats.memory.krylov_workspace_cells = cells;
    stats.memory.krylov_workspace_bytes = bytes;
    let mut rng = StdRng::seed_from_u64(0x368_f61a);
    let resume = match session.as_deref_mut() {
        Some(session) => session.resume_point(d)?,
        None => None,
    };
    if let Some(checkpoint) = resume {
        checkpoint.restore_counters(stats);
        for _ in 0..stats.wiedemann_attempts * d {
            F::random(&mut rng);
        }
    }
    let operator = algebra.operator(N - 1);
    let cells = operator.stored_cells() + operator.standard_columns();
    let workers = match control.parked_cells {
        None => product_workers(options.wiedemann_workers, cells),
        Some(gate) => options
            .wiedemann_workers
            .min(crate::grobner::f4::options::available_parallelism())
            .min(cells / gate)
            .max(1),
    };
    Products::new(operator, workers).run(control.parked_cells.is_some(), |products| {
        for attempt in stats.wiedemann_attempts..MAX_ATTEMPTS {
            control.poll(FglmStage::Wiedemann)?;
            stats.wiedemann_attempts += 1;
            let projection: Vec<F> = (0..d).map(|_| F::random(&mut rng)).collect();
            let (start, krylov) = match resume {
                Some(checkpoint) if checkpoint.attempt == attempt => {
                    (checkpoint.step, checkpoint.krylov.clone())
                }
                _ => (0, Krylov::new::<N>(projection)),
            };
            match reconstruct(
                algebra,
                source,
                start,
                krylov,
                options.measure_stages,
                products,
                control,
                stats,
                session.as_deref_mut(),
            )? {
                Ok(basis) => {
                    stats.conversion_route = ConversionRoute::Wiedemann;
                    stats.wiedemann_fallback = None;
                    return Ok(Some(basis));
                }
                Err(rejection) => {
                    stats.wiedemann_fallback = Some(rejection.reason);
                    if !rejection.retry {
                        break;
                    }
                }
            }
        }
        Ok(None)
    })
}

/// Whether [`DenseOperatorRule::OperationCount`] declines a last operator of `cells` stored cells
/// and unit columns on a quotient of dimension `d` in `variables` variables (#1233).
///
/// Both routes are counted in operations of length `d`, at one rate:
///
/// - Wiedemann applies the operator `2d` times for the sequence, shared over `team` members, and
///   `d` times to certify, counted on one thread though it has run on the team since #1828, so
///   the count overstates Wiedemann. A member is taken as half a thread (the sequence ran
///   6.3–7.3x faster on 8 and 5.2–7.9x on 16 at `d` = 4,096 and 8,192). So it costs
///   `cells · (1 + 4 / team)`, and `3 · cells` on one thread.
/// - The classical walk does `d^2 / 2` row operations (0.503–0.527 `d^2` on every dense row
///   measured) after building the other `variables - 1` operators. Those are credited at a
///   quarter of the last operator's cells each, shared over `border_workers`; the nine rows
///   measured paid 1.1 to 7 times that.
///
/// `docs/research/m42-w-dense-operator-rule.md` has the counts.
fn operation_count_declines(
    d: usize,
    variables: usize,
    cells: usize,
    team: usize,
    border_workers: usize,
) -> bool {
    let wide = |x: usize| u128::try_from(x).unwrap_or(u128::MAX);
    let (d, cells, team) = (wide(d), wide(cells), wide(team.max(1)));
    let border = wide(border_workers.max(1));
    let others = wide(variables.saturating_sub(1));
    let (passes, per) = if team < 2 { (3, 1) } else { (team + 4, team) };
    // Each side times `4 · border · per`, which is exact.
    let wiedemann = cells
        .saturating_mul(passes)
        .saturating_mul(border.saturating_mul(4));
    let walk = d
        .saturating_mul(d)
        .saturating_mul(border.saturating_mul(2))
        .saturating_mul(per);
    let other_operators = others.saturating_mul(cells).saturating_mul(per);
    wiedemann > walk.saturating_add(other_operators)
}

/// The team the classical route would build the other operators on.
fn border_workers(options: &FglmOptions) -> usize {
    if options.operator_construction == OperatorConstruction::BatchedBorder {
        options
            .border_batch
            .workers
            .clamp(1, crate::grobner::f4::options::available_parallelism())
    } else {
        1
    }
}

/// Scalar projections tried before the classical walk.
pub(super) const MAX_ATTEMPTS: usize = 3;

/// Why one scalar attempt returned no basis, and whether another projection could succeed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Rejection {
    reason: WiedemannFallback,
    /// False when the attempt proved that no projection can succeed.
    retry: bool,
}

impl From<WiedemannFallback> for Rejection {
    fn from(reason: WiedemannFallback) -> Self {
        Self {
            reason,
            retry: true,
        }
    }
}

/// One scalar attempt: the certified shape basis, why it was rejected, or the stop `control`
/// ordered at one of its safe points.
type Attempt<const N: usize, F> =
    Result<Result<Vec<MultivariatePolynomial<N, F>>, Rejection>, FglmError>;

/// The attempt from Krylov step `start`, where `krylov` holds the sequence's first `start` terms.
/// Its products run on the conversion team (#1779).
#[allow(clippy::too_many_arguments)]
fn reconstruct<const N: usize, F: FiniteField>(
    algebra: &QuotientAlgebra<N, F>,
    source: &[MultivariatePolynomial<N, F>],
    start: usize,
    mut krylov: Krylov<F>,
    measured: bool,
    products: &Products<'_, F>,
    control: &FglmControl<'_>,
    stats: &mut FglmStatistics,
    mut session: Option<&mut Session<'_, N, F>>,
) -> Attempt<N, F> {
    let mut clock = crate::grobner::f4::StageClock::new(measured);
    let d = algebra.dimension();
    let last = N - 1;
    let operator = algebra.operator(last);
    // Sparse coordinate classes make moment queries cheap when variables remain standard.
    let classes: Vec<Vec<(usize, F)>> = std::iter::once(algebra.one())
        .chain((0..last).map(|i| algebra.variable_class_in(source, i)))
        .map(|v| {
            v.into_iter()
                .enumerate()
                .filter(|(_, c)| !c.is_zero())
                .collect()
        })
        .collect();
    let cells = operator.stored_cells() + operator.standard_columns();

    let mut checkpoint = FIRST_CHECKPOINT;
    let checkpoint_limit = checkpoint_limit(d, cells);
    // A resumed sequence has passed every early-stop checkpoint up to its length.
    while checkpoint <= start && checkpoint <= checkpoint_limit && checkpoint < 2 * d {
        checkpoint *= 2;
    }
    for k in start..2 * d {
        if let Some(session) = session.as_deref_mut() {
            // This iteration's closure test can stop too, so its state is captured on entry.
            if k + 1 == checkpoint {
                session.capture(k, &krylov, stats);
            }
            session.write_if_due(k, &krylov, stats)?;
        }
        if k.is_multiple_of(SAFE_POINT_STRIDE) {
            if let Err(stop) = control.poll(FglmStage::Wiedemann) {
                if let Some(session) = session.as_deref_mut() {
                    session.capture(k, &krylov, stats);
                }
                stats.timings.scalar_sequence += clock.lap();
                return Err(stop);
            }
        }
        let dot = |class: &[(usize, F)]| {
            class
                .iter()
                .map(|(j, c)| krylov.projection[*j] * *c)
                .fold(F::zero(), |a, b| a + b)
        };
        let term = dot(&classes[0]);
        krylov.sequence.push(term);
        if k < d {
            for (values, class) in krylov.moments.iter_mut().zip(&classes[1..]) {
                values.push(dot(class));
            }
        }
        if k + 1 == checkpoint && checkpoint <= checkpoint_limit && k + 1 < 2 * d {
            checkpoint *= 2;
            stats.timings.scalar_sequence += clock.lap();
            let candidate = stable_prefix_recurrence(&krylov.sequence, d, &krylov.tested, stats);
            let closed = match &candidate {
                Some(p) => annihilates_one(algebra, p, products, control, stats)?,
                None => false,
            };
            stats.timings.scalar_reconstruction += clock.lap();
            if closed {
                return Ok(Err(Rejection {
                    reason: WiedemannFallback::NonCyclicProjection,
                    retry: false,
                }));
            }
            if let Some(p) = candidate {
                krylov.tested = p;
            }
        }
        if k + 1 < 2 * d {
            krylov.projection = products.transpose(&krylov.projection);
            stats.wiedemann_products += 1;
        }
    }
    stats.timings.scalar_sequence += clock.lap();
    // A checkpoint can supply moments that did not come from this operator.
    let use_moments = control.moment_certificate && start == 0 && session.is_none();
    if let Some(session) = session {
        session.capture(2 * d, &krylov, stats);
        session.write_if_due(2 * d, &krylov, stats)?;
    }
    let Krylov {
        sequence, moments, ..
    } = krylov;
    control.poll(FglmStage::Wiedemann)?;
    let p = berlekamp_massey(&sequence);
    if p.len() != d + 1 {
        // The recurrence of u·T^k·1 divides the minimal polynomial of 1 under T. If it
        // annihilates 1, then dim K[T]·1 = deg p < D and no projection can do better.
        let closed = if p.len() <= d {
            annihilates_one(algebra, &p, products, control, stats)
        } else {
            Ok(false)
        };
        stats.timings.scalar_reconstruction += clock.lap();
        return Ok(Err(Rejection {
            reason: WiedemannFallback::NonCyclicProjection,
            retry: !closed?,
        }));
    }
    let reconstructed = (|| {
        let modulus = UnivariatePolynomial::new(&p);
        let mut result = vec![shape_relation(last, last, &p)];
        if last > 0 {
            let numerator = numerator_for(&p, &sequence);
            let (gcd, _, inverse) = xgcd(&modulus, &UnivariatePolynomial::new(&numerator));
            if !gcd.is_one() {
                return Err(WiedemannFallback::NonCyclicProjection);
            }
            // Every product below has fewer than 2d coefficients, so one reciprocal serves them all.
            let reducer = PreparedDivisor::new(&modulus, d);
            for (variable, values) in moments.iter().enumerate() {
                let num = UnivariatePolynomial::new(&numerator_for(&p, values));
                let h = reducer.rem(&(&num * &inverse));
                let coefficients: Vec<_> = h.coefficients().iter().map(|c| -*c).collect();
                result.push(shape_relation(variable, last, &coefficients));
            }
        }
        Ok(result)
    })();
    stats.timings.scalar_reconstruction += clock.lap();
    let mut result = match reconstructed {
        Ok(result) => result,
        Err(reason) => return Ok(Err(reason.into())),
    };
    control.poll(FglmStage::Wiedemann)?;
    let certified = if use_moments {
        certify_moments(d, &result, &sequence, &moments, control)
    } else {
        certify(algebra, source, &result, control, products)
    };
    stats.timings.scalar_certificate += clock.lap();
    if !certified? {
        return Ok(Err(WiedemannFallback::VerificationFailed.into()));
    }
    let lex = MonomialOrder::Lexicographic;
    crate::sorting::sort_by_monomial_descending(&mut result, lex, |p| p.leading_monomial(lex));
    Ok(Ok(result))
}

/// Operator cells each member of the product's team must have before another member is added:
/// below twice this, the transpose product stays on the calling thread (#1779).
///
/// A member is a thread spawned per product, tens of microseconds, against about 1.5 ns a cell.
/// Measured on an M-series laptop under load with `transpose_team_timing` (a development figure,
/// not a bench-host one): 107 thousand cells ran 2.0x faster on 4 members, 534 thousand (the
/// Poseidon2 R_P = 2 operator's size) 3.9x on 8, and 1.4 million 5.4x on 14; more members than
/// one per 25–50 thousand cells gave the gain back.
pub(super) const CELLS_PER_WORKER: usize = 50_000;

/// The team one product over `cells` runs on, for `requested` workers. The classical walk's
/// dependence stage sizes its two teams by the same rule.
pub(super) fn product_workers(requested: usize, cells: usize) -> usize {
    requested
        .min(crate::grobner::f4::options::available_parallelism())
        .min(cells / CellsPerWorker::get().max(1))
        .max(1)
}

/// [`CELLS_PER_WORKER`], which a test may lower on its own thread to put a small operator's
/// products on a team.
pub(super) struct CellsPerWorker;

#[cfg(not(test))]
impl CellsPerWorker {
    pub(super) fn get() -> usize {
        CELLS_PER_WORKER
    }
}

#[cfg(test)]
thread_local! {
    static CELLS_PER_WORKER_OVERRIDE: std::cell::Cell<usize> = const { std::cell::Cell::new(CELLS_PER_WORKER) };
}

#[cfg(test)]
impl CellsPerWorker {
    pub(super) fn get() -> usize {
        CELLS_PER_WORKER_OVERRIDE.get()
    }

    /// Sets the figure on this thread until the guard drops.
    pub(super) fn set(cells: usize) -> impl Drop {
        struct Restore(usize);
        impl Drop for Restore {
            fn drop(&mut self) {
                CELLS_PER_WORKER_OVERRIDE.set(self.0);
            }
        }
        Restore(CELLS_PER_WORKER_OVERRIDE.replace(cells))
    }
}

/// Sequence length of the first early-stop checkpoint; later ones double it (#1274).
const FIRST_CHECKPOINT: usize = 64;

/// The prefix recurrences may cost at most this fraction's reciprocal of the sequence's products.
const PREFIX_WORK_SHARE: usize = 50;

/// The longest checkpoint whose prefix recurrences stay within `1 / PREFIX_WORK_SHARE` of the
/// sequence's `2D · cells` product work, pricing the doubling runs up to `k` at the classical
/// Berlekamp–Massey's `k² / 3` (half-GCD runs are cheaper). On a shape row's operator, about
/// `1.2 D` cells, a classical run costs as much per term as a product does, and unbudgeted
/// checkpoints made the conversion 1.16–1.27x slower.
fn checkpoint_limit(d: usize, cells: usize) -> usize {
    let work = 6u128 * d as u128 * cells as u128 / PREFIX_WORK_SHARE as u128;
    work.isqrt().try_into().unwrap_or(usize::MAX)
}

/// Terms a prefix's recurrence must predict past the `2L` that determine it before its closure is
/// worth `L` products. The closure, not this window, is the certificate.
const STABLE_WINDOW: usize = 16;

/// The prefix's minimal recurrence, if it is shorter than `d`, has predicted `STABLE_WINDOW`
/// terms past `2L`, and is not the one whose closure already failed.
fn stable_prefix_recurrence<F: FiniteField>(
    prefix: &[F],
    d: usize,
    tested: &[F],
    stats: &mut FglmStatistics,
) -> Option<Vec<F>> {
    stats.wiedemann_prefix_recurrences += 1;
    let p = berlekamp_massey(prefix);
    let complexity = p.len() - 1;
    (complexity < d && 2 * complexity + STABLE_WINDOW <= prefix.len() && p != tested).then_some(p)
}

/// Whether `p(T)·1 = 0` for the last operator `T`, by Horner's rule in `deg p` products.
///
/// The zero projection's recurrence `p = 1` is never closed, since `1 ≠ 0` in a nonzero quotient.
/// The products run on the conversion team (#1828).
fn annihilates_one<const N: usize, F: FiniteField>(
    algebra: &QuotientAlgebra<N, F>,
    p: &[F],
    products: &Products<'_, F>,
    control: &FglmControl<'_>,
    stats: &mut FglmStatistics,
) -> Result<bool, FglmError> {
    let one = algebra.one();
    let Some((&lead, rest)) = p.split_last() else {
        return Ok(false);
    };
    let mut w: Vec<F> = one.iter().map(|x| lead * *x).collect();
    for (i, c) in rest.iter().rev().enumerate() {
        if i.is_multiple_of(SAFE_POINT_STRIDE) {
            control.poll(FglmStage::Wiedemann)?;
        }
        w = products.forward(&w);
        stats.wiedemann_products += 1;
        if !c.is_zero() {
            for (slot, x) in w.iter_mut().zip(&one) {
                *slot += *c * *x;
            }
        }
    }
    Ok(w.iter().all(|x| x.is_zero()))
}

/// For moments s_k, [p(t) sum s_k t^(-k-1)]_+ has degree below deg(p).
///
/// Coefficient j is `sum_k p[j+1+k] s_k`, a correlation, so it is read off one product of the
/// reversed recurrence with the first `deg p` moments: coefficient `deg p - 1 - j` of that product.
fn numerator_for<F: FiniteField>(p: &[F], moments: &[F]) -> Vec<F> {
    let d = p.len() - 1;
    let reversed: Vec<F> = p.iter().rev().copied().collect();
    let product = &UnivariatePolynomial::new(&reversed) * &UnivariatePolynomial::new(&moments[..d]);
    let coefficients = product.coefficients();
    (0..d)
        .map(|j| coefficients.get(d - 1 - j).copied().unwrap_or(F::zero()))
        .collect()
}

/// The quadratic definition [`numerator_for`] replaces, kept as its differential oracle.
#[cfg(test)]
fn numerator_for_classical<F: FiniteField>(p: &[F], moments: &[F]) -> Vec<F> {
    let d = p.len() - 1;
    (0..d)
        .map(|j| {
            (j + 1..=d)
                .map(|i| p[i] * moments[i - j - 1])
                .fold(F::zero(), |a, b| a + b)
        })
        .collect()
}

fn shape_relation<const N: usize, F: FiniteField>(
    variable: usize,
    last: usize,
    coefficients: &[F],
) -> MultivariatePolynomial<N, F> {
    let mut terms: Vec<_> = coefficients
        .iter()
        .enumerate()
        .filter(|(_, c)| !c.is_zero())
        .map(|(k, c)| (Monomial::univariate(last, k as u32), *c))
        .collect();
    if variable != last {
        terms.push((Monomial::univariate(variable, 1), F::one()));
    }
    MultivariatePolynomial::new(&terms)
}

fn has_shape<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    d: usize,
) -> bool {
    let last = N - 1;
    basis.len() == N
        && basis.iter().enumerate().all(|(at, p)| {
            let (variable, exponent) = if at == 0 { (last, d) } else { (at - 1, 1) };
            let lead = Monomial::univariate(variable, exponent as u32);
            p.leading_monomial(MonomialOrder::Lexicographic) == lead
                && p.terms().get(&lead) == Some(&F::one())
        })
}

/// Requires fresh operator moments and a degree-D minimal recurrence on the 2D samples.
/// The rows u T^k for k < D are independent, since a dependence would give a shorter
/// recurrence on those samples. Testing all D row evaluations therefore detects every
/// nonzero quotient residual, including for nonradical algebras.
fn certify_moments<const N: usize, F: FiniteField>(
    d: usize,
    basis: &[MultivariatePolynomial<N, F>],
    sequence: &[F],
    moments: &[Vec<F>],
    control: &FglmControl<'_>,
) -> Result<bool, FglmError> {
    if !has_shape(basis, d) {
        return Ok(false);
    }
    let samples = UnivariatePolynomial::new(sequence);
    for (at, relation) in basis.iter().enumerate() {
        control.poll(FglmStage::Wiedemann)?;
        // Read the emitted relation itself. Its reversed univariate part times the
        // sequence has coefficient D+k equal to sum_j c_j s[k+j].
        let mut reversed = vec![F::zero(); d + 1];
        for (m, c) in relation.terms() {
            if at > 0 && *m == Monomial::univariate(at - 1, 1) {
                continue;
            }
            let exps = m.exponents();
            let j = exps[N - 1] as usize;
            if exps[..N - 1].iter().any(|&e| e != 0) || j > d || (at > 0 && j == d) {
                return Ok(false);
            }
            reversed[d - j] = *c;
        }
        let product = &UnivariatePolynomial::new(&reversed) * &samples;
        for k in 0..d {
            let value = product
                .coefficients()
                .get(d + k)
                .copied()
                .unwrap_or_else(F::zero);
            let expected = if at == 0 {
                F::zero()
            } else {
                -moments[at - 1][k]
            };
            if value != expected {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Membership plus these leading monomials gives the source quotient dimension, proving a basis.
/// The membership test's products run on the conversion team, as the sequence's do (#1828).
fn certify<const N: usize, F: FiniteField>(
    algebra: &QuotientAlgebra<N, F>,
    source: &[MultivariatePolynomial<N, F>],
    basis: &[MultivariatePolynomial<N, F>],
    control: &FglmControl<'_>,
    products: &Products<'_, F>,
) -> Result<bool, FglmError> {
    if !has_shape(basis, algebra.dimension()) {
        return Ok(false);
    }
    shape_relations_vanish_controlled(
        algebra,
        source,
        basis,
        N - 1,
        control,
        FglmStage::Wiedemann,
        products,
    )
}

#[cfg(test)]
mod tests {
    use super::{
        certify, certify_moments, dimension_ceiling, numerator_for, numerator_for_classical,
        reconstruct, try_conversion, ConversionStrategy, Krylov, WiedemannFallback,
    };
    use crate::grobner::FglmStatistics;
    use crate::{
        fields::Zp13 as F,
        grobner::{
            f4,
            fglm::{FglmControl, FglmOptions, QuotientAlgebra},
        },
        FiniteField, MonomialOrder, MultivariatePolynomial, One, Zero,
    };

    // The enumeration ceiling is the largest D whose linear workspace fits both span budgets.
    #[test]
    fn dimension_ceiling_is_the_workspace_budget_inverse() {
        type P = crate::fields::Zp2147483647;
        let recommended = FglmOptions::recommended();
        // (D + 1) * (4 * 14 + 64) <= 20,000,000 cells, and the 320 MB byte budget at 16 bytes a
        // cell admits the same 20,000,000.
        assert_eq!(dimension_ceiling::<14, P>(&recommended), 166_665);
        let classical = FglmOptions {
            conversion_strategy: ConversionStrategy::Classical,
            ..recommended
        };
        assert_eq!(dimension_ceiling::<14, P>(&classical), 4_096);
        // A cap above what the workspace admits is never lowered.
        let tight = FglmOptions {
            max_span_entries: 1_000,
            ..recommended
        };
        assert_eq!(dimension_ceiling::<14, P>(&tight), 4_096);
        assert_eq!(
            dimension_ceiling::<14, P>(&FglmOptions {
                max_quotient_dimension: 0,
                ..tight
            }),
            7
        );
    }

    // Rational numerators reconstruct a shifted moment series modulo its recurrence polynomial.
    #[test]
    fn numerator_agrees_with_the_shift_identity() {
        let p = [F::new(2), F::new(3), F::one()];
        let sequence = [
            F::new(5),
            F::new(7),
            -(F::new(2) * F::new(5) + F::new(3) * F::new(7)),
        ];
        assert_eq!(numerator_for(&p, &sequence), vec![F::new(9), F::new(5)]);
        assert_eq!(
            numerator_for(&p, &sequence[1..]),
            vec![-F::new(10), F::new(7)]
        );
    }

    // The product-based numerator equals the quadratic correlation on both sides of Karatsuba's base case.
    #[test]
    fn numerator_matches_the_classical_correlation() {
        use rand::{rngs::StdRng, SeedableRng};
        type W = crate::fields::Zp2147483647;
        let mut rng = StdRng::seed_from_u64(806);
        for d in [1, 2, 3, 17, 64, 65, 300, 1025] {
            let mut p: Vec<W> = (0..d).map(|_| W::random(&mut rng)).collect();
            p.push(W::one());
            if d % 2 == 1 {
                p[0] = W::zero();
            }
            let moments: Vec<W> = (0..2 * d).map(|_| W::random(&mut rng)).collect();
            assert_eq!(
                numerator_for(&p, &moments),
                numerator_for_classical(&p, &moments),
                "d = {d}"
            );
            let sparse = vec![W::zero(); d];
            assert_eq!(numerator_for(&p, &sparse), vec![W::zero(); d]);
        }
    }

    // Certification rejects a corrupted relation even when the leading shape is unchanged.
    #[test]
    fn independent_certification_rejects_tampering() {
        let order = MonomialOrder::GradedReverseLexicographic;
        let source: Vec<MultivariatePolynomial<2, F>> = ["x-y", "y^3-1"]
            .iter()
            .map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap())
            .collect();
        let source = f4(&source, order).unwrap();
        let algebra = QuotientAlgebra::new(&source, order, &FglmOptions::recommended()).unwrap();
        let mut result = reconstruct(
            &algebra,
            algebra.source_basis(),
            0,
            Krylov::new::<2>(vec![F::one(), F::new(2), F::new(3)]),
            false,
            &super::Products::new(algebra.operator(1), 1),
            &FglmControl::unlimited(),
            &mut FglmStatistics::default(),
            None,
        )
        .unwrap()
        .unwrap();
        let unlimited = FglmControl::unlimited();
        assert!(certify(
            &algebra,
            algebra.source_basis(),
            &{
                let mut v = result.clone();
                v.reverse();
                v
            },
            &unlimited,
            &super::Products::new(algebra.operator(1), 1)
        )
        .unwrap());
        let constant = MultivariatePolynomial::parse("1", ["x", "y"]).unwrap();
        result[0] = &result[0] + &constant;
        result.reverse();
        assert!(!certify(
            &algebra,
            algebra.source_basis(),
            &result,
            &unlimited,
            &super::Products::new(algebra.operator(1), 1)
        )
        .unwrap());
        assert!(reconstruct(
            &algebra,
            algebra.source_basis(),
            0,
            Krylov::new::<2>(vec![F::zero(); 3]),
            false,
            &super::Products::new(algebra.operator(1), 1),
            &unlimited,
            &mut FglmStatistics::default(),
            None,
        )
        .unwrap()
        .is_err());
    }

    #[test]
    fn moments_check_the_emitted_coefficients_and_minimal_factor() {
        let algebra = algebra2(&["x-y", "y^3-1"]);
        let control = FglmControl::unlimited();
        let sequence = [1, 2, 3, 1, 2, 3].map(F::new);
        let moments = [sequence[1..4].to_vec()];
        for (p, q, valid) in [
            ("y^3-1", "x-y", true),
            ("y^3-1", "x-y+1", false),
            ("y^3-1", "x-y+y^2", false),
            // Swap the factor y-1 for y+1, keeping degree and leading term.
            ("y^3+2*y^2+2*y+1", "x-y", false),
            ("y^3-1", "2*x-2*y", false),
        ] {
            let basis = [p, q].map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap());
            assert_eq!(
                certify(
                    &algebra,
                    algebra.source_basis(),
                    &basis,
                    &control,
                    &super::Products::new(algebra.operator(1), 1)
                )
                .unwrap(),
                valid
            );
            assert_eq!(
                certify_moments(3, &basis, &sequence, &moments, &control).unwrap(),
                valid
            );
        }
    }

    #[test]
    fn resumed_corrupt_moments_still_fail_independent_verification() {
        let algebra = algebra2(&["x-y", "y^3-1"]);
        let mut state = Krylov::new::<2>(vec![F::one(); 3]);
        state.sequence = [1, 2, 3, 1, 2, 3].map(F::new).to_vec();
        state.moments[0] = vec![F::zero(); 3];
        for control in [
            FglmControl::unlimited().without_moment_certificate(),
            FglmControl::unlimited(),
        ] {
            let failure = reconstruct(
                &algebra,
                algebra.source_basis(),
                6,
                state.clone(),
                false,
                &super::Products::new(algebra.operator(1), 1),
                &control,
                &mut FglmStatistics::default(),
                None,
            )
            .unwrap()
            .unwrap_err();
            assert_eq!(failure.reason, WiedemannFallback::VerificationFailed);
        }
    }

    #[test]
    fn fresh_moments_match_forward_evaluation_with_nilpotents() {
        for source in [["x-y^2", "y^3"], ["x^2", "y^2"]] {
            let algebra = algebra2(&source);
            let options = FglmOptions {
                conversion_strategy: ConversionStrategy::Wiedemann,
                ..FglmOptions::recommended()
            };
            let run = |control| {
                let mut stats = FglmStatistics::default();
                let result = try_conversion(
                    &algebra,
                    algebra.source_basis(),
                    &options,
                    &control,
                    &mut stats,
                    None,
                )
                .unwrap();
                (result, stats.wiedemann_fallback)
            };
            let forward = || FglmControl::unlimited().without_moment_certificate();
            let expected = run(forward().without_parked_products());
            assert_eq!(expected.0.is_some(), algebra.dimension() == 3);
            assert_eq!(run(forward().with_parked_products(1)), expected);
            assert_eq!(
                run(FglmControl::unlimited().without_parked_products()),
                expected
            );
            assert_eq!(run(FglmControl::unlimited()), expected);
        }
    }

    fn algebra2(polys: &[&str]) -> QuotientAlgebra<2, F> {
        let order = MonomialOrder::GradedReverseLexicographic;
        let source: Vec<MultivariatePolynomial<2, F>> = polys
            .iter()
            .map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap())
            .collect();
        let source = f4(&source, order).unwrap();
        QuotientAlgebra::new(&source, order, &FglmOptions::recommended()).unwrap()
    }

    // #1264: y has a degree-2 minimal polynomial on a 4-dimensional quotient, so a short
    // recurrence that annihilates 1 is a final verdict, reached in one attempt.
    #[test]
    fn a_closed_short_recurrence_certifies_a_derogatory_operator() {
        let algebra = algebra2(&["x^2 - 1", "y^2 - 1"]);
        let mut stats = FglmStatistics::default();
        let rejection = reconstruct(
            &algebra,
            algebra.source_basis(),
            0,
            Krylov::new::<2>(vec![F::one(), F::new(2), F::new(3), F::new(5)]),
            false,
            &super::Products::new(algebra.operator(1), 1),
            &FglmControl::unlimited(),
            &mut stats,
            None,
        )
        .unwrap()
        .unwrap_err();
        assert_eq!(rejection.reason, WiedemannFallback::NonCyclicProjection);
        assert!(!rejection.retry, "the Krylov space of 1 closed below D");
        // 2D - 1 transpose products for the sequence, m = 2 forward products for the closure.
        assert_eq!(stats.wiedemann_products, 7 + 2);

        let options = FglmOptions {
            conversion_strategy: ConversionStrategy::Wiedemann,
            ..FglmOptions::recommended()
        };
        let mut stats = FglmStatistics::default();
        let converted = try_conversion(
            &algebra,
            algebra.source_basis(),
            &options,
            &FglmControl::unlimited(),
            &mut stats,
            None,
        )
        .unwrap();
        assert!(converted.is_none());
        assert_eq!(stats.wiedemann_attempts, 1);
        assert_eq!(
            stats.wiedemann_fallback,
            Some(WiedemannFallback::NonCyclicProjection)
        );
    }

    // #1274: y^2 = 1 on a 200-dimensional quotient. The prefix recurrence is stable by the first
    // checkpoint, so the closure runs there and the sequence stops long before 2D - 1 products.
    #[test]
    fn a_stable_prefix_recurrence_stops_the_sequence_early() {
        let algebra = algebra2(&["x^100 - 1", "y^2 - 1"]);
        assert_eq!(algebra.dimension(), 200);
        let mut stats = FglmStatistics::default();
        let projection: Vec<F> = (0..200u64).map(|i| F::new(i * 7 + 1)).collect();
        let rejection = reconstruct(
            &algebra,
            algebra.source_basis(),
            0,
            Krylov::new::<2>(projection),
            false,
            &super::Products::new(algebra.operator(1), 1),
            &FglmControl::unlimited(),
            &mut stats,
            None,
        )
        .unwrap()
        .unwrap_err();
        assert_eq!(rejection.reason, WiedemannFallback::NonCyclicProjection);
        assert!(!rejection.retry);
        // 63 transpose products reach the 64-term checkpoint, and the closure costs m = 2.
        assert_eq!(stats.wiedemann_products, 63 + 2);
        assert_eq!(stats.wiedemann_prefix_recurrences, 1);
    }

    // A shape row's prefixes have full complexity, so no checkpoint tests closure and the
    // sequence runs to 2D terms as before; only the prefix recurrences are extra work.
    #[test]
    fn a_shape_row_runs_the_whole_sequence() {
        type W = crate::fields::Zp2147483647;
        let order = MonomialOrder::GradedReverseLexicographic;
        let source: Vec<MultivariatePolynomial<2, W>> = ["x - y^2", "y^200 - y - 1"]
            .iter()
            .map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap())
            .collect();
        let source = f4(&source, order).unwrap();
        let algebra = QuotientAlgebra::new(&source, order, &FglmOptions::recommended()).unwrap();
        assert_eq!(algebra.dimension(), 200);
        let options = FglmOptions {
            conversion_strategy: ConversionStrategy::Wiedemann,
            ..FglmOptions::recommended()
        };
        let mut stats = FglmStatistics::default();
        let converted = try_conversion(
            &algebra,
            algebra.source_basis(),
            &options,
            &FglmControl::unlimited(),
            &mut stats,
            None,
        )
        .unwrap();
        assert!(converted.is_some());
        assert_eq!(stats.wiedemann_attempts, 1);
        assert_eq!(stats.wiedemann_products, 2 * 200 - 1);
        // About 400 operator cells budget prefix runs up to k = 69: only the 64-term checkpoint.
        assert_eq!(stats.wiedemann_prefix_recurrences, 1);
    }

    // #1233: the operation count keeps a chain operator, declines Katsura's and the planted
    // quadratic's on one thread beside sixteen border workers, and keeps Katsura's on a team or
    // beside one border worker.
    #[test]
    fn the_operation_count_weighs_the_team_and_the_other_operators() {
        use super::operation_count_declines as declines;
        // (D, N, c): Katsura-11 and -12 from #1017's counts, Katsura-13 as #1233 measured it.
        for (d, n, c) in [
            (1_024, 11, 315_755),
            (2_048, 12, 1_245_117),
            (4_096, 13, 4_887_884),
        ] {
            assert!(d * d / 4 < c, "the quarter rule declines D = {d}");
            assert!(declines(d, n, c, 1, 16), "D = {d}, one thread");
            assert!(!declines(d, n, c, 8, 16), "D = {d}, a team of 8");
            assert!(!declines(d, n, c, 16, 16), "D = {d}, a team of 16");
            assert!(!declines(d, n, c, 1, 1), "D = {d}, one border worker");
        }
        // `pquad-10-1` (c / D^2 = 0.247), which the quarter rule sends to Wiedemann at a regret of
        // 1.39 (#1017).
        assert!(declines(1_024, 10, 258_789, 1, 16));
        // A chain: one cell a column.
        assert!(!declines(4_096, 4, 4_096, 1, 16));
        // A larger team, fewer border workers or a sparser operator never turns a kept operator
        // into a declined one.
        for c in (0..=16).map(|i| i * 1_024 * 64) {
            for (team, border) in [(1, 16), (2, 16), (4, 8), (8, 8), (16, 1)] {
                if !declines(1_024, 11, c, team, border) {
                    assert!(!declines(1_024, 11, c, team * 2, border));
                    assert!(!declines(1_024, 11, c, team, (border / 2).max(1)));
                    assert!(!declines(1_024, 11, c / 2, team, border));
                }
            }
        }
        // A dense operator at D = 2^21 is declined, and counts at the top of `usize` saturate.
        assert!(declines(1 << 21, 2, 1 << 42, 1, 16));
        let _ = declines(usize::MAX, usize::MAX, usize::MAX, usize::MAX, usize::MAX);
    }

    // #1233: on Katsura-8 (D = 128) the quarter rule declines the last operator and the operation
    // count beside one border worker keeps it, `recommended()` ships the count, and both
    // rules and both forced routes return one lex basis.
    #[test]
    fn the_dense_operator_rule_changes_the_route_and_not_the_basis() {
        use crate::grobner::benchmark_systems::katsura;
        use crate::grobner::fglm::{
            fglm_to_lex_with_options, BorderBatch, ConversionRoute, DenseOperatorRule,
        };
        type W = crate::fields::Zp2147483647;
        assert_eq!(
            FglmOptions::recommended().dense_operator_rule,
            DenseOperatorRule::OperationCount
        );
        for classical in [FglmOptions::unbounded(), FglmOptions::baseline()] {
            assert_eq!(
                classical.dense_operator_rule,
                DenseOperatorRule::QuarterDense
            );
        }
        let order = MonomialOrder::GradedReverseLexicographic;
        let source = f4(&katsura::<8, W>(), order).unwrap();
        let run = |strategy, rule| {
            let options = FglmOptions {
                conversion_strategy: strategy,
                border_batch: BorderBatch::recommended().with_workers(1),
                ..FglmOptions::recommended()
            }
            .with_dense_operator_rule(rule);
            fglm_to_lex_with_options(&source, order, &options).unwrap()
        };
        let quarter = DenseOperatorRule::QuarterDense;
        let counted = DenseOperatorRule::OperationCount;
        let (shipped, stats) = run(ConversionStrategy::Adaptive, quarter);
        assert_eq!(stats.quotient_dimension, 128);
        assert_eq!(stats.conversion_route, ConversionRoute::Classical);
        assert_eq!(
            stats.wiedemann_fallback,
            Some(WiedemannFallback::DenseOperator)
        );
        assert_eq!(stats.operators_built, 8);
        let (kept, stats) = run(ConversionStrategy::Adaptive, counted);
        assert_eq!(stats.conversion_route, ConversionRoute::Wiedemann);
        assert_eq!(stats.wiedemann_fallback, None);
        assert_eq!(stats.operators_built, 1);
        assert_eq!(kept, shipped);
        for (strategy, route) in [
            (ConversionStrategy::Classical, ConversionRoute::Classical),
            (ConversionStrategy::Wiedemann, ConversionRoute::Wiedemann),
        ] {
            for rule in [quarter, counted] {
                let (forced, stats) = run(strategy, rule);
                assert_eq!(stats.conversion_route, route);
                assert_eq!(forced, shipped, "{strategy:?} under {rule:?}");
            }
        }
    }

    // #1779: with the gate lowered so every product runs on the team, the lex basis and every
    // counter are those of one worker; at the shipped gate this small operator spawns nothing.
    #[test]
    fn the_sequence_on_a_team_is_the_serial_sequence() {
        use crate::grobner::f4::options::available_parallelism;
        use crate::grobner::fglm::{BorderBatch, ConversionRoute};
        use crate::util::team::census::Census;
        type W = crate::fields::Zp2147483647;
        let order = MonomialOrder::GradedReverseLexicographic;
        let source: Vec<MultivariatePolynomial<3, W>> =
            ["x - y^2 + z", "z - y^3 - 2", "y^150 - y - 1"]
                .iter()
                .map(|s| MultivariatePolynomial::parse(s, ["x", "z", "y"]).unwrap())
                .collect();
        let source = f4(&source, order).unwrap();
        // One border-batch worker, so the census counts only the sequence's teams.
        let options = FglmOptions {
            conversion_strategy: ConversionStrategy::Wiedemann,
            border_batch: BorderBatch::recommended().with_workers(1),
            ..FglmOptions::recommended()
        };
        let run = |workers: usize, cells_per_worker: usize| {
            let _gate = super::CellsPerWorker::set(cells_per_worker);
            let census = Census::arm(std::time::Duration::ZERO);
            // The per-product team, which the default control replaces with a parked one.
            let (lex, stats) = crate::grobner::fglm::fglm_to_lex_with_control(
                &source,
                order,
                &options.with_wiedemann_workers(workers),
                &FglmControl::unlimited().without_parked_products(),
            );
            (lex.unwrap(), stats, census.spawned())
        };
        let (serial, serial_stats, spawned) = run(1, 1);
        assert_eq!(serial_stats.conversion_route, ConversionRoute::Wiedemann);
        assert_eq!(serial_stats.quotient_dimension, 150);
        assert_eq!(spawned, 0);
        for workers in [2, 3, 16] {
            let (lex, stats, spawned) = run(workers, 1);
            assert_eq!(lex, serial, "{workers} workers");
            assert_eq!(stats, serial_stats, "{workers} workers");
            if available_parallelism() > 1 {
                assert!(
                    spawned >= stats.wiedemann_products,
                    "{workers} workers: {spawned} threads for {} products",
                    stats.wiedemann_products
                );
            }
        }
        for (workers, gate) in [(1, 1), (2, 1), (3, 1), (8, usize::MAX)] {
            let census = Census::arm(std::time::Duration::ZERO);
            let (result, stats) = crate::grobner::fglm::fglm_to_lex_with_control(
                &source,
                order,
                &options.with_wiedemann_workers(workers),
                &FglmControl::unlimited().with_parked_products(gate),
            );
            assert_eq!(result.unwrap(), serial);
            assert_eq!(stats, serial_stats);
            let expected = if gate == 1 {
                workers.min(available_parallelism()) - 1
            } else {
                0
            };
            assert_eq!(census.spawned(), expected);
            assert_eq!(census.live(), 0);
        }
        let (lex, stats, spawned) = run(16, super::CELLS_PER_WORKER);
        assert_eq!((lex, stats, spawned), (serial, serial_stats, 0));
    }

    // #1828: the certificate's forward products run on the sequence's team. The lex basis, every
    // counter and the route are one worker's at 1, 2, 4 and 8, on a shape row and on a row not in
    // shape position, and a tampered relation fails the certificate at every count.
    #[test]
    fn the_certificate_on_a_team_is_the_serial_certificate() {
        use crate::grobner::f4::options::available_parallelism;
        use crate::grobner::fglm::{fglm_to_lex_with_options, BorderBatch, ConversionRoute};
        use crate::util::team::census::Census;
        type W = crate::fields::Zp2147483647;
        let order = MonomialOrder::GradedReverseLexicographic;
        let parse = |system: &[&str]| -> Vec<MultivariatePolynomial<3, W>> {
            let system: Vec<_> = system
                .iter()
                .map(|s| MultivariatePolynomial::parse(s, ["x", "z", "y"]).unwrap())
                .collect();
            f4(&system, order).unwrap()
        };
        let shape = parse(&["x - y^2 + z", "z - y^3 - 2", "y^150 - y - 1"]);
        // y^2 = 1 on a 200-dimensional quotient: y does not separate, so no shape basis.
        let derogatory = parse(&["x^100 - 1", "z - x", "y^2 - 1"]);
        // The census counts every spawn, so the dependence stage's team, a default since M45,
        // is taken out: this test is the product team's.
        let options = FglmOptions {
            conversion_strategy: ConversionStrategy::Wiedemann,
            border_batch: BorderBatch::recommended().with_workers(1),
            dependence_workers: 1,
            ..FglmOptions::recommended()
        };
        let run = |source: &[MultivariatePolynomial<3, W>], workers: usize| {
            let _gate = super::CellsPerWorker::set(1);
            let census = Census::arm(std::time::Duration::ZERO);
            // The forward certificate on a per-product team: both are the escapes since M45.
            let (lex, stats) = crate::grobner::fglm::fglm_to_lex_with_control(
                source,
                order,
                &options.with_wiedemann_workers(workers),
                &FglmControl::unlimited()
                    .without_parked_products()
                    .without_moment_certificate(),
            );
            (lex.unwrap(), stats, census.spawned())
        };
        for (source, route) in [
            (&shape, ConversionRoute::Wiedemann),
            (&derogatory, ConversionRoute::Classical),
        ] {
            let (serial, serial_stats, spawned) = run(source, 1);
            assert_eq!(serial_stats.conversion_route, route);
            assert_eq!(spawned, 0);
            for workers in [2, 4, 8] {
                let (lex, stats, spawned) = run(source, workers);
                assert_eq!(lex, serial, "{route:?}, {workers} workers");
                assert_eq!(stats, serial_stats, "{route:?}, {workers} workers");
                if route == ConversionRoute::Wiedemann && available_parallelism() > 1 {
                    // The sequence's products and the certificate's D each spawn a member.
                    let products = stats.wiedemann_products + stats.quotient_dimension;
                    assert!(
                        spawned >= products,
                        "{workers} workers: {spawned} threads for {products} products"
                    );
                }
            }
        }

        // The certificate alone: the verdict on the shape basis and on a tampered one.
        let algebra = QuotientAlgebra::new(&shape, order, &FglmOptions::recommended()).unwrap();
        // Descending lex is x, z, y; the certificate takes y's relation first, then x's and z's.
        let (mut basis, _) = fglm_to_lex_with_options(&shape, order, &options).unwrap();
        basis.rotate_right(1);
        let operator = algebra.operator(2);
        let unlimited = FglmControl::unlimited();
        let tampered = {
            let mut v = basis.clone();
            v[1] = &v[1] + &MultivariatePolynomial::parse("y^7", ["x", "z", "y"]).unwrap();
            v
        };
        for workers in [1, 2, 4, 8] {
            let blocks = operator.transpose_blocks(workers);
            let census = Census::arm(std::time::Duration::ZERO);
            assert!(certify(
                &algebra,
                algebra.source_basis(),
                &basis,
                &unlimited,
                &super::Products::new(operator, workers)
            )
            .unwrap());
            assert!(!certify(
                &algebra,
                algebra.source_basis(),
                &tampered,
                &unlimited,
                &super::Products::new(operator, workers)
            )
            .unwrap());
            assert_eq!(census.spawned(), 2 * 150 * (blocks.len() - 1), "{workers}");
        }
    }

    // A projection orthogonal to part of a cyclic Krylov space gives a short recurrence that does
    // not annihilate 1: the projection was unlucky, and the route retries.
    #[test]
    fn an_open_short_recurrence_is_retried() {
        // y permutes {1, y, y^2} cyclically, so (1, 1, 1) is a left eigenvector for 1 and the
        // sequence it projects is constant: recurrence t - 1, while (T - 1)·1 = y - 1 ≠ 0.
        let algebra = algebra2(&["x - y", "y^3 - 1"]);
        assert_eq!(algebra.dimension(), 3);
        let mut stats = FglmStatistics::default();
        let rejection = reconstruct(
            &algebra,
            algebra.source_basis(),
            0,
            Krylov::new::<2>(vec![F::one(); 3]),
            false,
            &super::Products::new(algebra.operator(1), 1),
            &FglmControl::unlimited(),
            &mut stats,
            None,
        )
        .unwrap()
        .unwrap_err();
        assert_eq!(rejection.reason, WiedemannFallback::NonCyclicProjection);
        assert!(rejection.retry);
        assert_eq!(stats.wiedemann_products, 5 + 1);
        // The zero projection's recurrence is 1, which never annihilates 1.
        let rejection = reconstruct(
            &algebra,
            algebra.source_basis(),
            0,
            Krylov::new::<2>(vec![F::zero(); 3]),
            false,
            &super::Products::new(algebra.operator(1), 1),
            &FglmControl::unlimited(),
            &mut FglmStatistics::default(),
            None,
        )
        .unwrap()
        .unwrap_err();
        assert!(rejection.retry);
    }

    // Fast conversion and classical FGLM agree across prime, binary, extension and wide fields.
    crate::for_each_field!(
        fn conversion_agrees_in_every_field<K>() {
            use crate::grobner::fglm::{
                fglm_to_lex_with_options, ConversionRoute, ConversionStrategy,
            };
            let order = MonomialOrder::GradedReverseLexicographic;
            let input: Vec<MultivariatePolynomial<2, K>> = ["x-y^2", "y^7-y-1"]
                .iter()
                .map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap())
                .collect();
            let source = f4(&input, order).unwrap();
            let options = FglmOptions {
                conversion_strategy: ConversionStrategy::Wiedemann,
                ..FglmOptions::recommended()
            };
            let (fast, stats) = fglm_to_lex_with_options(&source, order, &options).unwrap();
            let (classical, _) =
                fglm_to_lex_with_options(&source, order, &FglmOptions::recommended()).unwrap();
            assert_eq!(fast, classical);
            assert_eq!(stats.conversion_route, ConversionRoute::Wiedemann);
            for relation in fast {
                assert!(relation.normal_form(&source, order).is_zero());
            }
        }
    );
}
