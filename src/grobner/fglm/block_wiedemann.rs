//! Block Wiedemann: `w` independent projections, a matrix generator, the lex basis by HNRS §2.4.
//!
//! Opt-in through [`FglmOptions::wiedemann_block_width`] (#1964). The `w` columns of a random left
//! block `U` each run their own Krylov sequence `u_i M^s` on their own share of the product team,
//! with no barrier between them; dotted against a random right block `V` they give the matrix
//! sequence `F_s = U^T M^s V`, whose minimal left generator `P` comes from
//! [`matrix_generator::determined`](super::matrix_generator). In shape position `det P` is the
//! minimal polynomial of `M` up to a constant, and with `a_1` the first row of the adjugate of
//! `P`, `a_1 · [P · sum_s U^T M^s c T^{-s-1}]_+` is the scalar route's numerator of `u_1` for the
//! class `c`, times that constant (HNRS Lemma 2.9). The relations then follow as in the scalar
//! route, and the forward certificate checks them. Every rejection hands the conversion to the
//! scalar attempts. `docs/research/1964-block-wiedemann.md` §7 has the theory.

use std::sync::atomic::{AtomicBool, Ordering};

use rand::{rngs::StdRng, SeedableRng};

use super::{
    matrix_generator::{self, determinant, Generator, Undetermined},
    multiplication::MultiplicationOperator,
    product_team::Products,
    wiedemann::{certify, numerator_for, product_workers, shape_relation},
    FglmControl, FglmError, FglmOptions, FglmStage, FglmStatistics, QuotientAlgebra,
    SAFE_POINT_STRIDE,
};
use crate::{
    fields::ConcurrentJob, lagrange_interpolate, multipoint_evaluate, poly::PreparedDivisor, util,
    xgcd, FiniteField, MonomialOrder, MultivariatePolynomial, Polynomial, UnivariatePolynomial,
};

/// Why the block route handed a conversion to the scalar attempts.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BlockWiedemannFallback {
    /// The `w` Krylov registers and the two blocks exceed the span budgets.
    WorkspaceBudget,
    /// The field has no `D + 1` distinct small integers to interpolate the determinant at.
    SmallField,
    /// The generator's leading row coefficients are singular, or the sequence was too short.
    SingularGenerator,
    /// The generator's determinant degree is not the quotient dimension: the operator has more
    /// than `w` invariant factors, or the blocks were unlucky.
    DeterminantDegree,
    /// The generator of the first `L` terms failed on a held-out term.
    HeldOut,
    /// The numerator of the class of 1 is not invertible modulo the determinant.
    NonInvertibleNumerator,
    /// The reconstructed relations failed the forward certificate.
    VerificationFailed,
}

/// Terms computed past the `2 ceil(D / w)` that determine a generic generator, and checked by it.
pub(super) const HELD_OUT: usize = 4;

/// The fixed seed of the two random blocks.
const SEED: u64 = 0x1964_b10c;

/// The certified lex basis by the block route, `Ok(None)` if it was rejected (the reason is in
/// `stats.block_wiedemann_fallback`), or the stop `control` ordered at a safe point.
pub(super) fn try_conversion<const N: usize, F: FiniteField>(
    algebra: &QuotientAlgebra<N, F>,
    source: &[MultivariatePolynomial<N, F>],
    options: &FglmOptions,
    control: &FglmControl<'_>,
    stats: &mut FglmStatistics,
) -> Result<Option<Vec<MultivariatePolynomial<N, F>>>, FglmError> {
    let w = options.wiedemann_block_width;
    let d = algebra.dimension();
    let reject = |stats: &mut FglmStatistics, reason| {
        stats.block_wiedemann_fallback = Some(reason);
        Ok(None)
    };
    // U, V and one register a column.
    let cells = w.checked_mul(d).and_then(|c| c.checked_mul(3));
    let bytes = cells.and_then(|c| c.checked_mul(std::mem::size_of::<F>()));
    if !matches!((cells, bytes), (Some(c), Some(b))
        if c <= options.max_span_entries && b <= options.max_span_bytes)
    {
        return reject(stats, BlockWiedemannFallback::WorkspaceBudget);
    }
    // `1..=D+1` are distinct exactly when the characteristic exceeds `D + 1`.
    if (1..=d as u64 + 1).any(|k| F::new(k).is_zero()) {
        return reject(stats, BlockWiedemannFallback::SmallField);
    }
    let measured = options.measure_stages;
    let mut clock = crate::grobner::f4::StageClock::new(measured);
    let last = N - 1;
    let operator = algebra.operator(last);
    let mut rng = StdRng::seed_from_u64(SEED);
    let left: Vec<Vec<F>> = (0..w)
        .map(|_| (0..d).map(|_| F::random(&mut rng)).collect())
        .collect();
    let right: Vec<Vec<F>> = (0..w)
        .map(|_| (0..d).map(|_| F::random(&mut rng)).collect())
        .collect();
    let classes: Vec<Vec<(usize, F)>> = std::iter::once(algebra.one())
        .chain((0..last).map(|i| algebra.variable_class_in(source, i)))
        .map(|v| {
            v.into_iter()
                .enumerate()
                .filter(|(_, c)| !c.is_zero())
                .collect()
        })
        .collect();
    let len = 2 * d.div_ceil(w) + HELD_OUT;
    let total = options
        .wiedemann_workers
        .min(crate::grobner::f4::options::available_parallelism())
        .max(1);
    let job = Columns {
        plan: Plan {
            operator,
            left: &left,
            right: &right,
            classes: &classes,
            len,
            threads: total.min(w),
            members: (total / w).max(1),
            parked: control.parked_cells,
        },
        control,
    };
    let columns = F::run_concurrent(job).unwrap_or_else(|job| job.serial());
    stats.block_wiedemann_products += w * (len - 1);
    stats.timings.block_sequence += clock.lap();
    let columns = columns?;
    control.poll(FglmStage::Wiedemann)?;

    // F_s[i][j] = u_i M^s v_j, row-major, term after term.
    let mut terms = vec![F::zero(); len * w * w];
    for (i, column) in columns.iter().enumerate() {
        for s in 0..len {
            terms[(s * w + i) * w..(s * w + i + 1) * w]
                .copy_from_slice(&column.projections[s * w..(s + 1) * w]);
        }
    }
    #[cfg(test)]
    if FAULT.get() {
        let at = terms.len() - 1;
        terms[at] += F::one();
    }
    let generator = matrix_generator::determined(&terms, w, d, HELD_OUT);
    stats.timings.block_generator += clock.lap();
    let generator = match generator {
        Ok(generator) => generator,
        Err(Undetermined::Empty | Undetermined::Singular) => {
            return reject(stats, BlockWiedemannFallback::SingularGenerator)
        }
        Err(Undetermined::Degree) => {
            return reject(stats, BlockWiedemannFallback::DeterminantDegree)
        }
        Err(Undetermined::HeldOut) => return reject(stats, BlockWiedemannFallback::HeldOut),
    };
    control.poll(FglmStage::Wiedemann)?;
    let recovered = recover::<N, F>(&generator, &columns, classes.len(), d);
    stats.timings.block_recovery += clock.lap();
    let mut result = match recovered {
        Ok(result) => result,
        Err(reason) => return reject(stats, reason),
    };
    control.poll(FglmStage::Wiedemann)?;
    let workers = match control.parked_cells {
        None => product_workers(options.wiedemann_workers, operator_cells(operator)),
        Some(gate) => total.min(operator_cells(operator) / gate).max(1),
    };
    let certified = Products::new(operator, workers).run(control.parked_cells.is_some(), |p| {
        certify(algebra, source, &result, control, p)
    });
    stats.timings.block_certificate += clock.lap();
    if !certified? {
        return reject(stats, BlockWiedemannFallback::VerificationFailed);
    }
    let lex = MonomialOrder::Lexicographic;
    crate::sorting::sort_by_monomial_descending(&mut result, lex, |p| p.leading_monomial(lex));
    stats.block_wiedemann_fallback = None;
    Ok(Some(result))
}

fn operator_cells<F: FiniteField>(operator: &MultiplicationOperator<F>) -> usize {
    operator.stored_cells() + operator.standard_columns()
}

#[cfg(test)]
thread_local! {
    /// Corrupts the last held-out term on this thread, so a test can force a generator failure.
    pub(super) static FAULT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// The relations of the shape basis from a generator whose determinant has degree `D`: `x_n`'s
/// minimal polynomial `p = det P / lc`, then `x_j = num_j · num_1^{-1} mod p`.
fn recover<const N: usize, F: FiniteField>(
    generator: &Generator<F>,
    columns: &[Column<F>],
    class_count: usize,
    d: usize,
) -> Result<Vec<MultivariatePolynomial<N, F>>, BlockWiedemannFallback> {
    let w = generator.width;
    let last = N - 1;
    // `det P` and the first row of `adj P`, both of degree at most D, from D + 1 points.
    let points: Vec<F> = (1..=d as u64 + 1).map(F::new).collect();
    let values: Vec<Vec<Vec<F>>> = (0..w)
        .map(|i| {
            (0..w)
                .map(|j| {
                    multipoint_evaluate(&UnivariatePolynomial::new(&generator.entry(i, j)), &points)
                })
                .collect()
        })
        .collect();
    let mut det_values = Vec::with_capacity(points.len());
    let mut adjugate_values: Vec<Vec<F>> = vec![Vec::with_capacity(points.len()); w];
    let mut minor = Vec::with_capacity((w - 1) * (w - 1));
    for k in 0..points.len() {
        let at = |i: usize, j: usize| values[i][j][k];
        let mut det = F::zero();
        for (j, adjugate) in adjugate_values.iter_mut().enumerate() {
            // adj(P)[0][j] is the cofactor of entry (j, 0).
            minor.clear();
            for r in (0..w).filter(|&r| r != j) {
                minor.extend((1..w).map(|c| at(r, c)));
            }
            let mut cofactor = determinant(minor.clone(), w - 1);
            if j % 2 == 1 {
                cofactor = -cofactor;
            }
            det += at(j, 0) * cofactor;
            adjugate.push(cofactor);
        }
        det_values.push(det);
    }
    let interpolate = |values: &[F]| {
        lagrange_interpolate(points.iter().copied().zip(values.iter().copied()).collect())
    };
    let det = interpolate(&det_values);
    if det.coefficients().len() != d + 1 {
        return Err(BlockWiedemannFallback::DeterminantDegree);
    }
    let lead = det.coefficients()[d].inverse();
    let p: Vec<F> = det.coefficients().iter().map(|c| *c * lead).collect();
    let adjugate: Vec<UnivariatePolynomial<F>> =
        adjugate_values.iter().map(|v| interpolate(v)).collect();

    let modulus = UnivariatePolynomial::new(&p);
    let reducer = PreparedDivisor::new(&modulus, d.max(1));
    // num_c = a_1 · N_c, with N_c[j] = sum_l [P[j][l] · sum_s E_c[l](s) T^{-s-1}]_+.
    let numerator = |class: usize| {
        let mut sum = UnivariatePolynomial::<F>::zero();
        for (j, a) in adjugate.iter().enumerate() {
            let mut n = vec![F::zero(); generator.degrees[j]];
            for (l, column) in columns.iter().enumerate() {
                let moments: Vec<F> = column
                    .moments
                    .iter()
                    .skip(class)
                    .step_by(class_count)
                    .copied()
                    .collect();
                for (x, y) in n
                    .iter_mut()
                    .zip(numerator_for(&generator.entry(j, l), &moments))
                {
                    *x += y;
                }
            }
            sum = &sum + &(a * &UnivariatePolynomial::new(&n));
        }
        reducer.rem(&sum)
    };
    let mut result = vec![shape_relation(last, last, &p)];
    if last > 0 {
        let (gcd, _, inverse) = xgcd(&modulus, &numerator(0));
        if !gcd.is_one() {
            return Err(BlockWiedemannFallback::NonInvertibleNumerator);
        }
        for variable in 0..last {
            let h = reducer.rem(&(&numerator(variable + 1) * &inverse));
            let coefficients: Vec<_> = h.coefficients().iter().map(|c| -*c).collect();
            result.push(shape_relation(variable, last, &coefficients));
        }
    }
    Ok(result)
}

/// One column's outputs: `u_i M^s v_j` at `projections[s * w + j]`, and `u_i M^s c` for class
/// `c` at `moments[s * classes + c]`.
struct Column<F> {
    projections: Vec<F>,
    moments: Vec<F>,
}

/// One thread's columns with their indices; `Err(None)` when the calling thread stopped it.
type Share<F> = Result<Vec<(usize, Column<F>)>, Option<FglmError>>;

/// The `w` Krylov sequences, on `threads` threads that take the columns in turn, each column's
/// products on a team of `members`.
struct Plan<'a, F: FiniteField> {
    operator: &'a MultiplicationOperator<F>,
    left: &'a [Vec<F>],
    right: &'a [Vec<F>],
    classes: &'a [Vec<(usize, F)>],
    len: usize,
    threads: usize,
    members: usize,
    parked: Option<usize>,
}

/// The plan and the control only its calling thread polls.
struct Columns<'a, 'c, F: FiniteField> {
    plan: Plan<'a, F>,
    control: &'a FglmControl<'c>,
}

impl<F: FiniteField> Plan<'_, F> {
    /// Thread `t`'s columns, in order. Only the calling thread, `t = 0`, polls the control; the
    /// others stop when it raises `stop`.
    fn share(&self, t: usize, stop: &AtomicBool, control: Option<&FglmControl<'_>>) -> Share<F> {
        let cells = operator_cells(self.operator);
        let members = match self.parked {
            None => product_workers(self.members, cells),
            Some(gate) => self.members.min(cells / gate).max(1),
        };
        let mut out = Vec::new();
        for i in (t..self.left.len()).step_by(self.threads) {
            let column = Products::new(self.operator, members).run(self.parked.is_some(), |p| {
                self.column(&self.left[i], p, stop, control)
            })?;
            out.push((i, column));
        }
        Ok(out)
    }

    fn column(
        &self,
        u: &[F],
        products: &Products<'_, F>,
        stop: &AtomicBool,
        control: Option<&FglmControl<'_>>,
    ) -> Result<Column<F>, Option<FglmError>> {
        let w = self.right.len();
        let mut projections = Vec::with_capacity(self.len * w);
        let mut moments = Vec::with_capacity(self.len * self.classes.len());
        let mut r = u.to_vec();
        for s in 0..self.len {
            if s.is_multiple_of(SAFE_POINT_STRIDE) {
                if let Some(control) = control {
                    if let Err(e) = control.poll(FglmStage::Wiedemann) {
                        stop.store(true, Ordering::Relaxed);
                        return Err(Some(e));
                    }
                } else if stop.load(Ordering::Relaxed) {
                    return Err(None);
                }
            }
            for v in self.right {
                projections.push(r.iter().zip(v).fold(F::zero(), |a, (x, y)| a + *x * *y));
            }
            for class in self.classes {
                moments.push(class.iter().fold(F::zero(), |a, (j, c)| a + r[*j] * *c));
            }
            if s + 1 < self.len {
                r = products.transpose(&r);
            }
        }
        Ok(Column {
            projections,
            moments,
        })
    }

    fn finish(&self, shares: Vec<Share<F>>) -> Result<Vec<Column<F>>, FglmError> {
        let mut columns: Vec<Option<Column<F>>> = (0..self.left.len()).map(|_| None).collect();
        for share in shares {
            match share {
                Ok(share) => {
                    for (i, column) in share {
                        columns[i] = Some(column);
                    }
                }
                Err(Some(e)) => return Err(e),
                Err(None) => {}
            }
        }
        // A column missing here was stopped by the calling thread, whose error came first.
        Ok(columns
            .into_iter()
            .map(|c| c.expect("every column ran"))
            .collect())
    }
}

impl<F: FiniteField> Columns<'_, '_, F> {
    /// Every column on the calling thread, for a field that cannot prove `Send + Sync`.
    fn serial(self) -> Result<Vec<Column<F>>, FglmError> {
        let plan = Plan {
            threads: 1,
            ..self.plan
        };
        let share = plan.share(0, &AtomicBool::new(false), Some(self.control));
        plan.finish(vec![share])
    }
}

impl<F: FiniteField> ConcurrentJob<F> for Columns<'_, '_, F> {
    type Output = Result<Vec<Column<F>>, FglmError>;

    fn run(self) -> Self::Output
    where
        F: Send + Sync,
    {
        let stop = AtomicBool::new(false);
        let plan = &self.plan;
        let shares = std::thread::scope(|scope| {
            let stop = &stop;
            let handles: Vec<_> = (1..plan.threads)
                .map(|t| util::team::spawn(scope, move || plan.share(t, stop, None)))
                .collect();
            let mut shares = vec![plan.share(0, stop, Some(self.control))];
            shares.extend(handles.into_iter().map(util::team::join));
            shares
        });
        plan.finish(shares)
    }
}

#[cfg(test)]
mod tests {
    use super::{BlockWiedemannFallback, FAULT};
    use crate::{
        fields::{Zp13, Zp18446744069414584321 as G},
        grobner::{
            benchmark_systems::{dense_random, katsura},
            f4,
            fglm::{
                fglm_to_lex_with_control, fglm_to_lex_with_options, wiedemann::CellsPerWorker,
                BorderBatch, ConversionRoute, ConversionStrategy, FglmControl, FglmOptions,
                FglmStatistics,
            },
        },
        FiniteField, MonomialOrder, MultivariatePolynomial,
    };

    const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    fn options(width: usize) -> FglmOptions {
        FglmOptions {
            conversion_strategy: ConversionStrategy::Wiedemann,
            border_batch: BorderBatch::recommended().with_workers(1),
            ..FglmOptions::recommended()
        }
        .with_wiedemann_block_width(width)
    }

    fn convert<const N: usize, F: FiniteField>(
        source: &[MultivariatePolynomial<N, F>],
        options: &FglmOptions,
    ) -> (Vec<MultivariatePolynomial<N, F>>, FglmStatistics) {
        fglm_to_lex_with_options(source, ORDER, options).unwrap()
    }

    /// The block route at widths 1 to 4 on 1, 3 and 8 workers against the scalar route's basis.
    fn check<const N: usize>(name: &str, source: &[MultivariatePolynomial<N, G>]) {
        let (scalar, scalar_stats) = convert(source, &options(0));
        assert_eq!(
            scalar_stats.conversion_route,
            ConversionRoute::Wiedemann,
            "{name}"
        );
        for width in [1, 2, 3, 4] {
            for workers in [1, 3, 8] {
                let (block, stats) =
                    convert(source, &options(width).with_wiedemann_workers(workers));
                assert_eq!(block, scalar, "{name}, w = {width}, {workers} workers");
                assert_eq!(stats.conversion_route, ConversionRoute::BlockWiedemann);
                assert_eq!(stats.block_wiedemann_fallback, None);
                assert_eq!(stats.wiedemann_attempts, 0);
                let d = stats.quotient_dimension;
                let len = 2 * d.div_ceil(width) + super::HELD_OUT;
                assert_eq!(stats.block_wiedemann_products, width * (len - 1));
            }
        }
    }

    // #1964: on shape-position inputs the block route at every width returns the scalar route's
    // lex basis, on one thread, on fewer threads than columns, and on a team of several a column.
    #[test]
    fn the_block_route_returns_the_scalar_basis() {
        let dense3: Vec<Vec<MultivariatePolynomial<3, G>>> = (3..=5)
            .map(|d| f4(&dense_random::<3, G>(d, 0x1964 + u64::from(d)), ORDER).unwrap())
            .collect();
        let katsura5 = f4(&katsura::<5, G>(), ORDER).unwrap();
        let _gate = CellsPerWorker::set(1);
        for (source, d) in dense3.iter().zip([27, 64, 125]) {
            assert_eq!(convert(source, &options(0)).1.quotient_dimension, d);
            check(&format!("dense D = {d}"), source);
        }
        check("katsura-5", &katsura5);
        // Parked teams and the per-product team give the same basis.
        let source = &dense3[1];
        let expected = convert(source, &options(0)).0;
        for control in [
            FglmControl::unlimited().with_parked_products(1),
            FglmControl::unlimited().without_parked_products(),
        ] {
            let (lex, stats) = fglm_to_lex_with_control(
                source,
                ORDER,
                &options(4).with_wiedemann_workers(8),
                &control,
            );
            assert_eq!(lex.unwrap(), expected);
            assert_eq!(stats.conversion_route, ConversionRoute::BlockWiedemann);
        }
    }

    // A generator that fails its held-out term hands the conversion to the scalar route, which
    // returns the same basis.
    #[test]
    fn a_failed_generator_falls_back_to_the_scalar_route() {
        let source = f4(&dense_random::<3, G>(4, 7), ORDER).unwrap();
        let (expected, _) = convert(&source, &options(0));
        FAULT.set(true);
        let (lex, stats) = convert(&source, &options(4));
        FAULT.set(false);
        assert_eq!(lex, expected);
        assert_eq!(stats.conversion_route, ConversionRoute::Wiedemann);
        assert_eq!(
            stats.block_wiedemann_fallback,
            Some(BlockWiedemannFallback::HeldOut)
        );
        assert_eq!(stats.wiedemann_attempts, 1);
    }

    // Off shape position the block route rejects, and the conversion ends where the scalar route
    // ends it: in the classical walk, with the classical basis.
    #[test]
    fn a_non_cyclic_operator_falls_back() {
        type W = crate::fields::Zp2147483647;
        let parse = |system: &[&str]| -> Vec<MultivariatePolynomial<2, W>> {
            let system: Vec<_> = system
                .iter()
                .map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap())
                .collect();
            f4(&system, ORDER).unwrap()
        };
        // y has 100 invariant factors: the determinant's degree falls short of D.
        // y has two invariant factors y^3 - 1: the degree is D, and the recovery is rejected.
        for (system, reasons) in [
            (
                &["x^100 - 1", "y^2 - 1"][..],
                &[BlockWiedemannFallback::DeterminantDegree][..],
            ),
            (
                &["x^2", "y^3 - 1"][..],
                &[
                    BlockWiedemannFallback::NonInvertibleNumerator,
                    BlockWiedemannFallback::VerificationFailed,
                ][..],
            ),
        ] {
            let source = parse(system);
            let (expected, _) = convert(&source, &FglmOptions::baseline());
            let (lex, stats) = convert(&source, &options(4));
            assert_eq!(lex, expected, "{system:?}");
            assert_eq!(stats.conversion_route, ConversionRoute::Classical);
            assert!(
                reasons.contains(&stats.block_wiedemann_fallback.unwrap()),
                "{system:?}: {:?}",
                stats.block_wiedemann_fallback
            );
        }
    }

    // GF(13) has no D + 1 distinct interpolation points at D = 20: the scalar route converts.
    #[test]
    fn a_small_field_falls_back() {
        let source: Vec<MultivariatePolynomial<2, Zp13>> = ["x - y^2", "y^20 - y - 1"]
            .iter()
            .map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap())
            .collect();
        let source = f4(&source, ORDER).unwrap();
        let (expected, _) = convert(&source, &options(0));
        let (lex, stats) = convert(&source, &options(2));
        assert_eq!(lex, expected);
        assert_eq!(
            stats.block_wiedemann_fallback,
            Some(BlockWiedemannFallback::SmallField)
        );
        assert_eq!(stats.block_wiedemann_products, 0);
    }

    // Every preset keeps the scalar route, and a default conversion never enters the block one.
    #[test]
    fn the_defaults_are_unchanged() {
        for preset in [
            FglmOptions::recommended(),
            FglmOptions::unbounded(),
            FglmOptions::baseline(),
        ] {
            assert_eq!(preset.wiedemann_block_width, 0);
        }
        let source = f4(&dense_random::<3, G>(4, 7), ORDER).unwrap();
        let wiedemann = FglmOptions {
            conversion_strategy: ConversionStrategy::Wiedemann,
            ..FglmOptions::recommended()
        };
        let (_, stats) = convert(&source, &wiedemann);
        assert_eq!(stats.conversion_route, ConversionRoute::Wiedemann);
        assert_eq!(stats.block_wiedemann_products, 0);
        assert_eq!(stats.block_wiedemann_fallback, None);
    }
}
