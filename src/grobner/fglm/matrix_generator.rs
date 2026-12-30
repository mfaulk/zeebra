//! The minimal left generator of a `w x w` matrix sequence, by quadratic matrix Berlekamp–Massey.
//!
//! Moved from `examples/matrix_generator.rs` (#1964), whose tests and timings it carries; the
//! example keeps its divide-and-conquer arm and its threaded orders, which the block route does
//! not use. The method and the count, `3 w D²` products, are §3 of
//! `docs/research/1964-block-wiedemann.md`.

use crate::FiniteField;

/// `acc += row * term` for a `1 x w` row and a `w x w` row-major term.
#[inline]
fn accumulate<F: FiniteField>(acc: &mut [F], row: &[F], term: &[F]) {
    let w = acc.len();
    for (a, line) in row.iter().zip(term.chunks_exact(w)) {
        if a.is_zero() {
            continue;
        }
        for (x, s) in acc.iter_mut().zip(line) {
            *x += *a * *s;
        }
    }
}

/// A left generator in recurrence form: row `i` has degree `degrees[i]` and its coefficient of
/// `x^u` is the `1 x w` vector at `rows[i][u * w..]`, with `sum_u c_u S_{k+u} = 0` for every `k`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Generator<F> {
    pub(super) width: usize,
    pub(super) degrees: Vec<usize>,
    pub(super) rows: Vec<Vec<F>>,
}

impl<F: FiniteField> Generator<F> {
    /// Row `i`'s recurrence at offset `k` of `terms`, as a `1 x w` vector.
    fn discrepancy(&self, i: usize, terms: &[F], k: usize) -> Vec<F> {
        let w = self.width;
        let cells = w * w;
        let mut acc = vec![F::zero(); w];
        for (u, c) in self.rows[i].chunks_exact(w).enumerate() {
            let at = (k + u) * cells;
            accumulate(&mut acc, c, &terms[at..at + cells]);
        }
        acc
    }

    /// Whether every row's recurrence holds at every offset whose window ends at term `from` or
    /// later.
    pub(super) fn annihilates(&self, terms: &[F], from: usize) -> bool {
        let len = terms.len() / (self.width * self.width);
        (0..self.width).all(|i| {
            let degree = self.degrees[i];
            (from.saturating_sub(degree)..len.saturating_sub(degree))
                .all(|k| self.discrepancy(i, terms, k).iter().all(F::is_zero))
        })
    }

    /// Entry `(i, j)` as a polynomial in ascending powers, of length `degrees[i] + 1`.
    pub(super) fn entry(&self, i: usize, j: usize) -> Vec<F> {
        self.rows[i]
            .iter()
            .skip(j)
            .step_by(self.width)
            .copied()
            .collect()
    }

    /// The determinant's degree, which is the sum of the row degrees when the matrix of leading
    /// row coefficients is nonsingular (the generator is row reduced), and `None` when it is not.
    pub(super) fn determinant_degree(&self) -> Option<usize> {
        let w = self.width;
        let mut leading = Vec::with_capacity(w * w);
        for (row, degree) in self.rows.iter().zip(&self.degrees) {
            leading.extend_from_slice(&row[degree * w..(degree + 1) * w]);
        }
        (determinant(leading, w) != F::zero()).then(|| self.degrees.iter().sum())
    }
}

/// The determinant of a `w x w` row-major matrix, by elimination.
pub(super) fn determinant<F: FiniteField>(mut matrix: Vec<F>, w: usize) -> F {
    let mut det = F::one();
    for col in 0..w {
        let Some(pivot) = (col..w).find(|r| !matrix[r * w + col].is_zero()) else {
            return F::zero();
        };
        if pivot != col {
            for c in 0..w {
                matrix.swap(col * w + c, pivot * w + c);
            }
            det = -det;
        }
        det *= matrix[col * w + col];
        let inverse = matrix[col * w + col].inverse();
        for r in col + 1..w {
            let factor = matrix[r * w + col] * inverse;
            if factor.is_zero() {
                continue;
            }
            for c in col..w {
                let above = matrix[col * w + c];
                matrix[r * w + c] -= factor * above;
            }
        }
    }
    det
}

/// Why a sequence did not determine a generator of the expected determinant degree.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Undetermined {
    /// The sequence has no more terms than the held-out tail.
    Empty,
    /// The candidate's leading coefficients are singular, so its rows are not a reduced basis.
    Singular,
    /// The candidate's determinant degree is not the expected dimension.
    Degree,
    /// The candidate fails on a held-out term.
    HeldOut,
}

/// The generator of the first `len - slack` terms, accepted only if it is row reduced, its
/// determinant degree is `dimension` and its recurrences hold on the `slack` held-out terms.
///
/// A sequence one term short of `2 ceil(D / w)` can still give a candidate of degree `D`, as a
/// scalar sequence of `2 D - 1` terms can, so the degree alone decides nothing; the held-out terms
/// reject such a candidate except with probability about `1 / |F|` a term.
pub(super) fn determined<F: FiniteField>(
    terms: &[F],
    width: usize,
    dimension: usize,
    slack: usize,
) -> Result<Generator<F>, Undetermined> {
    let len = terms.len() / (width * width);
    let Some(length) = len.checked_sub(slack).filter(|&l| l > 0) else {
        return Err(Undetermined::Empty);
    };
    let generator = quadratic(terms, width, length);
    match generator.determinant_degree() {
        None => Err(Undetermined::Singular),
        Some(found) if found != dimension => Err(Undetermined::Degree),
        Some(_) if !generator.annihilates(terms, length) => Err(Undetermined::HeldOut),
        Some(_) => Ok(generator),
    }
}

/// The rows one order raises, and how every other row with a residual is cleared.
struct Elimination<F> {
    /// Rows whose residual is independent of the residuals before it, in degree order.
    pivots: Vec<usize>,
    /// A row that is not a pivot, with its residual as `sum_q h[q] * residual(pivots[q])`.
    combinations: Vec<(usize, Vec<F>)>,
}

/// Gaussian elimination on the `cols`-wide residual rows taken in `order`, which is by degree.
///
/// A pivot row is left as it is and multiplied by `x` by the caller. Every other row is cleared
/// by pivots that precede it, so by rows of no larger degree, and keeps its degree.
fn eliminate<F: FiniteField>(residual: &[F], cols: usize, order: &[usize]) -> Elimination<F> {
    struct Reduced<F> {
        col: usize,
        inverse: F,
        /// The pivot's residual less the pivots before it.
        row: Vec<F>,
        /// `row` as a combination of the pivots' own residuals, this pivot's last.
        over: Vec<F>,
    }
    let mut reduced: Vec<Reduced<F>> = Vec::new();
    let mut pivots = Vec::new();
    let mut combinations = Vec::new();
    for &i in order {
        let mut row = residual[i * cols..(i + 1) * cols].to_vec();
        if row.iter().all(F::is_zero) {
            continue;
        }
        let mut h = vec![F::zero(); reduced.len()];
        for pivot in &reduced {
            let lead = row[pivot.col];
            if lead.is_zero() {
                continue;
            }
            let factor = lead * pivot.inverse;
            for (x, y) in row.iter_mut().zip(&pivot.row) {
                *x -= factor * *y;
            }
            for (x, y) in h.iter_mut().zip(&pivot.over) {
                *x += factor * *y;
            }
        }
        match row.iter().position(|x| !x.is_zero()) {
            Some(col) => {
                let mut over: Vec<F> = h.into_iter().map(|x| -x).collect();
                over.push(F::one());
                reduced.push(Reduced {
                    col,
                    inverse: row[col].inverse(),
                    row,
                    over,
                });
                pivots.push(i);
            }
            None => combinations.push((i, h)),
        }
    }
    Elimination {
        pivots,
        combinations,
    }
}

/// Quadratic matrix Berlekamp–Massey on the first `length` terms: an approximant basis of
/// `[S(x); -I]` at shift `(0, .., 0, 1, .., 1)`, one order at a time, returning its `w` rows of
/// least degree.
///
/// A row is `[c | n]` with `c S = n mod x^k`. Only `c` is kept, stored as the recurrence it
/// stands for, so multiplying a row by `x` appends a zero. Of `n` only the coefficients of order
/// `k` and above are kept, since nothing below is read again.
pub(super) fn quadratic<F: FiniteField>(terms: &[F], w: usize, length: usize) -> Generator<F> {
    let cells = w * w;
    let term = |k: usize| &terms[k * cells..(k + 1) * cells];
    let n = 2 * w;
    let mut degrees: Vec<usize> = (0..n).map(|i| usize::from(i >= w)).collect();
    let mut rows: Vec<Vec<F>> = (0..n)
        .map(|i| {
            let mut row = vec![F::zero(); (degrees[i] + 1) * w];
            if i < w {
                row[i] = F::one();
            }
            row
        })
        .collect();
    let mut tails: Vec<Vec<F>> = (0..n)
        .map(|i| {
            let mut tail = vec![F::zero(); if i < w { 0 } else { w }];
            if i >= w {
                tail[i - w] = F::one();
            }
            tail
        })
        .collect();
    let mut residual = vec![F::zero(); n * w];
    for k in 0..length {
        for (i, out) in residual.chunks_exact_mut(w).enumerate() {
            out.fill(F::zero());
            let degree = degrees[i];
            for u in degree.saturating_sub(k)..=degree {
                accumulate(out, &rows[i][u * w..(u + 1) * w], term(k + u - degree));
            }
            for (x, t) in out.iter_mut().zip(&tails[i]) {
                *x -= *t;
            }
        }
        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by_key(|&i| (degrees[i], i));
        let Elimination {
            pivots,
            combinations,
        } = eliminate(&residual, w, &order);
        for (i, h) in combinations {
            let mut row = std::mem::take(&mut rows[i]);
            let mut tail = std::mem::take(&mut tails[i]);
            for (factor, &p) in h.iter().zip(&pivots) {
                if factor.is_zero() {
                    continue;
                }
                // The pivot's degree is at most this row's, so its coefficients land at the end.
                let offset = (degrees[i] - degrees[p]) * w;
                for (x, y) in row[offset..].iter_mut().zip(&rows[p]) {
                    *x -= *factor * *y;
                }
                if tail.len() < tails[p].len() {
                    tail.resize(tails[p].len(), F::zero());
                }
                for (x, y) in tail.iter_mut().zip(&tails[p]) {
                    *x -= *factor * *y;
                }
            }
            rows[i] = row;
            tails[i] = tail;
        }
        for i in 0..n {
            if pivots.contains(&i) {
                degrees[i] += 1;
                let len = rows[i].len() + w;
                rows[i].resize(len, F::zero());
            } else if !tails[i].is_empty() {
                tails[i].drain(..w);
            }
        }
    }
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&i| (degrees[i], i));
    order.truncate(w);
    Generator {
        width: w,
        degrees: order.iter().map(|&i| degrees[i]).collect(),
        rows: order
            .iter()
            .map(|&i| std::mem::take(&mut rows[i]))
            .collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::{determinant, determined, quadratic, Undetermined};
    use crate::{berlekamp_massey, fields::Zp18446744069414584321 as G, FiniteField, Zero};
    use rand::{rngs::StdRng, Rng, SeedableRng};

    /// A planted Popov generator: row `i` is `x^{degrees[i]} e_i` plus dense lower terms, and a
    /// sequence of `len` terms obeying it from random free rows. Returns the terms and the planted
    /// matrix's evaluation.
    fn planted(
        w: usize,
        dimension: usize,
        len: usize,
        rng: &mut StdRng,
    ) -> (Vec<G>, impl Fn(G) -> Vec<G>) {
        let (low, extra) = (dimension / w, dimension % w);
        let degrees: Vec<usize> = (0..w).map(|i| low + usize::from(i < extra)).collect();
        let taps: Vec<Vec<(usize, Vec<G>)>> = (0..w)
            .map(|_| {
                let mut powers = vec![0];
                while powers.len() < 3.min(low) {
                    let power = rng.gen_range(0..low);
                    if !powers.contains(&power) {
                        powers.push(power);
                    }
                }
                powers.truncate(low.max(1));
                powers
                    .into_iter()
                    .map(|p| (p, (0..w).map(|_| G::random(rng)).collect()))
                    .collect()
            })
            .collect();
        let mut terms: Vec<G> = Vec::with_capacity(len * w * w);
        for k in 0..len {
            for i in 0..w {
                let degree = degrees[i];
                let row: Vec<G> = if k < degree {
                    (0..w).map(|_| G::random(rng)).collect()
                } else {
                    let mut acc = vec![G::zero(); w];
                    for (power, c) in &taps[i] {
                        let at = (k - degree + power) * w * w;
                        super::accumulate(&mut acc, c, &terms[at..at + w * w]);
                    }
                    acc.into_iter().map(|x| -x).collect()
                };
                terms.extend(row);
            }
        }
        let evaluate = move |x: G| {
            let mut out = vec![G::zero(); w * w];
            for i in 0..w {
                out[i * w + i] = x.pow(degrees[i] as u128);
                for (power, c) in &taps[i] {
                    let scale = x.pow(*power as u128);
                    for (o, a) in out[i * w..(i + 1) * w].iter_mut().zip(c) {
                        *o += *a * scale;
                    }
                }
            }
            out
        };
        (terms, evaluate)
    }

    fn evaluate(generator: &super::Generator<G>, x: G) -> Vec<G> {
        let w = generator.width;
        let mut out = vec![G::zero(); w * w];
        for i in 0..w {
            for j in 0..w {
                out[i * w + j] = generator
                    .entry(i, j)
                    .iter()
                    .rev()
                    .fold(G::zero(), |a, c| a * x + *c);
            }
        }
        out
    }

    // A planted generator with unequal row degrees is recovered: it annihilates the held-out
    // tail, has determinant degree D, and the planted determinant up to a constant.
    #[test]
    fn a_planted_generator_is_recovered() {
        let mut rng = StdRng::seed_from_u64(7);
        for (w, dimension) in [(1usize, 9usize), (2, 11), (3, 20), (4, 37), (4, 40)] {
            let len = 2 * dimension.div_ceil(w) + 4;
            let (terms, planted) = planted(w, dimension, len, &mut rng);
            let generator = determined(&terms, w, dimension, 4).expect("determined");
            assert!(generator.annihilates(&terms, 0));
            let (a, b) = (G::random(&mut rng), G::random(&mut rng));
            let ours = |x| determinant(evaluate(&generator, x), w);
            let theirs = |x| determinant(planted(x), w);
            assert_eq!(ours(a) * theirs(b), ours(b) * theirs(a), "w = {w}");
        }
    }

    // At width one the generator is the crate's Berlekamp–Massey recurrence, up to its scale.
    #[test]
    fn width_one_agrees_with_scalar_berlekamp_massey() {
        let mut rng = StdRng::seed_from_u64(1);
        for dimension in [1, 2, 7, 40] {
            let (terms, _) = planted(1, dimension, 2 * dimension, &mut rng);
            let scalar = berlekamp_massey(&terms);
            let generator = quadratic(&terms, 1, terms.len());
            let lead = generator.rows[0][dimension];
            let monic: Vec<_> = generator.rows[0].iter().map(|c| *c / lead).collect();
            assert_eq!(monic, scalar);
        }
    }

    // A sequence shorter than `2 ceil(D / w)` is rejected by its degree or by a held-out term, and
    // the zero sequence's generator is the identity, of degree zero.
    #[test]
    fn a_short_sequence_is_detected() {
        let mut rng = StdRng::seed_from_u64(5);
        let (w, dimension) = (4usize, 42usize);
        let needed = 2 * dimension.div_ceil(w);
        let (full, _) = planted(w, dimension, needed + 3, &mut rng);
        let cells = w * w;
        assert!(determined(&full, w, dimension, 3).is_ok());
        for short in 1..=6 {
            let got = determined(&full[..(needed - short + 3) * cells], w, dimension, 3);
            assert!(
                matches!(
                    got,
                    Err(Undetermined::Degree | Undetermined::HeldOut | Undetermined::Singular)
                ),
                "{short} short: {got:?}"
            );
        }
        assert_eq!(
            determined(&full[..3 * cells], w, dimension, 3),
            Err(Undetermined::Empty)
        );
        let zero = vec![G::zero(); 10 * cells];
        assert_eq!(quadratic(&zero, w, 10).degrees, vec![0; w]);
        assert_eq!(
            determined(&zero, w, dimension, 2),
            Err(Undetermined::Degree)
        );
    }
}
