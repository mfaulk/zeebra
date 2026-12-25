// Research instrument for #1964: the cost of a matrix generator in isolation. A `w x w` matrix
// sequence is drawn from a planted recurrence of determinant degree `D`, and its minimal left
// generator is computed by a quadratic matrix Berlekamp–Massey (an iterative approximant basis)
// and by a divide-and-conquer approximant basis over the crate's univariate multiplication.
// Nothing here is called by the library; `docs/research/1964-block-wiedemann.md` holds the method
// and the results.
use std::{env, process::ExitCode, time::Instant};

use rand::{rngs::StdRng, SeedableRng};
use zeebra::{
    berlekamp_massey,
    fields::{Zp18446744069414584321 as Goldilocks, Zp18446744073709551263 as Wide353},
    fields::{Zp2147483647 as Mersenne31, Zp65537},
    FiniteField, Polynomial, UnivariatePolynomial,
};

/// A field whose elements a team of threads can share.
pub trait Element: FiniteField + Send + Sync {}
impl<F: FiniteField + Send + Sync> Element for F {}

/// A sequence of `width x width` matrices; term `k` is row-major at `terms[k * width^2..]`.
#[derive(Clone)]
pub struct Sequence<F> {
    width: usize,
    terms: Vec<F>,
}

impl<F: Element> Sequence<F> {
    fn len(&self) -> usize {
        self.terms.len() / (self.width * self.width)
    }

    fn term(&self, k: usize) -> &[F] {
        let cells = self.width * self.width;
        &self.terms[k * cells..(k + 1) * cells]
    }

    #[cfg(test)]
    fn prefix(&self, len: usize) -> Self {
        Self {
            width: self.width,
            terms: self.terms[..len * self.width * self.width].to_vec(),
        }
    }
}

/// `acc += row * term` for a `1 x w` row and a `w x w` term.
#[inline]
fn accumulate<F: Element>(acc: &mut [F], row: &[F], term: &[F]) {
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
pub struct Generator<F> {
    width: usize,
    degrees: Vec<usize>,
    rows: Vec<Vec<F>>,
    /// Field products spent on residuals and on row updates; zero where the arm does not count.
    residual_products: u64,
    update_products: u64,
}

impl<F: Element> Generator<F> {
    /// Row `i`'s recurrence applied at offset `k`: `sum_u c_u S_{k+u}`.
    fn discrepancy(&self, i: usize, sequence: &Sequence<F>, k: usize) -> Vec<F> {
        let w = self.width;
        let mut acc = vec![F::zero(); w];
        for (u, c) in self.rows[i].chunks_exact(w).enumerate() {
            accumulate(&mut acc, c, sequence.term(k + u));
        }
        acc
    }

    /// Whether every row's recurrence holds at every offset whose window ends at term `from` or
    /// later.
    fn annihilates(&self, sequence: &Sequence<F>, from: usize) -> bool {
        (0..self.width).all(|i| {
            let degree = self.degrees[i];
            (from.saturating_sub(degree)..sequence.len().saturating_sub(degree))
                .all(|k| self.discrepancy(i, sequence, k).iter().all(F::is_zero))
        })
    }

    /// The generator evaluated at `point`, row-major.
    fn evaluate(&self, point: F) -> Vec<F> {
        let w = self.width;
        let mut out = vec![F::zero(); w * w];
        for (i, row) in self.rows.iter().enumerate() {
            let mut power = F::one();
            for c in row.chunks_exact(w) {
                for (x, a) in out[i * w..(i + 1) * w].iter_mut().zip(c) {
                    *x += *a * power;
                }
                power *= point;
            }
        }
        out
    }

    /// The degree of the determinant, which is the sum of the row degrees when the matrix of
    /// leading row coefficients is nonsingular (the generator is row reduced), and `None` when it
    /// is singular.
    fn determinant_degree(&self) -> Option<usize> {
        let w = self.width;
        let mut leading = Vec::with_capacity(w * w);
        for (row, degree) in self.rows.iter().zip(&self.degrees) {
            leading.extend_from_slice(&row[degree * w..(degree + 1) * w]);
        }
        (rank(&mut leading, w, w) == w).then(|| self.degrees.iter().sum())
    }
}

/// The rank of a `rows x cols` row-major matrix, which is destroyed.
fn rank<F: Element>(matrix: &mut [F], rows: usize, cols: usize) -> usize {
    let mut rank = 0;
    for col in 0..cols {
        let Some(pivot) = (rank..rows).find(|r| !matrix[r * cols + col].is_zero()) else {
            continue;
        };
        for c in 0..cols {
            matrix.swap(rank * cols + c, pivot * cols + c);
        }
        let inverse = matrix[rank * cols + col].inverse();
        for r in rank + 1..rows {
            let factor = matrix[r * cols + col] * inverse;
            if factor.is_zero() {
                continue;
            }
            for c in col..cols {
                let above = matrix[rank * cols + c];
                matrix[r * cols + c] -= factor * above;
            }
        }
        rank += 1;
        if rank == rows {
            break;
        }
    }
    rank
}

/// Why a sequence did not determine a generator of the expected determinant degree.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Undetermined {
    /// The sequence has fewer terms than the held-out tail asks for.
    Empty,
    /// The candidate's leading coefficients are singular, so its rows are not a reduced basis.
    Singular,
    /// The candidate's determinant degree is not the expected dimension.
    Degree { found: usize, expected: usize },
    /// The candidate fails on a held-out term.
    HeldOut,
}

/// The arm that computes a generator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Arm {
    /// One order at a time: `3 w D^2` products.
    Quadratic,
    /// Divide and conquer over entrywise univariate products, from this base order down.
    Divided { base: usize },
}

/// The generator of the first `len - slack` terms, accepted only if its determinant degree is
/// `dimension` and its recurrences hold on the `slack` held-out terms.
///
/// A sequence one term short of `2 ceil(D / w)` can still give a candidate of degree `D`, as a
/// scalar sequence of `2 D - 1` terms can, so the degree alone decides nothing; the held-out terms
/// reject such a candidate except with probability about `1 / |F|` a term.
pub fn determined<F: Element>(
    sequence: &Sequence<F>,
    dimension: usize,
    slack: usize,
    threads: usize,
    arm: Arm,
) -> Result<Generator<F>, Undetermined> {
    let Some(length) = sequence.len().checked_sub(slack) else {
        return Err(Undetermined::Empty);
    };
    let generator = generate(sequence, length, threads, arm);
    match generator.determinant_degree() {
        None => Err(Undetermined::Singular),
        Some(found) if found != dimension => Err(Undetermined::Degree {
            found,
            expected: dimension,
        }),
        Some(_) if !generator.annihilates(sequence, length) => Err(Undetermined::HeldOut),
        Some(_) => Ok(generator),
    }
}

/// The minimal left generator of the first `length` terms by `arm`.
pub fn generate<F: Element>(
    sequence: &Sequence<F>,
    length: usize,
    threads: usize,
    arm: Arm,
) -> Generator<F> {
    match arm {
        Arm::Quadratic => quadratic(sequence, length, threads),
        Arm::Divided { base } => divided(sequence, length, threads, base),
    }
}

/// Field products in one order below which a team costs more than it returns.
const TEAM_PRODUCTS: usize = 250_000;

/// The threads an order of `work` field products runs on. The tests put every order on the team.
fn team_for(work: usize, threads: usize) -> usize {
    if cfg!(test) || work >= TEAM_PRODUCTS {
        threads
    } else {
        1
    }
}

/// Runs `job` on every item, on up to `threads` scoped threads that take the items in turn.
fn on_team<T: Send>(threads: usize, items: impl Iterator<Item = T>, job: impl Fn(T) + Sync) {
    if threads <= 1 {
        items.for_each(job);
        return;
    }
    let mut shares: Vec<Vec<T>> = (0..threads).map(|_| Vec::new()).collect();
    for (at, item) in items.enumerate() {
        shares[at % threads].push(item);
    }
    std::thread::scope(|scope| {
        let job = &job;
        let mut shares = shares.into_iter();
        let mine = shares.next();
        for share in shares.filter(|share| !share.is_empty()) {
            scope.spawn(move || share.into_iter().for_each(job));
        }
        mine.into_iter().flatten().for_each(job);
    });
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
fn eliminate<F: Element>(residual: &[F], cols: usize, order: &[usize]) -> Elimination<F> {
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

/// A row an order clears: its index, its coefficients and its tail taken out of the basis while
/// the pivots are read, and its combination of the pivots.
type Cleared<F> = (usize, Vec<F>, Vec<F>, Vec<F>);

/// Quadratic matrix Berlekamp–Massey on the first `length` terms: an approximant basis of
/// `[S(x); -I]` at shift `(0, .., 0, 1, .., 1)`, one order at a time.
///
/// A row is `[c | n]` with `c S = n mod x^k`. Only `c` is kept, stored as the recurrence it
/// stands for (coefficient `u` of row `i` is the coefficient of `x^{degree - u}` of `c`), so
/// multiplying a row by `x` appends a zero. Of `n` only the coefficients of order `k` and above
/// are kept, since nothing below is read again; they exist only while a row's degree exceeds `k`.
pub fn quadratic<F: Element>(
    sequence: &Sequence<F>,
    length: usize,
    threads: usize,
) -> Generator<F> {
    let w = sequence.width;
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
    let (mut residual_products, mut update_products) = (0_u64, 0_u64);
    for k in 0..length {
        let work = degrees.iter().map(|d| d.min(&k) + 1).sum::<usize>() * w * w;
        residual_products += work as u64;
        let team = team_for(work, threads);
        on_team(
            team,
            residual.chunks_exact_mut(w).enumerate(),
            |(i, out)| {
                out.fill(F::zero());
                let degree = degrees[i];
                for u in degree.saturating_sub(k)..=degree {
                    let coefficient = &rows[i][u * w..(u + 1) * w];
                    accumulate(out, coefficient, sequence.term(k + u - degree));
                }
                for (x, t) in out.iter_mut().zip(&tails[i]) {
                    *x -= *t;
                }
            },
        );

        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by_key(|&i| (degrees[i], i));
        let Elimination {
            pivots,
            combinations,
        } = eliminate(&residual, w, &order);

        let mut work = 0;
        let mut jobs: Vec<Cleared<F>> = combinations
            .into_iter()
            .map(|(i, h)| {
                work += h
                    .iter()
                    .zip(&pivots)
                    .filter(|(f, _)| !f.is_zero())
                    .map(|(_, p)| (degrees[*p] + 1) * w)
                    .sum::<usize>();
                (
                    i,
                    std::mem::take(&mut rows[i]),
                    std::mem::take(&mut tails[i]),
                    h,
                )
            })
            .collect();
        update_products += work as u64;
        let team = team_for(work, threads);
        on_team(team, jobs.iter_mut(), |(i, row, tail, h)| {
            for (factor, &p) in h.iter().zip(&pivots) {
                if factor.is_zero() {
                    continue;
                }
                // The pivot's degree is at most this row's, so its coefficients land at the end.
                let offset = (degrees[*i] - degrees[p]) * w;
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
        });
        for (i, row, tail, _) in jobs {
            rows[i] = row;
            tails[i] = tail;
        }
        for i in 0..n {
            if pivots.contains(&i) {
                // Times x: the recurrence gains a zero top coefficient, and the coefficients of
                // `n` of order above `k` are the ones of order `k` and above before.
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
        residual_products,
        update_products,
    }
}

/// A matrix of univariate polynomials, entry `(r, c)` in ascending powers at `r * cols + c`.
struct PolyMatrix<F> {
    cols: usize,
    entries: Vec<Vec<F>>,
}

/// An approximant basis of `series` (with `rows` rows) at `order`, one order at a time, for the
/// row degrees in `shift`, which it advances. `M-Basis` of Giorgi, Jeannerod and Villard.
fn m_basis<F: Element>(series: &PolyMatrix<F>, order: usize, shift: &mut [usize]) -> PolyMatrix<F> {
    let (n, m) = (shift.len(), series.cols);
    let mut flat = vec![F::zero(); order * n * m];
    for (at, entry) in series.entries.iter().enumerate() {
        for (k, coefficient) in entry.iter().take(order).enumerate() {
            flat[k * n * m + at] = *coefficient;
        }
    }
    // Row `i` in ascending powers, `n` entries a power.
    let mut rows: Vec<Vec<F>> = (0..n)
        .map(|i| {
            let mut row = vec![F::zero(); n];
            row[i] = F::one();
            row
        })
        .collect();
    let mut residual = vec![F::zero(); n * m];
    for k in 0..order {
        for (row, out) in rows.iter().zip(residual.chunks_exact_mut(m)) {
            out.fill(F::zero());
            for (t, coefficient) in row.chunks_exact(n).enumerate().take(k + 1) {
                accumulate(
                    out,
                    coefficient,
                    &flat[(k - t) * n * m..(k - t + 1) * n * m],
                );
            }
        }
        let mut by_degree: Vec<usize> = (0..n).collect();
        by_degree.sort_by_key(|&i| (shift[i], i));
        let Elimination {
            pivots,
            combinations,
        } = eliminate(&residual, m, &by_degree);
        for (i, h) in combinations {
            let mut row = std::mem::take(&mut rows[i]);
            for (factor, &p) in h.iter().zip(&pivots) {
                if row.len() < rows[p].len() {
                    row.resize(rows[p].len(), F::zero());
                }
                for (x, y) in row.iter_mut().zip(&rows[p]) {
                    *x -= *factor * *y;
                }
            }
            rows[i] = row;
        }
        for p in pivots {
            shift[p] += 1;
            rows[p].splice(0..0, std::iter::repeat_n(F::zero(), n));
        }
    }
    let mut entries = vec![Vec::new(); n * n];
    for (i, row) in rows.iter().enumerate() {
        for (j, entry) in entries[i * n..(i + 1) * n].iter_mut().enumerate() {
            entry.extend(row.chunks_exact(n).map(|coefficient| coefficient[j]));
            trim(entry);
        }
    }
    PolyMatrix { cols: n, entries }
}

fn trim<F: Element>(coefficients: &mut Vec<F>) {
    while coefficients.last().is_some_and(F::is_zero) {
        coefficients.pop();
    }
}

/// Coefficients `from..to` of `a * b`, each entry a sum of the crate's univariate products.
fn product<F: Element>(
    a: &PolyMatrix<F>,
    b: &PolyMatrix<F>,
    from: usize,
    to: usize,
    threads: usize,
) -> PolyMatrix<F> {
    let polynomials = |matrix: &PolyMatrix<F>| -> Vec<UnivariatePolynomial<F>> {
        matrix
            .entries
            .iter()
            .map(|entry| UnivariatePolynomial::new(&entry[..entry.len().min(to)]))
            .collect()
    };
    let (left, right) = (polynomials(a), polynomials(b));
    let inner = a.cols;
    let mut entries = vec![Vec::new(); a.entries.len() / inner * b.cols];
    on_team(
        threads,
        entries.chunks_mut(b.cols).enumerate(),
        |(i, out)| {
            for (c, entry) in out.iter_mut().enumerate() {
                for j in 0..inner {
                    let (x, y) = (&left[i * inner + j], &right[j * b.cols + c]);
                    if x.is_zero() || y.is_zero() {
                        continue;
                    }
                    let term = x * y;
                    let coefficients = term.coefficients();
                    let end = coefficients.len().min(to);
                    if end <= from {
                        continue;
                    }
                    if entry.len() < end - from {
                        entry.resize(end - from, F::zero());
                    }
                    for (sum, value) in entry.iter_mut().zip(&coefficients[from..end]) {
                        *sum += *value;
                    }
                }
                trim(entry);
            }
        },
    );
    PolyMatrix {
        cols: b.cols,
        entries,
    }
}

/// An approximant basis of `series` at `order`: `PM-Basis` of Giorgi, Jeannerod and Villard, with
/// [`m_basis`] at orders of `base` and below. The two halves compose to the basis `m_basis` alone
/// returns, since its orders `order / 2..order` are its orders `0..` on the residual.
fn pm_basis<F: Element>(
    series: &PolyMatrix<F>,
    order: usize,
    shift: &mut [usize],
    threads: usize,
    base: usize,
) -> PolyMatrix<F> {
    if order <= base.max(1) {
        return m_basis(series, order, shift);
    }
    let half = order / 2;
    let low = pm_basis(series, half, shift, threads, base);
    let residual = product(&low, series, half, order, threads);
    let high = pm_basis(&residual, order - half, shift, threads, base);
    product(&high, &low, 0, usize::MAX, threads)
}

/// The same generator through a divide-and-conquer approximant basis of `[S(x); -I]`, whose
/// polynomial-matrix products are entrywise sums of the crate's univariate products.
pub fn divided<F: Element>(
    sequence: &Sequence<F>,
    length: usize,
    threads: usize,
    base: usize,
) -> Generator<F> {
    let w = sequence.width;
    let n = 2 * w;
    let mut entries = vec![Vec::new(); n * w];
    for (at, entry) in entries.iter_mut().take(w * w).enumerate() {
        entry.extend((0..length).map(|k| sequence.term(k)[at]));
    }
    for i in 0..w {
        entries[(w + i) * w + i].push(-F::one());
    }
    let series = PolyMatrix { cols: w, entries };
    let mut shift: Vec<usize> = (0..n).map(|i| usize::from(i >= w)).collect();
    let basis = pm_basis(&series, length, &mut shift, threads, base);
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&i| (shift[i], i));
    order.truncate(w);
    let rows = order
        .iter()
        .map(|&i| {
            let degree = shift[i];
            let mut row = vec![F::zero(); (degree + 1) * w];
            for j in 0..w {
                for (power, coefficient) in basis.entries[i * n + j].iter().enumerate() {
                    row[(degree - power) * w + j] = *coefficient;
                }
            }
            row
        })
        .collect();
    Generator {
        width: w,
        degrees: order.iter().map(|&i| shift[i]).collect(),
        rows,
        residual_products: 0,
        update_products: 0,
    }
}

/// A planted generator in Popov form: row `i` is `x^{degrees[i]} e_i` plus `taps` lower terms,
/// each a dense `1 x w` coefficient at a power below every row degree.
pub struct Planted<F> {
    width: usize,
    degrees: Vec<usize>,
    /// Row `i`'s lower terms as `(power, coefficient)`.
    taps: Vec<Vec<(usize, Vec<F>)>>,
}

impl<F: Element> Planted<F> {
    /// Row degrees `ceil(D / w)` on the first `D mod w` rows and `floor(D / w)` on the rest, and
    /// up to `taps` lower terms a row, the constant term among them.
    pub fn new(width: usize, dimension: usize, taps: usize, rng: &mut StdRng) -> Self {
        use rand::Rng;
        let (low, extra) = (dimension / width, dimension % width);
        let degrees: Vec<usize> = (0..width).map(|i| low + usize::from(i < extra)).collect();
        let rows = (0..width)
            .map(|_| {
                let mut powers = vec![0];
                while powers.len() < taps.min(low) {
                    let power = rng.gen_range(0..low);
                    if !powers.contains(&power) {
                        powers.push(power);
                    }
                }
                powers.truncate(low);
                powers
                    .into_iter()
                    .map(|power| (power, (0..width).map(|_| F::random(rng)).collect()))
                    .collect()
            })
            .collect();
        Self {
            width,
            degrees,
            taps: rows,
        }
    }

    /// A sequence of `len` terms obeying the recurrence, whose free rows are `initial(k, i)`.
    pub fn sequence(
        &self,
        len: usize,
        mut initial: impl FnMut(usize, usize) -> Vec<F>,
    ) -> Sequence<F> {
        let w = self.width;
        let mut terms: Vec<F> = Vec::with_capacity(len * w * w);
        for k in 0..len {
            for i in 0..w {
                let degree = self.degrees[i];
                let row = if k < degree {
                    initial(k, i)
                } else {
                    let mut acc = vec![F::zero(); w];
                    for (power, c) in &self.taps[i] {
                        let at = (k - degree + power) * w * w;
                        accumulate(&mut acc, c, &terms[at..at + w * w]);
                    }
                    acc.into_iter().map(|x| -x).collect()
                };
                terms.extend(row);
            }
        }
        Sequence { width: w, terms }
    }

    /// A sequence with uniformly random free rows.
    pub fn random_sequence(&self, len: usize, rng: &mut StdRng) -> Sequence<F> {
        let w = self.width;
        self.sequence(len, |_, _| (0..w).map(|_| F::random(rng)).collect())
    }

    /// The planted matrix evaluated at `point`, row-major.
    fn evaluate(&self, point: F) -> Vec<F> {
        let w = self.width;
        let mut out = vec![F::zero(); w * w];
        for i in 0..w {
            out[i * w + i] = point.pow(self.degrees[i] as u128);
            for (power, c) in &self.taps[i] {
                let scale = point.pow(*power as u128);
                for (x, a) in out[i * w..(i + 1) * w].iter_mut().zip(c) {
                    *x += *a * scale;
                }
            }
        }
        out
    }
}

/// The determinant of a `w x w` row-major matrix.
fn determinant<F: Element>(mut matrix: Vec<F>, w: usize) -> F {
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
            for c in col..w {
                let above = matrix[col * w + c];
                matrix[r * w + c] -= factor * above;
            }
        }
    }
    det
}

/// The points [`dump_text`] evaluates determinants at.
const DUMP_POINTS: [u64; 3] = [2, 3, 5];

/// `--dump` (#2003): the sequence a cell generated from, Zeebra's generator's row degrees, and
/// the determinants of that generator and of the planted matrix at [`DUMP_POINTS`], as the
/// `zeebra-matrix-sequence v1` file `tools/external/linbox-driver planted` reads. Another
/// engine's generator of the first `length` terms has the same determinant up to a constant.
fn dump_text<F: Element>(
    modulus: &str,
    dimension: usize,
    length: usize,
    sequence: &Sequence<F>,
    generator: &Generator<F>,
    planted: &Planted<F>,
) -> String {
    use std::fmt::Write as _;
    let w = sequence.width;
    let join = |values: &mut dyn Iterator<Item = String>| values.collect::<Vec<_>>().join(" ");
    let mut out = String::new();
    writeln!(out, "zeebra-matrix-sequence v1").unwrap();
    writeln!(out, "modulus {modulus}").unwrap();
    writeln!(out, "width {w}").unwrap();
    writeln!(out, "dimension {dimension}").unwrap();
    writeln!(out, "length {length}").unwrap();
    writeln!(out, "slack {}", sequence.len() - length).unwrap();
    writeln!(out, "terms").unwrap();
    for k in 0..sequence.len() {
        writeln!(
            out,
            "{}",
            join(&mut sequence.term(k).iter().map(ToString::to_string))
        )
        .unwrap();
    }
    writeln!(out, "degrees").unwrap();
    writeln!(
        out,
        "{}",
        join(&mut generator.degrees.iter().map(ToString::to_string))
    )
    .unwrap();
    writeln!(out, "determinants {}", DUMP_POINTS.len()).unwrap();
    for point in DUMP_POINTS {
        let x = F::new(point);
        let ours = determinant(generator.evaluate(x), w);
        let theirs = determinant(planted.evaluate(x), w);
        writeln!(out, "{x} {ours} {theirs}").unwrap();
    }
    writeln!(out, "end").unwrap();
    out
}

/// One measured cell as a JSON line.
#[allow(clippy::too_many_arguments)]
fn measure<F: Element>(
    field: &str,
    dimension: usize,
    width: usize,
    slack: usize,
    threads: usize,
    arm: Arm,
    taps: usize,
    seed: u64,
    dump: Option<(&str, &str)>,
) -> bool {
    let mut rng = StdRng::seed_from_u64(seed);
    let planted = Planted::<F>::new(width, dimension, taps, &mut rng);
    let length = 2 * dimension.div_ceil(width);
    let start = Instant::now();
    let sequence = planted.random_sequence(length + slack, &mut rng);
    let generate_seconds = start.elapsed().as_secs_f64();
    let start = Instant::now();
    let generator = generate(&sequence, length, threads, arm);
    let seconds = start.elapsed().as_secs_f64();
    if let Some((modulus, path)) = dump {
        let text = dump_text(modulus, dimension, length, &sequence, &generator, &planted);
        if let Err(error) = std::fs::write(path, text) {
            eprintln!("matrix_generator: cannot write {path}: {error}");
            return false;
        }
    }
    let found = generator.determinant_degree();
    let held = generator.annihilates(&sequence, length);
    let (name, base) = match arm {
        Arm::Quadratic => ("quadratic", 0),
        Arm::Divided { base } => ("divided", base),
    };
    println!(
        "{{\"instrument\":\"matrix_generator\",\"arm\":\"{name}\",\"base\":{base},\
         \"field\":\"{field}\",\"dimension\":{dimension},\"width\":{width},\"length\":{length},\
         \"slack\":{slack},\"threads\":{threads},\"taps\":{taps},\"seed\":{seed},\
         \"seconds\":{seconds:.6},\"generate_seconds\":{generate_seconds:.6},\
         \"residual_products\":{},\"update_products\":{},\"determinant_degree\":{},\
         \"max_row_degree\":{},\"held_out_terms_hold\":{held}}}",
        generator.residual_products,
        generator.update_products,
        found.map_or("null".to_string(), |d| d.to_string()),
        generator.degrees.iter().max().copied().unwrap_or(0),
    );
    found == Some(dimension) && held
}

/// The scalar comparand: the crate's Berlekamp–Massey on `2 D` terms of a planted recurrence.
fn measure_scalar<F: Element>(field: &str, dimension: usize, taps: usize, seed: u64) -> bool {
    let mut rng = StdRng::seed_from_u64(seed);
    let planted = Planted::<F>::new(1, dimension, taps, &mut rng);
    let sequence = planted.random_sequence(2 * dimension, &mut rng);
    let start = Instant::now();
    let recurrence = berlekamp_massey(&sequence.terms);
    let seconds = start.elapsed().as_secs_f64();
    let degree = recurrence.len() - 1;
    println!(
        "{{\"instrument\":\"matrix_generator\",\"arm\":\"scalar\",\"base\":0,\"field\":\"{field}\",\
         \"dimension\":{dimension},\"width\":1,\"length\":{},\"slack\":0,\"threads\":1,\
         \"taps\":{taps},\"seed\":{seed},\"seconds\":{seconds:.6},\"generate_seconds\":0,\
         \"residual_products\":0,\"update_products\":0,\"determinant_degree\":{degree},\
         \"max_row_degree\":{degree},\"held_out_terms_hold\":true}}",
        2 * dimension
    );
    degree == dimension
}

fn usage() -> ExitCode {
    eprintln!(
        "usage: matrix_generator --field goldilocks|wide353|m31|f65537 --dimension D --width W \
         [--arm quadratic|divided|scalar] [--base N] [--threads T] [--slack S] [--taps K] \
         [--seed N] [--dump FILE]"
    );
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let value = |name: &str| {
        args.iter()
            .position(|a| a == name)
            .and_then(|at| args.get(at + 1))
            .map(String::as_str)
    };
    let number = |name: &str, default: usize| {
        value(name).map_or(Some(default), |text| text.parse::<usize>().ok())
    };
    let (Some(field), Some(dimension), Some(width)) = (
        value("--field"),
        number("--dimension", 0),
        number("--width", 1),
    ) else {
        return usage();
    };
    let (Some(threads), Some(slack), Some(taps), Some(seed), Some(base)) = (
        number("--threads", 1),
        number("--slack", 4),
        number("--taps", 8),
        number("--seed", 1964),
        number("--base", 32),
    ) else {
        return usage();
    };
    if dimension == 0 || width == 0 || threads == 0 || base == 0 {
        return usage();
    }
    let arm = match value("--arm").unwrap_or("quadratic") {
        "quadratic" => Some(Arm::Quadratic),
        "divided" => Some(Arm::Divided { base }),
        "scalar" => None,
        _ => return usage(),
    };
    let modulus = match field {
        "goldilocks" => "18446744069414584321",
        "wide353" => "18446744073709551263",
        "m31" => "2147483647",
        "f65537" => "65537",
        _ => return usage(),
    };
    macro_rules! run {
        ($f:ty) => {
            match arm {
                Some(arm) => measure::<$f>(
                    field,
                    dimension,
                    width,
                    slack,
                    threads,
                    arm,
                    taps,
                    seed as u64,
                    value("--dump").map(|path| (modulus, path)),
                ),
                None => measure_scalar::<$f>(field, dimension, taps, seed as u64),
            }
        };
    }
    let determined = match field {
        "goldilocks" => run!(Goldilocks),
        "wide353" => run!(Wide353),
        "m31" => run!(Mersenne31),
        "f65537" => run!(Zp65537),
        _ => return usage(),
    };
    if determined {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

#[cfg(test)]
mod tests {
    use super::{
        accumulate, determinant, determined, divided, dump_text, generate, quadratic, rank, Arm,
        Element, Generator, Goldilocks, Mersenne31, Planted, Sequence, Undetermined, Wide353,
    };
    use rand::{rngs::StdRng, SeedableRng};
    use zeebra::{berlekamp_massey, fields::Zp13, FiniteField};

    /// The rank of the block Hankel matrix `[S_{i+j}]` with `blocks` block rows and columns: the
    /// determinant degree of the minimal generator, by definition and with no approximant in it.
    fn hankel_rank<F: Element>(sequence: &Sequence<F>, blocks: usize) -> usize {
        let w = sequence.width;
        let side = blocks * w;
        let mut matrix = vec![F::zero(); side * side];
        for i in 0..blocks {
            for j in 0..blocks {
                let term = sequence.term(i + j);
                for a in 0..w {
                    for b in 0..w {
                        matrix[(i * w + a) * side + j * w + b] = term[a * w + b];
                    }
                }
            }
        }
        rank(&mut matrix, side, side)
    }

    /// Every check a planted case owes: the generator annihilates the sequence and its held-out
    /// tail, is row reduced with determinant degree `D`, and has the planted determinant up to a
    /// constant at two random points.
    fn check_planted<F: Element>(width: usize, dimension: usize, taps: usize, seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        let planted = Planted::<F>::new(width, dimension, taps, &mut rng);
        let length = 2 * dimension.div_ceil(width);
        let sequence = planted.random_sequence(length + 5, &mut rng);
        for arm in [Arm::Quadratic, Arm::Divided { base: 4 }] {
            let generator = determined(&sequence, dimension, 5, 1, arm).expect("determined");
            assert!(generator.annihilates(&sequence, 0), "{arm:?}");
            assert_eq!(generator.determinant_degree(), Some(dimension));
            let (a, b) = (F::random(&mut rng), F::random(&mut rng));
            let ours = |x| determinant(generator.evaluate(x), width);
            let theirs = |x| determinant(planted.evaluate(x), width);
            assert!(!theirs(a).is_zero() && !theirs(b).is_zero());
            assert_eq!(ours(a) * theirs(b), ours(b) * theirs(a), "{arm:?}");
        }
    }

    /// #2003: the dump carries every term the cell generated from, and determinants of Zeebra's
    /// generator and of the planted matrix that differ by one constant at the three points.
    #[test]
    fn the_dump_is_the_sequence_and_proportional_determinants() {
        let (width, dimension, slack) = (3, 20, 4);
        let mut rng = StdRng::seed_from_u64(2003);
        let planted = Planted::<Goldilocks>::new(width, dimension, 3, &mut rng);
        let length = 2 * dimension.div_ceil(width);
        let sequence = planted.random_sequence(length + slack, &mut rng);
        let generator = generate(&sequence, length, 1, Arm::Quadratic);
        let text = dump_text(
            "18446744069414584321",
            dimension,
            length,
            &sequence,
            &generator,
            &planted,
        );
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(
            &lines[..7],
            &[
                "zeebra-matrix-sequence v1",
                "modulus 18446744069414584321",
                "width 3",
                "dimension 20",
                "length 14",
                "slack 4",
                "terms"
            ]
        );
        let terms = &lines[7..7 + length + slack];
        for (k, line) in terms.iter().enumerate() {
            let row: Vec<String> = sequence.term(k).iter().map(ToString::to_string).collect();
            assert_eq!(*line, row.join(" "));
        }
        let rest = &lines[7 + length + slack..];
        assert_eq!(rest[0], "degrees");
        let mut degrees: Vec<usize> = rest[1].split(' ').map(|d| d.parse().unwrap()).collect();
        degrees.sort_unstable();
        assert_eq!(degrees, vec![6, 7, 7]);
        assert_eq!((rest[2], rest[6]), ("determinants 3", "end"));
        assert!(text.ends_with("end\n"));
        let values: Vec<Vec<Goldilocks>> = rest[3..6]
            .iter()
            .map(|l| {
                l.split(' ')
                    .map(|v| Goldilocks::from_str(v).unwrap())
                    .collect()
            })
            .collect();
        for (row, point) in values.iter().zip([2u64, 3, 5]) {
            let x = Goldilocks::new(point);
            assert_eq!(row[0], x);
            assert_eq!(row[1], determinant(generator.evaluate(x), width));
            assert_eq!(row[2], determinant(planted.evaluate(x), width));
            assert!(row[2] != Goldilocks::new(0));
            assert_eq!(row[1] * values[0][2], values[0][1] * row[2]);
        }
    }

    // A planted Popov generator with unequal row degrees is recovered over both 64-bit fields.
    #[test]
    fn planted_generator_is_recovered_over_wide_fields() {
        for (width, dimension) in [(1, 9), (2, 11), (3, 20), (4, 37), (8, 67)] {
            check_planted::<Goldilocks>(width, dimension, 3, 7 + width as u64);
            check_planted::<Wide353>(width, dimension, usize::MAX, 11 + width as u64);
        }
        check_planted::<Mersenne31>(4, 50, 5, 3);
    }

    // Over GF(13) a random sequence is often degenerate, so the oracle is the block Hankel rank.
    #[test]
    fn determinant_degree_is_the_block_hankel_rank_over_a_small_field() {
        let mut rng = StdRng::seed_from_u64(13);
        for case in 0..60 {
            let width = 1 + case % 4;
            let dimension = width * (1 + case % 5) + case % 3;
            let planted = Planted::<Zp13>::new(width, dimension, 4, &mut rng);
            // `2 D + 6` terms cover any left and right degrees, however unbalanced.
            let blocks = dimension + 2;
            let sequence = planted.random_sequence(2 * dimension + 6, &mut rng);
            let expected = hankel_rank(&sequence, blocks);
            for arm in [Arm::Quadratic, Arm::Divided { base: 3 }] {
                let generator = generate(&sequence, sequence.len(), 1, arm);
                assert!(generator.annihilates(&sequence, 0), "case {case} {arm:?}");
                assert_eq!(
                    generator.determinant_degree(),
                    Some(expected),
                    "case {case}"
                );
            }
        }
    }

    // At width one the generator is the crate's Berlekamp–Massey recurrence, up to its scale.
    #[test]
    fn width_one_agrees_with_scalar_berlekamp_massey() {
        let mut rng = StdRng::seed_from_u64(1);
        for dimension in [1, 2, 7, 40] {
            let planted = Planted::<Goldilocks>::new(1, dimension, usize::MAX, &mut rng);
            let sequence = planted.random_sequence(2 * dimension, &mut rng);
            let scalar = berlekamp_massey(&sequence.terms);
            let generator = quadratic(&sequence, sequence.len(), 1);
            let lead = generator.rows[0][dimension];
            let monic: Vec<_> = generator.rows[0].iter().map(|c| *c / lead).collect();
            assert_eq!(monic, scalar);
        }
    }

    // Zero and rank-deficient leading terms, a zero sequence, a nilpotent recurrence and a
    // repeated column: each generator still annihilates and has the block Hankel rank.
    #[test]
    fn degenerate_sequences_are_generated_exactly() {
        let mut rng = StdRng::seed_from_u64(99);
        let w = 3;
        let planted = Planted::<Goldilocks>::new(w, 14, 3, &mut rng);
        let random = |rng: &mut StdRng| (0..w).map(|_| Goldilocks::random(rng)).collect::<Vec<_>>();
        let mut cases = Vec::new();
        // The first two terms are zero.
        cases.push(planted.sequence(34, |k, _| {
            if k < 2 {
                vec![Goldilocks::new(0); w]
            } else {
                random(&mut rng)
            }
        }));
        // Every free row is a multiple of one vector, so each leading term has rank one.
        let line = random(&mut rng);
        cases.push(planted.sequence(34, |_, _| {
            let scale = Goldilocks::random(&mut rng);
            line.iter().map(|x| *x * scale).collect()
        }));
        // The zero sequence.
        cases.push(planted.sequence(34, |_, _| vec![Goldilocks::new(0); w]));
        // A repeated column, as a block of projections with a repeated vector gives.
        let mut repeated = planted.random_sequence(34, &mut rng);
        for cell in repeated.terms.chunks_exact_mut(w) {
            cell[2] = cell[0];
        }
        cases.push(repeated);
        // A nilpotent recurrence: no constant term, so the sequence is zero from term `D / w` on.
        let mut nilpotent = Planted::<Goldilocks>::new(2, 8, 0, &mut rng);
        nilpotent.taps.iter_mut().for_each(Vec::clear);
        cases.push(nilpotent.random_sequence(22, &mut rng));
        for (case, sequence) in cases.iter().enumerate() {
            // Terms `0..=2 blocks - 2` of at least `2 D + 6`, so no degree is cut off.
            let blocks = sequence.len() / 2 - 1;
            let expected = hankel_rank(sequence, blocks);
            for arm in [Arm::Quadratic, Arm::Divided { base: 2 }] {
                let generator = generate(sequence, sequence.len(), 1, arm);
                assert!(generator.annihilates(sequence, 0), "case {case} {arm:?}");
                assert_eq!(
                    generator.determinant_degree(),
                    Some(expected),
                    "case {case}"
                );
            }
        }
        // The zero sequence's generator is the identity.
        assert_eq!(quadratic(&cases[2], 34, 1).degrees, vec![0; w]);
    }

    // A sequence shorter than `2 ceil(D / w)` is rejected, by its degree or by a held-out term.
    #[test]
    fn a_short_sequence_is_detected() {
        let mut rng = StdRng::seed_from_u64(5);
        let (width, dimension) = (4, 42);
        let planted = Planted::<Wide353>::new(width, dimension, usize::MAX, &mut rng);
        let needed = 2 * dimension.div_ceil(width);
        let full = planted.random_sequence(needed + 3, &mut rng);
        for arm in [Arm::Quadratic, Arm::Divided { base: 4 }] {
            assert!(determined(&full, dimension, 3, 1, arm).is_ok());
            // Enough terms, none of them held out: the degree is all there is to check.
            assert!(determined(&full.prefix(needed), dimension, 0, 1, arm).is_ok());
            for short in 1..=6 {
                // The generator is taken from `needed - short` terms and three more are held out.
                let got = determined(&full.prefix(needed - short + 3), dimension, 3, 1, arm);
                assert!(
                    matches!(
                        got,
                        Err(Undetermined::Degree { .. }
                            | Undetermined::HeldOut
                            | Undetermined::Singular)
                    ),
                    "{short} short: {got:?}"
                );
            }
            assert_eq!(
                determined(&full.prefix(2), dimension, 3, 1, arm),
                Err(Undetermined::Empty)
            );
        }
    }

    // The divided arm returns the quadratic arm's generator, row for row, at every base order.
    #[test]
    fn divided_arm_equals_the_quadratic_arm() {
        let mut rng = StdRng::seed_from_u64(21);
        for (width, dimension) in [(1, 30), (2, 33), (4, 70), (5, 61)] {
            let planted = Planted::<Goldilocks>::new(width, dimension, 4, &mut rng);
            let sequence = planted.random_sequence(2 * dimension.div_ceil(width) + 3, &mut rng);
            let reference = quadratic(&sequence, sequence.len(), 1);
            for base in [1, 2, 5, 1000] {
                let other = divided(&sequence, sequence.len(), 1, base);
                assert_eq!(other.degrees, reference.degrees, "base {base}");
                assert_eq!(other.rows, reference.rows, "base {base}");
            }
        }
    }

    // A team returns the one-thread generator bit for bit, and the same product counts.
    #[test]
    fn threads_do_not_change_the_generator() {
        let mut rng = StdRng::seed_from_u64(8);
        let planted = Planted::<Goldilocks>::new(6, 600, 6, &mut rng);
        let sequence = planted.random_sequence(204, &mut rng);
        let one: Generator<Goldilocks> = quadratic(&sequence, 204, 1);
        assert_eq!(quadratic(&sequence, 204, 3), one);
        assert_eq!(one.determinant_degree(), Some(600));
        let divided_one = divided(&sequence, 204, 1, 16);
        assert_eq!(divided(&sequence, 204, 3, 16).rows, divided_one.rows);
        assert_eq!(divided_one.rows, one.rows);
    }

    // The counted products are the closed form of a generic run: `w^2` a coefficient of every
    // row for the residuals, and `w` a coefficient of each pivot row into each other row.
    #[test]
    fn product_counts_follow_the_generic_degree_profile() {
        let mut rng = StdRng::seed_from_u64(4);
        let (w, d) = (4_u64, 25_u64);
        let planted = Planted::<Goldilocks>::new(4, 100, usize::MAX, &mut rng);
        let sequence = planted.random_sequence(50, &mut rng);
        let generator = quadratic(&sequence, 50, 1);
        let (mut residual, mut update) = (0, 0);
        // Rows 0..w start at degree 0 and rows w..2w at 1; each order raises the w lowest.
        let mut degrees: Vec<u64> = (0..2 * w).map(|i| u64::from(i >= w)).collect();
        for k in 0..2 * d {
            degrees.sort_unstable();
            for degree in &degrees {
                residual += (degree.min(&k) + 1) * w * w;
            }
            for degree in degrees.iter_mut().take(w as usize) {
                update += w * (*degree + 1) * w;
                *degree += 1;
            }
        }
        assert_eq!(generator.residual_products, residual);
        assert_eq!(generator.update_products, update);
    }

    // `accumulate` is a row vector times a matrix.
    #[test]
    fn accumulate_is_a_row_times_a_matrix() {
        let f = Zp13::new;
        let mut acc = vec![f(1), f(0)];
        accumulate(&mut acc, &[f(2), f(3)], &[f(1), f(4), f(5), f(6)]);
        assert_eq!(acc, vec![f(1 + 2 + 15), f(8 + 18)]);
    }
}
