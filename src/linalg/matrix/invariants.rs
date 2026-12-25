//! Similarity invariants of a square matrix: characteristic and minimal polynomial, the
//! eigenvalues in the base field, and diagonalizability over it.
//!
//! Every result is exact. Nothing here draws a random vector: the minimal polynomial is taken
//! over standard basis vectors until their Krylov spaces span the whole space, which is the
//! certificate that the least common multiple is the minimal polynomial and not a divisor of it.
//! The one use of randomness is the root finding behind [`Matrix::eigenvalues`], which is Las
//! Vegas: the random choices decide how long it runs, never what it returns.

use crate::{
    berlekamp_massey, lcm,
    linalg::matrix::{Error, Matrix},
    roots, FiniteField, KnownOrder, Polynomial, UnivariatePolynomial,
};
use rand::{CryptoRng, RngCore};

/// `A v`, for the `n x n` matrix whose row-major elements are `a`.
pub(super) fn apply<F: FiniteField>(a: &[F], n: usize, v: &[F]) -> Vec<F> {
    (0..n)
        .map(|i| {
            a[i * n..(i + 1) * n]
                .iter()
                .zip(v)
                .fold(F::ZERO, |sum, (x, y)| sum + *x * *y)
        })
        .collect()
}

/// Reduce the `n x n` row-major matrix `h` to upper Hessenberg form by a similarity, in place.
///
/// Column `k` is cleared below the subdiagonal with the first nonzero entry found there as the
/// pivot. Each row operation is paired with the inverse column operation, so the result is
/// `E A E^-1` and has the characteristic polynomial of `A`. The only divisions are by pivots.
fn reduce_to_hessenberg<F: FiniteField>(h: &mut [F], n: usize) {
    for k in 0..n.saturating_sub(2) {
        let pivot_row = k + 1;
        let Some(found) = (pivot_row..n).find(|&i| !h[i * n + k].is_zero()) else {
            continue;
        };
        if found != pivot_row {
            for j in 0..n {
                h.swap(found * n + j, pivot_row * n + j);
            }
            for i in 0..n {
                h.swap(i * n + found, i * n + pivot_row);
            }
        }
        let inverse = F::ONE / h[pivot_row * n + k];
        for i in pivot_row + 1..n {
            let u = h[i * n + k] * inverse;
            if u.is_zero() {
                continue;
            }
            // Row i loses u times the pivot row, whose entries left of column k are zero.
            for j in k..n {
                let pivot_entry = h[pivot_row * n + j];
                h[i * n + j] -= u * pivot_entry;
            }
            // The pivot column gains u times column i: the inverse operation, from the right.
            for r in 0..n {
                let entry = h[r * n + i];
                h[r * n + pivot_row] += u * entry;
            }
        }
    }
}

/// `det(x I - H)` for an upper Hessenberg `H`, in ascending powers.
///
/// With `p_m` the characteristic polynomial of the leading `m x m` block, expanding the last
/// column gives
///
/// ```text
/// p_m = (x - h[m-1][m-1]) p_{m-1} - sum_{i < m-1} h[i][m-1] (h[i+1][i] ... h[m-1][m-2]) p_i
/// ```
///
/// which uses no division at all.
fn hessenberg_characteristic_polynomial<F: FiniteField>(h: &[F], n: usize) -> Vec<F> {
    let mut leading: Vec<Vec<F>> = Vec::with_capacity(n + 1);
    leading.push(vec![F::ONE]);
    for j in 0..n {
        let previous = &leading[j];
        let mut next = vec![F::ZERO; j + 2];
        for (d, c) in previous.iter().enumerate() {
            next[d + 1] += *c;
            next[d] -= h[j * n + j] * *c;
        }
        let mut subdiagonal_product = F::ONE;
        for i in (0..j).rev() {
            subdiagonal_product *= h[(i + 1) * n + i];
            if subdiagonal_product.is_zero() {
                break;
            }
            let factor = h[i * n + j] * subdiagonal_product;
            for (d, c) in leading[i].iter().enumerate() {
                next[d] -= factor * *c;
            }
        }
        leading.push(next);
    }
    leading
        .pop()
        .expect("the empty block's polynomial is there")
}

/// A subspace of `F^n`, grown one vector at a time, as rows in echelon form.
#[derive(Clone)]
pub(super) struct Span<F: FiniteField> {
    /// `rows[pivot_row[c]]` has its first nonzero entry, a one, in column `c`.
    pivot_row: Vec<Option<usize>>,
    rows: Vec<Vec<F>>,
}

impl<F: FiniteField> Span<F> {
    pub(super) fn new(n: usize) -> Self {
        Self {
            pivot_row: vec![None; n],
            rows: Vec::new(),
        }
    }

    pub(super) fn dimension(&self) -> usize {
        self.rows.len()
    }

    /// `v` minus its projection on the span: zero exactly when `v` is in it.
    fn reduce(&self, mut v: Vec<F>) -> Vec<F> {
        // Ascending columns: a row changes `v` only from its own pivot column on.
        for c in 0..v.len() {
            if v[c].is_zero() {
                continue;
            }
            if let Some(r) = self.pivot_row[c] {
                let factor = v[c];
                for (x, y) in v.iter_mut().zip(&self.rows[r]).skip(c) {
                    *x -= factor * *y;
                }
            }
        }
        v
    }

    pub(super) fn contains(&self, v: &[F]) -> bool {
        self.reduce(v.to_vec()).iter().all(|x| x.is_zero())
    }

    pub(super) fn insert(&mut self, v: &[F]) {
        let mut reduced = self.reduce(v.to_vec());
        if let Some(c) = reduced.iter().position(|x| !x.is_zero()) {
            let inverse = F::ONE / reduced[c];
            for x in &mut reduced[c..] {
                *x *= inverse;
            }
            self.pivot_row[c] = Some(self.rows.len());
            self.rows.push(reduced);
        }
    }
}

/// The monic polynomial `f` of least degree with `f(A) v = 0`, for the `n x n` matrix whose
/// row-major elements are `a`. A basis of the Krylov space of `v`, the span of every `A^k v`, is
/// added to `span`.
///
/// Write `mu` for the answer. Each round holds `w = f(A) v` for an `f` dividing `mu`, starting
/// from `f = 1`, and stops when `w` is zero: `f` then annihilates `v` and divides `mu`, so it is
/// `mu`. Otherwise the round reads one coordinate `j` of `w`, `A w`, `A^2 w`, ... and takes the
/// minimal recurrence `g` of that scalar sequence by Berlekamp–Massey. The sequence satisfies
/// the recurrence of the vectors, whose minimal polynomial is `mu / f`, so `g` divides `mu / f`
/// and `f g` again divides `mu`. `mu / f` has degree at most `n - deg f`, and twice that many
/// terms determine `g`. Coordinate `j` is chosen where `w` is nonzero, so the sequence starts
/// with a nonzero term, `g` has degree at least one, and there are at most `deg mu` rounds.
fn krylov_annihilator<F: FiniteField>(
    a: &[F],
    n: usize,
    v: &[F],
    span: &mut Span<F>,
) -> UnivariatePolynomial<F> {
    let mut annihilator = UnivariatePolynomial::one();
    let mut w = v.to_vec();
    while let Some(j) = w.iter().position(|x| !x.is_zero()) {
        let bound = n - annihilator.degree() as usize;
        let mut sequence = Vec::with_capacity(2 * bound);
        let mut krylov = Vec::with_capacity(bound + 1);
        let mut power = w;
        for k in 0..2 * bound {
            sequence.push(power[j]);
            if k <= bound {
                krylov.push(power.clone());
            }
            if k + 1 < 2 * bound {
                power = apply(a, n, &power);
            }
        }
        let factor = berlekamp_massey(&sequence);

        // The vectors x^i f(A) v over all rounds have one polynomial of each degree below
        // deg mu, so together they are a basis of the Krylov space of v.
        let mut next = vec![F::ZERO; n];
        for (c, vector) in factor.iter().zip(&krylov) {
            for (x, y) in next.iter_mut().zip(vector) {
                *x += *c * *y;
            }
        }
        for vector in &krylov[..factor.len() - 1] {
            span.insert(vector);
        }
        w = next;
        annihilator *= UnivariatePolynomial::new(&factor);
    }
    annihilator
}

impl<F: FiniteField> Matrix<F> {
    /// The dimension of a square matrix, or `NotSquare`.
    pub(super) fn square_dimension(&self) -> Result<usize, Error> {
        if self.is_square() {
            Ok(self.num_rows)
        } else {
            Err(Error::NotSquare {
                num_rows: self.num_rows,
                num_columns: self.num_columns,
            })
        }
    }

    /// The characteristic polynomial `det(x I - A)`: monic, of degree `n` for an `n x n` matrix.
    ///
    /// The matrix is reduced to upper Hessenberg form by a similarity, and the polynomial is
    /// read off that form by a three-term-style recurrence over its leading blocks. Cubic in
    /// `n`, with one field inversion per pivot and no other division, so it holds in every
    /// characteristic. The `0 x 0` matrix has characteristic polynomial 1.
    ///
    /// # Errors
    /// * `NotSquare` if the matrix is not square.
    pub fn characteristic_polynomial(&self) -> Result<UnivariatePolynomial<F>, Error> {
        let n = self.square_dimension()?;
        let mut hessenberg = self.elements.clone();
        reduce_to_hessenberg(&mut hessenberg, n);
        Ok(UnivariatePolynomial::new(
            &hessenberg_characteristic_polynomial(&hessenberg, n),
        ))
    }

    /// The minimal polynomial: the monic `mu` of least degree with `mu(A) = 0`.
    ///
    /// Exact and deterministic. For a vector `v`, let `mu_v` be the monic polynomial of least
    /// degree with `mu_v(A) v = 0`; it divides `mu`. The result is the least common multiple `L`
    /// of `mu_v` over standard basis vectors `v`, taken in order and skipping one that already
    /// lies in the span of the Krylov spaces (the spans of `v, A v, A^2 v, ...`) of the vectors
    /// used so far. The loop stops when those Krylov spaces span the whole space. `L` then
    /// annihilates each start vector, so each `A^k v` since `L(A)` commutes with `A`, so
    /// everything: `mu` divides `L`, and `L` divides `mu` because each `mu_v` does. It also stops
    /// once `L` has degree `n`, which only the characteristic polynomial reaches.
    ///
    /// Each `mu_v` comes from Berlekamp–Massey on one coordinate of the Krylov sequence. That
    /// alone yields a divisor of `mu_v`, so the candidate `g` is applied: while `g(A) v` is not
    /// zero the same step runs again on `g(A) v`, on a coordinate where that vector is nonzero,
    /// and multiplies its result into `g`. No random vector is drawn, so there is no failure
    /// probability, over GF(2) or any other field.
    ///
    /// A start vector costs `O(n^3)` field operations. One is enough when the first basis vector
    /// is cyclic, which is the generic case over a large field; a matrix with many invariant
    /// factors needs one per new direction, at most `n`. The `0 x 0` matrix has minimal
    /// polynomial 1.
    ///
    /// # Errors
    /// * `NotSquare` if the matrix is not square.
    pub fn minimal_polynomial(&self) -> Result<UnivariatePolynomial<F>, Error> {
        let n = self.square_dimension()?;
        let mut span = Span::new(n);
        let mut minimal = UnivariatePolynomial::one();
        let mut start = vec![F::ZERO; n];
        for i in 0..n {
            if span.dimension() == n || minimal.degree() as usize == n {
                break;
            }
            start[i] = F::ONE;
            if !span.contains(&start) {
                let annihilator = krylov_annihilator(&self.elements, n, &start, &mut span);
                minimal = lcm(&minimal, &annihilator);
            }
            start[i] = F::ZERO;
        }
        Ok(minimal)
    }
}

impl<F: KnownOrder> Matrix<F> {
    /// The distinct eigenvalues that lie in the base field, in unspecified order.
    ///
    /// These are the roots in `F` of the characteristic polynomial, each reported once whatever
    /// its multiplicity. An eigenvalue that lies only in an extension of `F` is not reported, so
    /// the result can be empty. `rng` drives the root finding; it affects the order of the
    /// result and the running time, not the set returned.
    ///
    /// # Errors
    /// * `NotSquare` if the matrix is not square.
    pub fn eigenvalues<R: RngCore + CryptoRng>(&self, rng: &mut R) -> Result<Vec<F>, Error> {
        Ok(roots(&self.characteristic_polynomial()?, rng))
    }

    /// True if the matrix is similar over `F` to a diagonal matrix: `P^-1 A P` is diagonal for
    /// some invertible `P` with entries in `F`.
    ///
    /// That holds exactly when the minimal polynomial is a product of distinct linear factors
    /// over `F`, which is when it has as many roots in `F` as its degree. A matrix whose
    /// eigenvalues lie in an extension is not diagonalizable over the base field, though it may
    /// be over the extension. `rng` drives the root finding and does not affect the answer.
    ///
    /// # Errors
    /// * `NotSquare` if the matrix is not square.
    pub fn is_diagonalizable_over_base<R: RngCore + CryptoRng>(
        &self,
        rng: &mut R,
    ) -> Result<bool, Error> {
        let minimal = self.minimal_polynomial()?;
        Ok(roots(&minimal, rng).len() == minimal.degree() as usize)
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::{krylov_annihilator, Span};
    use crate::{
        berlekamp_massey,
        fields::{Gf256, Zp18446744069414584321, Zp2, Zp541, Zp7},
        linalg::{Error, Matrix, MatrixParams},
        FiniteField, KnownOrder, Polynomial, UnivariatePolynomial, Zero,
    };
    use proptest::prelude::*;
    use rand::{rngs::StdRng, SeedableRng};

    const MAX_DIMENSION: usize = 6;

    pub(in crate::linalg::matrix) fn matrix_of<F: FiniteField + Arbitrary + 'static>(
        num_rows: usize,
        num_columns: usize,
    ) -> BoxedStrategy<Matrix<F>> {
        any_with::<Matrix<F>>(MatrixParams::from((num_rows, num_columns))).boxed()
    }

    /// A square matrix with arbitrary entries: over a large field its minimal polynomial is
    /// almost always the characteristic one.
    fn arbitrary_square<F: FiniteField + Arbitrary + 'static>() -> BoxedStrategy<Matrix<F>> {
        (0..=MAX_DIMENSION)
            .prop_flat_map(|n| matrix_of::<F>(n, n))
            .boxed()
    }

    /// A square matrix of rank at most `r`, so that zero is a repeated eigenvalue.
    fn low_rank_square<F: FiniteField + Arbitrary + 'static>() -> BoxedStrategy<Matrix<F>> {
        (0..=MAX_DIMENSION, 0..=MAX_DIMENSION)
            .prop_flat_map(|(n, r)| (matrix_of::<F>(n, r), matrix_of::<F>(r, n)))
            .prop_map(|(left, right)| &left * &right)
            .boxed()
    }

    /// A direct sum of Jordan blocks on two eigenvalues, conjugated by an arbitrary matrix when
    /// that matrix is invertible. Repeated blocks make the minimal polynomial a proper divisor
    /// of the characteristic one over a large field too.
    fn jordan_sum<F: FiniteField + Arbitrary + 'static>() -> BoxedStrategy<Matrix<F>> {
        (
            any::<[F; 2]>(),
            proptest::collection::vec((0..2usize, 1..=3usize), 0..=3),
        )
            .prop_flat_map(|(eigenvalues, blocks)| {
                let n: usize = blocks.iter().map(|(_, size)| size).sum();
                let mut jordan = Matrix::zero(n, n);
                let mut offset = 0;
                for (which, size) in blocks {
                    for i in 0..size {
                        jordan[[offset + i, offset + i]] = eigenvalues[which];
                        if i + 1 < size {
                            jordan[[offset + i, offset + i + 1]] = F::ONE;
                        }
                    }
                    offset += size;
                }
                (Just(jordan), matrix_of::<F>(n, n))
            })
            .prop_map(|(jordan, change)| match change.inverse() {
                Ok(inverse) => &(&change * &jordan) * &inverse,
                Err(_) => jordan,
            })
            .boxed()
    }

    pub(in crate::linalg::matrix) fn any_square<F: FiniteField + Arbitrary + 'static>(
    ) -> BoxedStrategy<Matrix<F>> {
        prop_oneof![
            arbitrary_square::<F>(),
            low_rank_square::<F>(),
            jordan_sum::<F>()
        ]
        .boxed()
    }

    /// `p(A)`, by Horner's rule.
    fn evaluate_at<F: FiniteField>(p: &UnivariatePolynomial<F>, a: &Matrix<F>) -> Matrix<F> {
        let n = a.num_rows();
        let identity = Matrix::identity(n);
        p.coefficients()
            .iter()
            .rev()
            .fold(Matrix::zero(n, n), |sum, c| &(&sum * a) + &(&identity * *c))
    }

    fn is_monic<F: FiniteField>(p: &UnivariatePolynomial<F>) -> bool {
        p.coefficients().last() == Some(&F::ONE)
    }

    /// `A - lambda I`.
    fn shifted<F: FiniteField>(a: &Matrix<F>, lambda: F) -> Matrix<F> {
        let mut shifted = a.clone();
        for i in 0..a.num_rows() {
            shifted[[i, i]] -= lambda;
        }
        shifted
    }

    fn check_polynomials<F: FiniteField>(a: &Matrix<F>) {
        let n = a.num_rows();
        let zero = Matrix::zero(n, n);

        // Cayley–Hamilton, and the two coefficients with a closed form.
        let characteristic = a.characteristic_polynomial().unwrap();
        assert!(is_monic(&characteristic));
        assert_eq!(characteristic.degree() as usize, n);
        assert_eq!(evaluate_at(&characteristic, a), zero);
        if n > 0 {
            let sign = if n.is_multiple_of(2) {
                F::ONE
            } else {
                F::ZERO - F::ONE
            };
            assert_eq!(
                characteristic.coefficients()[0],
                sign * a.determinant().unwrap()
            );
            let trace = (0..n).fold(F::ZERO, |sum, i| sum + a[[i, i]]);
            assert_eq!(characteristic.coefficients()[n - 1], F::ZERO - trace);
        }

        // The minimal polynomial annihilates the matrix and divides the characteristic one. Its
        // degree is the dimension of the span of the powers of A, found here by flattening
        // I, A, ..., A^n into rows and taking a rank; a monic annihilator of that degree is the
        // minimal polynomial.
        let minimal = a.minimal_polynomial().unwrap();
        assert!(is_monic(&minimal));
        assert_eq!(evaluate_at(&minimal, a), zero);
        assert!((&characteristic % &minimal).is_zero());
        let mut powers = Vec::with_capacity((n + 1) * n * n);
        let mut power = Matrix::identity(n);
        for _ in 0..=n {
            powers.extend_from_slice(power.elements());
            power = &power * a;
        }
        let span_of_powers = Matrix::new(n + 1, n * n, &powers).rank();
        assert_eq!(minimal.degree() as usize, span_of_powers);

        // Both are invariants of the transpose as well, which has different Krylov spaces.
        let transpose = a.transpose();
        assert_eq!(
            transpose.characteristic_polynomial().unwrap(),
            characteristic
        );
        assert_eq!(transpose.minimal_polynomial().unwrap(), minimal);
    }

    /// `elements` is every element of the field when the field is small enough to list, and
    /// then the eigenvalues are checked to be complete, not only sound.
    fn check_spectrum<F: KnownOrder>(a: &Matrix<F>, elements: Option<&[F]>) {
        let n = a.num_rows();
        let mut rng = StdRng::seed_from_u64(2347);
        let eigenvalues = a.eigenvalues(&mut rng).unwrap();

        let nullity = |lambda: F| n - shifted(a, lambda).rank();
        for (i, lambda) in eigenvalues.iter().enumerate() {
            assert!(nullity(*lambda) > 0, "{lambda} is not an eigenvalue");
            assert!(!eigenvalues[..i].contains(lambda), "{lambda} is repeated");
        }
        if let Some(elements) = elements {
            let singular = elements.iter().filter(|x| nullity(**x) > 0).count();
            assert_eq!(eigenvalues.len(), singular);
        }

        // Diagonalizable exactly when the eigenspaces over the base field fill the space.
        let eigenspaces: usize = eigenvalues.iter().map(|lambda| nullity(*lambda)).sum();
        assert_eq!(
            a.is_diagonalizable_over_base(&mut rng).unwrap(),
            eigenspaces == n
        );
    }

    macro_rules! field_properties {
        ($name:ident, $field:ty, $elements:expr) => {
            mod $name {
                use super::*;

                proptest! {
                    #[test]
                    fn test_polynomials(a in any_square::<$field>()) {
                        check_polynomials(&a);
                    }

                    #[test]
                    fn test_spectrum(a in any_square::<$field>()) {
                        let elements: Option<Vec<$field>> = $elements;
                        check_spectrum(&a, elements.as_deref());
                    }
                }
            }
        };
    }

    field_properties!(gf2, Zp2, Some((0..2).map(Zp2::new).collect()));
    field_properties!(zp7, Zp7, Some((0..7).map(Zp7::new).collect()));
    field_properties!(goldilocks, Zp18446744069414584321, None);
    field_properties!(gf256, Gf256, None);

    fn polynomial<F: FiniteField>(coefficients: &[u64]) -> UnivariatePolynomial<F> {
        let coefficients: Vec<F> = coefficients.iter().map(|c| F::new(*c)).collect();
        UnivariatePolynomial::new(&coefficients)
    }

    #[test]
    fn test_by_hand() {
        type F = Zp541;
        let f = F::new;
        let mut rng = StdRng::seed_from_u64(0);

        // x^2 - 5x - 2, of discriminant 33, which is not a square modulo 541.
        let a: Matrix<F> = matrix![f(1), f(2); f(3), f(4)];
        let expected = polynomial::<F>(&[539, 536, 1]);
        assert_eq!(a.characteristic_polynomial(), Ok(expected.clone()));
        assert_eq!(a.minimal_polynomial(), Ok(expected));
        assert_eq!(a.eigenvalues(&mut rng), Ok(vec![]));
        assert_eq!(a.is_diagonalizable_over_base(&mut rng), Ok(false));

        // Triangular with distinct diagonal entries: diagonalizable, with those eigenvalues.
        let b: Matrix<F> = matrix![
            f(2), f(1), f(5);
            f(0), f(3), f(7);
            f(0), f(0), f(4)
        ];
        // (x - 2)(x - 3)(x - 4) = x^3 - 9x^2 + 26x - 24.
        let expected = polynomial::<F>(&[517, 26, 532, 1]);
        assert_eq!(b.characteristic_polynomial(), Ok(expected.clone()));
        assert_eq!(b.minimal_polynomial(), Ok(expected));
        let mut eigenvalues = b.eigenvalues(&mut rng).unwrap();
        eigenvalues.sort_by_key(|x| x.to_string());
        assert_eq!(eigenvalues, vec![f(2), f(3), f(4)]);
        assert_eq!(b.is_diagonalizable_over_base(&mut rng), Ok(true));

        // A Jordan block and a second block on the same eigenvalue: (x - 3)^3 and (x - 3)^2.
        let c: Matrix<F> = matrix![
            f(3), f(1), f(0);
            f(0), f(3), f(0);
            f(0), f(0), f(3)
        ];
        assert_eq!(
            c.characteristic_polynomial(),
            Ok(polynomial::<F>(&[514, 27, 532, 1]))
        );
        assert_eq!(c.minimal_polynomial(), Ok(polynomial::<F>(&[9, 535, 1])));
        assert_eq!(c.eigenvalues(&mut rng), Ok(vec![f(3)]));
        assert_eq!(c.is_diagonalizable_over_base(&mut rng), Ok(false));
    }

    /// Over GF(2) no single vector need be cyclic, and one coordinate of a Krylov sequence need
    /// not see the whole annihilator.
    #[test]
    fn test_gf2_needs_several_start_vectors() {
        type F = Zp2;
        let f = F::new;
        let mut rng = StdRng::seed_from_u64(0);

        // The identity: every vector has annihilator x + 1, and the span grows one at a time.
        for n in 1..=5 {
            let identity = Matrix::<F>::identity(n);
            assert_eq!(identity.minimal_polynomial(), Ok(polynomial::<F>(&[1, 1])));
            let mut characteristic = vec![F::ZERO; n + 1];
            for (k, c) in characteristic.iter_mut().enumerate() {
                // (x + 1)^n has the binomial coefficients modulo 2.
                *c = f(u64::from(k & (n - k) == 0));
            }
            assert_eq!(
                identity.characteristic_polynomial(),
                Ok(UnivariatePolynomial::new(&characteristic))
            );
            assert_eq!(identity.is_diagonalizable_over_base(&mut rng), Ok(true));
        }

        // diag(1, 1, 0, 1): the first two start vectors give x + 1, the third gives x.
        let diagonal = Matrix::from_diag(&[f(1), f(1), f(0), f(1)]);
        assert_eq!(
            diagonal.minimal_polynomial(),
            Ok(polynomial::<F>(&[0, 1, 1]))
        );
        assert_eq!(diagonal.is_diagonalizable_over_base(&mut rng), Ok(true));
        assert_eq!(diagonal.eigenvalues(&mut rng).unwrap().len(), 2);

        // The zero matrix has minimal polynomial x and characteristic polynomial x^n.
        let zero = Matrix::<F>::zero(3, 3);
        assert_eq!(zero.minimal_polynomial(), Ok(polynomial::<F>(&[0, 1])));
        assert_eq!(
            zero.characteristic_polynomial(),
            Ok(polynomial::<F>(&[0, 0, 0, 1]))
        );

        // x^2 + x + 1 is irreducible over GF(2): no eigenvalue there, and not diagonalizable.
        let companion: Matrix<F> = matrix![f(0), f(1); f(1), f(1)];
        assert_eq!(
            companion.minimal_polynomial(),
            Ok(polynomial::<F>(&[1, 1, 1]))
        );
        assert_eq!(companion.eigenvalues(&mut rng), Ok(vec![]));
        assert_eq!(companion.is_diagonalizable_over_base(&mut rng), Ok(false));
    }

    /// The first Berlekamp–Massey pass returns a proper divisor of the vector's annihilator, and
    /// the second round supplies the missing factor.
    #[test]
    fn test_one_coordinate_underestimates_the_annihilator() {
        type F = Zp2;
        let f = F::new;
        let a: Matrix<F> = matrix![f(1), f(1); f(0), f(1)];
        let v = [f(0), f(1)];

        // Coordinate 1 of v, A v, A^2 v, A^3 v is 1, 1, 1, 1, whose recurrence is x + 1, while
        // (A + I) v = (1, 0) is not zero.
        assert_eq!(berlekamp_massey(&[f(1); 4]), vec![f(1), f(1)]);
        let mut span = Span::new(2);
        assert_eq!(
            krylov_annihilator(a.elements(), 2, &v, &mut span),
            polynomial::<F>(&[1, 0, 1])
        );
        assert_eq!(span.dimension(), 2);
        assert!(span.contains(&[f(1), f(0)]));
        assert_eq!(a.minimal_polynomial(), Ok(polynomial::<F>(&[1, 0, 1])));
    }

    #[test]
    fn test_empty_and_one_by_one() {
        type F = Zp541;
        let mut rng = StdRng::seed_from_u64(0);
        let empty = Matrix::<F>::zero(0, 0);
        assert_eq!(empty.characteristic_polynomial(), Ok(polynomial::<F>(&[1])));
        assert_eq!(empty.minimal_polynomial(), Ok(polynomial::<F>(&[1])));
        assert_eq!(empty.eigenvalues(&mut rng), Ok(vec![]));
        assert_eq!(empty.is_diagonalizable_over_base(&mut rng), Ok(true));

        let scalar: Matrix<F> = matrix![F::new(5)];
        assert_eq!(
            scalar.characteristic_polynomial(),
            Ok(polynomial::<F>(&[536, 1]))
        );
        assert_eq!(scalar.minimal_polynomial(), Ok(polynomial::<F>(&[536, 1])));
        assert_eq!(scalar.eigenvalues(&mut rng), Ok(vec![F::new(5)]));
        assert_eq!(scalar.is_diagonalizable_over_base(&mut rng), Ok(true));
    }

    #[test]
    fn test_rejects_a_matrix_that_is_not_square() {
        type F = Zp541;
        let mut rng = StdRng::seed_from_u64(0);
        let wide = Matrix::<F>::zero(2, 3);
        let error = || Error::NotSquare {
            num_rows: 2,
            num_columns: 3,
        };
        assert_eq!(wide.characteristic_polynomial(), Err(error()));
        assert_eq!(wide.minimal_polynomial(), Err(error()));
        assert_eq!(wide.eigenvalues(&mut rng), Err(error()));
        assert_eq!(wide.is_diagonalizable_over_base(&mut rng), Err(error()));
    }
}
