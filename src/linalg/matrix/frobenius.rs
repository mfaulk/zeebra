//! The Frobenius (rational canonical) form of a square matrix, with its transform, and the
//! invariant factors it is built from.
//!
//! The space is written as a direct sum of cyclic subspaces, largest annihilator first, by the
//! construction in the proof of the cyclic decomposition theorem (Hoffman and Kunze, *Linear
//! Algebra*, section 7.2). Every step is exact and nothing is drawn at random, so the answer is
//! the same on every call, over GF(2) as over a large field.

use crate::{
    gcd,
    linalg::matrix::{
        invariants::{apply, Span},
        Error, Matrix,
    },
    FiniteField, Polynomial, UnivariatePolynomial,
};

/// The Frobenius (rational canonical) form of a matrix `A`, as [`Matrix::frobenius_form`]
/// returns it.
#[derive(Debug, Clone, Eq, PartialEq)]
pub struct FrobeniusForm<F: FiniteField> {
    form: Matrix<F>,
    transform: Matrix<F>,
    invariant_factors: Vec<UnivariatePolynomial<F>>,
}

impl<F: FiniteField> FrobeniusForm<F> {
    /// The form `F = P^-1 A P`: the direct sum of the companion matrices of the invariant
    /// factors, in the order of [`Self::invariant_factors`].
    ///
    /// The companion matrix of `x^d + c_{d-1} x^{d-1} + ... + c_0` has ones on the subdiagonal
    /// and `-c_0, ..., -c_{d-1}` down its last column, which is Sage's `format='right'`.
    pub fn form(&self) -> &Matrix<F> {
        &self.form
    }

    /// An invertible `P` with `P^-1 A P` equal to [`Self::form`].
    ///
    /// The columns belonging to one block are `v, A v, ..., A^{d-1} v` for a vector `v` whose
    /// annihilator is that block's invariant factor. The form is unique and `P` is not: this is
    /// the one the construction arrives at, the same on every call.
    pub fn transform(&self) -> &Matrix<F> {
        &self.transform
    }

    /// The invariant factors `f_1 | f_2 | ... | f_k`: monic, of degree at least one, each
    /// dividing the next. The last is the minimal polynomial and their product is the
    /// characteristic polynomial.
    pub fn invariant_factors(&self) -> &[UnivariatePolynomial<F>] {
        &self.invariant_factors
    }
}

/// A subspace of `F^n` given by generators `g_0, g_1, ...`, kept in echelon form with each row's
/// coordinates over the generators.
#[derive(Clone)]
struct TrackedSpan<F: FiniteField> {
    /// `rows[pivot_row[c]]` has its first nonzero entry, a one, in column `c`.
    pivot_row: Vec<Option<usize>>,
    /// A row and its tag: the row is the sum of `tag[j] * g_j`.
    rows: Vec<(Vec<F>, Vec<F>)>,
}

impl<F: FiniteField> TrackedSpan<F> {
    fn new(n: usize) -> Self {
        Self {
            pivot_row: vec![None; n],
            rows: Vec::new(),
        }
    }

    fn dimension(&self) -> usize {
        self.rows.len()
    }

    /// `(r, t)` with `r = v - sum of t[j] * g_j`, where `r` is zero exactly when `v` is in the
    /// span.
    fn reduce(&self, mut v: Vec<F>) -> (Vec<F>, Vec<F>) {
        let mut tag = vec![F::ZERO; v.len()];
        // Ascending columns: a row changes `v` only from its own pivot column on.
        for c in 0..v.len() {
            if v[c].is_zero() {
                continue;
            }
            if let Some(r) = self.pivot_row[c] {
                let factor = v[c];
                let (row, row_tag) = &self.rows[r];
                for (x, y) in v.iter_mut().zip(row).skip(c) {
                    *x -= factor * *y;
                }
                for (x, y) in tag.iter_mut().zip(row_tag) {
                    *x += factor * *y;
                }
            }
        }
        (v, tag)
    }

    /// Add generator number `slot`, given what [`Self::reduce`] returned for it. The generator
    /// must lie outside the span.
    fn insert(&mut self, slot: usize, mut remainder: Vec<F>, mut tag: Vec<F>) {
        let c = remainder
            .iter()
            .position(|x| !x.is_zero())
            .expect("a new generator lies outside the span");
        // The remainder is g_slot minus the combination in `tag`.
        for t in &mut tag {
            *t = F::ZERO - *t;
        }
        tag[slot] += F::ONE;
        let inverse = F::ONE / remainder[c];
        for x in remainder[c..].iter_mut().chain(&mut tag) {
            *x *= inverse;
        }
        self.pivot_row[c] = Some(self.rows.len());
        self.rows.push((remainder, tag));
    }
}

/// `p(A) v` by Horner's rule, for the `n x n` matrix whose row-major elements are `a`.
fn apply_polynomial<F: FiniteField>(
    a: &[F],
    n: usize,
    p: &UnivariatePolynomial<F>,
    v: &[F],
) -> Vec<F> {
    let mut result = vec![F::ZERO; n];
    for c in p.coefficients().iter().rev() {
        result = apply(a, n, &result);
        for (x, y) in result.iter_mut().zip(v) {
            *x += *c * *y;
        }
    }
    result
}

/// The conductor of `v` into the subspace `W` that `base` spans, which must be invariant under
/// `A`: the monic `f` of least degree with `f(A) v` in `W`.
///
/// Returned with the coordinates of `f(A) v` over the generators of `base`, and with
/// `v, A v, ..., A^{d-1} v` for `d = deg f`, which are independent modulo `W`.
///
/// The generators of `base` fill slots `0..dim W` of the tags, and `A^k v` takes slot
/// `dim W + k`. The first `A^d v` that reduces to zero does so with a tag that reads off both
/// answers: its entries past `dim W` are the lower coefficients of `f`, negated, and its entries
/// before are the coordinates.
fn conductor<F: FiniteField>(
    a: &[F],
    n: usize,
    v: &[F],
    base: &TrackedSpan<F>,
) -> (UnivariatePolynomial<F>, Vec<F>, Vec<Vec<F>>) {
    let offset = base.dimension();
    let mut span = base.clone();
    let mut krylov: Vec<Vec<F>> = Vec::new();
    let mut power = v.to_vec();
    loop {
        let (remainder, tag) = span.reduce(power.clone());
        if remainder.iter().all(|x| x.is_zero()) {
            let mut coefficients: Vec<F> = tag[offset..offset + krylov.len()]
                .iter()
                .map(|c| F::ZERO - *c)
                .collect();
            coefficients.push(F::ONE);
            return (
                UnivariatePolynomial::new(&coefficients),
                tag[..offset].to_vec(),
                krylov,
            );
        }
        span.insert(offset + krylov.len(), remainder, tag);
        let next = apply(a, n, &power);
        krylov.push(power);
        power = next;
    }
}

/// For monic `f` and `g`, the pair `(f', g')` with `f'` dividing `f`, `g'` dividing `g`,
/// `gcd(f', g') = 1` and `f' g' = lcm(f, g)`.
///
/// An irreducible `p` of multiplicity `i` in `f` and `j` in `g` goes to `f'` when `i >= j` and
/// to `g'` otherwise, with its larger power. No factorization is needed: `g / gcd(f, g)` is
/// divisible by exactly the `p` with `j > i`, and those are stripped from `f` by repeated
/// division.
fn coprime_split<F: FiniteField>(
    f: &UnivariatePolynomial<F>,
    g: &UnivariatePolynomial<F>,
) -> (UnivariatePolynomial<F>, UnivariatePolynomial<F>) {
    let common = gcd(f, g);
    let excess = g / &common;
    let mut left = f.clone();
    loop {
        let shared = gcd(&left, &excess);
        if shared.degree() == 0 {
            break;
        }
        left = &left / &shared;
    }
    let right = &(&(f * g) / &common) / &left;
    (left, right)
}

/// One cyclic summand: the span of `generator, A generator, ...`, on which `A` has minimal
/// polynomial `factor`.
struct Cyclic<F: FiniteField> {
    generator: Vec<F>,
    factor: UnivariatePolynomial<F>,
    /// `generator, A generator, ..., A^{d-1} generator` for `d = deg factor`.
    basis: Vec<Vec<F>>,
}

/// `F^n` as a direct sum of cyclic subspaces of the `n x n` matrix whose row-major elements are
/// `a`, each factor dividing the one before it.
///
/// With `W` the sum of the summands so far, a round has three steps.
///
/// 1. *A vector of maximal conductor.* The conductor of each standard basis vector into `W` is
///    computed, skipping a vector already in `W` plus the Krylov spaces of the vectors tried.
///    Two vectors `u`, `w` of conductors `f`, `g` are merged into `(f/f')(A) u + (g/g')(A) w`
///    for the [`coprime_split`] `(f', g')`: the two terms have the coprime conductors `f'` and
///    `g'`, so the sum has conductor `f' g' = lcm(f, g)`. When the spaces tried fill `F^n`, the
///    running conductor `f` carries every vector into `W`, so no vector has a larger one.
/// 2. *The correction.* For that `v`, `f(A) v` is a sum of `g_i(A) v_i` over the generators
///    `v_i` so far, and maximality at every earlier round makes `f` divide each `g_i`.
///    Subtracting `(g_i / f)(A) v_i` from `v` leaves a vector with the same conductor that `f(A)`
///    annihilates outright, so its cyclic subspace meets `W` in zero.
/// 3. The summand of the corrected vector is appended, and `f` divides the previous factor.
fn cyclic_decomposition<F: FiniteField>(a: &[F], n: usize) -> Vec<Cyclic<F>> {
    let mut base = TrackedSpan::new(n);
    let mut base_span = Span::new(n);
    let mut summands: Vec<Cyclic<F>> = Vec::new();

    while base.dimension() < n {
        let mut covered = base_span.clone();
        let mut best: Option<(Vec<F>, UnivariatePolynomial<F>)> = None;
        let mut start = vec![F::ZERO; n];
        for i in 0..n {
            if covered.dimension() == n {
                break;
            }
            start[i] = F::ONE;
            if !covered.contains(&start) {
                let (g, _, krylov) = conductor(a, n, &start, &base);
                for vector in &krylov {
                    covered.insert(vector);
                }
                best = Some(match best.take() {
                    None => (start.clone(), g),
                    Some((v, f)) if (&f % &g).is_zero() => (v, f),
                    Some((v, f)) => {
                        let (left, right) = coprime_split(&f, &g);
                        let mut merged = apply_polynomial(a, n, &(&f / &left), &v);
                        let other = apply_polynomial(a, n, &(&g / &right), &start);
                        for (x, y) in merged.iter_mut().zip(&other) {
                            *x += *y;
                        }
                        (merged, &left * &right)
                    }
                });
            }
            start[i] = F::ZERO;
        }
        let (mut generator, factor) =
            best.expect("a proper subspace leaves a standard basis vector outside it");

        let (found, coordinates, _) = conductor(a, n, &generator, &base);
        debug_assert_eq!(found, factor);
        let mut offset = 0;
        for summand in &summands {
            let d = summand.basis.len();
            let g = UnivariatePolynomial::new(&coordinates[offset..offset + d]);
            offset += d;
            if g.is_zero() {
                continue;
            }
            debug_assert!((&g % &factor).is_zero());
            let shift = apply_polynomial(a, n, &(&g / &factor), &summand.generator);
            for (x, y) in generator.iter_mut().zip(&shift) {
                *x -= *y;
            }
        }

        let mut basis = Vec::with_capacity(factor.degree() as usize);
        let mut power = generator.clone();
        for _ in 0..factor.degree() {
            let (remainder, tag) = base.reduce(power.clone());
            base.insert(base.dimension(), remainder, tag);
            base_span.insert(&power);
            let next = apply(a, n, &power);
            basis.push(power);
            power = next;
        }
        summands.push(Cyclic {
            generator,
            factor,
            basis,
        });
    }
    summands
}

impl<F: FiniteField> Matrix<F> {
    /// The Frobenius (rational canonical) form `F` of a square matrix `A`, with an invertible
    /// `P` such that `P^-1 A P = F`.
    ///
    /// `F` is the direct sum of the companion matrices of the invariant factors
    /// `f_1 | f_2 | ... | f_k`, smallest first, each with its coefficients down its last column.
    /// That is the matrix Sage's `A.rational_form()` returns. Two matrices are similar exactly
    /// when their forms are equal, over any field, with no eigenvalue needed.
    ///
    /// Exact and deterministic: the space is split into cyclic subspaces by the construction of
    /// the cyclic decomposition theorem, starting from standard basis vectors, with no random
    /// vector and no factorization. A matrix with a cyclic first basis vector, which is the
    /// generic case over a large field, costs `O(n^3)` field operations. The cost grows with the
    /// number of invariant factors and with the number of start vectors each one needs, to
    /// `O(n^5)` at worst. The `0 x 0` matrix has the empty form and no invariant factor.
    ///
    /// # Errors
    /// * `NotSquare` if the matrix is not square.
    pub fn frobenius_form(&self) -> Result<FrobeniusForm<F>, Error> {
        let n = self.square_dimension()?;
        let mut summands = cyclic_decomposition(&self.elements, n);
        // Found largest first; the form lists the smallest first.
        summands.reverse();

        let mut form = Matrix::zero(n, n);
        let mut transform = Matrix::zero(n, n);
        let mut offset = 0;
        for summand in &summands {
            let d = summand.basis.len();
            for (j, vector) in summand.basis.iter().enumerate() {
                for (i, x) in vector.iter().enumerate() {
                    transform[[i, offset + j]] = *x;
                }
                if j + 1 < d {
                    form[[offset + j + 1, offset + j]] = F::ONE;
                }
            }
            for (i, c) in summand.factor.coefficients()[..d].iter().enumerate() {
                form[[offset + i, offset + d - 1]] = F::ZERO - *c;
            }
            offset += d;
        }
        Ok(FrobeniusForm {
            form,
            transform,
            invariant_factors: summands.into_iter().map(|s| s.factor).collect(),
        })
    }

    /// The invariant factors `f_1 | f_2 | ... | f_k` of a square matrix: monic, of degree at
    /// least one, each dividing the next.
    ///
    /// The last is [`Matrix::minimal_polynomial`] and their product is
    /// [`Matrix::characteristic_polynomial`]. They are the nonconstant diagonal entries of the
    /// Smith form of `x I - A`, and are computed as [`Matrix::frobenius_form`] computes them.
    /// The `0 x 0` matrix has none.
    ///
    /// # Errors
    /// * `NotSquare` if the matrix is not square.
    pub fn invariant_factors(&self) -> Result<Vec<UnivariatePolynomial<F>>, Error> {
        Ok(self.frobenius_form()?.invariant_factors)
    }

    /// True if `other = P^-1 A P` for some invertible `P` over `F`: the two matrices have the
    /// same size and the same invariant factors.
    ///
    /// Similarity over an extension of `F` is the same relation, so the answer does not depend
    /// on where the eigenvalues lie.
    ///
    /// # Errors
    /// * `NotSquare` if either matrix is not square.
    pub fn is_similar(&self, other: &Self) -> Result<bool, Error> {
        if self.square_dimension()? != other.square_dimension()? {
            return Ok(false);
        }
        Ok(self.invariant_factors()? == other.invariant_factors()?)
    }
}

#[cfg(test)]
mod tests {
    use super::coprime_split;
    use crate::{
        fields::{Bn254Fr, Gf256, Zp18446744069414584321, Zp2, Zp541, Zp7},
        gcd,
        linalg::{
            matrix::invariants::tests::{any_square, matrix_of},
            Error, Matrix,
        },
        FiniteField, Polynomial, UnivariatePolynomial,
    };
    use proptest::prelude::*;

    fn polynomial<F: FiniteField>(coefficients: &[u64]) -> UnivariatePolynomial<F> {
        let coefficients: Vec<F> = coefficients.iter().map(|c| F::new(*c)).collect();
        UnivariatePolynomial::new(&coefficients)
    }

    /// A monic polynomial of degree 1 to 3.
    fn small_monic<F: FiniteField + Arbitrary + 'static>() -> BoxedStrategy<UnivariatePolynomial<F>>
    {
        proptest::collection::vec(any::<F>(), 1..=3)
            .prop_map(|mut coefficients| {
                coefficients.push(F::ONE);
                UnivariatePolynomial::new(&coefficients)
            })
            .boxed()
    }

    /// The direct sum of the companion matrices of `factors`, coefficients down the last column.
    fn companion_sum<F: FiniteField>(factors: &[UnivariatePolynomial<F>]) -> Matrix<F> {
        let n: usize = factors.iter().map(|f| f.degree() as usize).sum();
        let mut sum = Matrix::zero(n, n);
        let mut offset = 0;
        for factor in factors {
            let d = factor.degree() as usize;
            for i in 0..d {
                if i + 1 < d {
                    sum[[offset + i + 1, offset + i]] = F::ONE;
                }
                sum[[offset + i, offset + d - 1]] = F::ZERO - factor.coefficients()[i];
            }
            offset += d;
        }
        sum
    }

    /// `change * a * change^-1`, or `a` when `change` is singular.
    fn conjugate<F: FiniteField>(a: &Matrix<F>, change: &Matrix<F>) -> Matrix<F> {
        match change.inverse() {
            Ok(inverse) => &(change * a) * &inverse,
            Err(_) => a.clone(),
        }
    }

    /// A chain `f_1 | f_2 | f_3` built from random monic pieces, as the companion sum of its
    /// members in an arbitrary basis: up to three invariant factors with shared and repeated
    /// irreducible factors, known in advance.
    fn chain<F: FiniteField + Arbitrary + 'static>(
    ) -> BoxedStrategy<(Vec<UnivariatePolynomial<F>>, Matrix<F>)> {
        (proptest::collection::vec(small_monic::<F>(), 1..=3), 0..2u8)
            .prop_flat_map(|(pieces, repeat)| {
                let mut factors = Vec::new();
                let mut product = UnivariatePolynomial::one();
                for piece in &pieces {
                    product = &product * piece;
                    factors.push(product.clone());
                    if repeat == 1 {
                        factors.push(product.clone());
                    }
                }
                let block = companion_sum(&factors);
                let n = block.num_rows();
                (Just(factors), Just(block), matrix_of::<F>(n, n))
            })
            .prop_map(|(factors, block, change)| (factors, conjugate(&block, &change)))
            .boxed()
    }

    fn check_form<F: FiniteField>(a: &Matrix<F>) {
        let n = a.num_rows();
        let frobenius = a.frobenius_form().unwrap();
        let factors = frobenius.invariant_factors();

        // A divisibility chain of monic nonconstant polynomials, ending at the minimal
        // polynomial, with the characteristic polynomial as its product.
        let mut product = UnivariatePolynomial::one();
        for (i, factor) in factors.iter().enumerate() {
            assert!(factor.degree() >= 1);
            assert_eq!(factor.coefficients().last(), Some(&F::ONE));
            if i > 0 {
                assert!((factor % &factors[i - 1]).is_zero());
            }
            product = &product * factor;
        }
        assert_eq!(product, a.characteristic_polynomial().unwrap());
        assert_eq!(
            factors
                .last()
                .cloned()
                .unwrap_or(UnivariatePolynomial::one()),
            a.minimal_polynomial().unwrap()
        );
        assert_eq!(a.invariant_factors().unwrap(), factors);

        // The form is the companion sum of the factors, and the transform carries A to it.
        assert_eq!(frobenius.form(), &companion_sum(factors));
        let transform = frobenius.transform();
        assert_eq!(transform.shape(), (n, n));
        let inverse = transform.inverse().expect("the transform is invertible");
        assert_eq!(&(&inverse * a) * transform, *frobenius.form());

        // A matrix is similar to its transpose, whose Krylov spaces are different, and the form
        // of the form is itself.
        assert_eq!(a.is_similar(&a.transpose()), Ok(true));
        assert_eq!(
            a.transpose().frobenius_form().unwrap().form(),
            frobenius.form()
        );
        assert_eq!(
            frobenius.form().frobenius_form().unwrap().form(),
            frobenius.form()
        );
    }

    macro_rules! field_properties {
        ($name:ident, $field:ty) => {
            mod $name {
                use super::*;

                proptest! {
                    #[test]
                    fn test_form(a in any_square::<$field>()) {
                        check_form(&a);
                    }

                    #[test]
                    fn test_known_chain((factors, a) in chain::<$field>()) {
                        check_form(&a);
                        prop_assert_eq!(a.invariant_factors().unwrap(), factors);
                    }

                    #[test]
                    fn test_similar_matrices_have_equal_forms(
                        (a, change) in any_square::<$field>().prop_flat_map(|a| {
                            let n = a.num_rows();
                            (Just(a), matrix_of::<$field>(n, n))
                        })
                    ) {
                        let b = conjugate(&a, &change);
                        prop_assert_eq!(a.is_similar(&b), Ok(true));
                        let left = a.frobenius_form().unwrap();
                        let right = b.frobenius_form().unwrap();
                        prop_assert_eq!(left.form(), right.form());
                    }

                    #[test]
                    fn test_coprime_split(
                        f in small_monic::<$field>(),
                        g in small_monic::<$field>(),
                        h in small_monic::<$field>(),
                    ) {
                        // Shared factors at different multiplicities on the two sides.
                        let (squared, mixed) = (&f * &f, &f * &h);
                        let left = &squared * &h;
                        let right = &(&mixed * &h) * &g;
                        let (a, b) = coprime_split(&left, &right);
                        prop_assert!((&left % &a).is_zero());
                        prop_assert!((&right % &b).is_zero());
                        prop_assert_eq!(gcd(&a, &b).degree(), 0);
                        prop_assert_eq!(&a * &b, crate::lcm(&left, &right));
                    }
                }
            }
        };
    }

    field_properties!(gf2, Zp2);
    field_properties!(zp7, Zp7);
    field_properties!(goldilocks, Zp18446744069414584321);
    field_properties!(bn254_fr, Bn254Fr);
    field_properties!(gf256, Gf256);

    #[test]
    fn test_by_hand() {
        type F = Zp541;
        let f = F::new;

        // diag(2, 2, 3): invariant factors x - 2 and (x - 2)(x - 3) = x^2 - 5x + 6.
        let a = Matrix::from_diag(&[f(2), f(2), f(3)]);
        let frobenius = a.frobenius_form().unwrap();
        assert_eq!(
            frobenius.invariant_factors(),
            [polynomial::<F>(&[539, 1]), polynomial::<F>(&[6, 536, 1])]
        );
        let expected: Matrix<F> = matrix![
            f(2), f(0), f(0);
            f(0), f(0), f(535);
            f(0), f(1), f(5)
        ];
        assert_eq!(frobenius.form(), &expected);

        // A scalar matrix is its own form, with one factor per row.
        let scalar = Matrix::from_diag(&[f(7); 4]);
        let frobenius = scalar.frobenius_form().unwrap();
        assert_eq!(frobenius.form(), &scalar);
        assert_eq!(
            frobenius.invariant_factors(),
            vec![polynomial::<F>(&[534, 1]); 4]
        );

        // The zero matrix and a nilpotent of the same characteristic polynomial are not similar.
        let zero = Matrix::<F>::zero(2, 2);
        let nilpotent: Matrix<F> = matrix![f(0), f(1); f(0), f(0)];
        assert_eq!(
            zero.characteristic_polynomial(),
            nilpotent.characteristic_polynomial()
        );
        assert_eq!(zero.is_similar(&nilpotent), Ok(false));
        assert_eq!(
            nilpotent.invariant_factors(),
            Ok(vec![polynomial::<F>(&[0, 0, 1])])
        );
    }

    /// Over GF(2) no standard basis vector has the maximal annihilator, so the merge runs.
    #[test]
    fn test_merges_start_vectors_over_gf2() {
        type F = Zp2;
        let f = F::new;
        // diag(0, 1): e_0 has annihilator x and e_1 has x + 1; the form is one block x^2 + x.
        let a = Matrix::from_diag(&[f(0), f(1)]);
        let frobenius = a.frobenius_form().unwrap();
        assert_eq!(frobenius.invariant_factors(), [polynomial::<F>(&[0, 1, 1])]);
        let expected: Matrix<F> = matrix![f(0), f(0); f(1), f(1)];
        assert_eq!(frobenius.form(), &expected);
        check_form(&a);

        // diag(0, 1, 1, 0): two blocks x^2 + x, each needing a merge.
        let b = Matrix::from_diag(&[f(0), f(1), f(1), f(0)]);
        assert_eq!(
            b.invariant_factors(),
            Ok(vec![polynomial::<F>(&[0, 1, 1]); 2])
        );
        check_form(&b);
    }

    #[test]
    fn test_empty_and_shapes() {
        type F = Zp541;
        let empty = Matrix::<F>::zero(0, 0);
        let frobenius = empty.frobenius_form().unwrap();
        assert_eq!(frobenius.form(), &empty);
        assert_eq!(frobenius.transform(), &empty);
        assert!(frobenius.invariant_factors().is_empty());
        assert_eq!(empty.is_similar(&empty), Ok(true));

        // Square matrices of different sizes are not similar; a matrix that is not square is an
        // error on either side.
        let one = Matrix::<F>::identity(1);
        let two = Matrix::<F>::identity(2);
        assert_eq!(one.is_similar(&two), Ok(false));
        let wide = Matrix::<F>::zero(2, 3);
        let error = || Error::NotSquare {
            num_rows: 2,
            num_columns: 3,
        };
        assert_eq!(wide.frobenius_form().map(|_| ()), Err(error()));
        assert_eq!(wide.invariant_factors(), Err(error()));
        assert_eq!(wide.is_similar(&two), Err(error()));
        assert_eq!(two.is_similar(&wide), Err(error()));
    }
}
