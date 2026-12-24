//! The dense multilinear extension: a table of `2^n` hypercube values.

use std::fmt::{self, Display};

use crate::{FiniteField, Monomial, MultivariatePolynomial};

/// Why a table or polynomial could not become a [`DenseMultilinearExtension`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MultilinearError {
    /// The table's length is not a power of two (and so is not `2^n` for any `n`). Zero is
    /// included: the empty table is no polynomial.
    LengthNotPowerOfTwo(usize),
}

impl Display for MultilinearError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::LengthNotPowerOfTwo(len) => {
                write!(f, "a table of {len} values is not 2^n values for any n")
            }
        }
    }
}

impl std::error::Error for MultilinearError {}

/// A multilinear polynomial in `n` variables, held as its `2^n` values on `{0, 1}^n`.
///
/// Entry `b` is the value at the point whose `x_i` is bit `i` of `b` (see the module
/// documentation).
///
/// ```
/// use zeebra::{fields::KoalaBear, DenseMultilinearExtension, FiniteField};
///
/// // f(x_0, x_1) with f(0,0) = 1, f(1,0) = 2, f(0,1) = 3, f(1,1) = 4.
/// let f = DenseMultilinearExtension::from_evaluations(
///     [1, 2, 3, 4].map(KoalaBear::new).to_vec(),
/// )
/// .unwrap();
/// assert_eq!(f.num_vars(), 2);
/// // f = 1 + x_0 + 2 x_1, so f(5, 7) = 20.
/// let at = [KoalaBear::new(5), KoalaBear::new(7)];
/// assert_eq!(f.evaluate(&at), KoalaBear::new(20));
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DenseMultilinearExtension<F: FiniteField> {
    num_vars: usize,
    evaluations: Vec<F>,
}

impl<F: FiniteField> DenseMultilinearExtension<F> {
    /// The multilinear polynomial with these hypercube values; `n` is `log2` of their count.
    ///
    /// # Errors
    /// [`MultilinearError::LengthNotPowerOfTwo`] when the count is not `2^n`.
    pub fn from_evaluations(evaluations: Vec<F>) -> Result<Self, MultilinearError> {
        let len = evaluations.len();
        if !len.is_power_of_two() {
            return Err(MultilinearError::LengthNotPowerOfTwo(len));
        }
        Ok(Self {
            num_vars: len.trailing_zeros() as usize,
            evaluations,
        })
    }

    /// The number of variables, `n`.
    pub fn num_vars(&self) -> usize {
        self.num_vars
    }

    /// The `2^n` hypercube values, in the index convention of the module documentation.
    pub fn evaluations(&self) -> &[F] {
        &self.evaluations
    }

    /// The hypercube values, giving up the polynomial.
    pub fn into_evaluations(self) -> Vec<F> {
        self.evaluations
    }

    /// The value at an arbitrary point of `F^n`.
    ///
    /// `2^n - 1` multiplications: the table is folded one variable at a time, which costs half
    /// what a dot product with [`eq_table`] would.
    ///
    /// # Panics
    /// If `point.len()` is not [`Self::num_vars`].
    pub fn evaluate(&self, point: &[F]) -> F {
        assert_eq!(
            point.len(),
            self.num_vars,
            "a point of {} coordinates for a polynomial in {} variables",
            point.len(),
            self.num_vars
        );
        let Some((first, rest)) = point.split_first() else {
            return self.evaluations[0];
        };
        // The first fold reads the table and writes a half-size scratch, so the table is never
        // copied whole.
        let (pairs, _) = self.evaluations.as_chunks::<2>();
        let mut scratch: Vec<F> = pairs
            .iter()
            .map(|[lo, hi]| interpolate(*lo, *hi, *first))
            .collect();
        for r in rest {
            fold_in_place(&mut scratch, *r);
        }
        scratch[0]
    }

    /// Fixes `x_0 = r`, leaving a polynomial in `x_1, ..., x_{n-1}` (renumbered from zero).
    ///
    /// In place: `2^{n-1}` multiplications, and the table is truncated rather than reallocated.
    /// This is the prover's fold in each sumcheck round.
    ///
    /// # Panics
    /// If the polynomial has no variables left.
    pub fn fix_first_variable(&mut self, r: F) {
        assert!(self.num_vars > 0, "no variable left to fix");
        fold_in_place(&mut self.evaluations, r);
        self.num_vars -= 1;
    }

    /// Fixes `x_0, ..., x_{k-1}` to `values`, in that order. `ark-poly`'s `fix_variables`.
    ///
    /// # Panics
    /// If there are more values than variables.
    pub fn fix_variables(&mut self, values: &[F]) {
        assert!(
            values.len() <= self.num_vars,
            "{} values for a polynomial in {} variables",
            values.len(),
            self.num_vars
        );
        for r in values {
            self.fix_first_variable(*r);
        }
    }

    /// The multilinear polynomial that agrees with `p` on `{0, 1}^N`.
    ///
    /// When `p` is itself multilinear, that is `p`. Otherwise each `x_i^e` with `e >= 1` becomes
    /// `x_i`, which is what it is on the hypercube.
    pub fn from_multivariate<const N: usize>(p: &MultivariatePolynomial<N, F>) -> Self {
        // Coefficients in the multilinear monomial basis first, indexed by the set of variables
        // a monomial contains, then the zeta transform to values.
        let mut table = vec![F::zero(); 1 << N];
        for (monomial, coefficient) in p.terms() {
            let index = monomial
                .exponents()
                .iter()
                .enumerate()
                .filter(|(_, e)| **e > 0)
                .fold(0usize, |acc, (i, _)| acc | (1 << i));
            table[index] += *coefficient;
        }
        for i in 0..N {
            let bit = 1 << i;
            for b in 0..table.len() {
                if b & bit != 0 {
                    let lower = table[b ^ bit];
                    table[b] += lower;
                }
            }
        }
        Self {
            num_vars: N,
            evaluations: table,
        }
    }

    /// This polynomial as a sparse [`MultivariatePolynomial`] in `N = n` variables.
    ///
    /// The Möbius transform of the table, `n 2^{n-1}` subtractions; only nonzero coefficients
    /// become terms.
    ///
    /// # Panics
    /// If `N` is not [`Self::num_vars`].
    pub fn to_multivariate<const N: usize>(&self) -> MultivariatePolynomial<N, F> {
        assert_eq!(
            N, self.num_vars,
            "a polynomial in {} variables written into {N}",
            self.num_vars
        );
        let mut table = self.evaluations.clone();
        for i in 0..N {
            let bit = 1 << i;
            for b in 0..table.len() {
                if b & bit != 0 {
                    let lower = table[b ^ bit];
                    table[b] -= lower;
                }
            }
        }
        let terms: Vec<(Monomial<N>, F)> = table
            .into_iter()
            .enumerate()
            .filter(|(_, c)| !c.is_zero())
            .map(|(b, c)| {
                let mut exponents = [0u32; N];
                for (i, e) in exponents.iter_mut().enumerate() {
                    *e = ((b >> i) & 1) as u32;
                }
                (Monomial::new(&exponents), c)
            })
            .collect();
        MultivariatePolynomial::new(&terms)
    }
}

/// `lo + r (hi - lo)`: the line through `(0, lo)` and `(1, hi)`, at `r`.
#[inline]
fn interpolate<F: FiniteField>(lo: F, hi: F, r: F) -> F {
    lo + r * (hi - lo)
}

/// Halves `table` by fixing its lowest variable to `r`. Entry `j` reads entries `2j` and `2j + 1`,
/// both at or past `j`, so writing in ascending order never overwrites an unread value.
fn fold_in_place<F: FiniteField>(table: &mut Vec<F>, r: F) {
    let half = table.len() / 2;
    for j in 0..half {
        table[j] = interpolate(table[2 * j], table[2 * j + 1], r);
    }
    table.truncate(half);
}

/// The table of `eq(r, b) = prod_i (r_i b_i + (1 - r_i)(1 - b_i))` over every `b` in `{0, 1}^n`.
///
/// `eq(r, ·)` is the multilinear polynomial that is one at `r` when `r` is a hypercube point and
/// zero at every other hypercube point, so for any multilinear `f`,
/// `f(r) = sum_b f(b) eq(r, b)`. One multiplication per entry.
///
/// ```
/// use zeebra::{eq_table, fields::KoalaBear, FiniteField};
///
/// let r = [KoalaBear::new(3), KoalaBear::new(5)];
/// let table = eq_table(&r);
/// assert_eq!(table.len(), 4);
/// // Entry 0b01 is eq(r, (x_0, x_1) = (1, 0)) = r_0 (1 - r_1).
/// assert_eq!(table[1], KoalaBear::new(3) * (KoalaBear::new(1) - KoalaBear::new(5)));
/// ```
pub fn eq_table<F: FiniteField>(r: &[F]) -> Vec<F> {
    let mut table = Vec::with_capacity(1 << r.len());
    table.push(F::one());
    for r_i in r {
        // Entries 0..len hold eq over x_0..x_{i-1}; extend by x_i = 0 (in place) and x_i = 1
        // (appended at b + len, which sets bit i).
        let len = table.len();
        for b in 0..len {
            let high = table[b] * *r_i;
            table[b] -= high;
            table.push(high);
        }
    }
    table
}

/// `eq(a, b) = prod_i (a_i b_i + (1 - a_i)(1 - b_i))`, for two points of equal length.
///
/// # Panics
/// If the lengths differ.
pub fn eq_evaluate<F: FiniteField>(a: &[F], b: &[F]) -> F {
    assert_eq!(a.len(), b.len(), "eq of points of different lengths");
    a.iter().zip(b).fold(F::one(), |acc, (a_i, b_i)| {
        let ab = *a_i * *b_i;
        // a b + (1 - a)(1 - b) = 1 - a - b + 2ab
        acc * (F::one() - *a_i - *b_i + ab.double())
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, Rng, SeedableRng};

    fn random_table<F: FiniteField>(num_vars: usize, rng: &mut StdRng) -> Vec<F> {
        (0..1usize << num_vars).map(|_| F::random(rng)).collect()
    }

    fn random_point<F: FiniteField>(num_vars: usize, rng: &mut StdRng) -> Vec<F> {
        (0..num_vars).map(|_| F::random(rng)).collect()
    }

    fn hypercube_point<F: FiniteField>(b: usize, num_vars: usize) -> Vec<F> {
        (0..num_vars)
            .map(|i| F::new(((b >> i) & 1) as u64))
            .collect()
    }

    #[test]
    fn rejects_a_table_that_is_not_a_power_of_two() {
        use crate::fields::KoalaBear;
        for len in [0, 3, 5, 6, 7, 12] {
            assert_eq!(
                DenseMultilinearExtension::<KoalaBear>::from_evaluations(vec![
                    KoalaBear::new(1);
                    len
                ]),
                Err(MultilinearError::LengthNotPowerOfTwo(len))
            );
        }
        let constant =
            DenseMultilinearExtension::from_evaluations(vec![KoalaBear::new(9)]).unwrap();
        assert_eq!(constant.num_vars(), 0);
        assert_eq!(constant.evaluate(&[]), KoalaBear::new(9));
    }

    for_each_field!(
        fn evaluation_reproduces_the_table_on_the_hypercube<F>() {
            let mut rng = StdRng::seed_from_u64(1370);
            for num_vars in 0..=5 {
                let table = random_table::<F>(num_vars, &mut rng);
                let f = DenseMultilinearExtension::from_evaluations(table.clone()).unwrap();
                for (b, value) in table.iter().enumerate() {
                    assert_eq!(f.evaluate(&hypercube_point(b, num_vars)), *value);
                }
            }
        }
    );

    for_each_field!(
        fn evaluation_is_the_eq_weighted_sum<F>() {
            let mut rng = StdRng::seed_from_u64(1371);
            for num_vars in 0..=6 {
                let f = DenseMultilinearExtension::from_evaluations(random_table::<F>(
                    num_vars, &mut rng,
                ))
                .unwrap();
                let r = random_point::<F>(num_vars, &mut rng);
                let eq = eq_table(&r);
                let weighted = f
                    .evaluations()
                    .iter()
                    .zip(&eq)
                    .fold(F::zero(), |acc, (v, e)| acc + *v * *e);
                assert_eq!(f.evaluate(&r), weighted);
            }
        }
    );

    for_each_field!(
        fn eq_table_entries_are_eq_at_hypercube_points<F>() {
            let mut rng = StdRng::seed_from_u64(1372);
            for num_vars in 0..=5 {
                let r = random_point::<F>(num_vars, &mut rng);
                let table = eq_table(&r);
                assert_eq!(table.len(), 1 << num_vars);
                for (b, entry) in table.iter().enumerate() {
                    assert_eq!(*entry, eq_evaluate(&r, &hypercube_point(b, num_vars)));
                }
                // eq(r, ·) sums to one over the hypercube: it is the MLE of the constant 1
                // evaluated at r.
                assert_eq!(table.iter().fold(F::zero(), |a, e| a + *e), F::one());
            }
        }
    );

    for_each_field!(
        fn fixing_variables_then_evaluating_is_evaluating<F>() {
            let mut rng = StdRng::seed_from_u64(1373);
            let num_vars = 6;
            let f =
                DenseMultilinearExtension::from_evaluations(random_table::<F>(num_vars, &mut rng))
                    .unwrap();
            let r = random_point::<F>(num_vars, &mut rng);
            for k in 0..=num_vars {
                let mut g = f.clone();
                g.fix_variables(&r[..k]);
                assert_eq!(g.num_vars(), num_vars - k);
                assert_eq!(g.evaluations().len(), 1 << (num_vars - k));
                assert_eq!(g.evaluate(&r[k..]), f.evaluate(&r));
            }
        }
    );

    fn assert_multivariate_round_trip<const N: usize, F: FiniteField>(rng: &mut StdRng) {
        let f = DenseMultilinearExtension::from_evaluations(random_table::<F>(N, rng)).unwrap();
        let p = f.to_multivariate::<N>();
        for term in p.terms().keys() {
            assert!(term.exponents().iter().all(|e| *e <= 1), "{term}");
        }
        let r = random_point::<F>(N, rng);
        assert_eq!(p.eval(&r), f.evaluate(&r));
        assert_eq!(DenseMultilinearExtension::from_multivariate(&p), f);
    }

    fn assert_multilinearizes<const N: usize, F: FiniteField>(rng: &mut StdRng) {
        // Exponents up to 3: the extension agrees with p on the hypercube, not off it.
        let terms: Vec<(Monomial<N>, F)> = (0..8)
            .map(|_| {
                let exponents: [u32; N] = std::array::from_fn(|_| rng.gen_range(0..4));
                (Monomial::new(&exponents), F::random(rng))
            })
            .collect();
        let p = MultivariatePolynomial::<N, F>::new(&terms);
        let f = DenseMultilinearExtension::from_multivariate(&p);
        for b in 0..1usize << N {
            let point = hypercube_point::<F>(b, N);
            assert_eq!(f.evaluate(&point), p.eval(&point));
        }
    }

    for_each_field!(
        fn multivariate_conversions_agree<F>() {
            let mut rng = StdRng::seed_from_u64(1374);
            assert_multivariate_round_trip::<1, F>(&mut rng);
            assert_multivariate_round_trip::<3, F>(&mut rng);
            assert_multivariate_round_trip::<5, F>(&mut rng);
            assert_multilinearizes::<1, F>(&mut rng);
            assert_multilinearizes::<4, F>(&mut rng);
        }
    );

    #[test]
    fn the_zero_polynomial_converts_to_the_zero_table() {
        use crate::fields::Bn254Fr;
        let zero = MultivariatePolynomial::<3, Bn254Fr>::zero();
        let f = DenseMultilinearExtension::from_multivariate(&zero);
        assert_eq!(f.evaluations(), &[Bn254Fr::new(0); 8]);
        assert!(f.to_multivariate::<3>().is_zero());
    }

    #[test]
    #[should_panic(expected = "a point of 1 coordinates for a polynomial in 2 variables")]
    fn evaluation_checks_the_point_length() {
        use crate::fields::KoalaBear;
        let f = DenseMultilinearExtension::from_evaluations(vec![KoalaBear::new(1); 4]).unwrap();
        f.evaluate(&[KoalaBear::new(1)]);
    }
}
