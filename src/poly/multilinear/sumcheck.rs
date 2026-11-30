//! The prover-side algebra of sumcheck over a product of multilinear polynomials.
//!
//! For `g = f_1 f_2 ... f_d`, each `f_k` multilinear in `n` variables, sumcheck proves the value of
//! `sum_{b in {0,1}^n} g(b)`. Round one sends the univariate polynomial
//! `s(X) = sum_{b' in {0,1}^{n-1}} g(X, b')` of degree at most `d`; the verifier checks
//! `s(0) + s(1)` against the claim and answers with a challenge `r`; both sides then continue with
//! `x_0 = r` fixed. [`sumcheck_round`] computes `s` and [`sumcheck_fold`] fixes `x_0`. There is no
//! transcript and no proof object here: the algebra only.

use super::DenseMultilinearExtension;
use crate::{FiniteField, UnivariatePolynomial};

/// `sum_{b in {0,1}^n} prod_k f_k(b)`: the value sumcheck proves.
///
/// # Panics
/// If `factors` is empty, or the factors do not all have the same number of variables.
pub fn hypercube_product_sum<F: FiniteField>(factors: &[DenseMultilinearExtension<F>]) -> F {
    let len = common_table_len(factors);
    (0..len).fold(F::zero(), |sum, b| {
        sum + factors
            .iter()
            .fold(F::one(), |product, f| product * f.evaluations()[b])
    })
}

/// The round polynomial `s(X) = sum_{b'} prod_k f_k(X, b')` over the first variable `x_0`.
///
/// Returned in coefficient form, of degree at most `d = factors.len()`. Coefficients rather than
/// values at `0, 1, ..., d` because those points are not distinct in characteristic at most `d`,
/// and coefficient form costs the same `O(d^2)` per hypercube point.
///
/// # Panics
/// If `factors` is empty, the factors do not all have the same number of variables, or they have
/// none.
pub fn sumcheck_round<F: FiniteField>(
    factors: &[DenseMultilinearExtension<F>],
) -> UnivariatePolynomial<F> {
    let len = common_table_len(factors);
    assert!(len >= 2, "no variable left to sum over");
    let degree = factors.len();
    let mut sum = vec![F::zero(); degree + 1];
    // The product of the lines seen so far at this pair, coefficients low first.
    let mut product = vec![F::zero(); degree + 1];
    for j in 0..len / 2 {
        // f_k(X, b') = lo + X (hi - lo), with lo and hi the pair (2j, 2j + 1).
        let line = |f: &DenseMultilinearExtension<F>| {
            let lo = f.evaluations()[2 * j];
            (lo, f.evaluations()[2 * j + 1] - lo)
        };
        let (lo, slope) = line(&factors[0]);
        product[0] = lo;
        product[1] = slope;
        for (k, f) in factors.iter().enumerate().skip(1) {
            // Multiply the degree-k product by lo + slope X, top coefficient first so each read
            // precedes the write to its slot.
            let (lo, slope) = line(f);
            product[k + 1] = product[k] * slope;
            for i in (1..=k).rev() {
                product[i] = product[i] * lo + product[i - 1] * slope;
            }
            product[0] *= lo;
        }
        for (s, p) in sum.iter_mut().zip(&product) {
            *s += *p;
        }
    }
    UnivariatePolynomial::new(&sum)
}

/// The prover's fold: fixes `x_0 = r` in every factor, in place.
///
/// # Panics
/// If any factor has no variables left.
pub fn sumcheck_fold<F: FiniteField>(factors: &mut [DenseMultilinearExtension<F>], r: F) {
    for f in factors {
        f.fix_first_variable(r);
    }
}

/// The table length every factor shares.
fn common_table_len<F: FiniteField>(factors: &[DenseMultilinearExtension<F>]) -> usize {
    let (first, rest) = factors.split_first().expect("a product of no factors");
    let num_vars = first.num_vars();
    assert!(
        rest.iter().all(|f| f.num_vars() == num_vars),
        "factors in different numbers of variables"
    );
    first.evaluations().len()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Polynomial;
    use rand::{rngs::StdRng, SeedableRng};

    fn random_factors<F: FiniteField>(
        degree: usize,
        num_vars: usize,
        rng: &mut StdRng,
    ) -> Vec<DenseMultilinearExtension<F>> {
        (0..degree)
            .map(|_| {
                DenseMultilinearExtension::from_evaluations(
                    (0..1usize << num_vars).map(|_| F::random(rng)).collect(),
                )
                .unwrap()
            })
            .collect()
    }

    /// The whole protocol, prover and verifier side by side: each round's polynomial must sum to
    /// the running claim, and the last claim must be the product evaluated at the challenges.
    fn assert_sumcheck_completes<F: FiniteField>(degree: usize, num_vars: usize, seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        let original = random_factors::<F>(degree, num_vars, &mut rng);
        let mut factors = original.clone();
        let mut claim = hypercube_product_sum(&factors);
        let mut challenges = Vec::new();
        for _ in 0..num_vars {
            let s = sumcheck_round(&factors);
            assert!(s.degree() as usize <= degree);
            assert_eq!(s.eval(&F::zero()) + s.eval(&F::one()), claim);
            let r = F::random(&mut rng);
            claim = s.eval(&r);
            challenges.push(r);
            sumcheck_fold(&mut factors, r);
        }
        let product = original
            .iter()
            .fold(F::one(), |acc, f| acc * f.evaluate(&challenges));
        assert_eq!(claim, product);
        // Fully folded, each factor is the constant f_k(r).
        assert_eq!(hypercube_product_sum(&factors), product);
    }

    for_each_field!(
        fn sumcheck_over_a_product_completes<F>() {
            for degree in 1..=4 {
                for num_vars in 1..=5 {
                    assert_sumcheck_completes::<F>(degree, num_vars, 1370 + degree as u64);
                }
            }
        }
    );

    #[test]
    fn round_polynomial_of_a_single_factor_is_its_line() {
        use crate::fields::KoalaBear;
        // f = [1, 2, 3, 4]: pairs (1, 2) and (3, 4), so s(X) = (1 + X) + (3 + X) = 4 + 2X.
        let f =
            DenseMultilinearExtension::from_evaluations([1, 2, 3, 4].map(KoalaBear::new).to_vec())
                .unwrap();
        assert_eq!(
            sumcheck_round(&[f]),
            UnivariatePolynomial::new(&[KoalaBear::new(4), KoalaBear::new(2)])
        );
    }

    #[test]
    #[should_panic(expected = "factors in different numbers of variables")]
    fn round_rejects_mismatched_factors() {
        use crate::fields::KoalaBear;
        let a = DenseMultilinearExtension::from_evaluations(vec![KoalaBear::new(1); 4]).unwrap();
        let b = DenseMultilinearExtension::from_evaluations(vec![KoalaBear::new(1); 8]).unwrap();
        sumcheck_round(&[a, b]);
    }
}
