//! The Hilbert series of a monomial ideal under a positive integer grading, where `x_j` has degree
//! `w_j` instead of one.
//!
//! For an ideal homogeneous in that grading the quotient splits by weighted degree, and
//!
//! ```text
//! HS(z) = numerator(z) / Π_j (1 − z^{w_j})
//! ```
//!
//! with an integer numerator. The parent module's recursion carries over with one change: the
//! exact sequence `0 → R/(L : x_j) → R/L → R/(L + <x_j>) → 0` shifts by `w_j`, the degree of the
//! pivot, so `num(L) = (1 − z^{w_j}) · num(L') + z^{w_j} · num(L : x_j)`.
//!
//! With every weight one this is [`HilbertSeries`] exactly. A weighted-homogeneous regular
//! sequence of degrees `d_i` has numerator `Π (1 − z^{d_i})`, and when it is zero-dimensional the
//! quotient has dimension `Π d_i / Π w_j`.

use crate::{poly::MonomialOrder, FiniteField, Monomial, MultivariatePolynomial};

use super::{
    add_shifted, check_length, minimalize, multiply_by_one_minus_power, pairwise_coprime,
    HilbertError, DEFAULT_COEFFICIENT_BUDGET, DEFAULT_NODE_BUDGET,
};

/// A Hilbert series `numerator(z) / Π_j (1 − z^{w_j})` under the grading `deg x_j = w_j`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WeightedHilbertSeries {
    /// `numerator[d]` is the coefficient of `z^d`.
    numerator: Vec<i128>,

    /// One positive weight for each variable.
    weights: Vec<u32>,
}

impl WeightedHilbertSeries {
    /// `Π (1 − z^{d_i}) / Π (1 − z^{w_j})`: the series of a regular sequence of
    /// weighted-homogeneous forms of the given weighted degrees, whether or not any given sequence
    /// is one.
    ///
    /// # Panics
    /// If a weight is zero.
    ///
    /// # Errors
    /// [`HilbertError::Overflow`] or [`HilbertError::TooManyCoefficients`].
    pub fn of_regular_sequence(weights: &[u32], degrees: &[u64]) -> Result<Self, HilbertError> {
        check_weights(weights, weights.len());
        let mut numerator = vec![1i128];
        for degree in degrees {
            numerator = multiply_by_one_minus_power(&numerator, *degree)?;
        }
        Ok(Self {
            numerator,
            weights: weights.to_vec(),
        })
    }

    /// The exact weighted series of `R/<generators>` for a **monomial** ideal, under
    /// [`DEFAULT_NODE_BUDGET`].
    ///
    /// # Panics
    /// If `weights` does not have one positive weight for each of the `N` variables.
    ///
    /// # Errors
    /// As [`HilbertSeries::of_monomial_ideal`](super::HilbertSeries::of_monomial_ideal).
    pub fn of_monomial_ideal<const N: usize>(
        generators: &[Monomial<N>],
        weights: &[u32],
    ) -> Result<Self, HilbertError> {
        Self::of_monomial_ideal_within(generators, weights, DEFAULT_NODE_BUDGET)
    }

    /// As [`WeightedHilbertSeries::of_monomial_ideal`], under the given node budget.
    ///
    /// # Panics
    /// If `weights` does not have one positive weight for each of the `N` variables.
    pub fn of_monomial_ideal_within<const N: usize>(
        generators: &[Monomial<N>],
        weights: &[u32],
        budget: usize,
    ) -> Result<Self, HilbertError> {
        check_weights(weights, N);
        let minimal = minimalize(generators);
        let mut nodes = 0;
        let numerator = numerator_of(&minimal, weights, budget, &mut nodes)?;
        Ok(Self {
            numerator,
            weights: weights.to_vec(),
        })
    }

    /// The weighted series of the leading-term ideal of a Gröbner basis under `order`.
    ///
    /// This is the series of the ideal itself when the ideal is homogeneous in the grading. It
    /// does not require `order` to be a weighted order: the standard monomials of the leading-term
    /// ideal are a basis of the quotient in each weighted degree under any order.
    ///
    /// # Panics
    /// If `weights` does not have one positive weight for each of the `N` variables.
    ///
    /// # Errors
    /// As [`WeightedHilbertSeries::of_monomial_ideal`].
    pub fn of_basis<const N: usize, F: FiniteField>(
        basis: &[MultivariatePolynomial<N, F>],
        order: MonomialOrder,
        weights: &[u32],
    ) -> Result<Self, HilbertError> {
        let leads: Vec<Monomial<N>> = basis
            .iter()
            .filter(|p| !p.is_zero())
            .map(|p| p.leading_monomial(order))
            .collect();
        Self::of_monomial_ideal(&leads, weights)
    }

    /// The numerator's coefficients, lowest degree first.
    pub fn numerator(&self) -> &[i128] {
        &self.numerator
    }

    /// The weight of each variable.
    pub fn weights(&self) -> &[u32] {
        &self.weights
    }

    /// `H(0), …, H(up_to)`: the dimension of the quotient in each weighted degree.
    ///
    /// # Errors
    /// [`HilbertError::TooManyCoefficients`] if `up_to` asks for more than
    /// [`DEFAULT_COEFFICIENT_BUDGET`] values, or [`HilbertError::Overflow`].
    pub fn values(&self, up_to: u64) -> Result<Vec<i128>, HilbertError> {
        check_length(up_to.saturating_add(1), DEFAULT_COEFFICIENT_BUDGET)?;
        let length = up_to as usize + 1;
        let mut series = vec![0i128; length];
        for (slot, coefficient) in series.iter_mut().zip(&self.numerator) {
            *slot = *coefficient;
        }
        // Dividing by (1 − z^w) is a running sum with stride w.
        for weight in &self.weights {
            let stride = *weight as usize;
            for degree in stride..length {
                series[degree] = series[degree]
                    .checked_add(series[degree - stride])
                    .ok_or(HilbertError::Overflow)?;
            }
        }
        Ok(series)
    }

    /// `H(degree)`.
    ///
    /// Costs one expansion to `degree`; ask [`WeightedHilbertSeries::values`] for a range.
    ///
    /// # Errors
    /// As [`WeightedHilbertSeries::values`].
    pub fn function(&self, degree: u64) -> Result<i128, HilbertError> {
        let values = self.values(degree)?;
        Ok(values[degree as usize])
    }

    /// `dim_F R/I` when the monomial ideal `generators` is zero-dimensional, and `None` when it is
    /// not.
    ///
    /// A standard monomial has `x_j`-exponent below the pure power `x_j^{a_j}` among the minimal
    /// generators, so its weighted degree is at most `Σ w_j (a_j − 1)`, and the sum stops there.
    ///
    /// # Errors
    /// As [`WeightedHilbertSeries::values`].
    pub fn quotient_dimension<const N: usize>(
        &self,
        generators: &[Monomial<N>],
    ) -> Result<Option<i128>, HilbertError> {
        check_weights(&self.weights, N);
        let Some(bound) = weighted_socle_bound(generators, &self.weights) else {
            return Ok(None);
        };
        let mut total: i128 = 0;
        for value in self.values(bound)? {
            total = total.checked_add(value).ok_or(HilbertError::Overflow)?;
        }
        Ok(Some(total))
    }
}

fn check_weights(weights: &[u32], variables: usize) {
    assert_eq!(
        weights.len(),
        variables,
        "{} weights for {} variables",
        weights.len(),
        variables
    );
    assert!(
        weights.iter().all(|weight| *weight > 0),
        "every weight must be positive"
    );
}

fn weighted_degree<const N: usize>(monomial: &Monomial<N>, weights: &[u32]) -> u64 {
    monomial
        .exponents()
        .iter()
        .zip(weights)
        .map(|(exponent, weight)| *exponent as u64 * *weight as u64)
        .sum()
}

/// The parent's recursion, with every shift measured in weighted degree.
fn numerator_of<const N: usize>(
    minimal: &[Monomial<N>],
    weights: &[u32],
    budget: usize,
    nodes: &mut usize,
) -> Result<Vec<i128>, HilbertError> {
    *nodes += 1;
    if *nodes > budget {
        return Err(HilbertError::TooManyNodes { limit: budget });
    }
    if minimal.is_empty() {
        return Ok(vec![1]);
    }
    if pairwise_coprime(minimal) {
        let mut numerator = vec![1i128];
        for generator in minimal {
            numerator =
                multiply_by_one_minus_power(&numerator, weighted_degree(generator, weights))?;
        }
        return Ok(numerator);
    }

    let mut occurrences = [0usize; N];
    for generator in minimal {
        for (variable, exponent) in generator.exponents().iter().enumerate() {
            if *exponent > 0 {
                occurrences[variable] += 1;
            }
        }
    }
    let pivot = (0..N)
        .max_by_key(|variable| occurrences[*variable])
        .expect("a non-empty generating set has a variable");
    let shift = weights[pivot] as u64;

    let untouched: Vec<Monomial<N>> = minimal
        .iter()
        .filter(|g| g.exponents()[pivot] == 0)
        .copied()
        .collect();
    let sum =
        multiply_by_one_minus_power(&numerator_of(&untouched, weights, budget, nodes)?, shift)?;

    let quotient: Vec<Monomial<N>> = minimal
        .iter()
        .map(|g| {
            let mut exponents = [0u32; N];
            exponents.copy_from_slice(g.exponents());
            exponents[pivot] = exponents[pivot].saturating_sub(1);
            Monomial::new(&exponents)
        })
        .collect();
    let colon = numerator_of(&minimalize(&quotient), weights, budget, nodes)?;

    check_length(
        (colon.len() as u64).saturating_add(shift),
        DEFAULT_COEFFICIENT_BUDGET,
    )?;
    add_shifted(sum, &colon, shift as usize)
}

/// `Σ w_j (a_j − 1)` over the pure powers `x_j^{a_j}` among the minimal generators, or `None` if
/// some variable has none.
fn weighted_socle_bound<const N: usize>(
    generators: &[Monomial<N>],
    weights: &[u32],
) -> Option<u64> {
    let minimal = minimalize(generators);
    let mut total = 0u64;
    for variable in 0..N {
        let power = minimal
            .iter()
            .filter(|g| {
                g.exponents()
                    .iter()
                    .enumerate()
                    .all(|(other, exponent)| other == variable || *exponent == 0)
            })
            .map(|g| g.exponents()[variable] as u64)
            .min()?;
        total = total.saturating_add(power.saturating_sub(1) * weights[variable] as u64);
    }
    Some(total)
}

#[cfg(test)]
mod tests {
    use super::WeightedHilbertSeries;
    use crate::{grobner::HilbertSeries, Monomial};

    fn monomials<const N: usize>(exponents: &[[u32; N]]) -> Vec<Monomial<N>> {
        exponents.iter().map(|e| Monomial::new(e)).collect()
    }

    /// Counts standard monomials of each weighted degree by enumeration.
    fn enumerated(generators: &[Monomial<3>], weights: [u32; 3], up_to: u64) -> Vec<i128> {
        let mut counts = vec![0i128; up_to as usize + 1];
        let bound = up_to as u32;
        for a in 0..=bound {
            for b in 0..=bound {
                for c in 0..=bound {
                    let degree = (a * weights[0] + b * weights[1] + c * weights[2]) as u64;
                    let standard = !generators.iter().any(|g| {
                        let e = g.exponents();
                        e[0] <= a && e[1] <= b && e[2] <= c
                    });
                    if degree <= up_to && standard {
                        counts[degree as usize] += 1;
                    }
                }
            }
        }
        counts
    }

    #[test]
    fn test_unit_weights_give_the_standard_series() {
        let ideals: [Vec<Monomial<3>>; 4] = [
            vec![],
            monomials(&[[2, 0, 0], [1, 1, 0], [0, 3, 0], [0, 0, 2]]),
            monomials(&[[2, 1, 0], [0, 2, 1], [1, 0, 2]]),
            monomials(&[[1, 1, 1], [3, 0, 0]]),
        ];
        for ideal in &ideals {
            let standard = HilbertSeries::of_monomial_ideal(ideal).unwrap();
            let weighted = WeightedHilbertSeries::of_monomial_ideal(ideal, &[1, 1, 1]).unwrap();
            assert_eq!(weighted.values(12).unwrap(), standard.values(12).unwrap());
        }
    }

    #[test]
    fn test_the_polynomial_ring_counts_monomials_by_weighted_degree() {
        let series = WeightedHilbertSeries::of_monomial_ideal::<2>(&[], &[1, 2]).unwrap();
        let expected: Vec<i128> = (0..=10).map(|d| d / 2 + 1).collect();
        assert_eq!(series.values(10).unwrap(), expected);
        assert_eq!(series.function(7).unwrap(), 4);
    }

    #[test]
    fn test_the_series_agrees_with_enumeration() {
        let ideals: [Vec<Monomial<3>>; 4] = [
            monomials(&[[2, 0, 0], [1, 1, 0], [0, 3, 0], [0, 0, 2]]),
            monomials(&[[2, 1, 0], [0, 2, 1], [1, 0, 2]]),
            monomials(&[[1, 1, 1], [3, 0, 0], [0, 2, 2]]),
            monomials(&[[4, 0, 0], [2, 2, 0], [1, 1, 3], [0, 0, 5]]),
        ];
        for weights in [[1, 2, 3], [3, 1, 2], [2, 2, 5], [1, 7, 49]] {
            for ideal in &ideals {
                let series = WeightedHilbertSeries::of_monomial_ideal(ideal, &weights).unwrap();
                assert_eq!(
                    series.values(40).unwrap(),
                    enumerated(ideal, weights, 40),
                    "{:?} under {:?}",
                    ideal,
                    weights
                );
            }
        }
    }

    #[test]
    fn test_a_weighted_complete_intersection_has_the_product_dimension() {
        // x^6, y^3, z^2 are each of weighted degree 6 under (1, 2, 3).
        let weights = [1, 2, 3];
        let ideal = monomials(&[[6, 0, 0], [0, 3, 0], [0, 0, 2]]);
        let series = WeightedHilbertSeries::of_monomial_ideal(&ideal, &weights).unwrap();
        let regular = WeightedHilbertSeries::of_regular_sequence(&weights, &[6, 6, 6]).unwrap();
        assert_eq!(series, regular);
        // 6 * 6 * 6 / (1 * 2 * 3).
        assert_eq!(series.quotient_dimension(&ideal).unwrap(), Some(36));
    }

    #[test]
    fn test_a_positive_dimensional_ideal_has_no_quotient_dimension() {
        let ideal = monomials(&[[2, 0, 0], [0, 1, 1]]);
        let series = WeightedHilbertSeries::of_monomial_ideal(&ideal, &[1, 2, 3]).unwrap();
        assert_eq!(series.quotient_dimension(&ideal).unwrap(), None);
    }

    #[test]
    #[should_panic(expected = "2 weights for 3 variables")]
    fn test_a_weight_vector_of_the_wrong_length_is_refused() {
        let _ = WeightedHilbertSeries::of_monomial_ideal::<3>(&[], &[1, 2]);
    }

    #[test]
    #[should_panic(expected = "every weight must be positive")]
    fn test_a_zero_weight_is_refused() {
        let _ = WeightedHilbertSeries::of_monomial_ideal::<2>(&[], &[1, 0]);
    }
}
