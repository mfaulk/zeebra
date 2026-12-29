//! A univariate polynomial over a finite field.
//!
//! A polynomial is an expression of the form:
//!      a_n x^n + a_{n-1} x^{n-1} + \dots + a_1 x + a_0
//! where n is a non-negative integer and the coefficients a_i are drawn from some set.
//! Here, the coefficients belong to a finite field.
//!
//! The zero polynomial contains the single monomial '0'. Its degree is undefined.

mod berlekamp_massey;
pub use berlekamp_massey::berlekamp_massey;
mod compose_mod;
pub use compose_mod::{compose_mod, compose_mod_horner, ModularComposer};
mod dense_polynomial;
mod dense_polynomial_arithmetic;
mod div_with_remainder;
mod factorize;
mod gcd;
mod graeffe;
mod irreducible;
pub use irreducible::{
    conway_polynomial, conway_polynomial_coefficients, count_irreducibles,
    cyclotomic_factor_pattern, cyclotomic_polynomial, first_irreducible, is_primitive_polynomial,
    random_irreducible, random_primitive, CyclotomicError, CyclotomicFactorPattern,
    PolynomialSearchError,
};
mod karatsuba;
mod lagrange_interpolation;
mod modular;
pub use modular::{
    crt, discriminant, inverse_mod, is_squarefree, rational_reconstruct, PolynomialModularError,
};
mod polynomial_trait;
mod pow_mod;
mod power_permutation;
mod product;
mod resultant;
pub use resultant::{resultant, resultant_at_formal_degrees, resultant_from_coefficients};
mod root_stream;
pub use root_stream::{RootStream, RootStreamCounters, RootStreamError};
mod roots;
mod subproduct_tree;
// TEMPORARY (#2596): the carried shape, for the A/B only.
mod subproduct_tree_carried;
pub use subproduct_tree::multipoint_evaluate;
mod transform_tree;
mod univariate_parser;

use crate::FiniteField;
pub use dense_polynomial::{DensePolynomial as UnivariatePolynomial, PolynomialParams};
#[cfg(test)]
pub(crate) use factorize::trace_to_gf2;
pub use factorize::{factorize, is_irreducible};
pub use gcd::{gcd, lcm, partial_bezout, xgcd, Xgcd};
pub use graeffe::{
    graeffe_2, graeffe_2_over_domain, graeffe_all_roots, graeffe_l, graeffe_root,
    graeffe_root_with_stats, GraeffeError, GraeffeStats, SubgroupRoute,
};
// The schoolbook-or-Karatsuba route, which `fft::multiply` dispatches to below its own crossover.
// Crate-internal: it is reached publicly through `fft::multiply`, and `Mul` is the operator a
// caller reaches for otherwise.
pub use div_with_remainder::div_with_remainder_with;
pub(crate) use div_with_remainder::PreparedDivisor;
pub(crate) use karatsuba::multiply_dense;
pub use lagrange_interpolation::interpolate as lagrange_interpolate;
// The cubic textbook form, for differential testing against the quadratic one. Not public: it was
// not public before, and it is strictly slower. Re-exported here, unused for now, so that #162's
// subproduct tree can diff against it from its own module rather than reintroducing it.
#[cfg(test)]
#[allow(unused_imports)]
pub(crate) use lagrange_interpolation::interpolate_reference as lagrange_interpolate_reference;
pub use polynomial_trait::Polynomial;
pub use pow_mod::pow_mod;
pub use power_permutation::{
    inverse_exponent, is_permutation_exponent, is_permutation_polynomial, permutation_exponents,
    PowerPermutation,
};
pub use roots::roots;

/// Measurement and differential-testing hooks for the examples and benches, not API.
///
/// Each crossover's arms have to be separately reachable, or the crossover cannot be swept and a
/// differential test could only check whichever arm the shipped constant selects. This module is
/// the one list of them: `poly` and the crate root re-export it by glob, so a new hook is added
/// here and nowhere else.
#[doc(hidden)]
pub mod unstable {
    pub use super::berlekamp_massey::{
        berlekamp_massey_classical_unstable, berlekamp_massey_euclid_unstable,
    };
    pub use super::div_with_remainder::{
        div_with_remainder_long_unstable, div_with_remainder_newton_unstable,
        newton_crossover_unstable, newton_floor_unstable, newton_is_cheaper_at_unstable,
        newton_is_cheaper_unstable,
    };
    pub use super::factorize::{
        factorize_with_route as factorize_with_route_unstable,
        factorize_with_routes as factorize_with_routes_unstable,
        is_irreducible_with_route as is_irreducible_with_route_unstable, DistinctDegreeRoute,
        FrobeniusRoute, IrreducibilityRoute,
    };
    pub use super::gcd::{
        gcd_classical_unstable, gcd_half_unstable, gcd_half_with_base_case_unstable,
        partial_bezout_classical_unstable, partial_bezout_half_unstable, xgcd_classical_unstable,
        xgcd_half_unstable,
    };
    pub use super::karatsuba::{karatsuba_base_case_unstable, karatsuba_unstable};
    pub use super::lagrange_interpolation::{
        interpolate_quadratic_unstable, tree_interpolate_unstable,
    };
    // The limb-exponent form: a 254-bit q does not fit a `u128`. The route form is #1205's
    // cached-inverse Frobenius candidate.
    pub use super::pow_mod::{
        pow_mod_limbs as pow_mod_limbs_unstable,
        pow_mod_limbs_with_route as pow_mod_limbs_with_route_unstable, PowModRoute, PowModStats,
    };
    pub use super::resultant::{
        half_gcd_resultant_crossover_unstable, resultant_from_coefficients_auto_unstable,
        resultant_from_coefficients_half_gcd_unstable, resultant_half_gcd_unstable,
        resultant_half_gcd_with_base_case_unstable,
    };
    pub use super::roots::roots_with_frobenius_route as roots_with_frobenius_route_unstable;
    pub use super::subproduct_tree::{
        evaluation_crossover_unstable, from_zeros_crossover_unstable, product_of_factors_unstable,
        subproduct_evaluate_unstable, subproduct_interpolate_unstable, tree_crossover_unstable,
        tree_evaluate_unstable,
    };
    pub use super::subproduct_tree_carried::{
        carried_evaluate_unstable, carried_interpolate_unstable,
        carried_product_of_factors_unstable,
    };
    pub use super::transform_tree::{
        transform_tree_interpolate_unstable, TransformKernel, TransformTree,
    };
}
use std::cmp::max;
#[doc(hidden)]
pub use unstable::*;

// Trim leading terms with zero coefficient so the highest power of x has non-zero coefficient.
pub fn trim<F: FiniteField>(coefficients: &mut Vec<F>) {
    // [] --> [0]
    if coefficients.is_empty() {
        coefficients.push(F::zero());
        return;
    }

    // Index of last non-zero coefficient.
    if let Some(num_trailing_zeros) = coefficients.iter().rev().position(|&f| f != F::zero()) {
        let result_len = max(1, coefficients.len() - num_trailing_zeros);
        coefficients.truncate(result_len);
    } else {
        // All elements are zero. Truncate to a single zero.
        coefficients.truncate(1);
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        fields::PrimeFieldElement64, identities::Zero, poly::univariate::trim, FiniteField,
    };

    fn get_elements(values: Vec<u64>) -> Vec<PrimeFieldElement64<13>> {
        values
            .iter()
            .map(|v| PrimeFieldElement64::new(*v))
            .collect()
    }

    #[test]
    // [] --> [0]
    fn test_trim_empty_slice() {
        type F = PrimeFieldElement64<13>;
        let mut empty: Vec<F> = vec![];
        trim(&mut empty);
        assert_eq!(empty, vec![F::zero()]);
    }

    #[test]
    // [0] --> [0]
    fn test_trim_zero() {
        let mut zero = vec![PrimeFieldElement64::<13>::zero()];
        trim(&mut zero);
        assert_eq!(zero, vec![PrimeFieldElement64::<13>::zero()]);
    }

    #[test]
    // [0,0,...,0] --> [0]
    fn test_trim_zeros() {
        let mut zeros = vec![PrimeFieldElement64::<13>::zero(); 3];
        trim(&mut zeros);
        assert_eq!(zeros, vec![PrimeFieldElement64::<13>::zero()]);
    }

    #[test]
    // [a, b, c, 0,  ..., 0] -> [a, b, c]
    fn test_trim() {
        let mut coefficients = get_elements(vec![1, 2, 0, 4, 0, 0, 0]);
        let expected = get_elements(vec![1, 2, 0, 4]);
        trim(&mut coefficients);
        assert_eq!(coefficients, expected);
    }
}
