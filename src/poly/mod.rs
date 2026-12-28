//! Polynomials over finite fields.

mod multilinear;
mod multivariate;
mod univariate;
#[cfg(feature = "research-work")]
pub use multivariate::gcd_profile;

pub use multilinear::{
    eq_evaluate, eq_table, hypercube_product_sum, sumcheck_fold, sumcheck_round,
    DenseMultilinearExtension, MultilinearError,
};
pub(crate) use multivariate::PreparedDivisors;
pub use multivariate::{
    kronecker_selected, multiply_bivariate, try_multiply_kronecker, BlockOrder, BlockOrderError,
    BlockOrderKind, BuildMonomialHasher, CrossCallRepeats, DivisionRoute, FactorizeBudget,
    FactorizeRoute, GcdError, GcdRoute, Monomial, MonomialHasher, MonomialMap, MonomialOrder,
    MonomialSet, MultivariateFactorization, MultivariateFactorizeError, MultivariatePolynomial,
    NormalFormCounts, NormalFormError, SquarefreeError, WeightedOrder, WeightedOrderError,
    WeightedTieBreak, KRONECKER_CROSSOVER,
};
pub(crate) use univariate::multiply_dense;
pub(crate) use univariate::PreparedDivisor;
pub use univariate::{
    berlekamp_massey, compose_mod, compose_mod_horner, div_with_remainder_with, factorize, gcd,
    graeffe_2, graeffe_2_over_domain, graeffe_all_roots, graeffe_l, graeffe_root,
    graeffe_root_with_stats, inverse_exponent, is_irreducible, is_permutation_exponent,
    is_permutation_polynomial, lagrange_interpolate, lcm, multipoint_evaluate, partial_bezout,
    permutation_exponents, pow_mod, resultant, resultant_at_formal_degrees,
    resultant_from_coefficients, roots, xgcd, GraeffeError, GraeffeStats, ModularComposer,
    Polynomial, PolynomialParams, PowerPermutation, RootStream, RootStreamCounters,
    RootStreamError, SubgroupRoute, UnivariatePolynomial, Xgcd,
};
pub use univariate::{
    conway_polynomial, conway_polynomial_coefficients, count_irreducibles,
    cyclotomic_factor_pattern, cyclotomic_polynomial, first_irreducible, is_primitive_polynomial,
    random_irreducible, random_primitive, CyclotomicError, CyclotomicFactorPattern,
    PolynomialSearchError,
};
pub use univariate::{
    crt, discriminant, inverse_mod, is_squarefree, rational_reconstruct, PolynomialModularError,
};
/// Measurement and differential-testing hooks, not API: the union of the submodules' lists.
#[doc(hidden)]
pub mod unstable {
    pub use super::multivariate::unstable::*;
    pub use super::univariate::unstable::*;
}
#[doc(hidden)]
pub use unstable::*;

#[cfg(test)]
pub(crate) use univariate::trace_to_gf2;
