//! Multivariate polynomials over finite fields.

mod dense_index;
#[cfg(feature = "research-work")]
pub mod gcd_profile;
mod heap_division;
mod kronecker;
mod monomial;
mod monomial_arithmetic;
mod monomial_hash;
mod monomial_order;
mod multi_poly_parser;
mod multivariate_gcd;
mod sparse_multivariate_compose;
mod sparse_multivariate_multiply;
mod sparse_multivariate_polynomial;
mod sparse_multivariate_polynomial_arithmetic;
mod sparse_multivariate_polynomial_conversions;
mod term;
mod term_arithmetic;

pub use kronecker::{
    kronecker_selected, multiply_bivariate, try_multiply_kronecker, KRONECKER_CROSSOVER,
};
pub use monomial::Monomial;
pub use monomial_hash::{BuildMonomialHasher, MonomialHasher, MonomialMap, MonomialSet};
pub use monomial_order::{
    BlockOrder, BlockOrderError, BlockOrderKind, MonomialOrder, WeightedOrder, WeightedOrderError,
    WeightedTieBreak,
};
pub use multivariate_gcd::{GcdError, GcdRoute, SquarefreeError};
/// Measurement and differential-testing hooks, not API. See `univariate::unstable`.
#[doc(hidden)]
pub mod unstable {
    pub use super::sparse_multivariate_multiply::{
        multiply_multivariate_sorted_unstable, multiply_multivariate_unstable,
        multivariate_multiply_route_unstable, MultiplyRoute,
    };
}
pub use sparse_multivariate_polynomial::SparseMultiPoly as MultivariatePolynomial;
pub(crate) use sparse_multivariate_polynomial_arithmetic::PreparedDivisors;
pub use sparse_multivariate_polynomial_arithmetic::{
    CrossCallRepeats, DivisionRoute, NormalFormCounts, NormalFormError,
};
