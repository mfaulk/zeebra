//! Stub: the entry points of #2351, before their implementation.

use crate::{FiniteField, UnivariatePolynomial};

/// Why a modular operation on univariate polynomials has no answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolynomialModularError {
    /// A modulus is the zero polynomial.
    ZeroModulus,
    /// The polynomial shares a factor with the modulus, so it has no inverse.
    NotInvertible,
    /// No polynomial satisfies every congruence.
    NoSolution,
    /// The numerator degree is not below the degree of the modulus.
    NumeratorDegreeTooLarge,
    /// No reduced fraction within the degree bounds is congruent to the polynomial.
    NoReconstruction,
}

type P<F> = UnivariatePolynomial<F>;

/// Stub.
pub fn inverse_mod<F: FiniteField>(_a: &P<F>, _m: &P<F>) -> Result<P<F>, PolynomialModularError> {
    todo!()
}

/// Stub.
pub fn crt<F: FiniteField>(_congruences: &[(P<F>, P<F>)]) -> Result<P<F>, PolynomialModularError> {
    todo!()
}

/// Stub.
pub fn discriminant<F: FiniteField>(_f: &P<F>) -> F {
    todo!()
}

/// Stub.
pub fn is_squarefree<F: FiniteField>(_f: &P<F>) -> bool {
    todo!()
}

/// Stub.
pub fn rational_reconstruct<F: FiniteField>(
    _g: &P<F>,
    _m: &P<F>,
    _numerator_degree: u32,
) -> Result<(P<F>, P<F>), PolynomialModularError> {
    todo!()
}
