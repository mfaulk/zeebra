//! Constructing polynomials over `GF(q)`: irreducible and primitive ones, the cyclotomic
//! polynomials, and a small table of Conway polynomials (#2350).
//!
//! [`is_irreducible`] tests a polynomial; this module produces one, which is what building
//! `GF(q^n)` for a new `n` needs. Everything is generic over [`KnownOrder`], with `q` the order of
//! the coefficient field `F`.
//!
//! Two costs here depend on an integer and not on the degree alone. Primitivity needs the prime
//! factors of `q^n - 1`, so [`is_primitive_polynomial`] and [`random_primitive`] take the
//! [`EcmBudget`] that [`is_primitive`](crate::fields::is_primitive) takes and report a budget that
//! did not finish as a typed error. The searches for an irreducible polynomial take none: an
//! irreducible polynomial of every degree exists, and about one monic polynomial in `n` is one.

use rand::{CryptoRng, RngCore};
use std::fmt::{Display, Formatter};

use super::{
    factorize::{is_irreducible, make_monic, variable},
    pow_mod::pow_mod_limbs,
};
use crate::{
    fields::MultiplicativeOrderError,
    integers::{big_uint::BigUInt, factor_with_budget, EcmBudget},
    FiniteField, KnownOrder, Polynomial, UnivariatePolynomial,
};

/// Why a search for an irreducible or a primitive polynomial returned nothing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PolynomialSearchError {
    /// Degree zero was asked for: a constant is a unit, and neither irreducible nor primitive.
    ZeroDegree,
    /// The field does not enumerate its elements through [`KnownOrder::element_at`], so it has no
    /// order to be least in. No field in this crate reports it.
    FieldNotEnumerable,
    /// The budget ran out before `q^n - 1` was fully factored, so no polynomial can be certified
    /// primitive: these are the composite cofactors a larger budget would have to split.
    IncompleteFactorization {
        /// The unsplit cofactors of `q^n - 1`, in increasing order.
        unfactored: Vec<BigUInt>,
    },
}

impl Display for PolynomialSearchError {
    fn fmt(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ZeroDegree => write!(formatter, "there is no such polynomial of degree zero"),
            Self::FieldNotEnumerable => write!(
                formatter,
                "the field does not enumerate its elements, so no polynomial is the least"
            ),
            Self::IncompleteFactorization { unfactored } => {
                let cofactors: Vec<String> = unfactored.iter().map(BigUInt::to_dec_str).collect();
                write!(
                    formatter,
                    "the effort budget did not finish factoring q^n - 1; the unsplit cofactors: {}",
                    cofactors.join(", ")
                )
            }
        }
    }
}

impl std::error::Error for PolynomialSearchError {}

/// Why a cyclotomic polynomial was not produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CyclotomicError {
    /// There is no cyclotomic polynomial of index zero.
    ZeroIndex,
}

impl Display for CyclotomicError {
    fn fmt(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ZeroIndex => write!(formatter, "there is no cyclotomic polynomial of index zero"),
        }
    }
}

impl std::error::Error for CyclotomicError {}

/// How a cyclotomic polynomial factors over a field: `factors` distinct irreducible factors, each
/// of degree `degree`, each to the power `multiplicity`.
///
/// `factors * degree * multiplicity` is the polynomial's degree, `phi(n)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CyclotomicFactorPattern {
    /// The number of distinct irreducible factors.
    pub factors: u32,
    /// The degree every one of them has.
    pub degree: u32,
    /// The power every one of them appears to: one unless the characteristic divides the index.
    pub multiplicity: u32,
}


// Stubs: the tests of #2350 are written first and fail against these.

#[allow(missing_docs)]
pub fn random_irreducible<F: KnownOrder, R: RngCore + CryptoRng>(
    _degree: u32,
    _rng: &mut R,
) -> Result<UnivariatePolynomial<F>, PolynomialSearchError> {
    Err(PolynomialSearchError::ZeroDegree)
}

#[allow(missing_docs)]
pub fn first_irreducible<F: KnownOrder>(
    _degree: u32,
) -> Result<UnivariatePolynomial<F>, PolynomialSearchError> {
    Err(PolynomialSearchError::ZeroDegree)
}

#[allow(missing_docs)]
pub fn is_primitive_polynomial<F: KnownOrder, R: RngCore + CryptoRng>(
    _f: &UnivariatePolynomial<F>,
    _budget: &EcmBudget,
    _rng: &mut R,
) -> Result<bool, MultiplicativeOrderError> {
    Ok(false)
}

#[allow(missing_docs)]
pub fn random_primitive<F: KnownOrder, R: RngCore + CryptoRng>(
    _degree: u32,
    _budget: &EcmBudget,
    _rng: &mut R,
) -> Result<UnivariatePolynomial<F>, PolynomialSearchError> {
    Err(PolynomialSearchError::ZeroDegree)
}

#[allow(missing_docs)]
pub fn count_irreducibles(_q: &BigUInt, _degree: u32) -> BigUInt {
    BigUInt::zero()
}

#[allow(missing_docs)]
pub fn cyclotomic_polynomial<F: FiniteField>(
    _n: u32,
) -> Result<UnivariatePolynomial<F>, CyclotomicError> {
    Err(CyclotomicError::ZeroIndex)
}

#[allow(missing_docs)]
pub fn cyclotomic_factor_pattern<F: KnownOrder>(
    _n: u32,
) -> Result<CyclotomicFactorPattern, CyclotomicError> {
    Err(CyclotomicError::ZeroIndex)
}

#[allow(missing_docs)]
pub fn conway_polynomial_coefficients(_p: u64, _degree: u32) -> Option<Vec<u64>> {
    None
}

#[allow(missing_docs)]
pub fn conway_polynomial<F: KnownOrder>(_degree: u32) -> Option<UnivariatePolynomial<F>> {
    None
}
