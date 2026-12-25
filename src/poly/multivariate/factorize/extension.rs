//! Factoring over a finite extension of the coefficient field, and taking norms back.
//!
//! Not yet written: every call refuses, so the tests that need it fail.

use rand::{CryptoRng, RngCore};

use super::{FactorizeBudget, MultivariateFactorizeError, Poly};
use crate::KnownOrder;

/// The largest extension degree.
pub(super) const MAX_DEGREE: usize = 16;

/// The factors of a polynomial over the base field, found over an extension of it.
pub(super) struct ExtensionFactors<const N: usize, F: KnownOrder> {
    /// The irreducible factors over the base field, up to units.
    pub(super) factors: Vec<Poly<N, F>>,
    /// How many irreducible factors the polynomial has over the extension.
    pub(super) over_extension: usize,
}

/// The irreducible factors over `F` of `g`, by factoring over the extension of degree `degree`.
pub(super) fn factor_separable<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    _g: &Poly<N, F>,
    _x: usize,
    _degree: usize,
    _budget: &FactorizeBudget,
    _rng: &mut R,
) -> Result<ExtensionFactors<N, F>, MultivariateFactorizeError> {
    Err(MultivariateFactorizeError::FieldTooSmall {
        order: None,
        points_tried: 0,
        exhaustive: false,
    })
}
