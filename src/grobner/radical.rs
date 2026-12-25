//! The radical of a zero-dimensional ideal over a finite field, and whether such an ideal is
//! radical (#2354).
//!
//! For a zero-dimensional `I ⊆ k[x_1, …, x_n]`, each elimination ideal `I ∩ k[x_i]` is generated
//! by one nonzero polynomial `m_i`, the minimal polynomial of multiplication by `x_i` on `k[x]/I`.
//! With `s_i` its squarefree part,
//!
//! ```text
//! √I = I + ⟨s_1(x_1), …, s_n(x_n)⟩.
//! ```
//!
//! *The right side is inside `√I`*: `m_i` divides a power of `s_i`, so that power is in `I`.
//! *The right side is radical*: Seidenberg's Lemma 92 says a zero-dimensional ideal that holds,
//! for every variable, a univariate polynomial `g` with `gcd(g, g') = 1` is radical. A finite
//! field is perfect, and over a perfect field a squarefree polynomial has `gcd(g, g') = 1`: an
//! irreducible factor `q` of `g` divides `g'` only if it divides `q'`, so only if `q' = 0`, so
//! only if `q` is a polynomial in `x^p`, and over a perfect field such a polynomial is a `p`-th
//! power and not irreducible.
//!
//! The same lemma decides radicality without a second basis: `I` is radical exactly when every
//! `m_i` is squarefree. If each is, the lemma applies to `I` itself; if `I` is radical then
//! `s_i ∈ √I = I`, so `m_i` divides `s_i`.
//!
//! What characteristic `p` asks of the squarefree part is that it be the product of **every**
//! distinct irreducible factor. `m / gcd(m, m')` drops each factor whose multiplicity `p` divides,
//! and is the constant 1 on `x^p − a`. [`MultivariatePolynomial::squarefree_part`] takes the
//! `p`-th root of what the derivative cannot see, with each coefficient's root `c^(q/p)`, and is
//! what is called here.

use std::fmt::{Display, Formatter};

use crate::{
    grobner::{
        classify_ideal, f4_with_options, F4Error, F4Options, FglmError, FglmOptions, IdealClass,
        QuotientAlgebra, SpectralError, SpectralOptions,
    },
    KnownOrder, Monomial, MonomialOrder, MultivariatePolynomial, Polynomial,
};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// The limits a radical computation runs under: one set for each stage.
///
/// The default is each stage's own default, which admits a quotient `k[x]/I` of dimension up to
/// [`SpectralOptions::max_dimension`] (128). Raise that, and the workspace and work limits beside
/// it, for a larger ideal: the minimal polynomials cost `O(D²)` cells and `O(D³)` field
/// operations per variable at quotient dimension `D`.
#[derive(Clone, Debug, Default)]
pub struct RadicalOptions {
    /// For the grevlex basis of the input and the basis of the result.
    pub f4: F4Options,
    /// For the multiplication operators of `k[x]/I`.
    pub fglm: FglmOptions,
    /// For each variable's minimal polynomial.
    pub spectral: SpectralOptions,
}

/// Why a radical computation returned no answer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RadicalError {
    /// The ideal is not zero-dimensional, the zero ideal included. No limit can be raised to
    /// change that; the radical of a positive-dimensional ideal is not computed by this module.
    PositiveDimensional,
    /// A Gröbner basis computation crossed a limit in [`RadicalOptions::f4`].
    Grobner(F4Error),
    /// Building the quotient algebra crossed a limit in [`RadicalOptions::fglm`].
    Fglm(FglmError),
    /// A minimal polynomial crossed a limit in [`RadicalOptions::spectral`].
    Spectral(SpectralError),
}

impl Display for RadicalError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::PositiveDimensional => write!(
                f,
                "the ideal is not zero-dimensional, and only a zero-dimensional radical is computed"
            ),
            Self::Grobner(e) => write!(f, "the Gröbner basis could not be computed: {}", e),
            Self::Fglm(e) => write!(f, "the quotient algebra could not be built: {}", e),
            Self::Spectral(e) => write!(f, "a minimal polynomial could not be computed: {}", e),
        }
    }
}

impl std::error::Error for RadicalError {}

impl From<F4Error> for RadicalError {
    fn from(e: F4Error) -> Self {
        Self::Grobner(e)
    }
}

impl From<FglmError> for RadicalError {
    fn from(e: FglmError) -> Self {
        match e {
            FglmError::PositiveDimensional => Self::PositiveDimensional,
            e => Self::Fglm(e),
        }
    }
}

impl From<SpectralError> for RadicalError {
    fn from(e: SpectralError) -> Self {
        Self::Spectral(e)
    }
}

/// The radical `√I = {f : f^k ∈ I for some k}` of a zero-dimensional ideal, as a reduced Gröbner
/// basis under `order`.
///
/// `√I` is the ideal of every polynomial that vanishes on the points of `V(I)` over the algebraic
/// closure, so `k[x]/√I` has one dimension for each point. The radical of the unit ideal is the
/// unit ideal. An ideal that is already radical comes back as its own reduced basis.
///
/// Adjoins the squarefree part of each variable's elimination polynomial, which is exact over a
/// finite field in every characteristic; see the [module](self) for the argument.
///
/// ```
/// use zeebra::{fields::Zp2, grobner::{radical_zero_dimensional, RadicalOptions}};
/// use zeebra::{MonomialOrder, MultivariatePolynomial};
///
/// let parse = |text| MultivariatePolynomial::<2, Zp2>::parse(text, ["x", "y"]).unwrap();
/// // Over GF(2), x^2 + 1 = (x + 1)^2 has derivative zero, and y^2 + x = y^2 + 1 on x = 1.
/// let ideal = [parse("x^2+1"), parse("y^2+x")];
/// let order = MonomialOrder::GradedReverseLexicographic;
/// let radical = radical_zero_dimensional(&ideal, order, &RadicalOptions::default()).unwrap();
/// assert_eq!(radical, vec![parse("x+1"), parse("y+1")]);
/// ```
///
/// # Errors
/// [`RadicalError::PositiveDimensional`] if the ideal is not zero-dimensional, and otherwise the
/// stage whose limit in `options` was crossed.
pub fn radical_zero_dimensional<const N: usize, F: KnownOrder>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &RadicalOptions,
) -> Result<Vec<MultivariatePolynomial<N, F>>, RadicalError> {
    let (basis, _) = f4_with_options(generators, GREVLEX, &options.f4)?;
    let repeated = squarefree_parts_of_repeated_eliminants(&basis, options)?;
    if repeated.is_empty() && order == GREVLEX {
        return Ok(basis);
    }
    let together: Vec<_> = basis.into_iter().chain(repeated).collect();
    let (radical, _) = f4_with_options(&together, order, &options.f4)?;
    Ok(radical)
}

/// Whether a zero-dimensional ideal is radical: whether it equals its radical, which is whether
/// every point of `V(I)` over the algebraic closure is a simple one.
///
/// Decided from the elimination polynomials alone: the ideal is radical exactly when each
/// variable's is squarefree, so no basis of the radical is computed. The unit ideal is radical.
///
/// ```
/// use zeebra::{fields::Zp32003, grobner::{is_radical_zero_dimensional, RadicalOptions}};
/// use zeebra::MultivariatePolynomial;
///
/// let parse = |text| MultivariatePolynomial::<2, Zp32003>::parse(text, ["x", "y"]).unwrap();
/// let options = RadicalOptions::default();
/// // Two simple points, and then one of them doubled.
/// assert!(is_radical_zero_dimensional(&[parse("x^2-1"), parse("y-x")], &options).unwrap());
/// let doubled = [parse("x^2-1"), parse("y^2-2*x*y+x^2")];
/// assert!(!is_radical_zero_dimensional(&doubled, &options).unwrap());
/// ```
///
/// # Errors
/// As [`radical_zero_dimensional`].
pub fn is_radical_zero_dimensional<const N: usize, F: KnownOrder>(
    generators: &[MultivariatePolynomial<N, F>],
    options: &RadicalOptions,
) -> Result<bool, RadicalError> {
    let (basis, _) = f4_with_options(generators, GREVLEX, &options.f4)?;
    Ok(squarefree_parts_of_repeated_eliminants(&basis, options)?.is_empty())
}

/// For each variable whose elimination polynomial has a repeated factor, that polynomial's
/// squarefree part, in the variable. Empty exactly when the ideal `basis` generates is radical.
///
/// `basis` must be a grevlex Gröbner basis.
fn squarefree_parts_of_repeated_eliminants<const N: usize, F: KnownOrder>(
    basis: &[MultivariatePolynomial<N, F>],
    options: &RadicalOptions,
) -> Result<Vec<MultivariatePolynomial<N, F>>, RadicalError> {
    match classify_ideal(basis, GREVLEX) {
        IdealClass::Unit => return Ok(Vec::new()),
        IdealClass::PositiveDimensional => return Err(RadicalError::PositiveDimensional),
        IdealClass::ZeroDimensional => {}
    }
    let algebra = QuotientAlgebra::new(basis, GREVLEX, &options.fglm)?;
    let mut parts = Vec::new();
    for variable in 0..N {
        let (minimal, _) = algebra.variable_minimal_polynomial(variable, &options.spectral)?;
        let powers = (0u32..).zip(minimal.coefficients().iter().copied());
        let eliminant = in_variable::<1, F>(powers, 0);
        let squarefree = eliminant
            .squarefree_part()
            .expect("a minimal polynomial is not zero");
        if squarefree.degree() < eliminant.degree() {
            let powers = squarefree
                .terms()
                .iter()
                .map(|(m, c)| (m.exponents()[0], *c));
            parts.push(in_variable(powers, variable));
        }
    }
    Ok(parts)
}

/// The polynomial in `x_variable` alone with these `(power, coefficient)` terms.
pub(super) fn in_variable<const N: usize, F: KnownOrder>(
    powers: impl Iterator<Item = (u32, F)>,
    variable: usize,
) -> MultivariatePolynomial<N, F> {
    let terms: Vec<(Monomial<N>, F)> = powers
        .map(|(power, c)| (Monomial::univariate(variable, power), c))
        .collect();
    MultivariatePolynomial::new(&terms)
}

#[cfg(test)]
mod tests {
    //! One ring only, `GF(32003)[x, y]`: the tests over the other fields, and against Singular
    //! and Sage, are in `tests/radical.rs`.

    use super::*;
    use crate::{fields::Zp32003, grobner::f4};

    /// `text` as a polynomial, or as the product of its factors where it has ` * ` between them:
    /// the parser takes no parentheses.
    fn parse(text: &str) -> MultivariatePolynomial<2, Zp32003> {
        text.split(" * ")
            .map(|factor| MultivariatePolynomial::parse(factor, ["x", "y"]).unwrap())
            .fold(MultivariatePolynomial::one(), |product, factor| {
                &product * &factor
            })
    }

    fn ideal(texts: &[&str]) -> Vec<MultivariatePolynomial<2, Zp32003>> {
        texts.iter().map(|t| parse(t)).collect()
    }

    fn options() -> RadicalOptions {
        RadicalOptions::default()
    }

    fn radical(
        generators: &[MultivariatePolynomial<2, Zp32003>],
    ) -> Vec<MultivariatePolynomial<2, Zp32003>> {
        radical_zero_dimensional(generators, GREVLEX, &options()).unwrap()
    }

    #[test]
    fn test_the_result_is_the_reduced_basis_under_the_order_asked_for() {
        let lex = MonomialOrder::Lexicographic;
        for texts in [&["x^2-y", "y^2-1"][..], &["x-y * x-y * x+y", "y^3-y^2"][..]] {
            let generators = ideal(texts);
            let under_lex = radical_zero_dimensional(&generators, lex, &options()).unwrap();
            assert_eq!(under_lex, f4(&radical(&generators), lex).unwrap());
        }
    }

    #[test]
    fn test_a_positive_dimensional_ideal_is_refused() {
        let curve = ideal(&["x*y", "x^2"]);
        let zero: [MultivariatePolynomial<2, Zp32003>; 0] = [];
        for generators in [&curve[..], &zero[..], &ideal(&["0"])[..]] {
            assert_eq!(
                radical_zero_dimensional(generators, GREVLEX, &options()),
                Err(RadicalError::PositiveDimensional)
            );
            assert_eq!(
                is_radical_zero_dimensional(generators, &options()),
                Err(RadicalError::PositiveDimensional)
            );
        }
    }

    #[test]
    fn test_a_limit_stops_with_the_stage_that_crossed_it() {
        let generators = ideal(&["x^3", "y^2"]);
        let spectral = SpectralOptions {
            max_dimension: 5,
            ..SpectralOptions::default()
        };
        let narrow = RadicalOptions {
            spectral,
            ..RadicalOptions::default()
        };
        let refused = Err(RadicalError::Spectral(SpectralError::DimensionExceeded {
            dimension: 6,
            limit: 5,
        }));
        assert_eq!(
            radical_zero_dimensional(&generators, GREVLEX, &narrow),
            refused
        );
        assert_eq!(
            is_radical_zero_dimensional(&generators, &narrow),
            refused.map(|_| false)
        );

        let fglm = FglmOptions {
            max_quotient_dimension: 5,
            ..FglmOptions::default()
        };
        let narrow = RadicalOptions {
            fglm,
            ..RadicalOptions::default()
        };
        assert_eq!(
            radical_zero_dimensional(&generators, GREVLEX, &narrow),
            Err(RadicalError::Fglm(FglmError::QuotientDimensionExceeded {
                limit: 5
            }))
        );
    }
}
