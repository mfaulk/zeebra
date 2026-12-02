//! Saturation, ideal quotients and intersections, by elimination (#1356).
//!
//! Each operation adds one variable `t`, computes a basis under the two-block order that
//! eliminates it, and keeps the elements free of `t`:
//!
//! - `I : g^∞ = (I + ⟨1 − t·g⟩) ∩ k[x]`, the Rabinowitsch construction;
//! - `I ∩ J = (t·I + (1 − t)·J) ∩ k[x]`;
//! - `I : g = (1/g)·(I ∩ ⟨g⟩)`, since every element of `I ∩ ⟨g⟩` is a multiple of `g`.
//!
//! Stable Rust cannot name the width `N + 1`, so the caller names it as `M` and a compile-time
//! assertion checks it, as `AffineElimination::project` takes its second width. Saturation by a
//! variable needs no `t` when the ideal is homogeneous ([`saturate_by_variable`]).
//!
//! Every result is the reduced Gröbner basis under the order the caller asks for, and every F4
//! run is under the caller's [`F4Options`], so a budget stops it with a typed [`F4Error`].

use std::fmt::{Display, Formatter};

use crate::{
    grobner::{f4_with_options, hilbert::is_homogeneous, F4Error, F4Options},
    BlockOrder, BlockOrderKind, FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

/// Why an ideal operation returned no basis.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IdealOperationError {
    /// An F4 run stopped: a budget in the given [`F4Options`], or an invalid option.
    F4(F4Error),
    /// [`saturate_by_variable`] named a variable the ring does not have.
    VariableOutOfRange {
        /// The index given.
        variable: usize,
        /// The number of variables.
        variables: usize,
    },
    /// [`saturate_by_variable`] needs a homogeneous ideal; [`saturate`] takes any.
    NotHomogeneous,
}

impl From<F4Error> for IdealOperationError {
    fn from(error: F4Error) -> Self {
        Self::F4(error)
    }
}

impl Display for IdealOperationError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::F4(error) => write!(f, "F4 stopped: {}", error),
            Self::VariableOutOfRange {
                variable,
                variables,
            } => write!(
                f,
                "variable {} is out of range for a ring of {} variables",
                variable, variables
            ),
            Self::NotHomogeneous => write!(
                f,
                "saturation by a variable needs a homogeneous ideal; use saturate for any ideal"
            ),
        }
    }
}

impl std::error::Error for IdealOperationError {}

/// The saturation `I : g^∞ = {f : g^k f ∈ I for some k}`, as a reduced Gröbner basis under
/// `order`.
///
/// Removes the components of `V(I)` on which `g` vanishes: the standard way to discard a
/// degenerate component before solving. `M` must be `N + 1`. Saturating by zero gives the unit
/// ideal.
///
/// ```
/// use zeebra::{fields::Zp32003, grobner::{saturate, F4Options}, MonomialOrder, MultivariatePolynomial};
///
/// let parse = |text| MultivariatePolynomial::<2, Zp32003>::parse(text, ["x", "y"]).unwrap();
/// // V(x*y, x*(x-1)) is the line x = 0 and the point (1, 0); saturating by x keeps the point.
/// let ideal = [parse("x*y"), parse("x^2-x")];
/// let order = MonomialOrder::GradedReverseLexicographic;
/// let point = saturate::<2, 3, _>(&ideal, &parse("x"), order, &F4Options::default()).unwrap();
/// assert_eq!(point, vec![parse("x-1"), parse("y")]);
/// ```
///
/// # Errors
/// [`IdealOperationError::F4`] if a budget in `options` stops the elimination.
pub fn saturate<const N: usize, const M: usize, F: FiniteField>(
    ideal: &[MultivariatePolynomial<N, F>],
    g: &MultivariatePolynomial<N, F>,
    order: MonomialOrder,
    options: &F4Options,
) -> Result<Vec<MultivariatePolynomial<N, F>>, IdealOperationError> {
    const { assert!(M == N + 1, "M must be N + 1: the ring with t added") };
    if g.is_zero() {
        return Ok(vec![MultivariatePolynomial::one()]);
    }
    let mut extended: Vec<MultivariatePolynomial<M, F>> = ideal.iter().map(lift).collect();
    extended.push(MultivariatePolynomial::one() - t::<M, F>() * lift(g));
    let eliminated = eliminate_t::<N, M, F>(&extended, options)?;
    reorder(eliminated, order, options)
}

/// The saturation `I : x_variable^∞` of a **homogeneous** ideal, with no added variable.
///
/// Bayer's construction: with `x_variable` last under grevlex, dividing each element of the
/// reduced basis by the largest power of `x_variable` that divides it gives a Gröbner basis of the
/// saturation. That holds for homogeneous ideals only, so any other is refused rather than
/// answered wrongly; [`saturate`] serves it.
///
/// # Errors
/// [`IdealOperationError::VariableOutOfRange`], [`IdealOperationError::NotHomogeneous`], or
/// [`IdealOperationError::F4`] if a budget in `options` stops a basis computation.
pub fn saturate_by_variable<const N: usize, F: FiniteField>(
    ideal: &[MultivariatePolynomial<N, F>],
    variable: usize,
    order: MonomialOrder,
    options: &F4Options,
) -> Result<Vec<MultivariatePolynomial<N, F>>, IdealOperationError> {
    if variable >= N {
        return Err(IdealOperationError::VariableOutOfRange {
            variable,
            variables: N,
        });
    }
    if !is_homogeneous(ideal) {
        return Err(IdealOperationError::NotHomogeneous);
    }
    let last = N - 1;
    let swapped: Vec<_> = ideal.iter().map(|p| swap(p, variable, last)).collect();
    let (basis, _) = f4_with_options(&swapped, MonomialOrder::GradedReverseLexicographic, options)?;
    let divided: Vec<_> = basis
        .iter()
        .map(|p| {
            let power = p
                .terms()
                .keys()
                .map(|m| m.exponents()[last])
                .min()
                .unwrap_or(0);
            let terms: Vec<(Monomial<N>, F)> = p
                .terms()
                .iter()
                .map(|(m, c)| {
                    let mut exponents = m.exponents().to_vec();
                    exponents[last] -= power;
                    (Monomial::new(&exponents), *c)
                })
                .collect();
            swap(&MultivariatePolynomial::new(&terms), variable, last)
        })
        .collect();
    let (basis, _) = f4_with_options(&divided, order, options)?;
    Ok(basis)
}

/// The intersection `I ∩ J`, as a reduced Gröbner basis under `order`. `M` must be `N + 1`.
///
/// ```
/// use zeebra::{fields::Zp32003, grobner::{intersect, F4Options}, MonomialOrder, MultivariatePolynomial};
///
/// let parse = |text| MultivariatePolynomial::<2, Zp32003>::parse(text, ["x", "y"]).unwrap();
/// let order = MonomialOrder::GradedReverseLexicographic;
/// let both = intersect::<2, 3, _>(&[parse("x")], &[parse("y")], order, &F4Options::default());
/// assert_eq!(both.unwrap(), vec![parse("x*y")]);
/// ```
///
/// # Errors
/// [`IdealOperationError::F4`] if a budget in `options` stops the elimination.
pub fn intersect<const N: usize, const M: usize, F: FiniteField>(
    first: &[MultivariatePolynomial<N, F>],
    second: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
) -> Result<Vec<MultivariatePolynomial<N, F>>, IdealOperationError> {
    let eliminated = intersect_grevlex::<N, M, F>(first, second, options)?;
    reorder(eliminated, order, options)
}

/// The ideal quotient `I : g = {f : g·f ∈ I}`, as a reduced Gröbner basis under `order`. `M` must
/// be `N + 1`. The quotient by zero is the unit ideal.
///
/// ```
/// use zeebra::{fields::Zp32003, grobner::{ideal_quotient, F4Options}, MonomialOrder, MultivariatePolynomial};
///
/// let parse = |text| MultivariatePolynomial::<3, Zp32003>::parse(text, ["x", "y", "z"]).unwrap();
/// let order = MonomialOrder::GradedReverseLexicographic;
/// let ideal = [parse("x*y"), parse("x*z")];
/// let quotient = ideal_quotient::<3, 4, _>(&ideal, &parse("x"), order, &F4Options::default());
/// assert_eq!(quotient.unwrap(), vec![parse("y"), parse("z")]);
/// ```
///
/// # Errors
/// [`IdealOperationError::F4`] if a budget in `options` stops the elimination.
pub fn ideal_quotient<const N: usize, const M: usize, F: FiniteField>(
    ideal: &[MultivariatePolynomial<N, F>],
    g: &MultivariatePolynomial<N, F>,
    order: MonomialOrder,
    options: &F4Options,
) -> Result<Vec<MultivariatePolynomial<N, F>>, IdealOperationError> {
    if g.is_zero() {
        return Ok(vec![MultivariatePolynomial::one()]);
    }
    let both = intersect_grevlex::<N, M, F>(ideal, std::slice::from_ref(g), options)?;
    let quotients: Vec<_> = both
        .iter()
        .map(|h| {
            h.exact_div(g)
                .expect("every element of I ∩ <g> is a multiple of g")
        })
        .collect();
    let (basis, _) = f4_with_options(&quotients, order, options)?;
    Ok(basis)
}

/// `I ∩ J` as the reduced grevlex basis the elimination leaves.
fn intersect_grevlex<const N: usize, const M: usize, F: FiniteField>(
    first: &[MultivariatePolynomial<N, F>],
    second: &[MultivariatePolynomial<N, F>],
    options: &F4Options,
) -> Result<Vec<MultivariatePolynomial<N, F>>, IdealOperationError> {
    const { assert!(M == N + 1, "M must be N + 1: the ring with t added") };
    let t = t::<M, F>();
    let complement = MultivariatePolynomial::one() - t.clone();
    let extended: Vec<MultivariatePolynomial<M, F>> = first
        .iter()
        .map(|f| t.clone() * lift(f))
        .chain(second.iter().map(|f| complement.clone() * lift(f)))
        .collect();
    eliminate_t::<N, M, F>(&extended, options)
}

/// The reduced basis of `⟨generators⟩ ∩ k[x]`, under grevlex in `x`.
///
/// Under the two-block order with `t` alone in the first block, the elements of a reduced basis
/// that do not involve `t` are the reduced basis of the elimination ideal, under the second
/// block's order.
fn eliminate_t<const N: usize, const M: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<M, F>],
    options: &F4Options,
) -> Result<Vec<MultivariatePolynomial<N, F>>, IdealOperationError> {
    let blocks = BlockOrder::checked(
        M,
        1,
        BlockOrderKind::Lexicographic,
        BlockOrderKind::GradedReverseLexicographic,
    )
    .expect("M = N + 1 >= 2, so both blocks are nonempty");
    let (basis, _) = f4_with_options(generators, MonomialOrder::Block(blocks), options)?;
    Ok(basis
        .iter()
        .filter(|p| p.terms().keys().all(|m| m.exponents()[0] == 0))
        .map(drop_t)
        .collect())
}

/// A reduced grevlex basis, as the reduced basis under `order`.
fn reorder<const N: usize, F: FiniteField>(
    grevlex: Vec<MultivariatePolynomial<N, F>>,
    order: MonomialOrder,
    options: &F4Options,
) -> Result<Vec<MultivariatePolynomial<N, F>>, IdealOperationError> {
    if order == MonomialOrder::GradedReverseLexicographic {
        return Ok(grevlex);
    }
    let (basis, _) = f4_with_options(&grevlex, order, options)?;
    Ok(basis)
}

/// The variable `t`, first in the ring of `M` variables.
fn t<const M: usize, F: FiniteField>() -> MultivariatePolynomial<M, F> {
    MultivariatePolynomial::new(&[(Monomial::univariate(0, 1), F::one())])
}

/// `p` in the ring with `t` first: `x_i` becomes variable `i + 1`.
fn lift<const N: usize, const M: usize, F: FiniteField>(
    p: &MultivariatePolynomial<N, F>,
) -> MultivariatePolynomial<M, F> {
    let terms: Vec<(Monomial<M>, F)> = p
        .terms()
        .iter()
        .map(|(m, c)| {
            let mut exponents = [0u32; M];
            exponents[1..].copy_from_slice(m.exponents());
            (Monomial::new(&exponents), *c)
        })
        .collect();
    MultivariatePolynomial::new(&terms)
}

/// The inverse of [`lift`] on a polynomial free of `t`.
fn drop_t<const N: usize, const M: usize, F: FiniteField>(
    p: &MultivariatePolynomial<M, F>,
) -> MultivariatePolynomial<N, F> {
    let terms: Vec<(Monomial<N>, F)> = p
        .terms()
        .iter()
        .map(|(m, c)| (Monomial::new(&m.exponents()[1..]), *c))
        .collect();
    MultivariatePolynomial::new(&terms)
}

/// `p` with variables `a` and `b` exchanged.
fn swap<const N: usize, F: FiniteField>(
    p: &MultivariatePolynomial<N, F>,
    a: usize,
    b: usize,
) -> MultivariatePolynomial<N, F> {
    let terms: Vec<(Monomial<N>, F)> = p
        .terms()
        .iter()
        .map(|(m, c)| {
            let mut exponents = m.exponents().to_vec();
            exponents.swap(a, b);
            (Monomial::new(&exponents), *c)
        })
        .collect();
    MultivariatePolynomial::new(&terms)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::Zp32003,
        grobner::{f4, F4Limits},
        One,
    };

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    fn parse<const N: usize>(text: &str) -> MultivariatePolynomial<N, Zp32003> {
        let names = ["x", "y", "z", "w"];
        MultivariatePolynomial::parse(text, std::array::from_fn::<_, N, _>(|i| names[i])).unwrap()
    }

    fn ideal<const N: usize>(texts: &[&str]) -> Vec<MultivariatePolynomial<N, Zp32003>> {
        texts.iter().map(|t| parse(t)).collect()
    }

    /// The reduced grevlex basis of the ideal `texts` generate.
    fn basis<const N: usize>(texts: &[&str]) -> Vec<MultivariatePolynomial<N, Zp32003>> {
        f4(&ideal::<N>(texts), GREVLEX).unwrap()
    }

    fn options() -> F4Options {
        F4Options::default()
    }

    #[test]
    fn test_saturation_removes_the_component_where_g_vanishes() {
        // (x) ∩ (x - 1, y): the line x = 0 and the point (1, 0).
        let i = ideal::<2>(&["x*y", "x^2-x"]);
        let sat = saturate::<2, 3, _>(&i, &parse("x"), GREVLEX, &options()).unwrap();
        assert_eq!(sat, basis::<2>(&["x-1", "y"]));
        // x*y : x^∞ = (y), and saturating by anything in I gives the unit ideal.
        let sat = saturate::<2, 3, _>(&ideal(&["x*y"]), &parse("x"), GREVLEX, &options());
        assert_eq!(sat.unwrap(), basis::<2>(&["y"]));
        let unit = saturate::<2, 3, _>(&i, &parse("x*y"), GREVLEX, &options()).unwrap();
        assert_eq!(unit, basis::<2>(&["1"]));
        let by_zero = saturate::<2, 3, _>(&i, &parse("0"), GREVLEX, &options()).unwrap();
        assert_eq!(by_zero, basis::<2>(&["1"]));
        // A unit g changes nothing.
        let same = saturate::<2, 3, _>(&i, &parse("5"), GREVLEX, &options()).unwrap();
        assert_eq!(same, f4(&i, GREVLEX).unwrap());
    }

    #[test]
    fn test_saturation_by_a_variable_agrees_with_rabinowitsch() {
        for (texts, variable) in [
            (&["x^2*y", "x*z^2"][..], 0),
            (&["x*y^2-z^3", "x^2*y-y*z^2", "y^3*z"][..], 1),
            (&["x*z-y^2", "x^3-y*z^2", "z^4"][..], 2),
        ] {
            let i = ideal::<3>(texts);
            let mut g = [0u32; 3];
            g[variable] = 1;
            let g = MultivariatePolynomial::new(&[(Monomial::new(&g), Zp32003::one())]);
            let rabinowitsch = saturate::<3, 4, _>(&i, &g, GREVLEX, &options()).unwrap();
            let bayer = saturate_by_variable(&i, variable, GREVLEX, &options()).unwrap();
            assert_eq!(bayer, rabinowitsch, "{:?} by x{}", texts, variable);
        }
        let known = saturate_by_variable(&ideal::<3>(&["x^2*y", "x*z^2"]), 0, GREVLEX, &options());
        assert_eq!(known.unwrap(), basis::<3>(&["y", "z^2"]));
    }

    #[test]
    fn test_saturation_by_a_variable_refuses_what_it_cannot_answer() {
        let i = ideal::<2>(&["x*y-1"]);
        assert_eq!(
            saturate_by_variable(&i, 0, GREVLEX, &options()),
            Err(IdealOperationError::NotHomogeneous)
        );
        assert_eq!(
            saturate_by_variable(&ideal::<2>(&["x*y"]), 2, GREVLEX, &options()),
            Err(IdealOperationError::VariableOutOfRange {
                variable: 2,
                variables: 2
            })
        );
    }

    #[test]
    fn test_intersection_of_known_ideals() {
        let i = intersect::<2, 3, _>(&ideal(&["x"]), &ideal(&["y"]), GREVLEX, &options());
        assert_eq!(i.unwrap(), basis::<2>(&["x*y"]));
        // The points (0, 0) and (1, 1).
        let points = intersect::<2, 3, _>(
            &ideal(&["x", "y"]),
            &ideal(&["x-1", "y-1"]),
            GREVLEX,
            &options(),
        )
        .unwrap();
        assert_eq!(points, basis::<2>(&["x-y", "x^2-x"]));
        // With the zero ideal and with the unit ideal.
        let zero = intersect::<2, 3, _>(&[], &ideal(&["x"]), GREVLEX, &options()).unwrap();
        assert!(zero.is_empty());
        let unit = intersect::<2, 3, _>(&ideal(&["1"]), &ideal(&["x", "y^2"]), GREVLEX, &options());
        assert_eq!(unit.unwrap(), basis::<2>(&["x", "y^2"]));
    }

    #[test]
    fn test_quotients_of_known_ideals() {
        let q = |i: &[&str], g: &str| {
            ideal_quotient::<3, 4, _>(&ideal(i), &parse(g), GREVLEX, &options()).unwrap()
        };
        assert_eq!(q(&["x*y", "x*z"], "x"), basis::<3>(&["y", "z"]));
        assert_eq!(q(&["x^2", "y"], "x"), basis::<3>(&["x", "y"]));
        assert_eq!(q(&["x^2", "y"], "y"), basis::<3>(&["1"]));
        assert_eq!(q(&["x^2", "y"], "0"), basis::<3>(&["1"]));
        assert!(q(&[], "x").is_empty());
        // I : g^k reaches I : g^∞ once k passes the saturation exponent.
        let i = ["x^3*y", "x*y^2-x*z"];
        let sat = saturate::<3, 4, _>(&ideal(&i), &parse("x"), GREVLEX, &options()).unwrap();
        assert_eq!(q(&i, "x^3"), sat);
        // x*(y^2 - z) and y leave y^2 - z, so z.
        assert_eq!(sat, basis::<3>(&["y", "z"]));
    }

    #[test]
    fn test_results_are_reduced_under_the_order_asked_for() {
        let lex = MonomialOrder::Lexicographic;
        let i = ideal::<2>(&["x*y", "x^2-x"]);
        let sat = saturate::<2, 3, _>(&i, &parse("x"), lex, &options()).unwrap();
        assert_eq!(sat, f4(&ideal::<2>(&["x-1", "y"]), lex).unwrap());
        let both = intersect::<2, 3, _>(
            &ideal(&["x", "y"]),
            &ideal(&["x-1", "y-1"]),
            lex,
            &options(),
        );
        assert_eq!(
            both.unwrap(),
            f4(&ideal::<2>(&["x-y", "x^2-x"]), lex).unwrap()
        );
    }

    // The constructions are field-generic: GF(2^8), the issue's extension-field case.
    #[test]
    fn test_the_operations_over_gf256() {
        use crate::fields::Gf256;
        let parse =
            |text: &str| MultivariatePolynomial::<2, Gf256>::parse(text, ["x", "y"]).unwrap();
        let both = intersect::<2, 3, _>(&[parse("x")], &[parse("y")], GREVLEX, &options());
        assert_eq!(both.unwrap(), vec![parse("x*y")]);
        let i = [parse("x*y"), parse("x^2+x")];
        let point = saturate::<2, 3, _>(&i, &parse("x"), GREVLEX, &options()).unwrap();
        assert_eq!(point, f4(&[parse("x+1"), parse("y")], GREVLEX).unwrap());
        let quotient = ideal_quotient::<2, 3, _>(&i, &parse("x"), GREVLEX, &options());
        assert_eq!(quotient.unwrap(), point);
    }

    #[test]
    fn test_a_budget_is_a_typed_stop() {
        let tight = F4Options {
            limits: F4Limits {
                max_batches: Some(0),
                ..F4Limits::default()
            },
            ..F4Options::default()
        };
        let i = ideal::<3>(&["x^2-y*z", "y^2-x*z", "z^2-x*y-1"]);
        let stopped = saturate::<3, 4, _>(&i, &parse("x"), GREVLEX, &tight);
        assert!(
            matches!(stopped, Err(IdealOperationError::F4(_))),
            "{:?}",
            stopped
        );
        let error = stopped.unwrap_err();
        assert!(error.to_string().starts_with("F4 stopped: "), "{}", error);
    }
}
