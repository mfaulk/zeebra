//! Operations on ideals: saturation, quotients and intersections (#1356); elimination, membership,
//! inclusion, equality, sums, products and powers (#2353).
//!
//! Three operations add one variable `t`, compute a basis under the two-block order that
//! eliminates it, and keep the elements free of `t`:
//!
//! - `I : g^∞ = (I + ⟨1 − t·g⟩) ∩ k[x]`, the Rabinowitsch construction;
//! - `I ∩ J = (t·I + (1 − t)·J) ∩ k[x]`;
//! - `I : g = (1/g)·(I ∩ ⟨g⟩)`, since every element of `I ∩ ⟨g⟩` is a multiple of `g`.
//!
//! Stable Rust cannot name the width `N + 1`, so the caller names it as `M` and a compile-time
//! assertion checks it, as `AffineElimination::project` takes its second width. Saturation by a
//! variable needs no `t` when the ideal is homogeneous ([`saturate_by_variable`]).
//!
//! [`eliminate`] is the same two-block construction on variables the caller names. The questions
//! ([`ideal_contains`], [`is_subideal`], [`ideals_equal`], [`is_proper`]) reduce by, or compare,
//! reduced grevlex bases, and [`radical_contains`] asks whether `I + ⟨1 − t·f⟩` is the unit ideal.
//! [`ideal_sum`], [`ideal_product`] and [`ideal_power`] take a basis of the generators they form.
//!
//! Every ideal returned is the reduced Gröbner basis under the order the caller asks for, and
//! every F4 run is under the caller's [`F4Options`], so a budget stops it with a typed [`F4Error`].

use std::fmt::{Display, Formatter};

use crate::{
    grobner::{f4_with_options, hilbert::is_homogeneous, F4Error, F4Options},
    poly::{DivisionRoute, PreparedDivisors},
    BlockOrder, BlockOrderKind, FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// Why an ideal operation returned no basis.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IdealOperationError {
    /// An F4 run stopped: a budget in the given [`F4Options`], or an invalid option.
    F4(F4Error),
    /// [`saturate_by_variable`] or [`eliminate`] named a variable the ring does not have.
    VariableOutOfRange {
        /// The index given.
        variable: usize,
        /// The number of variables.
        variables: usize,
    },
    /// [`eliminate`] was given a variable twice.
    RepeatedVariable {
        /// The index repeated.
        variable: usize,
    },
    /// [`eliminate`]'s result arity is not the number of variables left.
    RemainingArity {
        /// The number of variables.
        variables: usize,
        /// How many were to be eliminated.
        eliminated: usize,
        /// The arity `K` the result was asked for in.
        remaining: usize,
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
            Self::RepeatedVariable { variable } => {
                write!(f, "variable {} is named twice", variable)
            }
            Self::RemainingArity {
                variables,
                eliminated,
                remaining,
            } => write!(
                f,
                "eliminating {} of {} variables leaves {}, and the result was asked for in {}",
                eliminated,
                variables,
                variables - eliminated,
                remaining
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

/// The elimination ideal `I ∩ k[remaining variables]`, as a reduced Gröbner basis under `order` in
/// the ring of the `K` variables that remain.
///
/// `variables_to_eliminate` holds indices into the `N` variables, in any order and without
/// repeats; `K` must be `N` less their number. The variables that remain keep their relative
/// order, so eliminating `y` from `k[x, y, z]` answers in `k[x, z]`. Geometrically this is the
/// closure of the projection of `V(I)` onto the remaining coordinates.
///
/// The basis is computed under the two-block order that ranks every eliminated variable above
/// every remaining one, grevlex in each block; its elements free of the eliminated variables are
/// the answer. Eliminating nothing gives the basis of `I`, and eliminating everything gives `{1}`
/// for the unit ideal and the empty basis otherwise.
///
/// ```
/// use zeebra::{fields::Zp32003, grobner::{eliminate, F4Options}, MonomialOrder, MultivariatePolynomial};
///
/// // The curve (t^2, t^3): eliminate t from <x - t^2, y - t^3>.
/// let parse = |text| MultivariatePolynomial::<3, Zp32003>::parse(text, ["t", "x", "y"]).unwrap();
/// let order = MonomialOrder::GradedReverseLexicographic;
/// let image = eliminate::<3, 2, _>(&[parse("x-t^2"), parse("y-t^3")], &[0], order, &F4Options::default());
/// let cusp = MultivariatePolynomial::<2, Zp32003>::parse("x^3-y^2", ["x", "y"]).unwrap();
/// assert_eq!(image.unwrap(), vec![cusp]);
/// ```
///
/// # Errors
/// [`IdealOperationError::VariableOutOfRange`], [`IdealOperationError::RepeatedVariable`] or
/// [`IdealOperationError::RemainingArity`] for a variable list that does not leave `K` of the `N`
/// variables, and [`IdealOperationError::F4`] if a budget in `options` stops a basis computation.
pub fn eliminate<const N: usize, const K: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    variables_to_eliminate: &[usize],
    order: MonomialOrder,
    options: &F4Options,
) -> Result<Vec<MultivariatePolynomial<K, F>>, IdealOperationError> {
    let eliminated = variables_to_eliminate.len();
    let mut is_eliminated = [false; N];
    for &variable in variables_to_eliminate {
        if variable >= N {
            return Err(IdealOperationError::VariableOutOfRange {
                variable,
                variables: N,
            });
        }
        if std::mem::replace(&mut is_eliminated[variable], true) {
            return Err(IdealOperationError::RepeatedVariable { variable });
        }
    }
    if eliminated + K != N {
        return Err(IdealOperationError::RemainingArity {
            variables: N,
            eliminated,
            remaining: K,
        });
    }
    // The eliminated variables first, then the others in their own order.
    let sources: Vec<usize> = variables_to_eliminate
        .iter()
        .copied()
        .chain((0..N).filter(|&variable| !is_eliminated[variable]))
        .collect();
    let permuted: Vec<MultivariatePolynomial<N, F>> = generators
        .iter()
        .map(|p| {
            map_exponents(p, |exponents| {
                std::array::from_fn::<u32, N, _>(|i| exponents[sources[i]])
            })
        })
        .collect();
    let kept = eliminate_prefix::<N, K, F>(
        &permuted,
        BlockOrderKind::GradedReverseLexicographic,
        options,
    )?;
    if K == 0 {
        // A ring of no variables has one order.
        return Ok(kept);
    }
    reorder(kept, order, options)
}

/// Whether `f` is in the ideal the generators span.
///
/// Computes the reduced grevlex basis and reduces `f` by it: the normal form is zero exactly on
/// members. The basis is computed on every call, so to test many polynomials against one ideal
/// pass them together to [`is_subideal`], which computes it once.
///
/// ```
/// use zeebra::{fields::Zp32003, grobner::{ideal_contains, F4Options}, MultivariatePolynomial};
///
/// let parse = |text| MultivariatePolynomial::<2, Zp32003>::parse(text, ["x", "y"]).unwrap();
/// let ideal = [parse("x*y-1"), parse("y^2-1")];
/// // x - y = y*(x*y - 1) - x*(y^2 - 1), which no generator's leading term shows.
/// assert!(ideal_contains(&ideal, &parse("x-y"), &F4Options::default()).unwrap());
/// assert!(!ideal_contains(&ideal, &parse("x"), &F4Options::default()).unwrap());
/// ```
///
/// # Errors
/// [`IdealOperationError::F4`] if a budget in `options` stops the basis computation.
pub fn ideal_contains<const N: usize, F: FiniteField>(
    ideal: &[MultivariatePolynomial<N, F>],
    f: &MultivariatePolynomial<N, F>,
    options: &F4Options,
) -> Result<bool, IdealOperationError> {
    is_subideal(std::slice::from_ref(f), ideal, options)
}

/// Whether `first ⊆ second`: every generator of `first` is in the ideal `second` spans.
///
/// One basis of `second` serves every generator of `first`, so this is also the batch form of
/// [`ideal_contains`].
///
/// # Errors
/// [`IdealOperationError::F4`] if a budget in `options` stops the basis computation.
pub fn is_subideal<const N: usize, F: FiniteField>(
    first: &[MultivariatePolynomial<N, F>],
    second: &[MultivariatePolynomial<N, F>],
    options: &F4Options,
) -> Result<bool, IdealOperationError> {
    let (basis, _) = f4_with_options(second, GREVLEX, options)?;
    let divisors = PreparedDivisors::new(&basis, GREVLEX);
    Ok(first
        .iter()
        .all(|f| divisors.normal_form(f, DivisionRoute::default()).is_zero()))
}

/// Whether the two generating sets span the same ideal.
///
/// A reduced Gröbner basis is unique for an ideal and an order, so this compares the two reduced
/// grevlex bases.
///
/// # Errors
/// [`IdealOperationError::F4`] if a budget in `options` stops a basis computation.
pub fn ideals_equal<const N: usize, F: FiniteField>(
    first: &[MultivariatePolynomial<N, F>],
    second: &[MultivariatePolynomial<N, F>],
    options: &F4Options,
) -> Result<bool, IdealOperationError> {
    let (first, _) = f4_with_options(first, GREVLEX, options)?;
    let (second, _) = f4_with_options(second, GREVLEX, options)?;
    Ok(first.len() == second.len() && first.iter().all(|p| second.contains(p)))
}

/// The sum `I + J`, the ideal the two generating sets span together, as a reduced Gröbner basis
/// under `order`. `V(I + J) = V(I) ∩ V(J)`.
///
/// # Errors
/// [`IdealOperationError::F4`] if a budget in `options` stops the basis computation.
pub fn ideal_sum<const N: usize, F: FiniteField>(
    first: &[MultivariatePolynomial<N, F>],
    second: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
) -> Result<Vec<MultivariatePolynomial<N, F>>, IdealOperationError> {
    let together: Vec<_> = first.iter().chain(second).cloned().collect();
    let (basis, _) = f4_with_options(&together, order, options)?;
    Ok(basis)
}

/// The product `I·J`, spanned by the products of a generator of each, as a reduced Gröbner basis
/// under `order`. `I·J ⊆ I ∩ J`, with the same radical.
///
/// ```
/// use zeebra::{fields::Zp32003, grobner::{ideal_product, intersect, F4Options}, MonomialOrder, MultivariatePolynomial};
///
/// let parse = |text| MultivariatePolynomial::<2, Zp32003>::parse(text, ["x", "y"]).unwrap();
/// let order = MonomialOrder::GradedReverseLexicographic;
/// let (i, j) = ([parse("x"), parse("y")], [parse("x")]);
/// let product = ideal_product(&i, &j, order, &F4Options::default()).unwrap();
/// assert_eq!(product, vec![parse("x^2"), parse("x*y")]);
/// // The intersection is larger: it is <x>.
/// let meet = intersect::<2, 3, _>(&i, &j, order, &F4Options::default()).unwrap();
/// assert_eq!(meet, vec![parse("x")]);
/// ```
///
/// # Errors
/// [`IdealOperationError::F4`] if a budget in `options` stops the basis computation.
pub fn ideal_product<const N: usize, F: FiniteField>(
    first: &[MultivariatePolynomial<N, F>],
    second: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
) -> Result<Vec<MultivariatePolynomial<N, F>>, IdealOperationError> {
    let (basis, _) = f4_with_options(&products(first, second), order, options)?;
    Ok(basis)
}

/// The power `I^exponent`, as a reduced Gröbner basis under `order`. `I^0` is the unit ideal, for
/// the zero ideal too.
///
/// Multiplies by the generators `exponent − 1` times and takes a reduced basis after each, so the
/// generating set stays the size of a basis instead of growing as `(number of generators)^exponent`.
///
/// # Errors
/// [`IdealOperationError::F4`] if a budget in `options` stops a basis computation.
pub fn ideal_power<const N: usize, F: FiniteField>(
    ideal: &[MultivariatePolynomial<N, F>],
    exponent: u32,
    order: MonomialOrder,
    options: &F4Options,
) -> Result<Vec<MultivariatePolynomial<N, F>>, IdealOperationError> {
    if exponent == 0 {
        return Ok(vec![MultivariatePolynomial::one()]);
    }
    if exponent == 1 {
        let (basis, _) = f4_with_options(ideal, order, options)?;
        return Ok(basis);
    }
    let (generators, _) = f4_with_options(ideal, GREVLEX, options)?;
    let mut power = generators.clone();
    // Every power of the zero ideal and of the unit ideal is itself.
    if !generators.is_empty() && !is_unit(&generators) {
        for _ in 1..exponent {
            power = f4_with_options(&products(&power, &generators), GREVLEX, options)?.0;
        }
    }
    reorder(power, order, options)
}

/// Whether `f` is in the radical of the ideal: whether some power of `f` is in it, which is
/// whether `f` vanishes on `V(I)` over the algebraic closure.
///
/// By the Rabinowitsch trick, `f ∈ √I` exactly when `I + ⟨1 − t·f⟩` is the unit ideal of
/// `k[t, x]`, so one basis in `M = N + 1` variables answers and the radical itself is never
/// computed.
///
/// ```
/// use zeebra::{fields::Zp32003, grobner::{ideal_contains, radical_contains, F4Options}, MultivariatePolynomial};
///
/// let parse = |text| MultivariatePolynomial::<2, Zp32003>::parse(text, ["x", "y"]).unwrap();
/// let ideal = [parse("x^2"), parse("y^3")];
/// let options = F4Options::default();
/// // (x + y)^4 is in the ideal and x + y is not.
/// assert!(radical_contains::<2, 3, _>(&ideal, &parse("x+y"), &options).unwrap());
/// assert!(!ideal_contains(&ideal, &parse("x+y"), &options).unwrap());
/// ```
///
/// # Errors
/// [`IdealOperationError::F4`] if a budget in `options` stops the basis computation.
pub fn radical_contains<const N: usize, const M: usize, F: FiniteField>(
    ideal: &[MultivariatePolynomial<N, F>],
    f: &MultivariatePolynomial<N, F>,
    options: &F4Options,
) -> Result<bool, IdealOperationError> {
    const { assert!(M == N + 1, "M must be N + 1: the ring with t added") };
    let mut extended: Vec<MultivariatePolynomial<M, F>> = ideal.iter().map(lift).collect();
    extended.push(MultivariatePolynomial::one() - t::<M, F>() * lift(f));
    let (basis, _) = f4_with_options(&extended, GREVLEX, options)?;
    Ok(is_unit(&basis))
}

/// Whether the ideal is proper: not the whole ring, which is whether the generators have a common
/// zero over the algebraic closure. The zero ideal is proper.
///
/// # Errors
/// [`IdealOperationError::F4`] if a budget in `options` stops the basis computation.
pub fn is_proper<const N: usize, F: FiniteField>(
    ideal: &[MultivariatePolynomial<N, F>],
    options: &F4Options,
) -> Result<bool, IdealOperationError> {
    let (basis, _) = f4_with_options(ideal, GREVLEX, options)?;
    Ok(!is_unit(&basis))
}

/// Whether a reduced basis is that of the whole ring.
fn is_unit<const N: usize, F: FiniteField>(basis: &[MultivariatePolynomial<N, F>]) -> bool {
    basis.iter().any(|p| p.is_constant() && !p.is_zero())
}

/// The products of one polynomial of each list, which generate the product of the ideals.
fn products<const N: usize, F: FiniteField>(
    first: &[MultivariatePolynomial<N, F>],
    second: &[MultivariatePolynomial<N, F>],
) -> Vec<MultivariatePolynomial<N, F>> {
    first
        .iter()
        .filter(|f| !f.is_zero())
        .flat_map(|f| {
            second
                .iter()
                .filter(|g| !g.is_zero())
                .map(move |g| f.clone() * g.clone())
        })
        .collect()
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

/// The reduced basis of `⟨generators⟩ ∩ k[x]`, under grevlex in `x`, with `t` the first variable.
fn eliminate_t<const N: usize, const M: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<M, F>],
    options: &F4Options,
) -> Result<Vec<MultivariatePolynomial<N, F>>, IdealOperationError> {
    eliminate_prefix::<M, N, F>(generators, BlockOrderKind::Lexicographic, options)
}

/// The reduced grevlex basis of `⟨generators⟩ ∩ k[the last K variables]`.
///
/// Under the two-block order with the first `N − K` variables in the first block, the elements of
/// a reduced basis that involve none of them are the reduced basis of the elimination ideal, under
/// the second block's order. With either block empty the order is grevlex itself.
fn eliminate_prefix<const N: usize, const K: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    prefix: BlockOrderKind,
    options: &F4Options,
) -> Result<Vec<MultivariatePolynomial<K, F>>, IdealOperationError> {
    let split = N - K;
    let order = BlockOrder::checked(N, split, prefix, BlockOrderKind::GradedReverseLexicographic)
        .map_or(GREVLEX, MonomialOrder::Block);
    let (basis, _) = f4_with_options(generators, order, options)?;
    Ok(basis
        .iter()
        .filter(|p| {
            p.terms()
                .keys()
                .all(|m| m.exponents()[..split].iter().all(|&e| e == 0))
        })
        .map(|p| {
            map_exponents(p, |exponents| {
                std::array::from_fn::<u32, K, _>(|i| exponents[split + i])
            })
        })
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

/// `p` with each monomial's exponents sent through `exponents`, into a ring of `K` variables.
fn map_exponents<const N: usize, const K: usize, F: FiniteField>(
    p: &MultivariatePolynomial<N, F>,
    exponents: impl Fn(&[u32]) -> [u32; K],
) -> MultivariatePolynomial<K, F> {
    let terms: Vec<(Monomial<K>, F)> = p
        .terms()
        .iter()
        .map(|(m, c)| (Monomial::new(&exponents(m.exponents())), *c))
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

    fn tight() -> F4Options {
        F4Options {
            limits: F4Limits {
                max_batches: Some(0),
                ..F4Limits::default()
            },
            ..F4Options::default()
        }
    }

    #[test]
    fn test_elimination_of_known_ideals() {
        // Substituting x = y^2 into x*z - 1.
        let curve = eliminate::<3, 2, _>(&ideal(&["x-y^2", "x*z-1"]), &[0], GREVLEX, &options());
        assert_eq!(curve.unwrap(), basis::<2>(&["x^2*y-1"]));
        // The twisted cubic from its parametrization (t, t^2, t^3), with t the first variable.
        let cubic = eliminate::<4, 3, _>(
            &ideal(&["y-x", "z-x^2", "w-x^3"]),
            &[0],
            GREVLEX,
            &options(),
        );
        assert_eq!(cubic.unwrap(), basis::<3>(&["y^2-x*z", "x*y-z", "x^2-y"]));
        // Two variables that are neither first nor adjacent to the front, in either order:
        // x = z + w and y = z*w on z^2 + w^2 = 1.
        let circle = ideal::<4>(&["x-z-w", "y-z*w", "z^2+w^2-1"]);
        for eliminated in [[2, 3], [3, 2]] {
            let image = eliminate::<4, 2, _>(&circle, &eliminated, GREVLEX, &options());
            assert_eq!(
                image.unwrap(),
                basis::<2>(&["x^2-2*y-1"]),
                "{:?}",
                eliminated
            );
        }
        // A variable in the middle: the remaining ones keep their relative order.
        let middle = eliminate::<3, 2, _>(&ideal(&["y-x^2", "z-y*x"]), &[1], GREVLEX, &options());
        assert_eq!(middle.unwrap(), basis::<2>(&["x^3-y"]));
    }

    #[test]
    fn test_elimination_at_the_ends_of_the_range() {
        let i = ideal::<2>(&["x*y", "x^2-x"]);
        // Nothing eliminated: the basis itself.
        let all = eliminate::<2, 2, _>(&i, &[], GREVLEX, &options()).unwrap();
        assert_eq!(all, f4(&i, GREVLEX).unwrap());
        // Everything eliminated: the ideal meets the constants in zero unless it is the unit ideal.
        let none = eliminate::<2, 0, _>(&i, &[0, 1], GREVLEX, &options()).unwrap();
        assert!(none.is_empty());
        let unit = eliminate::<2, 0, _>(&ideal(&["x*y-1", "x"]), &[1, 0], GREVLEX, &options());
        assert_eq!(unit.unwrap(), vec![MultivariatePolynomial::one()]);
        // No element free of the eliminated variable, and the zero ideal.
        let nothing = eliminate::<2, 1, _>(&ideal(&["x*y-1"]), &[0], GREVLEX, &options());
        assert!(nothing.unwrap().is_empty());
        assert!(eliminate::<2, 1, Zp32003>(&[], &[1], GREVLEX, &options())
            .unwrap()
            .is_empty());
    }

    #[test]
    fn test_elimination_returns_the_reduced_basis_under_the_order_asked_for() {
        let lex = MonomialOrder::Lexicographic;
        let i = ideal::<3>(&["x-y*z", "y^2+z^2-1", "x*y-z^3"]);
        let kept = eliminate::<3, 2, _>(&i, &[0], lex, &options()).unwrap();
        let grevlex = eliminate::<3, 2, _>(&i, &[0], GREVLEX, &options()).unwrap();
        assert!(!grevlex.is_empty());
        assert_eq!(kept, f4(&grevlex, lex).unwrap());
    }

    #[test]
    fn test_elimination_refuses_a_variable_list_it_cannot_use() {
        let i = ideal::<3>(&["x-y", "y-z"]);
        assert_eq!(
            eliminate::<3, 2, _>(&i, &[3], GREVLEX, &options()),
            Err(IdealOperationError::VariableOutOfRange {
                variable: 3,
                variables: 3
            })
        );
        assert_eq!(
            eliminate::<3, 1, _>(&i, &[1, 1], GREVLEX, &options()),
            Err(IdealOperationError::RepeatedVariable { variable: 1 })
        );
        let wrong = eliminate::<3, 1, _>(&i, &[1], GREVLEX, &options());
        assert_eq!(
            wrong,
            Err(IdealOperationError::RemainingArity {
                variables: 3,
                eliminated: 1,
                remaining: 1
            })
        );
        let message = wrong.unwrap_err().to_string();
        assert!(message.contains("leaves 2"), "{}", message);
    }

    #[test]
    fn test_membership_in_known_ideals() {
        let i = ideal::<2>(&["x^2", "y"]);
        let contains = |f: &str| ideal_contains(&i, &parse(f), &options()).unwrap();
        assert!(contains("x^2*y+y"));
        assert!(contains("x^3-7*y"));
        assert!(contains("0"));
        assert!(!contains("x"));
        assert!(!contains("x+y"));
        assert!(!contains("1"));
        // Generators that are not a basis: x is in <x*y - 1, y^2 - 1> as y*(x*y - 1) - x*(y^2 - 1).
        let j = ideal::<2>(&["x*y-1", "y^2-1"]);
        assert!(ideal_contains(&j, &parse("x-y"), &options()).unwrap());
        assert!(!ideal_contains(&j, &parse("x"), &options()).unwrap());
        // The zero ideal holds zero only, and the unit ideal everything.
        let zero = ideal::<2>(&["0"]);
        assert!(ideal_contains(&zero, &parse("0"), &options()).unwrap());
        assert!(!ideal_contains(&zero, &parse("x"), &options()).unwrap());
        assert!(!ideal_contains::<2, Zp32003>(&[], &parse("1"), &options()).unwrap());
        assert!(ideal_contains(&ideal::<2>(&["3"]), &parse("x*y+1"), &options()).unwrap());
    }

    #[test]
    fn test_inclusion_and_equality_of_known_ideals() {
        let small = ideal::<2>(&["x^2", "y"]);
        let large = ideal::<2>(&["x", "y"]);
        assert!(is_subideal(&small, &large, &options()).unwrap());
        assert!(!is_subideal(&large, &small, &options()).unwrap());
        assert!(!ideals_equal(&small, &large, &options()).unwrap());
        // Two generating sets of one ideal, with a zero and a repeat among them.
        let other = ideal::<2>(&["x+y", "0", "x-y", "x+y"]);
        assert!(ideals_equal(&large, &other, &options()).unwrap());
        assert!(is_subideal(&other, &large, &options()).unwrap());
        // The zero ideal is inside everything, and everything is inside the unit ideal.
        assert!(is_subideal(&[], &small, &options()).unwrap());
        assert!(!is_subideal(&small, &[], &options()).unwrap());
        assert!(is_subideal(&small, &ideal(&["1"]), &options()).unwrap());
        assert!(ideals_equal::<2, Zp32003>(&[], &ideal(&["0"]), &options()).unwrap());
        assert!(ideals_equal(&ideal::<2>(&["1"]), &ideal(&["x", "x-2"]), &options()).unwrap());
    }

    #[test]
    fn test_sums_products_and_powers_of_known_ideals() {
        let (x, y) = (ideal::<2>(&["x"]), ideal::<2>(&["y"]));
        let m = ideal::<2>(&["x", "y"]);
        let sum = ideal_sum(&x, &y, GREVLEX, &options()).unwrap();
        assert_eq!(sum, basis::<2>(&["x", "y"]));
        let product = ideal_product(&x, &y, GREVLEX, &options()).unwrap();
        assert_eq!(product, basis::<2>(&["x*y"]));
        let square = ideal_product(&m, &m, GREVLEX, &options()).unwrap();
        assert_eq!(square, basis::<2>(&["x^2", "x*y", "y^2"]));
        // <x - 1> and <x + 1> are comaximal, so their sum is everything.
        let unit = ideal_sum(&ideal::<2>(&["x-1"]), &ideal(&["x+1"]), GREVLEX, &options());
        assert_eq!(unit.unwrap(), basis::<2>(&["1"]));
        // The zero ideal and the unit ideal.
        assert_eq!(ideal_sum(&[], &m, GREVLEX, &options()).unwrap(), m);
        assert!(ideal_product(&[], &m, GREVLEX, &options())
            .unwrap()
            .is_empty());
        assert!(ideal_product(&ideal(&["0"]), &m, GREVLEX, &options())
            .unwrap()
            .is_empty());
        let same = ideal_product(&ideal(&["1"]), &m, GREVLEX, &options()).unwrap();
        assert_eq!(same, basis::<2>(&["x", "y"]));

        let i = ideal::<2>(&["x^2-y", "x*y"]);
        let power = |k| ideal_power(&i, k, GREVLEX, &options()).unwrap();
        assert_eq!(power(0), basis::<2>(&["1"]));
        assert_eq!(power(1), f4(&i, GREVLEX).unwrap());
        assert_eq!(
            power(2),
            ideal_product(&i, &i, GREVLEX, &options()).unwrap()
        );
        let cube = ideal_product(&power(2), &i, GREVLEX, &options()).unwrap();
        assert_eq!(power(3), cube);
        assert_eq!(
            ideal_power(&m, 3, GREVLEX, &options()).unwrap(),
            basis::<2>(&["x^3", "x^2*y", "x*y^2", "y^3"])
        );
        // The zero ideal: its zeroth power is the empty product, every other is zero.
        let zeroth = ideal_power::<2, Zp32003>(&[], 0, GREVLEX, &options()).unwrap();
        assert_eq!(zeroth, basis::<2>(&["1"]));
        assert!(ideal_power::<2, Zp32003>(&[], 2, GREVLEX, &options())
            .unwrap()
            .is_empty());
        // Under another order.
        let lex = MonomialOrder::Lexicographic;
        assert_eq!(
            ideal_power(&i, 2, lex, &options()).unwrap(),
            f4(&power(2), lex).unwrap()
        );
    }

    #[test]
    fn test_radical_membership_needs_no_radical() {
        let i = ideal::<2>(&["x^2", "y^3"]);
        let inside = |f: &str| radical_contains::<2, 3, _>(&i, &parse(f), &options()).unwrap();
        // x + y is nilpotent modulo I and is not in I.
        assert!(inside("x+y"));
        assert!(!ideal_contains(&i, &parse("x+y"), &options()).unwrap());
        assert!(inside("x^2"));
        assert!(inside("0"));
        assert!(!inside("x+1"));
        assert!(!inside("1"));
        // The line x = 0 doubled and a point off it: x*(x - 1) vanishes on both.
        let j = ideal::<2>(&["x^2*y", "x^3-x^2"]);
        assert!(radical_contains::<2, 3, _>(&j, &parse("x*y"), &options()).unwrap());
        assert!(radical_contains::<2, 3, _>(&j, &parse("x^2-x"), &options()).unwrap());
        assert!(!radical_contains::<2, 3, _>(&j, &parse("y"), &options()).unwrap());
        // Everything is in the radical of the unit ideal; only zero in that of the zero ideal.
        let unit = ideal::<2>(&["1"]);
        assert!(radical_contains::<2, 3, _>(&unit, &parse("x"), &options()).unwrap());
        assert!(!radical_contains::<2, 3, Zp32003>(&[], &parse("x"), &options()).unwrap());
        assert!(radical_contains::<2, 3, Zp32003>(&[], &parse("0"), &options()).unwrap());
    }

    #[test]
    fn test_properness_of_known_ideals() {
        let proper = |texts: &[&str]| is_proper(&ideal::<2>(texts), &options()).unwrap();
        assert!(proper(&["x", "y"]));
        assert!(proper(&["x*y-1"]));
        assert!(proper(&["0"]));
        assert!(proper(&[]));
        assert!(!proper(&["5"]));
        assert!(!proper(&["x*y-1", "x"]));
        assert!(!proper(&["x^2+1", "x^2+2", "y"]));
    }

    #[test]
    fn test_every_new_operation_stops_on_a_budget() {
        let i = ideal::<3>(&["x^2-y*z", "y^2-x*z", "z^2-x*y-1"]);
        let j = ideal::<3>(&["x*y-z^2+1", "x^3-y"]);
        let f = parse::<3>("x+y");
        let tight = tight();
        let stopped = |result: Result<(), IdealOperationError>, name: &str| {
            assert!(
                matches!(result, Err(IdealOperationError::F4(_))),
                "{}: {:?}",
                name,
                result
            );
        };
        stopped(
            eliminate::<3, 2, _>(&i, &[0], GREVLEX, &tight).map(drop),
            "eliminate",
        );
        stopped(ideal_contains(&i, &f, &tight).map(drop), "ideal_contains");
        stopped(is_subideal(&j, &i, &tight).map(drop), "is_subideal");
        stopped(ideals_equal(&i, &j, &tight).map(drop), "ideals_equal");
        stopped(ideal_sum(&i, &j, GREVLEX, &tight).map(drop), "ideal_sum");
        stopped(
            ideal_product(&i, &j, GREVLEX, &tight).map(drop),
            "ideal_product",
        );
        stopped(ideal_power(&i, 2, GREVLEX, &tight).map(drop), "ideal_power");
        stopped(
            radical_contains::<3, 4, _>(&i, &f, &tight).map(drop),
            "radical_contains",
        );
        stopped(is_proper(&i, &tight).map(drop), "is_proper");
    }

    /// The identities, over one field: `I·J ⊆ I ∩ J`, `(I : J)·J ⊆ I ⊆ I : J`,
    /// `I·J ⊆ I ⊆ I + J`, `I² ⊆ I·J` when `I ⊆ J`, and `√I ⊇ I`.
    fn identities<F: FiniteField>(first: &[Terms], second: &[Terms]) -> Result<(), String> {
        let build = |terms: &Terms| {
            let terms: Vec<(Monomial<3>, F)> = terms
                .iter()
                .map(|(exponents, c)| {
                    let c = (0..*c).fold(F::zero(), |sum, _| sum + F::one());
                    (Monomial::new(exponents), c)
                })
                .collect();
            MultivariatePolynomial::<3, F>::new(&terms)
        };
        let i: Vec<_> = first.iter().map(build).collect();
        let j: Vec<_> = second.iter().map(build).collect();
        let options = F4Options::default();
        let check = |holds: Result<bool, IdealOperationError>, name: &str| match holds {
            Ok(true) => Ok(()),
            other => Err(format!(
                "{}: {:?} for I = {:?}, J = {:?}",
                name, other, i, j
            )),
        };

        let product = ideal_product(&i, &j, GREVLEX, &options).unwrap();
        let meet = intersect::<3, 4, F>(&i, &j, GREVLEX, &options).unwrap();
        let sum = ideal_sum(&i, &j, GREVLEX, &options).unwrap();
        check(is_subideal(&product, &meet, &options), "I*J in I meet J")?;
        check(is_subideal(&meet, &i, &options), "I meet J in I")?;
        check(is_subideal(&i, &sum, &options), "I in I + J")?;
        check(is_subideal(&j, &sum, &options), "J in I + J")?;
        // The product of radicals and the radical of the meet agree, so each generator of the
        // meet is in the radical of the product.
        for f in &meet {
            check(
                radical_contains::<3, 4, F>(&product, f, &options),
                "I meet J in rad(I*J)",
            )?;
        }

        // I : J is the meet of the quotients by J's generators.
        let mut quotient = vec![MultivariatePolynomial::<3, F>::one()];
        for g in &j {
            let by_g = ideal_quotient::<3, 4, F>(&i, g, GREVLEX, &options).unwrap();
            quotient = intersect::<3, 4, F>(&quotient, &by_g, GREVLEX, &options).unwrap();
        }
        let back = ideal_product(&quotient, &j, GREVLEX, &options).unwrap();
        check(is_subideal(&back, &i, &options), "(I : J)*J in I")?;
        check(is_subideal(&i, &quotient, &options), "I in I : J")?;

        let square = ideal_power(&i, 2, GREVLEX, &options).unwrap();
        let direct = ideal_product(&i, &i, GREVLEX, &options).unwrap();
        check(ideals_equal(&square, &direct, &options), "I^2 = I*I")?;
        check(
            ideals_equal(
                &ideal_product(&i, &sum, GREVLEX, &options).unwrap(),
                &ideal_sum(&square, &product, GREVLEX, &options).unwrap(),
                &options,
            ),
            "I*(I + J) = I^2 + I*J",
        )?;
        let together: Vec<_> = i.iter().chain(&j).cloned().collect();
        let unit = sum.len() == 1 && sum[0].is_constant();
        check(
            is_proper(&together, &options).map(|proper| proper != unit),
            "I + J is proper unless its basis is {1}",
        )
    }

    type Terms = Vec<([u32; 3], u64)>;

    fn generators() -> impl proptest::strategy::Strategy<Value = Vec<Terms>> {
        let polynomial =
            proptest::collection::vec((proptest::array::uniform3(0u32..2), 1u64..6), 1..4);
        proptest::collection::vec(polynomial, 1..3)
    }

    proptest::proptest! {
        #![proptest_config(proptest::test_runner::Config::with_cases(12))]

        /// #2353: the identities over a small prime, GF(2), a 64-bit prime, a 4-limb prime and two
        /// extension fields.
        #[test]
        fn test_the_ideal_identities_hold_over_every_kind_of_field(
            first in generators(),
            second in generators(),
        ) {
            use crate::fields::{Bn254Fr, Gf13Pow4, Gf256, Zp18446744069414584321, Zp2};
            let results = [
                identities::<Zp32003>(&first, &second),
                identities::<Zp2>(&first, &second),
                identities::<Zp18446744069414584321>(&first, &second),
                identities::<Bn254Fr>(&first, &second),
                identities::<Gf256>(&first, &second),
                identities::<Gf13Pow4>(&first, &second),
            ];
            for result in results {
                proptest::prop_assert_eq!(result, Ok(()));
            }
        }
    }
}
