//! Arithmetic modulo a univariate polynomial, by name: the inverse, the Chinese remainder,
//! rational function reconstruction, and the discriminant and squarefree test beside them (#2351).
//!
//! Each is a few lines over a kernel that already exists, and is here because it is the name a
//! reader looks for:
//!
//! | Entry point | Kernel |
//! |---|---|
//! | [`inverse_mod`] | [`xgcd`]: the cofactor of `a` |
//! | [`crt`] | [`xgcd`] at each node of a balanced product tree of the moduli |
//! | [`rational_reconstruct`] | [`partial_bezout`]: the Euclidean sequence of `(m, g)`, halted |
//! | [`discriminant`] | [`resultant_at_formal_degrees`] of `f` and its formal derivative |
//! | [`is_squarefree`] | [`gcd`] of `f` and its formal derivative |
//!
//! So each inherits its kernel's dispatch (classical Euclid below a crossover, half-GCD above) and
//! its cost, which is polynomial in the degrees: nothing here takes a budget. What can fail is the
//! input, and that is a [`PolynomialModularError`], never a panic.

use std::fmt::{Display, Formatter};

use super::{
    gcd::{gcd, partial_bezout, xgcd},
    resultant::resultant_at_formal_degrees,
    subproduct_tree::derivative,
};
use crate::{FiniteField, Polynomial, UnivariatePolynomial};

/// Why a modular operation on univariate polynomials has no answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolynomialModularError {
    /// A modulus is the zero polynomial.
    ZeroModulus,
    /// [`inverse_mod`]: the polynomial shares a factor with the modulus, so it has no inverse.
    NotInvertible,
    /// [`crt`]: no polynomial satisfies every congruence. Two of the moduli share a factor, and
    /// their residues differ modulo it.
    NoSolution,
    /// [`rational_reconstruct`]: the numerator degree is not below the degree of the modulus, so
    /// no degree is left for a denominator.
    NumeratorDegreeTooLarge,
    /// [`rational_reconstruct`]: no fraction in lowest terms within the degree bounds, with a
    /// denominator prime to the modulus, is congruent to the polynomial.
    NoReconstruction,
}

impl Display for PolynomialModularError {
    fn fmt(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(match self {
            Self::ZeroModulus => "the modulus is the zero polynomial",
            Self::NotInvertible => "the polynomial shares a factor with the modulus",
            Self::NoSolution => "the congruences have no common solution",
            Self::NumeratorDegreeTooLarge => {
                "the numerator degree is not below the degree of the modulus"
            }
            Self::NoReconstruction => {
                "no reduced fraction within the degree bounds has this residue"
            }
        })
    }
}

impl std::error::Error for PolynomialModularError {}

fn leading<F: FiniteField>(p: &UnivariatePolynomial<F>) -> F {
    p.coefficients()[p.degree() as usize]
}

/// The inverse of `a` modulo `m`: the `b` of degree below `deg m` with `a * b = 1` modulo `m`.
///
/// It is the cofactor of `a` in [`xgcd`]`(a mod m, m)`, reduced. `a` need not be reduced.
///
/// # Errors
/// [`PolynomialModularError::NotInvertible`] if `gcd(a, m)` is not 1, which includes `a = 0`
/// modulo `m`, and [`PolynomialModularError::ZeroModulus`] if `m` is zero.
///
/// Modulo a nonzero constant the quotient ring is the zero ring, where `0` is the inverse of
/// everything: the answer there is `Ok(0)`, as it is in Sage.
///
/// ```
/// use zeebra::{fields::Zp13, inverse_mod, Polynomial, PolynomialModularError, UnivariatePolynomial};
///
/// type P = UnivariatePolynomial<Zp13>;
/// let (a, m) = (P::try_from("x + 1").unwrap(), P::try_from("x^2 + 1").unwrap());
/// let inverse = inverse_mod(&a, &m).unwrap();
/// assert_eq!(inverse, P::try_from("6*x + 7").unwrap());
/// assert!((&(&a * &inverse) % &m).is_one());
///
/// // x + 1 divides x^2 - 1.
/// let m = P::try_from("x^2 + 12").unwrap();
/// assert_eq!(inverse_mod(&a, &m), Err(PolynomialModularError::NotInvertible));
/// ```
pub fn inverse_mod<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    m: &UnivariatePolynomial<F>,
) -> Result<UnivariatePolynomial<F>, PolynomialModularError> {
    if m.is_zero() {
        return Err(PolynomialModularError::ZeroModulus);
    }
    let (g, u, _) = xgcd(&(a % m), m);
    if !g.is_one() {
        return Err(PolynomialModularError::NotInvertible);
    }
    Ok(&u % m)
}

/// The Chinese remainder: the polynomial congruent to each `residue` modulo its `modulus`, for
/// `(residue, modulus)` pairs.
///
/// The solution is unique modulo the least common multiple of the moduli, and the one returned is
/// reduced modulo it, so over coprime moduli its degree is below the sum of their degrees. The
/// moduli **need not be coprime**: where two share a factor the system is solvable exactly when
/// their residues agree modulo it, and then it is solved, as Sage's `crt` does. A residue need not
/// be reduced. No congruences at all have the solution `0`, the one residue modulo 1.
///
/// The moduli are multiplied up a balanced binary tree, and two halves `(r1, M1)` and `(r2, M2)`
/// are joined with one [`xgcd`]: with `g = u*M1 + v*M2`, the join is
/// `r1 + M1 * (u * (r2 - r1)/g mod M2/g)` modulo `M1 * M2/g`. That is `O(log k)` levels of
/// products and extended gcds for `k` congruences, against the `k` sequential joins of the
/// textbook fold. The tree is this function's own: the one under [`multipoint_evaluate`] and
/// [`lagrange_interpolate`] has the linear leaves `x - a` only, and over such moduli this
/// function computes what `lagrange_interpolate` does, more slowly.
///
/// [`multipoint_evaluate`]: crate::multipoint_evaluate
/// [`lagrange_interpolate`]: crate::lagrange_interpolate
///
/// # Errors
/// [`PolynomialModularError::NoSolution`] if the congruences are inconsistent, and
/// [`PolynomialModularError::ZeroModulus`] if a modulus is zero.
///
/// ```
/// use zeebra::{crt, fields::Zp13, PolynomialModularError, UnivariatePolynomial};
///
/// type P = UnivariatePolynomial<Zp13>;
/// let poly = |text: &str| P::try_from(text).unwrap();
/// let system = [(poly("x"), poly("x^2 + x + 1")), (poly("1"), poly("x^3"))];
/// let solution = crt(&system).unwrap();
/// assert_eq!(solution, poly("x^4 + 12*x^3 + 1"));
/// for (residue, modulus) in &system {
///     assert_eq!(&(&solution % modulus), residue);
/// }
///
/// // x^2 and x^3 share x^2, and 1 is not x modulo x^2.
/// let system = [(poly("x"), poly("x^2")), (poly("1"), poly("x^3"))];
/// assert_eq!(crt(&system), Err(PolynomialModularError::NoSolution));
/// ```
pub fn crt<F: FiniteField>(
    congruences: &[(UnivariatePolynomial<F>, UnivariatePolynomial<F>)],
) -> Result<UnivariatePolynomial<F>, PolynomialModularError> {
    if congruences.is_empty() {
        return Ok(UnivariatePolynomial::zero());
    }
    if congruences.iter().any(|(_, modulus)| modulus.is_zero()) {
        return Err(PolynomialModularError::ZeroModulus);
    }
    crt_subtree(congruences).map(|(solution, _)| solution)
}

/// The solution of a nonempty run of congruences with nonzero moduli, reduced, and a least
/// common multiple of the moduli.
fn crt_subtree<F: FiniteField>(
    congruences: &[(UnivariatePolynomial<F>, UnivariatePolynomial<F>)],
) -> Result<(UnivariatePolynomial<F>, UnivariatePolynomial<F>), PolynomialModularError> {
    if let [(residue, modulus)] = congruences {
        return Ok((residue % modulus, modulus.clone()));
    }
    let (left, right) = congruences.split_at(congruences.len() / 2);
    let (left_solution, left_modulus) = crt_subtree(left)?;
    let (right_solution, right_modulus) = crt_subtree(right)?;

    let (g, u, _) = xgcd(&left_modulus, &right_modulus);
    let (difference, remainder) = (&right_solution - &left_solution).div_with_remainder(&g);
    if !remainder.is_zero() {
        return Err(PolynomialModularError::NoSolution);
    }
    let right_cofactor = &right_modulus / &g;
    let lift = &(&u * &difference) % &right_cofactor;
    Ok((
        &left_solution + &(&left_modulus * &lift),
        &left_modulus * &right_cofactor,
    ))
}

/// The fraction `n/d` in lowest terms that `g` is modulo `m`: `(n, d)` with `n = d * g` modulo
/// `m`, `deg n <= numerator_degree`, `deg d <= deg m - 1 - numerator_degree`, `d` monic,
/// `gcd(n, d) = 1` and `gcd(d, m) = 1`, so that `g = n * d^-1` in the quotient ring.
///
/// With `m = x^k` this is the Padé approximant of the power series `g + O(x^k)` of type
/// `(numerator_degree, k - 1 - numerator_degree)`. With `m = prod (x - a_i)` and `g` the
/// interpolant of values at the `a_i` it is Cauchy interpolation.
///
/// The two degree bounds sum to `deg m - 1`, which is what makes the answer **unique** when
/// there is one: the pair is the first row of the extended Euclidean sequence of `(m, g)` whose
/// remainder has degree at most `numerator_degree`, taken from [`partial_bezout`] and scaled to a
/// monic denominator (von zur Gathen and Gerhard, *Modern Computer Algebra*, Theorem 5.16).
/// `g` need not be reduced.
///
/// # Errors
/// - [`PolynomialModularError::NoReconstruction`] if no such fraction exists, which is when that
///   row's remainder and cofactor share a factor. The row itself still satisfies
///   `r = t * g` modulo `m` within the degree bounds, and `partial_bezout(m, g,
///   numerator_degree + 1)` returns it as `(t, r)` for a caller who wants the weaker form. Sage's
///   `g.rational_reconstruction(m, n_deg, d_deg)` returns that row without the test.
/// - [`PolynomialModularError::NumeratorDegreeTooLarge`] if `numerator_degree >= deg m`.
/// - [`PolynomialModularError::ZeroModulus`] if `m` is zero.
///
/// ```
/// use zeebra::{fields::Zp13, rational_reconstruct, PolynomialModularError, UnivariatePolynomial};
///
/// type P = UnivariatePolynomial<Zp13>;
/// let poly = |text: &str| P::try_from(text).unwrap();
/// // 1/(1 - x - x^2) = 1 + x + 2x^2 + 3x^3 + 5x^4 + ..., the Fibonacci numbers.
/// let (g, m) = (poly("5*x^4 + 3*x^3 + 2*x^2 + x + 1"), poly("x^5"));
/// let (n, d) = rational_reconstruct(&g, &m, 2).unwrap();
/// assert_eq!((n, d), (poly("12"), poly("x^2 + x + 12")));
///
/// // x^3 + x^2 is x^2/(1 - x) modulo x^4, and no fraction with a numerator of degree 1.
/// let (g, m) = (poly("x^3 + x^2"), poly("x^4"));
/// assert_eq!(rational_reconstruct(&g, &m, 2), Ok((poly("12*x^2"), poly("x + 12"))));
/// assert_eq!(rational_reconstruct(&g, &m, 1), Err(PolynomialModularError::NoReconstruction));
/// ```
pub fn rational_reconstruct<F: FiniteField>(
    g: &UnivariatePolynomial<F>,
    m: &UnivariatePolynomial<F>,
    numerator_degree: u32,
) -> Result<(UnivariatePolynomial<F>, UnivariatePolynomial<F>), PolynomialModularError> {
    if m.is_zero() {
        return Err(PolynomialModularError::ZeroModulus);
    }
    if numerator_degree >= m.degree() {
        return Err(PolynomialModularError::NumeratorDegreeTooLarge);
    }
    let (cofactor, remainder) = partial_bezout(m, &(g % m), numerator_degree + 1);
    let scale = leading(&cofactor).inverse();
    let (numerator, denominator) = (remainder.scale(&scale), cofactor.scale(&scale));
    if !gcd(&numerator, &denominator).is_one() {
        return Err(PolynomialModularError::NoReconstruction);
    }
    Ok((numerator, denominator))
}

/// The discriminant of `f`: for `f = a * prod (x - r_i)` of degree `n`, the product
/// `a^(2n - 2) * prod_{i < j} (r_i - r_j)^2` over its roots in a splitting field.
///
/// It is zero exactly when `f` of degree at least 1 has a repeated root, which is when `f` is
/// not squarefree. The convention is Sage's `f.discriminant()` and PARI's `poldisc`, including
/// at the edges: a linear polynomial has discriminant 1, and a constant, zero included, has 0.
///
/// Computed as `(-1)^(n(n-1)/2) * Res(f, f') / a`, with the resultant taken as the Sylvester
/// determinant at the **formal** degrees `n` and `n - 1` by [`resultant_at_formal_degrees`].
/// That matters when the characteristic divides `n`: the formal derivative then has degree
/// below `n - 1`, and the resultant at its true degree is off by a power of `a`. When `f'`
/// vanishes altogether, `f` is a `p`-th power and the discriminant is 0.
///
/// ```
/// use zeebra::{discriminant, fields::Zp13, FiniteField, UnivariatePolynomial};
///
/// type P = UnivariatePolynomial<Zp13>;
/// // b^2 - 4ac = 9 - 40.
/// let f = P::try_from("5*x^2 + 3*x + 2").unwrap();
/// assert_eq!(discriminant(&f), Zp13::new(9 + 13 * 4 - 40));
/// // (x - 1)^2 (x + 3) has a repeated root.
/// let f = P::try_from("x^3 + x^2 + 8*x + 3").unwrap();
/// assert_eq!(discriminant(&f), Zp13::new(0));
/// ```
pub fn discriminant<F: FiniteField>(f: &UnivariatePolynomial<F>) -> F {
    let n = f.degree();
    if n == 0 {
        return F::zero();
    }
    let determinant = resultant_at_formal_degrees(f, &derivative(f), n, n - 1);
    let unsigned = determinant * leading(f).inverse();
    if n % 4 >= 2 {
        -unsigned
    } else {
        unsigned
    }
}

/// True if no square of a nonconstant polynomial divides `f`.
///
/// `gcd(f, f') = 1` by [`gcd`], with the formal derivative. Over a finite field that test is
/// exact in every characteristic: an inseparable `f`, one in `x^p` whose derivative vanishes,
/// is the `p`-th power of a polynomial because the field is perfect, and the test says so, since
/// `gcd(f, 0) = f`. A nonzero constant is squarefree. The zero polynomial is not, every square
/// divides it; Sage's `is_squarefree` answers `True` there.
///
/// For the factors themselves see [`factorize`](crate::factorize).
///
/// ```
/// use zeebra::{fields::Zp13, is_squarefree, UnivariatePolynomial};
///
/// type P = UnivariatePolynomial<Zp13>;
/// assert!(is_squarefree(&P::try_from("x^2 + 12").unwrap()));
/// assert!(!is_squarefree(&P::try_from("x^3 + x^2").unwrap()));
/// // x^13 + 1 = (x + 1)^13, and its derivative is zero.
/// assert!(!is_squarefree(&P::try_from("x^13 + 1").unwrap()));
/// ```
pub fn is_squarefree<F: FiniteField>(f: &UnivariatePolynomial<F>) -> bool {
    !f.is_zero() && gcd(f, &derivative(f)).is_one()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::{Zp13, Zp2};

    type P13 = UnivariatePolynomial<Zp13>;

    fn poly(text: &str) -> P13 {
        P13::try_from(text).unwrap()
    }

    /// Every unit of `GF(13)[x]/(x^2 + 1)`, a ring with zero divisors, has its inverse, and
    /// every other element is reported as not invertible.
    #[test]
    fn test_inverse_mod_over_every_residue() {
        let m = poly("x^2 + 1");
        let mut units = 0;
        for c0 in 0..13 {
            for c1 in 0..13 {
                let a = P13::new(&[Zp13::new(c0), Zp13::new(c1)]);
                match inverse_mod(&a, &m) {
                    Ok(inverse) => {
                        assert!((&(&a * &inverse) % &m).is_one(), "{a}");
                        units += 1;
                    }
                    Err(error) => {
                        assert_eq!(error, PolynomialModularError::NotInvertible);
                        assert!(!gcd(&a, &m).is_one(), "{a}");
                    }
                }
            }
        }
        // x^2 + 1 = (x - 5)(x + 5) modulo 13: the units are 12 * 12 of the 169 residues.
        assert_eq!(units, 144);
    }

    #[test]
    fn test_crt_solves_coprime_and_shared_moduli() {
        let h = poly("x^9 + 3*x^5 + 7*x + 2");
        let moduli = ["x^2 + 1", "x^3 + 2", "x + 4", "x^2 + x + 5", "x"].map(poly);
        let system: Vec<_> = moduli.iter().map(|m| (&h % m, m.clone())).collect();
        assert_eq!(crt(&system), Ok(h.clone()));

        // x^2 (x + 1) and x (x + 1)^2: the least common multiple has degree 4.
        let system = [poly("x^3 + x^2"), poly("x^3 + 2*x^2 + x")].map(|m| (&h % &m, m));
        let solution = crt(&system).unwrap();
        assert_eq!(solution, &h % &poly("x^4 + 2*x^3 + x^2"));
        let unsolvable = [(poly("1"), poly("x^2")), (poly("x"), poly("x^3"))];
        assert_eq!(crt(&unsolvable), Err(PolynomialModularError::NoSolution));
    }

    /// The degrees the characteristic divides, against the product over the roots.
    #[test]
    fn test_discriminant_where_the_characteristic_divides_the_degree() {
        // x^13 - x + 1 has derivative -1: Res_{13,12}(f, -1) = (-1)^13, and 13 * 12 / 2 is even.
        assert_eq!(discriminant(&poly("x^13 + 12*x + 1")), Zp13::new(12));
        // Scaling f by c scales the discriminant by c^(2n - 2).
        let scaled = poly("2*x^13 + 11*x + 2");
        assert_eq!(discriminant(&scaled), Zp13::new(12) * Zp13::new(2).pow(24));
        assert_eq!(discriminant(&poly("x^13 + 1")), Zp13::new(0));

        // Over GF(2): x^2 + x + 1 is irreducible, x^2 + 1 = (x + 1)^2.
        let over_gf2 = |text: &str| UnivariatePolynomial::<Zp2>::try_from(text).unwrap();
        assert_eq!(discriminant(&over_gf2("x^2 + x + 1")), Zp2::new(1));
        assert_eq!(discriminant(&over_gf2("x^2 + 1")), Zp2::new(0));
        assert!(is_squarefree(&over_gf2("x^2 + x + 1")));
        assert!(!is_squarefree(&over_gf2("x^2 + 1")));
        assert!(!is_squarefree(&over_gf2("x^4 + x^2 + 1")));
    }

    #[test]
    fn test_rational_reconstruct_recovers_a_fraction() {
        let (n, d) = (poly("3*x^2 + 1"), poly("x^3 + 5*x + 2"));
        let m = poly("x^6 + x + 7");
        let g = &(&n * &inverse_mod(&d, &m).unwrap()) % &m;
        assert_eq!(rational_reconstruct(&g, &m, 2), Ok((n, d)));
        assert_eq!(
            rational_reconstruct(&g, &m, 6),
            Err(PolynomialModularError::NumeratorDegreeTooLarge)
        );
        assert_eq!(
            rational_reconstruct(&g, &P13::zero(), 2),
            Err(PolynomialModularError::ZeroModulus)
        );
    }
}
