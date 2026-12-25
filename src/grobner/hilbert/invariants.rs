//! What a geometer reads off a Hilbert series: its reduced form, the dimension, the degree, the
//! Hilbert polynomial and the index of regularity (#2356).
//!
//! A [`HilbertSeries`] is stored as `numerator(t) / (1 − t)^n` with `n` the number of variables.
//! The numerator usually vanishes at `t = 1`, and cancelling gives the reduced form
//!
//! ```text
//! H(t) = N(t) / (1 − t)^d,    N(1) ≠ 0
//! ```
//!
//! from which everything here is read. `d` is the Krull dimension of `R/I`, `N(1)` is the degree,
//! and for `d ≥ 1` the Hilbert function agrees with a polynomial of degree `d − 1` from the index
//! of regularity `max(0, deg N − d + 1)` on.
//!
//! # Two readings of the dimension
//!
//! [`HilbertSeries::dimension`] is the **affine** reading: the Krull dimension of the ring `R/I`,
//! the number Singular's `dim` and [`krull_dimension`](crate::grobner::krull_dimension) give. The
//! projective variety a homogeneous ideal cuts out has dimension one less, and that is also the
//! degree of the Hilbert polynomial. A series from [`affine_hilbert_series`] is the series of the
//! homogenized ideal in one more variable, so its `dimension()` is one **more** than the Krull
//! dimension of the inhomogeneous ideal it came from.

use std::fmt;

use super::{HilbertError, HilbertSeries};
use crate::{poly::MonomialOrder, FiniteField, MultivariatePolynomial};

/// A Hilbert series with the common powers of `1 − t` cancelled: `N(t) / (1 − t)^d`.
///
/// `N(1) ≠ 0` unless the series is zero, in which case the numerator is `[0]` and the pole order
/// is `0`. Built by [`HilbertSeries::reduced`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReducedHilbertSeries {
    numerator: Vec<i128>,
    pole_order: usize,
}

impl ReducedHilbertSeries {
    /// The coefficients of `N(t)`, lowest degree first, with no trailing zero.
    pub fn numerator(&self) -> &[i128] {
        &self.numerator
    }

    /// The power `d` of `1 − t` left in the denominator.
    pub fn pole_order(&self) -> usize {
        self.pole_order
    }

    fn is_zero(&self) -> bool {
        self.numerator.iter().all(|c| *c == 0)
    }
}

impl fmt::Display for ReducedHilbertSeries {
    /// `(1 + 2*t) / (1 - t)^2`: the numerator lowest degree first, then the denominator.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_quotient(f, &self.numerator, self.pole_order)
    }
}

impl fmt::Display for HilbertSeries {
    /// The reduced form, as [`ReducedHilbertSeries`] prints it.
    ///
    /// If cancelling overflows `i128`, the series is printed as stored, over `(1 - t)^n`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.reduced() {
            Ok(reduced) => reduced.fmt(f),
            Err(_) => write_quotient(f, &self.numerator, self.variables),
        }
    }
}

/// A polynomial with rational coefficients, stored as integer numerators over one denominator.
///
/// The Hilbert polynomial of a graded ring: `P(d) = H(d)` for every `d` from the index of
/// regularity on. It takes integer values at integers although its coefficients are fractions —
/// `(d + 1)(d + 2)/2` for the plane. The representation is normalized (positive denominator, no
/// common factor, no leading zero), so equality is equality of polynomials.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HilbertPolynomial {
    /// `numerators[k] / denominator` is the coefficient of `d^k`.
    numerators: Vec<i128>,
    denominator: i128,
}

impl HilbertPolynomial {
    fn zero() -> Self {
        Self {
            numerators: Vec::new(),
            denominator: 1,
        }
    }

    /// Normalizes `numerators / denominator`; `denominator` must be positive.
    fn new(mut numerators: Vec<i128>, denominator: i128) -> Self {
        while numerators.last() == Some(&0) {
            numerators.pop();
        }
        if numerators.is_empty() {
            return Self::zero();
        }
        let common = numerators
            .iter()
            .fold(denominator.unsigned_abs(), |g, c| gcd(g, c.unsigned_abs()));
        // `common` divides the positive `denominator`, so it fits.
        let common = common as i128;
        for numerator in &mut numerators {
            *numerator /= common;
        }
        Self {
            numerators,
            denominator: denominator / common,
        }
    }

    /// True for the zero polynomial, which is the Hilbert polynomial of a zero-dimensional ring.
    pub fn is_zero(&self) -> bool {
        self.numerators.is_empty()
    }

    /// The degree, or `None` for the zero polynomial.
    pub fn degree(&self) -> Option<usize> {
        self.numerators.len().checked_sub(1)
    }

    /// The numerators over [`Self::denominator`], lowest degree first. Empty for zero.
    pub fn numerators(&self) -> &[i128] {
        &self.numerators
    }

    /// The common denominator: positive, and sharing no factor with all the numerators at once.
    pub fn denominator(&self) -> i128 {
        self.denominator
    }

    /// The coefficient of `d^power` in lowest terms, as `(numerator, denominator)`.
    pub fn coefficient(&self, power: usize) -> (i128, i128) {
        let numerator = self.numerators.get(power).copied().unwrap_or(0);
        let common = gcd(numerator.unsigned_abs(), self.denominator.unsigned_abs()) as i128;
        (numerator / common, self.denominator / common)
    }

    /// Every coefficient in lowest terms, lowest degree first. Empty for zero.
    pub fn coefficients(&self) -> Vec<(i128, i128)> {
        (0..self.numerators.len())
            .map(|power| self.coefficient(power))
            .collect()
    }

    /// `P(degree)`, which is an integer.
    ///
    /// # Errors
    /// [`HilbertError::Overflow`] if an intermediate value exceeds `i128`.
    pub fn evaluate(&self, degree: u64) -> Result<i128, HilbertError> {
        let mut value: i128 = 0;
        for numerator in self.numerators.iter().rev() {
            value = value
                .checked_mul(degree as i128)
                .and_then(|v| v.checked_add(*numerator))
                .ok_or(HilbertError::Overflow)?;
        }
        debug_assert_eq!(value % self.denominator, 0, "integer-valued at integers");
        Ok(value / self.denominator)
    }
}

impl fmt::Display for HilbertPolynomial {
    /// `1/2*d^2 + 3/2*d + 1`: highest degree first, in the variable `d`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let terms: Vec<(i128, i128, usize)> = (0..self.numerators.len())
            .rev()
            .map(|power| {
                let (numerator, denominator) = self.coefficient(power);
                (numerator, denominator, power)
            })
            .collect();
        write_terms(f, &terms, "d")
    }
}

impl HilbertSeries {
    /// The series with the common powers of `1 − t` cancelled.
    ///
    /// At most [`variables`](Self::variables) powers are cancelled, so a numerator that vanishes at
    /// `1` to a higher order — which no ideal produces, but
    /// [`of_regular_sequence`](Self::of_regular_sequence) with more degrees than variables does —
    /// keeps the rest.
    ///
    /// ```
    /// use zeebra::{grobner::hilbert::HilbertSeries, Monomial};
    ///
    /// // <x^2, y^2>: (1 - t^2)^2 / (1 - t)^2 = (1 + t)^2.
    /// let squares = [Monomial::<2>::new(&[2, 0]), Monomial::new(&[0, 2])];
    /// let series = HilbertSeries::of_monomial_ideal(&squares).unwrap();
    /// assert_eq!(series.numerator(), &[1, 0, -2, 0, 1]);
    /// let reduced = series.reduced().unwrap();
    /// assert_eq!((reduced.numerator(), reduced.pole_order()), (&[1, 2, 1][..], 0));
    /// ```
    ///
    /// # Errors
    /// [`HilbertError::Overflow`] if a coefficient of the reduced numerator exceeds `i128`.
    pub fn reduced(&self) -> Result<ReducedHilbertSeries, HilbertError> {
        let mut numerator = self.numerator.clone();
        while numerator.last() == Some(&0) {
            numerator.pop();
        }
        if numerator.is_empty() {
            return Ok(ReducedHilbertSeries {
                numerator: vec![0],
                pole_order: 0,
            });
        }
        let mut pole_order = self.variables;
        while pole_order > 0 {
            // a(t) = (1 − t)·q(t) exactly when a(1) = 0, and then q's coefficients are a's
            // partial sums.
            let mut sums = Vec::with_capacity(numerator.len());
            let mut sum: i128 = 0;
            for coefficient in &numerator {
                sum = sum
                    .checked_add(*coefficient)
                    .ok_or(HilbertError::Overflow)?;
                sums.push(sum);
            }
            if sum != 0 {
                break;
            }
            sums.pop();
            numerator = sums;
            pole_order -= 1;
        }
        Ok(ReducedHilbertSeries {
            numerator,
            pole_order,
        })
    }

    /// The Krull dimension of `R/I`, or `None` for the zero series, which is the unit ideal's.
    ///
    /// The **affine** reading, the one [`krull_dimension`](crate::grobner::krull_dimension) and
    /// Singular's `dim` give: `0` for a ring of finite dimension as a vector space, the number of
    /// variables for the zero ideal. The projective variety of a homogeneous ideal has dimension
    /// one less. For a series from [`affine_hilbert_series`] this is one more than the Krull
    /// dimension of the inhomogeneous ideal.
    ///
    /// # Errors
    /// As [`Self::reduced`].
    pub fn dimension(&self) -> Result<Option<usize>, HilbertError> {
        let reduced = self.reduced()?;
        Ok((!reduced.is_zero()).then_some(reduced.pole_order))
    }

    /// The degree (multiplicity) of `R/I`: the reduced numerator at `t = 1`.
    ///
    /// For dimension `d ≥ 1` the Hilbert polynomial's leading coefficient is `degree / (d − 1)!`,
    /// and this is the degree of the projective variety counted with multiplicity. For dimension
    /// `0` it is `dim_F R/I`. Singular's `mult` in both cases, and `0` for the unit ideal.
    ///
    /// # Errors
    /// As [`Self::reduced`].
    pub fn degree(&self) -> Result<i128, HilbertError> {
        let reduced = self.reduced()?;
        reduced.numerator.iter().try_fold(0i128, |sum, c| {
            sum.checked_add(*c).ok_or(HilbertError::Overflow)
        })
    }

    /// The Hilbert polynomial: the polynomial `P` with `P(d) = H(d)` for every
    /// `d ≥` [`index_of_regularity`](Self::index_of_regularity).
    ///
    /// Zero when the dimension is `0`, and otherwise of degree `dimension − 1` — the **projective**
    /// reading, as Sage's `hilbert_polynomial()` and Singular's `hilbPoly`. With the reduced form
    /// `Σ c_j t^j / (1 − t)^d` it is `Σ c_j · binomial(x − j + d − 1, d − 1)`.
    ///
    /// ```
    /// use zeebra::{fields::Zp32003, grobner::{f4, hilbert::HilbertSeries}};
    /// use zeebra::{MonomialOrder, MultivariatePolynomial};
    ///
    /// // The twisted cubic in projective space.
    /// let order = MonomialOrder::GradedReverseLexicographic;
    /// let cubic: Vec<MultivariatePolynomial<4, Zp32003>> = ["x*z - y^2", "y*w - z^2", "x*w - y*z"]
    ///     .iter()
    ///     .map(|text| MultivariatePolynomial::parse(text, ["x", "y", "z", "w"]).unwrap())
    ///     .collect();
    /// let series = HilbertSeries::of_basis(&f4(&cubic, order).unwrap(), order).unwrap();
    /// assert_eq!(series.to_string(), "(1 + 2*t) / (1 - t)^2");
    /// assert_eq!(series.dimension().unwrap(), Some(2)); // a curve: projective dimension 1
    /// assert_eq!(series.degree().unwrap(), 3);
    /// let polynomial = series.hilbert_polynomial().unwrap();
    /// assert_eq!(polynomial.to_string(), "3*d + 1");
    /// assert_eq!(polynomial.evaluate(5).unwrap(), series.function(5).unwrap());
    /// ```
    ///
    /// # Errors
    /// [`HilbertError::Overflow`] if a coefficient or `(dimension − 1)!` exceeds `i128`, which the
    /// factorial does from dimension 35 on.
    pub fn hilbert_polynomial(&self) -> Result<HilbertPolynomial, HilbertError> {
        let reduced = self.reduced()?;
        if reduced.pole_order == 0 || reduced.is_zero() {
            return Ok(HilbertPolynomial::zero());
        }
        let top = reduced.pole_order - 1;
        let overflow = HilbertError::Overflow;

        // Σ_j c_j · Π_{k=1..top} (x + k − j), over the denominator top!.
        let mut total = vec![0i128; top + 1];
        for (shift, coefficient) in reduced.numerator.iter().enumerate() {
            if *coefficient == 0 {
                continue;
            }
            let shift = i128::try_from(shift).map_err(|_| overflow)?;
            let mut term = vec![*coefficient];
            for k in 1..=top {
                let root = k as i128 - shift;
                let mut next = vec![0i128; term.len() + 1];
                for (power, c) in term.iter().enumerate() {
                    next[power + 1] = next[power + 1].checked_add(*c).ok_or(overflow)?;
                    let scaled = c.checked_mul(root).ok_or(overflow)?;
                    next[power] = next[power].checked_add(scaled).ok_or(overflow)?;
                }
                term = next;
            }
            for (sum, c) in total.iter_mut().zip(&term) {
                *sum = sum.checked_add(*c).ok_or(overflow)?;
            }
        }
        let mut factorial: i128 = 1;
        for k in 2..=top {
            factorial = factorial.checked_mul(k as i128).ok_or(overflow)?;
        }
        Ok(HilbertPolynomial::new(total, factorial))
    }

    /// The least `s` with `H(d) = P(d)` for every `d ≥ s`, `P` the Hilbert polynomial.
    ///
    /// `max(0, deg N − d + 1)` for the reduced form `N(t) / (1 − t)^d`, and `0` for the zero
    /// series. Sharp: when it is positive, `H` and `P` differ at the degree before it. For a
    /// zero-dimensional ring, where `P = 0`, it is one past the top degree of `R/I`.
    ///
    /// # Errors
    /// As [`Self::reduced`].
    pub fn index_of_regularity(&self) -> Result<u64, HilbertError> {
        let reduced = self.reduced()?;
        if reduced.is_zero() {
            return Ok(0);
        }
        Ok(reduced.numerator.len().saturating_sub(reduced.pole_order) as u64)
    }
}

/// Why [`affine_hilbert_series`] did not answer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AffineHilbertError {
    /// The order does not compare by total degree first, so the leading monomials of a basis
    /// under it do not count the ideal degree by degree. Carries the order's name.
    OrderNotDegreeCompatible { order: &'static str },

    /// The series of the leading-term ideal could not be computed.
    Hilbert(HilbertError),
}

impl fmt::Display for AffineHilbertError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OrderNotDegreeCompatible { order } => write!(
                f,
                "the affine Hilbert series needs a degree-compatible order, and {} is not one",
                order
            ),
            Self::Hilbert(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for AffineHilbertError {}

impl From<HilbertError> for AffineHilbertError {
    fn from(error: HilbertError) -> Self {
        Self::Hilbert(error)
    }
}

/// The affine Hilbert series of an ideal that need not be homogeneous, from a Gröbner basis under
/// a degree-compatible order.
///
/// The affine Hilbert function counts by degree **at most** `s`:
/// `ᵃH(s) = dim_F R_{≤s} / I_{≤s}`, the number of standard monomials of degree at most `s`. Under
/// an order that compares total degree first those are the monomials outside the leading-term
/// ideal, so the series is that ideal's numerator over one more power of `1 − t`. It is returned as
/// a [`HilbertSeries`] in `N + 1` variables, and is the series of the homogenization of the ideal,
/// that is, of the projective closure of its variety. So on the result
/// [`function`](HilbertSeries::function) is `ᵃH`, [`hilbert_polynomial`](HilbertSeries::hilbert_polynomial)
/// has the degree of the **affine** Krull dimension, [`degree`](HilbertSeries::degree) is the
/// degree of the projective closure (the number of points with multiplicity when the variety is
/// finite), and [`dimension`](HilbertSeries::dimension) is the affine Krull dimension **plus one**.
///
/// `basis` must be a Gröbner basis under `order`; that is the caller's claim and is not checked.
/// For a homogeneous ideal read as it stands, use [`HilbertSeries::of_basis`].
///
/// ```
/// use zeebra::{fields::Zp32003, grobner::{f4, hilbert::affine_hilbert_series}};
/// use zeebra::{MonomialOrder, MultivariatePolynomial};
///
/// // Six points: y is a cube root of one and x a square root of y.
/// let order = MonomialOrder::GradedReverseLexicographic;
/// let points: Vec<MultivariatePolynomial<2, Zp32003>> = ["x^2 - y", "y^3 - 1"]
///     .iter()
///     .map(|text| MultivariatePolynomial::parse(text, ["x", "y"]).unwrap())
///     .collect();
/// let series = affine_hilbert_series(&f4(&points, order).unwrap(), order).unwrap();
/// assert_eq!(series.values(4).unwrap(), vec![1, 3, 5, 6, 6]);
/// assert_eq!(series.hilbert_polynomial().unwrap().to_string(), "6");
/// assert_eq!(series.degree().unwrap(), 6);
/// assert_eq!(series.dimension().unwrap(), Some(1)); // affine dimension 0, plus one
/// ```
///
/// # Errors
/// [`AffineHilbertError::OrderNotDegreeCompatible`] for lex, a block order, or a weighted order
/// whose weights are not all equal, in two or more variables;
/// [`AffineHilbertError::Hilbert`] as [`HilbertSeries::of_basis`].
pub fn affine_hilbert_series<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
) -> Result<HilbertSeries, AffineHilbertError> {
    let by_degree = match order {
        MonomialOrder::GradedLexicographic | MonomialOrder::GradedReverseLexicographic => true,
        MonomialOrder::Weighted(weighted) => weighted.weights().windows(2).all(|w| w[0] == w[1]),
        MonomialOrder::Lexicographic | MonomialOrder::Block(_) => false,
    };
    if !by_degree && N > 1 {
        return Err(AffineHilbertError::OrderNotDegreeCompatible {
            order: order.name(),
        });
    }
    let leading = HilbertSeries::of_basis(basis, order)?;
    Ok(HilbertSeries {
        numerator: leading.numerator,
        variables: N + 1,
    })
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.max(1)
}

/// `numerator / (1 - t)^pole_order`, with the parentheses and the denominator only where needed.
fn write_quotient(
    f: &mut fmt::Formatter<'_>,
    numerator: &[i128],
    pole_order: usize,
) -> fmt::Result {
    let terms: Vec<(i128, i128, usize)> = numerator
        .iter()
        .enumerate()
        .map(|(power, c)| (*c, 1, power))
        .collect();
    let several = numerator.iter().filter(|c| **c != 0).count() > 1;
    if pole_order == 0 {
        return write_terms(f, &terms, "t");
    }
    if several {
        write!(f, "(")?;
    }
    write_terms(f, &terms, "t")?;
    if several {
        write!(f, ")")?;
    }
    match pole_order {
        1 => write!(f, " / (1 - t)"),
        _ => write!(f, " / (1 - t)^{}", pole_order),
    }
}

/// The nonzero terms `(numerator, denominator, power)` in the order given, as `3/2*x^2 - x + 1`.
fn write_terms(
    f: &mut fmt::Formatter<'_>,
    terms: &[(i128, i128, usize)],
    variable: &str,
) -> fmt::Result {
    let mut first = true;
    for (numerator, denominator, power) in terms {
        if *numerator == 0 {
            continue;
        }
        match (first, *numerator < 0) {
            (true, true) => write!(f, "-")?,
            (true, false) => {}
            (false, true) => write!(f, " - ")?,
            (false, false) => write!(f, " + ")?,
        }
        first = false;
        let magnitude = numerator.unsigned_abs();
        let unit = magnitude == 1 && *denominator == 1;
        if !unit || *power == 0 {
            write!(f, "{}", magnitude)?;
            if *denominator != 1 {
                write!(f, "/{}", denominator)?;
            }
            if *power > 0 {
                write!(f, "*")?;
            }
        }
        match power {
            0 => {}
            1 => write!(f, "{}", variable)?,
            _ => write!(f, "{}^{}", variable, power)?,
        }
    }
    if first {
        write!(f, "0")?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{affine_hilbert_series, AffineHilbertError, HilbertPolynomial};
    use crate::{
        fields::{Bn254Fr, Gf13Pow4, Gf256, Zp18446744069414584321, Zp2, Zp32003},
        grobner::{
            f4,
            hilbert::{HilbertError, HilbertSeries},
            krull_dimension,
        },
        poly::MonomialOrder,
        FiniteField, Monomial, MultivariatePolynomial, One, WeightedTieBreak,
    };

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
    const NAMES: [&str; 6] = ["x", "y", "z", "w", "u", "v"];

    /// Reads `13*x^2 - y*z + 1` with an integer `k` as `k·1`.
    ///
    /// Not `MultivariatePolynomial::parse`: the reference systems name integers, and the image of
    /// an integer in an extension field has to be the prime field's.
    fn parsed<const N: usize, F: FiniteField>(
        generators: &[&str],
    ) -> Vec<MultivariatePolynomial<N, F>> {
        let polynomial = |text: &str| {
            let mut sum = MultivariatePolynomial::<N, F>::zero();
            let mut negative = false;
            for token in text.split(' ') {
                if token == "+" || token == "-" {
                    negative = token == "-";
                    continue;
                }
                let mut exponents = [0u32; N];
                let mut coefficient = F::one();
                for factor in token.split('*') {
                    let (name, power) = factor.split_once('^').unwrap_or((factor, "1"));
                    match NAMES.iter().position(|n| *n == name) {
                        Some(variable) => exponents[variable] += power.parse::<u32>().unwrap(),
                        None => {
                            let count: u32 = name.parse().expect("an integer");
                            coefficient = (0..count).fold(F::zero(), |sum, _| sum + F::one());
                        }
                    }
                }
                if negative {
                    coefficient = F::zero() - coefficient;
                }
                let term = MultivariatePolynomial::new(&[(Monomial::new(&exponents), coefficient)]);
                sum = &sum + &term;
            }
            sum
        };
        generators.iter().map(|text| polynomial(text)).collect()
    }

    fn trimmed(values: &[i128]) -> Vec<i128> {
        let mut values = values.to_vec();
        while values.len() > 1 && values.last() == Some(&0) {
            values.pop();
        }
        values
    }

    /// `H = P` from the index of regularity on, and not at the degree before it.
    fn assert_the_index_is_sharp(series: &HilbertSeries, context: &str) {
        let polynomial = series.hilbert_polynomial().expect("in range");
        let index = series.index_of_regularity().expect("in range");
        for degree in index..index + 8 {
            assert_eq!(
                polynomial.evaluate(degree).unwrap(),
                series.function(degree).unwrap(),
                "{context}: degree {degree}, index {index}"
            );
        }
        if index > 0 {
            assert_ne!(
                polynomial.evaluate(index - 1).unwrap(),
                series.function(index - 1).unwrap(),
                "{context}: the index {index} is not the least"
            );
        }
    }

    /// One line of `invariants_reference.txt`; `tools/reference/2356-hilbert.sage` writes them.
    struct Reference<'a> {
        field: &'a str,
        affine: bool,
        name: &'a str,
        variables: usize,
        generators: Vec<&'a str>,
        numerator: Vec<i128>,
        reduced: Vec<i128>,
        dimension: Option<usize>,
        degree: i128,
        polynomial: Vec<(i128, i128)>,
    }

    fn reference() -> Vec<Reference<'static>> {
        fn integers(text: &str) -> Vec<i128> {
            text.split(' ')
                .map(|c| c.parse().expect("an integer"))
                .collect()
        }
        include_str!("invariants_reference.txt")
            .lines()
            .map(|line| {
                let columns: Vec<&str> = line.split('|').collect();
                assert_eq!(columns.len(), 10, "{line}");
                let mut polynomial: Vec<(i128, i128)> = columns[9]
                    .split(' ')
                    .map(|c| match c.split_once('/') {
                        Some((n, d)) => (n.parse().unwrap(), d.parse().unwrap()),
                        None => (c.parse().unwrap(), 1),
                    })
                    .collect();
                while polynomial.last() == Some(&(0, 1)) {
                    polynomial.pop();
                }
                Reference {
                    field: columns[0],
                    affine: columns[1] == "affine",
                    name: columns[2],
                    variables: columns[3].parse().unwrap(),
                    generators: columns[4].split(", ").collect(),
                    numerator: integers(columns[5]),
                    reduced: integers(columns[6]),
                    dimension: columns[7].parse::<usize>().ok(),
                    degree: columns[8].parse().unwrap(),
                    polynomial,
                }
            })
            .collect()
    }

    fn replay<const N: usize, F: FiniteField>(row: &Reference) {
        let context = format!(
            "{} {} over GF({})",
            if row.affine { "affine" } else { "graded" },
            row.name,
            row.field
        );
        let basis = f4(&parsed::<N, F>(&row.generators), GREVLEX).expect("within limits");
        assert_eq!(krull_dimension(&basis, GREVLEX), row.dimension, "{context}");

        let (series, dimension) = if row.affine {
            (
                affine_hilbert_series(&basis, GREVLEX).expect("a degree order"),
                row.dimension.map(|d| d + 1),
            )
        } else {
            (
                HilbertSeries::of_basis(&basis, GREVLEX).unwrap(),
                row.dimension,
            )
        };
        assert_eq!(series.variables(), N + usize::from(row.affine), "{context}");
        assert_eq!(trimmed(series.numerator()), row.numerator, "{context}");
        let reduced = series.reduced().expect("in range");
        assert_eq!(reduced.numerator(), row.reduced, "{context}");
        assert_eq!(series.dimension().unwrap(), dimension, "{context}");
        assert_eq!(reduced.pole_order(), dimension.unwrap_or(0), "{context}");
        assert_eq!(series.degree().unwrap(), row.degree, "{context}");
        assert_eq!(
            series.hilbert_polynomial().unwrap().coefficients(),
            row.polynomial,
            "{context}"
        );
        assert_the_index_is_sharp(&series, &context);
    }

    fn replay_over<F: FiniteField>(row: &Reference) {
        match row.variables {
            2 => replay::<2, F>(row),
            3 => replay::<3, F>(row),
            4 => replay::<4, F>(row),
            6 => replay::<6, F>(row),
            other => panic!("no instantiation for {other} variables"),
        }
    }

    /// Sage and Singular's series, dimension, degree and Hilbert polynomial on the fixed list,
    /// over a small prime, GF(2), GF(2^8), GF(13^4), a 64-bit prime and a 4-limb prime.
    #[test]
    fn test_the_invariants_agree_with_sage_on_the_fixed_list() {
        let rows = reference();
        assert_eq!(rows.len(), 96);
        for row in &rows {
            match row.field {
                "32003" => replay_over::<Zp32003>(row),
                "2" => replay_over::<Zp2>(row),
                "2^8" => replay_over::<Gf256>(row),
                "13^4" => replay_over::<Gf13Pow4>(row),
                "18446744069414584321" => replay_over::<Zp18446744069414584321>(row),
                "bn254" => replay_over::<Bn254Fr>(row),
                other => panic!("no field for {other}"),
            }
        }
    }

    #[test]
    fn test_the_ring_the_unit_ideal_and_no_variables() {
        // F[x, y, z]: 1 / (1 - t)^3, the plane's (d + 1)(d + 2) / 2.
        let ring = HilbertSeries::polynomial_ring(3);
        assert_eq!(ring.dimension().unwrap(), Some(3));
        assert_eq!(ring.degree().unwrap(), 1);
        assert_eq!(ring.index_of_regularity().unwrap(), 0);
        let polynomial = ring.hilbert_polynomial().unwrap();
        assert_eq!(polynomial.coefficients(), vec![(1, 1), (3, 2), (1, 2)]);
        assert_eq!(
            (polynomial.numerators(), polynomial.denominator()),
            (&[2, 3, 1][..], 2)
        );
        assert_eq!(polynomial.degree(), Some(2));
        assert_eq!(polynomial.coefficient(7), (0, 1));
        assert_the_index_is_sharp(&ring, "the ring");

        let unit = HilbertSeries::zero(3);
        assert_eq!(unit.reduced().unwrap().numerator(), &[0]);
        assert_eq!(unit.dimension().unwrap(), None);
        assert_eq!(unit.degree().unwrap(), 0);
        assert_eq!(unit.index_of_regularity().unwrap(), 0);
        assert!(unit.hilbert_polynomial().unwrap().is_zero());
        assert_eq!(unit.hilbert_polynomial().unwrap().degree(), None);

        let field = HilbertSeries::polynomial_ring(0);
        assert_eq!(field.dimension().unwrap(), Some(0));
        assert_eq!(field.degree().unwrap(), 1);
        assert_eq!(field.index_of_regularity().unwrap(), 1);
        assert_eq!(
            field.hilbert_polynomial().unwrap(),
            HilbertPolynomial::zero()
        );
    }

    #[test]
    fn test_display() {
        let series = |exponents: &[[u32; 2]]| {
            let generators: Vec<Monomial<2>> = exponents.iter().map(|e| Monomial::new(e)).collect();
            HilbertSeries::of_monomial_ideal(&generators).unwrap()
        };
        assert_eq!(series(&[]).to_string(), "1 / (1 - t)^2");
        assert_eq!(series(&[[1, 0]]).to_string(), "1 / (1 - t)");
        assert_eq!(
            series(&[[2, 0], [1, 1]]).to_string(),
            "(1 + t - t^2) / (1 - t)"
        );
        assert_eq!(
            series(&[[2, 0], [0, 3]]).to_string(),
            "1 + 2*t + 2*t^2 + t^3"
        );
        assert_eq!(series(&[[0, 0]]).to_string(), "0");
        assert_eq!(
            series(&[[2, 0], [1, 1]]).reduced().unwrap().to_string(),
            "(1 + t - t^2) / (1 - t)"
        );

        let ring = HilbertSeries::polynomial_ring(4);
        assert_eq!(ring.to_string(), "1 / (1 - t)^4");
        assert_eq!(
            ring.hilbert_polynomial().unwrap().to_string(),
            "1/6*d^3 + d^2 + 11/6*d + 1"
        );
        assert_eq!(HilbertPolynomial::zero().to_string(), "0");
        assert_eq!(HilbertPolynomial::new(vec![2, -1], 1).to_string(), "-d + 2");
        assert_eq!(
            HilbertPolynomial::new(vec![0, -6, 3], 4).to_string(),
            "3/4*d^2 - 3/2*d"
        );
    }

    #[test]
    fn test_overflow_is_an_error() {
        // 34! does not fit i128.
        assert!(HilbertSeries::polynomial_ring(34)
            .hilbert_polynomial()
            .is_ok());
        assert_eq!(
            HilbertSeries::polynomial_ring(35).hilbert_polynomial(),
            Err(HilbertError::Overflow)
        );
        // The partial sums of a numerator are the quotient by 1 - t.
        let wide = HilbertSeries {
            numerator: vec![i128::MAX, i128::MAX, -i128::MAX, -i128::MAX],
            variables: 1,
        };
        assert_eq!(wide.reduced(), Err(HilbertError::Overflow));
        assert_eq!(wide.dimension(), Err(HilbertError::Overflow));
        assert!(
            wide.to_string().ends_with(" / (1 - t)"),
            "printed as stored"
        );
    }

    /// More forms than variables: no ideal's series, and only `variables` powers cancel.
    #[test]
    fn test_a_numerator_with_spare_factors_keeps_them() {
        let series = HilbertSeries::of_regular_sequence(2, &[2, 2, 2]).unwrap();
        let reduced = series.reduced().unwrap();
        // (1 + t)^3 (1 - t).
        assert_eq!(
            (reduced.numerator(), reduced.pole_order()),
            (&[1, 2, 0, -2, -1][..], 0)
        );
        assert_eq!(series.dimension().unwrap(), Some(0));
        assert_eq!(series.degree().unwrap(), 0);
        assert_the_index_is_sharp(&series, "three quadrics in two variables");
    }

    #[test]
    fn test_the_affine_series_needs_a_degree_order() {
        let basis = parsed::<2, Zp32003>(&["x^2 - y", "y^3 - 1"]);
        assert_eq!(
            affine_hilbert_series(&basis, MonomialOrder::Lexicographic),
            Err(AffineHilbertError::OrderNotDegreeCompatible {
                order: MonomialOrder::Lexicographic.name()
            })
        );
        let weighted = MonomialOrder::weighted(&[1, 2], WeightedTieBreak::ReverseLexicographic)
            .expect("a valid weight vector");
        assert!(matches!(
            affine_hilbert_series(&basis, weighted),
            Err(AffineHilbertError::OrderNotDegreeCompatible { .. })
        ));
        // Equal weights order by total degree.
        let flat = MonomialOrder::weighted(&[3, 3], WeightedTieBreak::ReverseLexicographic)
            .expect("a valid weight vector");
        let expected = affine_hilbert_series(&basis, GREVLEX).unwrap();
        assert_eq!(affine_hilbert_series(&basis, flat), Ok(expected.clone()));
        assert_eq!(
            affine_hilbert_series(&basis, MonomialOrder::GradedLexicographic),
            Ok(expected)
        );
        // In one variable every order is a degree order.
        let line = parsed::<1, Zp32003>(&["x^3 - 1"]);
        let series = affine_hilbert_series(&line, MonomialOrder::Lexicographic).unwrap();
        assert_eq!(series.values(4).unwrap(), vec![1, 2, 3, 3, 3]);
        assert!(AffineHilbertError::from(HilbertError::Overflow)
            .to_string()
            .contains("integer range"));
    }

    /// The affine series counts the monomials of degree at most `s` outside the leading terms.
    #[test]
    fn test_the_affine_function_is_the_running_sum() {
        let basis = f4(
            &parsed::<3, Zp32003>(&["x*y - z", "x^2 + y^2 - 1"]),
            GREVLEX,
        )
        .unwrap();
        let leading = HilbertSeries::of_basis(&basis, GREVLEX).unwrap();
        let affine = affine_hilbert_series(&basis, GREVLEX).unwrap();
        let mut sum = 0;
        for degree in 0..10 {
            sum += leading.function(degree).unwrap();
            assert_eq!(affine.function(degree).unwrap(), sum, "degree {degree}");
        }
        assert_eq!(
            affine.dimension().unwrap(),
            krull_dimension(&basis, GREVLEX).map(|d| d + 1)
        );
    }

    /// `dimension()` against `krull_dimension`, and the degree against the recorded quotient
    /// dimension, on the corpus rows a debug build finishes.
    #[cfg(feature = "external-runners")]
    #[test]
    fn test_the_dimension_agrees_with_krull_dimension_on_the_corpus() {
        use crate::fields::Zp2147483647;
        use crate::grobner::external::corpus::{
            degeneracy, instance, ladder, BINARY_CHARACTERISTIC, REFERENCE_CHARACTERISTIC,
        };

        fn check<const N: usize, F: FiniteField>(name: &str, characteristic: u64) -> bool {
            let Some(built) = instance(name, characteristic, GREVLEX) else {
                return false;
            };
            let names: [&str; N] = std::array::from_fn(|i| built.variables[i].as_str());
            let system: Vec<MultivariatePolynomial<N, F>> = built
                .system
                .iter()
                .map(|text| MultivariatePolynomial::parse(text, names).expect("parses"))
                .collect();
            let basis = f4(&system, GREVLEX).expect("within limits");
            let series = HilbertSeries::of_basis(&basis, GREVLEX).expect("within the budget");
            let dimension = series.dimension().unwrap();
            assert_eq!(
                dimension,
                krull_dimension(&basis, GREVLEX),
                "{name} at {characteristic}"
            );

            let entry = ladder()
                .into_iter()
                .find(|e| e.name == name)
                .expect("in the ladder");
            // The recorded invariants are claims about the characteristics a rung is published at.
            if entry.digest_at(characteristic).is_none() {
                return true;
            }
            let context = format!("{name} at {characteristic}: {series}");
            assert_eq!(
                dimension == Some(0),
                entry.zero_dimensional_at(characteristic),
                "{context}"
            );
            if let Some(recorded) = degeneracy(name, characteristic) {
                assert_eq!(
                    dimension,
                    Some(recorded.krull_dimension as usize),
                    "{context}"
                );
            }
            if let Some(quotient) = entry.quotient_dimension_at(characteristic) {
                assert_eq!(series.degree().unwrap(), i128::from(quotient), "{context}");
            }
            true
        }

        let mut read = 0;
        for (characteristic, binary) in [
            (REFERENCE_CHARACTERISTIC, false),
            (BINARY_CHARACTERISTIC, true),
        ] {
            for (name, variables) in [
                ("katsura-4", 4),
                ("katsura-5", 5),
                ("katsura-6", 6),
                ("cyclic-4", 4),
                ("cyclic-5", 5),
                ("cyclic-6", 6),
                ("mq-planted-6", 6),
            ] {
                let done = match (variables, binary) {
                    (4, false) => check::<4, Zp2147483647>(name, characteristic),
                    (5, false) => check::<5, Zp2147483647>(name, characteristic),
                    (6, false) => check::<6, Zp2147483647>(name, characteristic),
                    (4, true) => check::<4, Zp2>(name, characteristic),
                    (5, true) => check::<5, Zp2>(name, characteristic),
                    (_, true) => check::<6, Zp2>(name, characteristic),
                    _ => unreachable!(),
                };
                read += usize::from(done);
            }
        }
        assert!(read >= 12, "only {read} corpus rows were read");
    }

    proptest::proptest! {
        #![proptest_config(proptest::test_runner::Config::with_cases(96))]

        /// On random monomial ideals in four variables: cancelling is exact, the dimension is
        /// `krull_dimension`'s, the leading coefficient is `degree / (d − 1)!`, and the Hilbert
        /// polynomial is the Hilbert function from the index of regularity on and not before.
        #[test]
        fn test_the_invariants_of_a_random_monomial_ideal(
            exponents in proptest::collection::vec(proptest::array::uniform4(0u32..4), 0..6),
        ) {
            let generators: Vec<Monomial<4>> = exponents.iter().map(|e| Monomial::new(e)).collect();
            let series = HilbertSeries::of_monomial_ideal(&generators).unwrap();
            let reduced = series.reduced().unwrap();

            let mut restored = reduced.numerator().to_vec();
            let cancelled = if reduced.numerator() == [0] { 0 } else { 4 - reduced.pole_order() };
            for _ in 0..cancelled {
                restored = super::super::multiply_by_one_minus_power(&restored, 1).unwrap();
            }
            proptest::prop_assert_eq!(trimmed(&restored), trimmed(series.numerator()));

            let polynomials: Vec<MultivariatePolynomial<4, Zp32003>> = generators
                .iter()
                .map(|m| MultivariatePolynomial::new(&[(*m, Zp32003::one())]))
                .collect();
            let dimension = series.dimension().unwrap();
            proptest::prop_assert_eq!(dimension, krull_dimension(&polynomials, GREVLEX));

            let degree = series.degree().unwrap();
            proptest::prop_assert_eq!(degree > 0, dimension.is_some());
            let polynomial = series.hilbert_polynomial().unwrap();
            match dimension {
                Some(d) if d > 0 => {
                    let factorial: i128 = (1..d as i128).product();
                    let (numerator, denominator) = polynomial.coefficient(d - 1);
                    proptest::prop_assert_eq!(polynomial.degree(), Some(d - 1));
                    proptest::prop_assert_eq!(numerator * factorial, degree * denominator);
                }
                _ => proptest::prop_assert!(polynomial.is_zero()),
            }
            assert_the_index_is_sharp(&series, &format!("{exponents:?}"));
        }
    }
}
