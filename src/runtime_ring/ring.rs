//! `PolynomialRing` and `RingElement` (#2393): a ring whose field, variable names and order are
//! values, as a wrapper over the const-generic types.
//!
//! An element is plain data, exponent vectors and canonical residues, and never a field element:
//! it outlives a change of the runtime modulus, and elements over two primes coexist. Every
//! operation that needs the field is one job for the dispatch, which converts on the way in and
//! on the way out.

use std::fmt::{self, Write};
use std::sync::Arc;

use super::{with_ring, Field, RingError, RingJob};
use crate::fields::integer_image;
use crate::grobner::{
    AffineHilbertError, F4Error, HilbertError, IdealOperationError, RadicalError, SolveError,
};
use crate::{KnownOrder, Monomial, MonomialOrder, MultivariatePolynomial};

/// A canonical residue in `[0, p)`: little-endian 64-bit limbs with no high zero limb, so zero
/// is the empty list.
pub(super) type Residue = Vec<u64>;

/// A polynomial as data: its terms, descending under the ring's order, each an exponent vector
/// and a nonzero residue.
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub(super) struct Plain {
    pub(super) terms: Vec<(Vec<u32>, Residue)>,
}

pub(super) fn residue<F: KnownOrder>(coefficient: &F) -> Residue {
    let mut limbs = coefficient
        .prime_subfield_residue()
        .expect("the fields of the dispatch are prime fields");
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    limbs
}

/// The polynomial `plain` is, over `F`.
pub(super) fn lift<const N: usize, F: KnownOrder>(plain: &Plain) -> MultivariatePolynomial<N, F> {
    let terms: Vec<(Monomial<N>, F)> = plain
        .terms
        .iter()
        .map(|(exponents, residue)| (Monomial::new(exponents), integer_image(residue)))
        .collect();
    MultivariatePolynomial::new(&terms)
}

/// `polynomial` as data, its terms descending under `order`.
pub(super) fn lower<const N: usize, F: KnownOrder>(
    polynomial: &MultivariatePolynomial<N, F>,
    order: MonomialOrder,
) -> Plain {
    let (monomials, coefficients): (Vec<Monomial<N>>, Vec<&F>) = polynomial
        .terms()
        .iter()
        .map(|(monomial, coefficient)| (*monomial, coefficient))
        .unzip();
    let terms = crate::sorting::positions_descending_packed(&monomials, order)
        .into_iter()
        .map(|at| {
            let at = at as usize;
            (
                monomials[at].exponents().to_vec(),
                residue(coefficients[at]),
            )
        })
        .collect();
    Plain { terms }
}

/// What is wrong with a variable name.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NameProblem {
    /// Not letters, then an optional underscore, then optional digits: the names the polynomial
    /// parser reads.
    Malformed,
    /// The ring already has a variable of this name.
    Repeated,
}

/// Why a [`PolynomialRing`], one of its elements or one of its ideals gave no answer.
#[derive(Debug)]
pub enum PolynomialRingError {
    /// A variable name the ring cannot have.
    Name {
        /// The name.
        name: String,
        /// What is wrong with it.
        problem: NameProblem,
    },
    /// The field is not served at this width, or the modulus is not a prime in range.
    Ring(RingError),
    /// A block or weighted order written for another number of variables.
    Order {
        /// The variables of the ring.
        width: usize,
        /// The variables the order is for.
        order: usize,
    },
    /// Text that is not a polynomial in the ring's variables.
    Parse {
        /// The text.
        text: String,
        /// The parser's report.
        message: String,
    },
    /// Two elements, or an element and an ideal, of different rings.
    DifferentRings,
    /// A name that is not a variable of the ring.
    UnknownVariable(String),
    /// A variable named twice in one list.
    RepeatedVariable(String),
    /// A point with the wrong number of coordinates.
    PointLength {
        /// The variables of the ring.
        expected: usize,
        /// The coordinates given.
        found: usize,
    },
    /// A coordinate of a point that is not a constant.
    NotConstant,
    /// A Gröbner basis computation stopped at one of its limits.
    Grobner(F4Error),
    /// An ideal operation gave no answer.
    Operation(IdealOperationError),
    /// The radical gave no answer.
    Radical(RadicalError),
    /// Solving gave no answer.
    Solve(SolveError),
    /// The Hilbert series gave no answer.
    Hilbert(HilbertError),
    /// The affine Hilbert series gave no answer.
    AffineHilbert(AffineHilbertError),
}

impl fmt::Display for PolynomialRingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Name {
                name,
                problem: NameProblem::Malformed,
            } => write!(
                f,
                "{name:?} is not a variable name: letters, then an optional underscore and digits"
            ),
            Self::Name {
                name,
                problem: NameProblem::Repeated,
            } => write!(f, "the variable {name} is named twice"),
            Self::Ring(error) => error.fmt(f),
            Self::Order { width, order } => write!(
                f,
                "the order is for {order} variables and the ring has {width}"
            ),
            Self::Parse { text, message } => write!(f, "cannot parse {text:?}: {message}"),
            Self::DifferentRings => f.write_str("the operands belong to different rings"),
            Self::UnknownVariable(name) => write!(f, "{name} is not a variable of the ring"),
            Self::RepeatedVariable(name) => write!(f, "{name} is named twice"),
            Self::PointLength { expected, found } => write!(
                f,
                "a point of {found} coordinates in a ring of {expected} variables"
            ),
            Self::NotConstant => f.write_str("a coordinate of the point is not a constant"),
            Self::Grobner(error) => error.fmt(f),
            Self::Operation(error) => error.fmt(f),
            Self::Radical(error) => error.fmt(f),
            Self::Solve(error) => error.fmt(f),
            Self::Hilbert(error) => error.fmt(f),
            Self::AffineHilbert(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for PolynomialRingError {}

macro_rules! from_error {
    ($($source:ty => $variant:ident),* $(,)?) => {$(
        impl From<$source> for PolynomialRingError {
            fn from(error: $source) -> Self {
                Self::$variant(error)
            }
        }
    )*};
}

from_error!(
    RingError => Ring,
    F4Error => Grobner,
    IdealOperationError => Operation,
    RadicalError => Radical,
    SolveError => Solve,
    HilbertError => Hilbert,
    AffineHilbertError => AffineHilbert,
);

#[derive(Debug, Eq, PartialEq)]
pub(super) struct Shared {
    pub(super) field: Field,
    pub(super) names: Vec<String>,
    pub(super) order: MonomialOrder,
}

impl Shared {
    pub(super) fn names<const N: usize>(&self) -> [&str; N] {
        std::array::from_fn(|i| self.names[i].as_str())
    }
}

/// A polynomial ring `GF(p)[names]` under a monomial order, all three chosen at run time.
///
/// A handle: cloning it is cheap, and two rings are equal when their field, names and order are.
///
/// ```
/// use zeebra::runtime_ring::{Field, PolynomialRing};
/// use zeebra::MonomialOrder;
///
/// let ring = PolynomialRing::new(
///     Field::Prime(65521),
///     &["x", "y", "z"],
///     MonomialOrder::GradedReverseLexicographic,
/// )?;
/// let f = ring.parse("x^2 + 3*y*z - 1")?;
/// let g = ring.parse("x - y")?;
/// assert_eq!(f.mul(&g)?.to_string(), "x^3+65520*x^2*y+3*x*y*z+65518*y^2*z+65520*x+y");
/// # Ok::<(), zeebra::runtime_ring::PolynomialRingError>(())
/// ```
#[derive(Clone, Debug)]
pub struct PolynomialRing {
    pub(super) shared: Arc<Shared>,
}

impl PartialEq for PolynomialRing {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.shared, &other.shared) || self.shared == other.shared
    }
}

impl Eq for PolynomialRing {}

/// Whether the polynomial parser reads `name` as one variable: letters, then an optional
/// underscore, then optional digits.
fn is_a_name(name: &str) -> bool {
    let rest = name.trim_start_matches(|c: char| c.is_ascii_alphabetic());
    if rest.len() == name.len() {
        return false;
    }
    let rest = rest.strip_prefix('_').unwrap_or(rest);
    rest.bytes().all(|b| b.is_ascii_digit())
}

/// A job that asks nothing: whether the dispatch serves a field at a width.
struct Probe;

impl RingJob for Probe {
    type Output = ();

    fn run<const N: usize, const M: usize, F: KnownOrder>(self) {}
}

impl PolynomialRing {
    /// `GF(field)[names]` under `order`.
    ///
    /// # Errors
    /// [`PolynomialRingError::Name`] for a malformed or repeated name,
    /// [`PolynomialRingError::Ring`] for a width the field is not served at or a modulus that is
    /// not prime, and [`PolynomialRingError::Order`] for a block or weighted order of another
    /// width.
    pub fn new(
        field: Field,
        names: &[&str],
        order: MonomialOrder,
    ) -> Result<Self, PolynomialRingError> {
        for (at, name) in names.iter().enumerate() {
            let problem = if !is_a_name(name) {
                NameProblem::Malformed
            } else if names[..at].contains(name) {
                NameProblem::Repeated
            } else {
                continue;
            };
            return Err(PolynomialRingError::Name {
                name: name.to_string(),
                problem,
            });
        }
        with_ring(field, names.len(), Probe)?;
        let for_width = match order {
            MonomialOrder::Block(block) => block.arity(),
            MonomialOrder::Weighted(weighted) => weighted.weights().len(),
            _ => names.len(),
        };
        if for_width != names.len() {
            return Err(PolynomialRingError::Order {
                width: names.len(),
                order: for_width,
            });
        }
        Ok(Self {
            shared: Arc::new(Shared {
                field,
                names: names.iter().map(|name| name.to_string()).collect(),
                order,
            }),
        })
    }

    /// The coefficient field.
    pub fn field(&self) -> Field {
        self.shared.field
    }

    /// The variable names, in the ring's variable order.
    pub fn names(&self) -> &[String] {
        &self.shared.names
    }

    /// The monomial order.
    pub fn order(&self) -> MonomialOrder {
        self.shared.order
    }

    pub(super) fn width(&self) -> usize {
        self.shared.names.len()
    }

    pub(super) fn element(&self, plain: Plain) -> RingElement {
        RingElement {
            ring: self.clone(),
            plain,
        }
    }

    pub(super) fn position(&self, name: &str) -> Result<usize, PolynomialRingError> {
        self.shared
            .names
            .iter()
            .position(|declared| declared == name)
            .ok_or_else(|| PolynomialRingError::UnknownVariable(name.to_string()))
    }

    fn run(&self, operation: Operation) -> Result<RingElement, PolynomialRingError> {
        let job = ElementJob {
            ring: &self.shared,
            operation,
        };
        Ok(self.element(with_ring(self.shared.field, self.width(), job)??))
    }

    /// The element `text` names, in the ring's variables.
    pub fn parse(&self, text: &str) -> Result<RingElement, PolynomialRingError> {
        self.run(Operation::Parse(text))
    }

    /// Zero.
    pub fn zero(&self) -> RingElement {
        self.element(Plain::default())
    }

    /// The image of the integer `value`.
    pub fn constant(&self, value: u64) -> Result<RingElement, PolynomialRingError> {
        self.run(Operation::Constant(value))
    }

    /// The variable `name`.
    pub fn variable(&self, name: &str) -> Result<RingElement, PolynomialRingError> {
        let mut exponents = vec![0; self.width()];
        exponents[self.position(name)?] = 1;
        Ok(self.element(Plain {
            terms: vec![(exponents, vec![1])],
        }))
    }
}

/// An element of a [`PolynomialRing`]: the ring, and the polynomial as exponent vectors and
/// canonical residues.
///
/// It holds no field element, so it outlives any change of the runtime modulus, and elements of
/// rings over two primes coexist. Arithmetic converts to the const-generic polynomial and back on
/// every operation; a loop belongs on [`MultivariatePolynomial`] inside one
/// [`RingJob`](super::RingJob).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RingElement {
    pub(super) ring: PolynomialRing,
    pub(super) plain: Plain,
}

/// `limbs`, a little-endian integer, in decimal.
fn decimal(limbs: &[u64]) -> String {
    const CHUNK: u128 = 10_000_000_000_000_000_000;
    let mut limbs = limbs.to_vec();
    let mut chunks = Vec::new();
    loop {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        if limbs.is_empty() {
            break;
        }
        let mut remainder = 0u128;
        for limb in limbs.iter_mut().rev() {
            let current = (remainder << 64) | u128::from(*limb);
            *limb = (current / CHUNK) as u64;
            remainder = current % CHUNK;
        }
        chunks.push(remainder as u64);
    }
    let Some(leading) = chunks.pop() else {
        return "0".into();
    };
    let mut text = leading.to_string();
    for chunk in chunks.iter().rev() {
        write!(text, "{chunk:019}").expect("writing to a String");
    }
    text
}

/// The text [`polynomial_to_string`](crate::grobner::differential::polynomial_to_string) writes:
/// terms descending under the ring's order, joined by `+`, residues in `[0, p)`.
impl fmt::Display for RingElement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.plain.terms.is_empty() {
            return f.write_str("0");
        }
        for (at, (exponents, residue)) in self.plain.terms.iter().enumerate() {
            if at > 0 {
                f.write_str("+")?;
            }
            let constant = exponents.iter().all(|e| *e == 0);
            if constant || residue.as_slice() != [1] {
                f.write_str(&decimal(residue))?;
                if constant {
                    continue;
                }
                f.write_str("*")?;
            }
            let mut first = true;
            for (name, &exponent) in self.ring.shared.names.iter().zip(exponents) {
                if exponent == 0 {
                    continue;
                }
                if !first {
                    f.write_str("*")?;
                }
                first = false;
                f.write_str(name)?;
                if exponent > 1 {
                    write!(f, "^{exponent}")?;
                }
            }
        }
        Ok(())
    }
}

impl RingElement {
    /// The ring this element belongs to.
    pub fn ring(&self) -> &PolynomialRing {
        &self.ring
    }

    /// Whether this is zero.
    pub fn is_zero(&self) -> bool {
        self.plain.terms.is_empty()
    }

    /// Whether this is a constant, zero included.
    pub fn is_constant(&self) -> bool {
        self.plain
            .terms
            .iter()
            .all(|(exponents, _)| exponents.iter().all(|e| *e == 0))
    }

    /// The terms, descending under the ring's order: each an exponent vector and its
    /// coefficient's residue in `[0, p)` as little-endian 64-bit limbs.
    pub fn terms(&self) -> impl Iterator<Item = (&[u32], &[u64])> {
        self.plain
            .terms
            .iter()
            .map(|(exponents, residue)| (exponents.as_slice(), residue.as_slice()))
    }

    /// The total degree, and `None` for zero.
    pub fn total_degree(&self) -> Option<u64> {
        self.plain
            .terms
            .iter()
            .map(|(exponents, _)| exponents.iter().map(|e| u64::from(*e)).sum())
            .max()
    }

    /// The leading term under the ring's order, and `None` for zero.
    pub fn leading_term(&self) -> Option<RingElement> {
        let leading = self.plain.terms.first()?.clone();
        Some(self.ring.element(Plain {
            terms: vec![leading],
        }))
    }

    pub(super) fn of(&self, ring: &PolynomialRing) -> Result<&Plain, PolynomialRingError> {
        if self.ring == *ring {
            Ok(&self.plain)
        } else {
            Err(PolynomialRingError::DifferentRings)
        }
    }

    /// `self + other`.
    ///
    /// # Errors
    /// [`PolynomialRingError::DifferentRings`], as for every operation on two elements.
    pub fn add(&self, other: &Self) -> Result<Self, PolynomialRingError> {
        let other = other.of(&self.ring)?;
        self.ring.run(Operation::Add(&self.plain, other))
    }

    /// `self - other`.
    pub fn sub(&self, other: &Self) -> Result<Self, PolynomialRingError> {
        let other = other.of(&self.ring)?;
        self.ring.run(Operation::Sub(&self.plain, other))
    }

    /// `self * other`.
    pub fn mul(&self, other: &Self) -> Result<Self, PolynomialRingError> {
        let other = other.of(&self.ring)?;
        self.ring.run(Operation::Mul(&self.plain, other))
    }

    /// `-self`.
    pub fn neg(&self) -> Result<Self, PolynomialRingError> {
        self.ring.run(Operation::Neg(&self.plain))
    }

    /// `self^exponent`, and one for an exponent of zero.
    pub fn pow(&self, exponent: u32) -> Result<Self, PolynomialRingError> {
        self.ring.run(Operation::Pow(&self.plain, exponent))
    }

    /// This polynomial with `value` in place of the variable `name`.
    pub fn substitute(&self, name: &str, value: &Self) -> Result<Self, PolynomialRingError> {
        let variable = self.ring.position(name)?;
        let value = value.of(&self.ring)?;
        self.ring
            .run(Operation::Substitute(&self.plain, variable, value))
    }

    /// The value at `point`, one constant of the ring for each variable, as a constant.
    ///
    /// # Errors
    /// [`PolynomialRingError::PointLength`] and [`PolynomialRingError::NotConstant`] for a point
    /// that is not one.
    pub fn evaluate(&self, point: &[Self]) -> Result<Self, PolynomialRingError> {
        if point.len() != self.ring.width() {
            return Err(PolynomialRingError::PointLength {
                expected: self.ring.width(),
                found: point.len(),
            });
        }
        let mut coordinates = Vec::with_capacity(point.len());
        for coordinate in point {
            let plain = coordinate.of(&self.ring)?;
            if !coordinate.is_constant() {
                return Err(PolynomialRingError::NotConstant);
            }
            coordinates.push(plain.terms.first().map_or(&[][..], |(_, r)| r.as_slice()));
        }
        self.ring
            .run(Operation::Evaluate(&self.plain, &coordinates))
    }
}

/// An operation whose answer is one element.
enum Operation<'a> {
    Parse(&'a str),
    Constant(u64),
    Add(&'a Plain, &'a Plain),
    Sub(&'a Plain, &'a Plain),
    Mul(&'a Plain, &'a Plain),
    Neg(&'a Plain),
    Pow(&'a Plain, u32),
    Substitute(&'a Plain, usize, &'a Plain),
    Evaluate(&'a Plain, &'a [&'a [u64]]),
}

/// One job for every element operation, so that each (field, width) compiles one function.
struct ElementJob<'a> {
    ring: &'a Shared,
    operation: Operation<'a>,
}

impl RingJob for ElementJob<'_> {
    type Output = Result<Plain, PolynomialRingError>;

    fn run<const N: usize, const M: usize, F: KnownOrder>(self) -> Self::Output {
        type P<const N: usize, F> = MultivariatePolynomial<N, F>;
        let constant = |c: F| P::<N, F>::new(&[(Monomial::new(&[0; N]), c)]);
        let answer: P<N, F> = match self.operation {
            Operation::Parse(text) => P::parse(text, self.ring.names::<N>()).map_err(|error| {
                PolynomialRingError::Parse {
                    text: text.to_string(),
                    message: error.to_string(),
                }
            })?,
            Operation::Constant(value) => constant(F::new(value)),
            Operation::Add(a, b) => lift::<N, F>(a) + lift(b),
            Operation::Sub(a, b) => lift::<N, F>(a) - lift(b),
            Operation::Mul(a, b) => lift::<N, F>(a) * lift(b),
            Operation::Neg(a) => P::zero() - lift::<N, F>(a),
            Operation::Pow(a, exponent) => {
                let mut square = lift::<N, F>(a);
                let mut power = P::one();
                let mut left = exponent;
                while left > 0 {
                    if left & 1 == 1 {
                        power = &power * &square;
                    }
                    left >>= 1;
                    if left > 0 {
                        square = &square * &square;
                    }
                }
                power
            }
            Operation::Substitute(a, variable, value) => {
                let substitutions: [P<N, F>; N] = std::array::from_fn(|i| {
                    if i == variable {
                        lift(value)
                    } else {
                        let mut exponents = [0; N];
                        exponents[i] = 1;
                        P::new(&[(Monomial::new(&exponents), F::ONE)])
                    }
                });
                lift::<N, F>(a).compose(&substitutions)
            }
            Operation::Evaluate(a, point) => {
                let point: Vec<F> = point.iter().map(|c| integer_image(c)).collect();
                constant(lift::<N, F>(a).eval(&point))
            }
        };
        Ok(lower(&answer, self.ring.order))
    }
}
