//! `PolynomialRing` and `RingElement` (#2393): a ring whose field, variable names and order are
//! values, as a wrapper over the const-generic types.
//!
//! An element is plain data, exponent vectors and canonical residues, and never a field element:
//! it outlives a change of the runtime modulus, and elements over two primes coexist. Every
//! operation that needs the field is one job for the dispatch, which converts on the way in and
//! on the way out.
//!
//! **Every method of the façade is `#[cfg_attr(not(debug_assertions), inline)]`, here and in
//! `ideal.rs`, and has to stay so.** A job is compiled at every (field, width) pair the dispatch
//! serves, in the crate that names it. A method that is not generic and not inline is compiled
//! into this crate, and its job with it, so the library carries the engines at every pair.
//!
//! - An unoptimized build shares instantiations across crates, so that copy is the only one:
//!   every test and doctest that uses a ring links to it. Inline there, each of them would
//!   compile the engines again, 8.7 GiB and 100 seconds for one doctest that takes an ideal.
//! - An optimized build shares none. A crate with jobs of its own carried the engines twice,
//!   which was 46% of the Python wheel (#2420). Inline there, a method is compiled where it is
//!   called, beside the caller's own jobs.
//!
//! `debug_assertions` stands for "unoptimized": no profile of this repository sets one without
//! the other. `tests/runtime_ring.rs` checks the attribute.

use std::fmt::{self, Write};
use std::sync::Arc;

use super::extension::{is_a_sum, parse_expression, write_in_generator};
use super::{with_ring, Field, RingError, RingJob, ServedField};
use crate::grobner::{
    AffineHilbertError, F4Error, HilbertError, IdealOperationError, RadicalError, SolveError,
};
use crate::{conway_polynomial_coefficients, Monomial, MonomialOrder, MultivariatePolynomial};

/// A coefficient as [`ServedField::to_words`] gives it: over a prime field the residue's
/// little-endian limbs, over an extension its coefficients over the generator. Zero is the empty
/// list.
pub(super) type Residue = Vec<u64>;

/// A polynomial as data: its terms, descending under the ring's order, each an exponent vector
/// and a nonzero residue.
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub(super) struct Plain {
    pub(super) terms: Vec<(Vec<u32>, Residue)>,
}

/// The polynomial `plain` is, over `F`.
pub(super) fn lift<const N: usize, F: ServedField>(plain: &Plain) -> MultivariatePolynomial<N, F> {
    let terms: Vec<(Monomial<N>, F)> = plain
        .terms
        .iter()
        .map(|(exponents, residue)| (Monomial::new(exponents), F::from_words(residue)))
        .collect();
    MultivariatePolynomial::new(&terms)
}

/// `polynomial` as data, its terms descending under `order`.
pub(super) fn lower<const N: usize, F: ServedField>(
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
                coefficients[at].to_words(),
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
    /// The ring already has a variable of this name, or it is the generator's.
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
    /// A generator asked of, or named for, a ring over a prime field.
    NoGenerator,
    /// No map this crate knows carries the element's field into the ring's.
    NoEmbedding,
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
            Self::NoGenerator => f.write_str("a prime field has no generator"),
            Self::NoEmbedding => f.write_str(
                "no embedding: the fields must share a characteristic, the degree of one divide \
                 the other's, and both moduli be Conway polynomials",
            ),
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
    /// The name of the field's generator, over an extension.
    pub(super) generator: Option<String>,
    pub(super) names: Vec<String>,
    pub(super) order: MonomialOrder,
}

impl Shared {
    pub(super) fn names<const N: usize>(&self) -> [&str; N] {
        std::array::from_fn(|i| self.names[i].as_str())
    }
}

/// A polynomial ring `GF(q)[names]` under a monomial order, all three chosen at run time.
///
/// A handle: cloning it is cheap, and two rings are equal when their field, names, order and
/// generator name are.
///
/// Over a [`Field::Extension`] a coefficient is a polynomial in the field's generator, which has
/// a name of its own (`a` unless [`Self::with_generator`] says otherwise): elements parse and
/// print as `(a^2+2*a+1)*x*y+a*x+3`.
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

    fn run<const N: usize, const M: usize, F: ServedField>(self) {}
}

impl PolynomialRing {
    /// `GF(field)[names]` under `order`. Over an extension the generator is named `a`.
    ///
    /// # Errors
    /// [`PolynomialRingError::Name`] for a malformed or repeated name,
    /// [`PolynomialRingError::Ring`] for a width the field is not served at, a modulus that is
    /// not prime or an extension that is not a field, and [`PolynomialRingError::Order`] for a
    /// block or weighted order of another width.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn new(
        field: Field,
        names: &[&str],
        order: MonomialOrder,
    ) -> Result<Self, PolynomialRingError> {
        let generator = matches!(field, Field::Extension { .. }).then_some("a");
        Self::build(field, generator, names, order)
    }

    /// [`Self::new`] over an extension field, with the field's generator named `generator`.
    ///
    /// # Errors
    /// As [`Self::new`], with the generator's name held to the rules of a variable's and
    /// distinct from every variable; and [`PolynomialRingError::NoGenerator`] over a prime field.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn with_generator(
        field: Field,
        generator: &str,
        names: &[&str],
        order: MonomialOrder,
    ) -> Result<Self, PolynomialRingError> {
        if !matches!(field, Field::Extension { .. }) {
            return Err(PolynomialRingError::NoGenerator);
        }
        Self::build(field, Some(generator), names, order)
    }

    #[cfg_attr(not(debug_assertions), inline)]
    fn build(
        field: Field,
        generator: Option<&str>,
        names: &[&str],
        order: MonomialOrder,
    ) -> Result<Self, PolynomialRingError> {
        // The generator first, so that a variable of its name is the one reported.
        let all: Vec<&str> = generator.iter().chain(names).copied().collect();
        for (at, name) in all.iter().enumerate() {
            let problem = if !is_a_name(name) {
                NameProblem::Malformed
            } else if all[..at].contains(name) {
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
                generator: generator.map(str::to_string),
                names: names.iter().map(|name| name.to_string()).collect(),
                order,
            }),
        })
    }

    /// The coefficient field.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn field(&self) -> Field {
        self.shared.field
    }

    /// The variable names, in the ring's variable order.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn names(&self) -> &[String] {
        &self.shared.names
    }

    /// The monomial order.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn order(&self) -> MonomialOrder {
        self.shared.order
    }

    /// The name of the field's generator, over an extension.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn generator_name(&self) -> Option<&str> {
        self.shared.generator.as_deref()
    }

    #[cfg_attr(not(debug_assertions), inline)]
    pub(super) fn width(&self) -> usize {
        self.shared.names.len()
    }

    #[cfg_attr(not(debug_assertions), inline)]
    pub(super) fn element(&self, plain: Plain) -> RingElement {
        RingElement {
            ring: self.clone(),
            plain,
        }
    }

    #[cfg_attr(not(debug_assertions), inline)]
    pub(super) fn position(&self, name: &str) -> Result<usize, PolynomialRingError> {
        self.shared
            .names
            .iter()
            .position(|declared| declared == name)
            .ok_or_else(|| PolynomialRingError::UnknownVariable(name.to_string()))
    }

    #[cfg_attr(not(debug_assertions), inline)]
    fn run(&self, operation: Operation) -> Result<RingElement, PolynomialRingError> {
        let job = ElementJob {
            ring: &self.shared,
            operation,
        };
        Ok(self.element(with_ring(self.shared.field, self.width(), job)??))
    }

    /// The element `text` names, in the ring's variables.
    ///
    /// Sums, differences and products of integers, variables, powers by a non-negative integer
    /// and sums in parentheses: `(x + 1)^2*(y - 3)`. An integer is its image in the field. Over
    /// an extension the generator's name is the generator, so a coefficient may be any
    /// expression in it: `(a^2 + 1)*x - a`.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn parse(&self, text: &str) -> Result<RingElement, PolynomialRingError> {
        self.run(Operation::Parse(text))
    }

    /// Zero.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn zero(&self) -> RingElement {
        self.element(Plain::default())
    }

    /// The image of the integer `value`.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn constant(&self, value: u64) -> Result<RingElement, PolynomialRingError> {
        self.run(Operation::Constant(value))
    }

    /// The field's generator, as a constant of the ring.
    ///
    /// # Errors
    /// [`PolynomialRingError::NoGenerator`] over a prime field.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn generator(&self) -> Result<RingElement, PolynomialRingError> {
        let name = self
            .generator_name()
            .ok_or(PolynomialRingError::NoGenerator)?;
        self.parse(name)
    }

    /// The image of `element`, of a ring with this ring's variables and order over a subfield,
    /// under the embedding of that subfield.
    ///
    /// The prime field `GF(p)` embeds in every `GF(p^k)`. `GF(p^d)` embeds in `GF(p^k)` when `d`
    /// divides `k` and both moduli are Conway polynomials, by the map that makes Conway
    /// polynomials compatible: the generator of the smaller field goes to the power
    /// `(p^k - 1) / (p^d - 1)` of the larger one's. An element of this ring is returned as it is.
    ///
    /// # Errors
    /// [`PolynomialRingError::DifferentRings`] for other variables or another order, and
    /// [`PolynomialRingError::NoEmbedding`] for a pair of fields with no such map.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn embed(&self, element: &RingElement) -> Result<RingElement, PolynomialRingError> {
        if element.ring == *self {
            return Ok(element.clone());
        }
        let source = &element.ring.shared;
        if source.names != self.shared.names || source.order != self.shared.order {
            return Err(PolynomialRingError::DifferentRings);
        }
        let Field::Extension { p, k, .. } = self.shared.field else {
            return Err(PolynomialRingError::NoEmbedding);
        };
        let conway = |field: &Field, degree: u8| {
            field.extension_modulus()
                == conway_polynomial_coefficients(u64::from(p), u32::from(degree))
        };
        let subfield = match source.field {
            Field::Prime(q) if q == p => None,
            Field::Extension { p: q, k: d, .. }
                if q == p
                    && d != 0
                    && k % d == 0
                    && conway(&source.field, d)
                    && conway(&self.shared.field, k) =>
            {
                Some((u128::from(p).pow(u32::from(d)), k / d))
            }
            _ => return Err(PolynomialRingError::NoEmbedding),
        };
        self.run(Operation::Embed(&element.plain, subfield))
    }

    /// The variable `name`.
    #[cfg_attr(not(debug_assertions), inline)]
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
/// terms descending under the ring's order, joined by `+`, residues in `[0, p)`. Over an
/// extension a coefficient is a polynomial in the generator, highest power first, in parentheses
/// when it is a sum that multiplies a monomial.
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
                match &self.ring.shared.generator {
                    None => f.write_str(&decimal(residue))?,
                    // A sum is one factor of the term only inside parentheses.
                    Some(generator) if !constant && is_a_sum(residue) => {
                        f.write_str("(")?;
                        write_in_generator(f, residue, generator)?;
                        f.write_str(")")?;
                    }
                    Some(generator) => write_in_generator(f, residue, generator)?,
                }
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
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn ring(&self) -> &PolynomialRing {
        &self.ring
    }

    /// Whether this is zero.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn is_zero(&self) -> bool {
        self.plain.terms.is_empty()
    }

    /// Whether this is a constant, zero included.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn is_constant(&self) -> bool {
        self.plain
            .terms
            .iter()
            .all(|(exponents, _)| exponents.iter().all(|e| *e == 0))
    }

    /// The terms, descending under the ring's order: each an exponent vector and its
    /// coefficient's residue in `[0, p)` as little-endian 64-bit limbs.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn terms(&self) -> impl Iterator<Item = (&[u32], &[u64])> {
        self.plain
            .terms
            .iter()
            .map(|(exponents, residue)| (exponents.as_slice(), residue.as_slice()))
    }

    /// The total degree, and `None` for zero.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn total_degree(&self) -> Option<u64> {
        self.plain
            .terms
            .iter()
            .map(|(exponents, _)| exponents.iter().map(|e| u64::from(*e)).sum())
            .max()
    }

    /// The leading term under the ring's order, and `None` for zero.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn leading_term(&self) -> Option<RingElement> {
        let leading = self.plain.terms.first()?.clone();
        Some(self.ring.element(Plain {
            terms: vec![leading],
        }))
    }

    #[cfg_attr(not(debug_assertions), inline)]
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
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn add(&self, other: &Self) -> Result<Self, PolynomialRingError> {
        let other = other.of(&self.ring)?;
        self.ring.run(Operation::Add(&self.plain, other))
    }

    /// `self - other`.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn sub(&self, other: &Self) -> Result<Self, PolynomialRingError> {
        let other = other.of(&self.ring)?;
        self.ring.run(Operation::Sub(&self.plain, other))
    }

    /// `self * other`.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn mul(&self, other: &Self) -> Result<Self, PolynomialRingError> {
        let other = other.of(&self.ring)?;
        self.ring.run(Operation::Mul(&self.plain, other))
    }

    /// `-self`.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn neg(&self) -> Result<Self, PolynomialRingError> {
        self.ring.run(Operation::Neg(&self.plain))
    }

    /// `self^exponent`, and one for an exponent of zero.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn pow(&self, exponent: u32) -> Result<Self, PolynomialRingError> {
        self.ring.run(Operation::Pow(&self.plain, exponent))
    }

    /// This polynomial with `value` in place of the variable `name`.
    #[cfg_attr(not(debug_assertions), inline)]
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
    #[cfg_attr(not(debug_assertions), inline)]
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
    /// The image of an element over a subfield: for `GF(p^d)`, its order `p^d` and the degree
    /// of this field over it, and `None` for the prime field.
    Embed(&'a Plain, Option<(u128, u8)>),
}

/// One job for every element operation, so that each (field, width) compiles one function.
struct ElementJob<'a> {
    ring: &'a Shared,
    operation: Operation<'a>,
}

impl RingJob for ElementJob<'_> {
    type Output = Result<Plain, PolynomialRingError>;

    fn run<const N: usize, const M: usize, F: ServedField>(self) -> Self::Output {
        type P<const N: usize, F> = MultivariatePolynomial<N, F>;
        let constant = |c: F| P::<N, F>::new(&[(Monomial::new(&[0; N]), c)]);
        let answer: P<N, F> = match self.operation {
            Operation::Parse(text) => {
                let names = self.ring.names::<N>();
                let expression = || {
                    let generator = self.ring.generator.as_deref().unwrap_or_default();
                    parse_expression(text, names, generator).map_err(|error| {
                        PolynomialRingError::Parse {
                            text: text.to_string(),
                            message: error.to_string(),
                        }
                    })
                };
                match &self.ring.generator {
                    // `MultivariatePolynomial::parse` reads an integer as an element's index,
                    // which over an extension is not the integer's image.
                    Some(_) => expression()?,
                    // Over a prime field the two agree, and the library's grammar is the one
                    // every other front end reads; the expression grammar adds parentheses.
                    None => match P::parse(text, names) {
                        Ok(polynomial) => polynomial,
                        Err(_) => expression()?,
                    },
                }
            }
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
                let point: Vec<F> = point.iter().map(|c| F::from_words(c)).collect();
                constant(lift::<N, F>(a).eval(&point))
            }
            Operation::Embed(a, subfield) => {
                // The image of the subfield's generator: the product of the conjugates of this
                // field's generator over the subfield, which is its power (p^k - 1) / (p^d - 1).
                let image = subfield.map(|(order, degree)| {
                    let mut conjugate = F::generator().expect("an extension field");
                    let mut product = F::ONE;
                    for _ in 0..degree {
                        product *= conjugate;
                        conjugate = conjugate.pow(order);
                    }
                    product
                });
                let terms: Vec<(Monomial<N>, F)> = a
                    .terms
                    .iter()
                    .map(|(exponents, words)| {
                        let coefficient = match image {
                            // A residue of the prime field, which is one limb below 2^31.
                            None => F::new(words[0]),
                            Some(image) => words
                                .iter()
                                .rev()
                                .fold(F::ZERO, |value, word| value * image + F::new(*word)),
                        };
                        (Monomial::new(exponents), coefficient)
                    })
                    .collect();
                P::new(&terms)
            }
        };
        Ok(lower(&answer, self.ring.order))
    }
}
