//! Ideals of a [`PolynomialRing`] (#2393): each operation one job for the dispatch that calls
//! the library's existing entry point.

use rand::rngs::OsRng;

use super::ring::{lift, lower, Plain, PolynomialRing, PolynomialRingError, Residue, Shared};
use super::{with_ring, RingElement, RingJob, ServedField};
use crate::grobner::{
    affine_hilbert_series, f4_with_options, ideal_contains, ideal_quotient, intersect,
    krull_dimension, radical_zero_dimensional, saturate, solve_zero_dimensional_with_options,
    F4Options, HilbertSeries, RadicalOptions, SolveOptions,
};
use crate::{BlockOrder, BlockOrderKind, Monomial, MonomialOrder, MultivariatePolynomial};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// The limits an ideal's operations run under, each the options of the entry point it calls.
#[derive(Clone, Debug, Default)]
pub struct IdealOptions {
    /// For every Gröbner basis but the radical's and the solver's.
    pub f4: F4Options,
    /// For [`RingIdeal::radical`].
    pub radical: RadicalOptions,
    /// For [`RingIdeal::solve`].
    pub solve: SolveOptions,
}

/// The ideal a list of a ring's elements generates.
///
/// It is its generators: nothing is computed until an operation is asked for, and an operation
/// that answers with an ideal answers with generators, which are a Gröbner basis under the
/// ring's order where the entry point computes one. [`groebner_basis`](Self::groebner_basis) is
/// the reduced basis under the ring's order.
///
/// ```
/// use zeebra::runtime_ring::{Field, PolynomialRing};
/// use zeebra::MonomialOrder;
///
/// let ring = PolynomialRing::new(Field::Prime(101), &["x", "y"], MonomialOrder::Lexicographic)?;
/// let ideal = ring.ideal(&[ring.parse("x^2 + y^2 - 2")?, ring.parse("x - y")?])?;
/// let basis: Vec<String> = ideal.groebner_basis()?.iter().map(|g| g.to_string()).collect();
/// assert_eq!(basis, ["x+100*y", "y^2+100"]);
/// assert_eq!(ideal.dimension()?, Some(0));
/// assert_eq!(ideal.solve()?.len(), 2);
/// # Ok::<(), zeebra::runtime_ring::PolynomialRingError>(())
/// ```
#[derive(Clone, Debug)]
pub struct RingIdeal {
    ring: PolynomialRing,
    generators: Vec<Plain>,
    options: IdealOptions,
}

impl PolynomialRing {
    /// The ideal `generators` span.
    ///
    /// # Errors
    /// [`PolynomialRingError::DifferentRings`] for a generator of another ring.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn ideal(&self, generators: &[RingElement]) -> Result<RingIdeal, PolynomialRingError> {
        let generators = generators
            .iter()
            .map(|g| g.of(self).cloned())
            .collect::<Result<_, _>>()?;
        Ok(self.ideal_of(generators, IdealOptions::default()))
    }

    #[cfg_attr(not(debug_assertions), inline)]
    fn ideal_of(&self, generators: Vec<Plain>, options: IdealOptions) -> RingIdeal {
        RingIdeal {
            ring: self.clone(),
            generators,
            options,
        }
    }
}

/// What an operation on an ideal answers with.
enum Answer {
    Basis(Vec<Plain>),
    Element(Plain),
    Flag(bool),
    Dimension(Option<usize>),
    Series(HilbertSeries),
    Points(Vec<Vec<Residue>>),
}

enum Operation<'a> {
    GroebnerBasis,
    NormalForm(&'a Plain),
    Contains(&'a Plain),
    /// The positions of the variables to eliminate.
    Eliminate(&'a [usize]),
    Saturate(&'a Plain),
    Quotient(&'a Plain),
    Intersect(&'a [Plain]),
    Dimension,
    HilbertSeries {
        affine: bool,
    },
    Radical,
    Solve,
}

/// One job for every ideal operation, so that each (field, width) compiles one function.
struct IdealJob<'a> {
    ring: &'a Shared,
    generators: &'a [Plain],
    options: &'a IdealOptions,
    operation: Operation<'a>,
}

fn lifted<const N: usize, F: ServedField>(plain: &[Plain]) -> Vec<MultivariatePolynomial<N, F>> {
    plain.iter().map(lift).collect()
}

/// `polynomial` with variable `i` renamed to variable `to[i]`.
fn renamed<const N: usize, F: ServedField>(
    polynomial: &MultivariatePolynomial<N, F>,
    to: &[usize],
) -> MultivariatePolynomial<N, F> {
    let terms: Vec<(Monomial<N>, F)> = polynomial
        .terms()
        .iter()
        .map(|(monomial, coefficient)| {
            let mut exponents = [0; N];
            for (from, exponent) in monomial.exponents().iter().enumerate() {
                exponents[to[from]] = *exponent;
            }
            (Monomial::new(&exponents), *coefficient)
        })
        .collect();
    MultivariatePolynomial::new(&terms)
}

/// Generators of `⟨system⟩ ∩ k[the variables not in eliminated]`, in the ring of `system`.
///
/// The library's `eliminate::<N, K, _>` answers in a ring of `K` variables, which would need
/// every pair `(N, K)` compiled. This is its construction at the one width: with the eliminated
/// variables moved to the front, the elements of the reduced basis under the two-block order
/// that hold none of them generate the elimination ideal.
fn eliminate<const N: usize, F: ServedField>(
    system: &[MultivariatePolynomial<N, F>],
    eliminated: &[usize],
    options: &F4Options,
) -> Result<Vec<MultivariatePolynomial<N, F>>, PolynomialRingError> {
    let split = eliminated.len();
    // `front[i]` is the variable that sits at position `i` once the eliminated ones lead.
    let mut front = eliminated.to_vec();
    front.extend((0..N).filter(|v| !eliminated.contains(v)));
    let mut to_front = [0; N];
    for (position, variable) in front.iter().enumerate() {
        to_front[*variable] = position;
    }
    let moved: Vec<_> = system.iter().map(|p| renamed(p, &to_front)).collect();
    let grevlex = BlockOrderKind::GradedReverseLexicographic;
    // With either block empty the order is grevlex itself.
    let order =
        BlockOrder::checked(N, split, grevlex, grevlex).map_or(GREVLEX, MonomialOrder::Block);
    let (basis, _) = f4_with_options(&moved, order, options)?;
    Ok(basis
        .iter()
        .filter(|p| {
            p.terms()
                .keys()
                .all(|m| m.exponents()[..split].iter().all(|e| *e == 0))
        })
        .map(|p| renamed(p, &front))
        .collect())
}

impl RingJob for IdealJob<'_> {
    type Output = Result<Answer, PolynomialRingError>;

    fn run<const N: usize, const M: usize, F: ServedField>(self) -> Self::Output {
        let order = self.ring.order;
        let f4 = &self.options.f4;
        let system = lifted::<N, F>(self.generators);
        let basis = |polynomials: Vec<MultivariatePolynomial<N, F>>| {
            Answer::Basis(polynomials.iter().map(|p| lower(p, order)).collect())
        };
        // The invariants are read off leading terms under a degree order, whatever the ring's.
        let graded = || Ok::<_, PolynomialRingError>(f4_with_options(&system, GREVLEX, f4)?.0);
        Ok(match self.operation {
            Operation::GroebnerBasis => basis(f4_with_options(&system, order, f4)?.0),
            Operation::NormalForm(f) => {
                let divisors = f4_with_options(&system, order, f4)?.0;
                Answer::Element(lower(&lift::<N, F>(f).normal_form(&divisors, order), order))
            }
            Operation::Contains(f) => Answer::Flag(ideal_contains(&system, &lift(f), f4)?),
            Operation::Eliminate(eliminated) => basis(eliminate(&system, eliminated, f4)?),
            Operation::Saturate(g) => basis(saturate::<N, M, F>(&system, &lift(g), order, f4)?),
            Operation::Quotient(g) => {
                basis(ideal_quotient::<N, M, F>(&system, &lift(g), order, f4)?)
            }
            Operation::Intersect(other) => {
                basis(intersect::<N, M, F>(&system, &lifted(other), order, f4)?)
            }
            Operation::Dimension => Answer::Dimension(krull_dimension(&graded()?, GREVLEX)),
            Operation::HilbertSeries { affine: false } => {
                Answer::Series(HilbertSeries::of_basis(&graded()?, GREVLEX)?)
            }
            Operation::HilbertSeries { affine: true } => {
                Answer::Series(affine_hilbert_series(&graded()?, GREVLEX)?)
            }
            Operation::Radical => basis(radical_zero_dimensional(
                &system,
                order,
                &self.options.radical,
            )?),
            // The draws choose the route and never the points, so the source is not the caller's.
            Operation::Solve => {
                let (points, _) =
                    solve_zero_dimensional_with_options(&system, &mut OsRng, &self.options.solve)?;
                Answer::Points(
                    points
                        .iter()
                        .map(|point| point.iter().map(F::to_words).collect())
                        .collect(),
                )
            }
        })
    }
}

impl RingIdeal {
    /// The ring this ideal is in.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn ring(&self) -> &PolynomialRing {
        &self.ring
    }

    /// The generators, as given or as the operation that made this ideal returned them.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn generators(&self) -> Vec<RingElement> {
        self.elements(self.generators.clone())
    }

    /// This ideal under other limits. Ideals made from it keep them.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn with_options(mut self, options: IdealOptions) -> Self {
        self.options = options;
        self
    }

    #[cfg_attr(not(debug_assertions), inline)]
    fn elements(&self, plain: Vec<Plain>) -> Vec<RingElement> {
        plain.into_iter().map(|p| self.ring.element(p)).collect()
    }

    #[cfg_attr(not(debug_assertions), inline)]
    fn run(&self, operation: Operation) -> Result<Answer, PolynomialRingError> {
        let job = IdealJob {
            ring: &self.ring.shared,
            generators: &self.generators,
            options: &self.options,
            operation,
        };
        with_ring(self.ring.field(), self.ring.width(), job)?
    }

    #[cfg_attr(not(debug_assertions), inline)]
    fn basis(&self, operation: Operation) -> Result<Vec<Plain>, PolynomialRingError> {
        match self.run(operation)? {
            Answer::Basis(basis) => Ok(basis),
            _ => unreachable!("the operation answers with a basis"),
        }
    }

    #[cfg_attr(not(debug_assertions), inline)]
    fn ideal(&self, operation: Operation) -> Result<Self, PolynomialRingError> {
        Ok(self
            .ring
            .ideal_of(self.basis(operation)?, self.options.clone()))
    }

    /// The reduced Gröbner basis under the ring's order.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn groebner_basis(&self) -> Result<Vec<RingElement>, PolynomialRingError> {
        Ok(self.elements(self.basis(Operation::GroebnerBasis)?))
    }

    /// The remainder of `f` on division by the reduced Gröbner basis under the ring's order: the
    /// canonical representative of `f` modulo the ideal.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn normal_form(&self, f: &RingElement) -> Result<RingElement, PolynomialRingError> {
        match self.run(Operation::NormalForm(f.of(&self.ring)?))? {
            Answer::Element(remainder) => Ok(self.ring.element(remainder)),
            _ => unreachable!("a normal form is an element"),
        }
    }

    /// Whether `f` is in the ideal.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn contains(&self, f: &RingElement) -> Result<bool, PolynomialRingError> {
        match self.run(Operation::Contains(f.of(&self.ring)?))? {
            Answer::Flag(flag) => Ok(flag),
            _ => unreachable!("membership is a flag"),
        }
    }

    /// The ideal's elements that hold none of `variables`, as an ideal of the same ring whose
    /// generators hold none of them.
    ///
    /// # Errors
    /// [`PolynomialRingError::UnknownVariable`] and [`PolynomialRingError::RepeatedVariable`].
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn eliminate(&self, variables: &[&str]) -> Result<Self, PolynomialRingError> {
        let mut eliminated = Vec::with_capacity(variables.len());
        for name in variables {
            let position = self.ring.position(name)?;
            if eliminated.contains(&position) {
                return Err(PolynomialRingError::RepeatedVariable(name.to_string()));
            }
            eliminated.push(position);
        }
        self.ideal(Operation::Eliminate(&eliminated))
    }

    /// `I : g^∞`.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn saturate(&self, g: &RingElement) -> Result<Self, PolynomialRingError> {
        self.ideal(Operation::Saturate(g.of(&self.ring)?))
    }

    /// `I : g`.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn quotient(&self, g: &RingElement) -> Result<Self, PolynomialRingError> {
        self.ideal(Operation::Quotient(g.of(&self.ring)?))
    }

    /// `I ∩ J`.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn intersect(&self, other: &Self) -> Result<Self, PolynomialRingError> {
        if other.ring != self.ring {
            return Err(PolynomialRingError::DifferentRings);
        }
        self.ideal(Operation::Intersect(&other.generators))
    }

    /// The Krull dimension of the quotient, and `None` for the unit ideal.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn dimension(&self) -> Result<Option<usize>, PolynomialRingError> {
        match self.run(Operation::Dimension)? {
            Answer::Dimension(dimension) => Ok(dimension),
            _ => unreachable!("a dimension"),
        }
    }

    #[cfg_attr(not(debug_assertions), inline)]
    fn series(&self, affine: bool) -> Result<HilbertSeries, PolynomialRingError> {
        match self.run(Operation::HilbertSeries { affine })? {
            Answer::Series(series) => Ok(series),
            _ => unreachable!("a series"),
        }
    }

    /// The Hilbert series of the ideal's leading terms under grevlex, which is the ideal's own
    /// when it is homogeneous.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn hilbert_series(&self) -> Result<HilbertSeries, PolynomialRingError> {
        self.series(false)
    }

    /// The Hilbert series of the ideal's homogenization: its affine Hilbert function, summed.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn affine_hilbert_series(&self) -> Result<HilbertSeries, PolynomialRingError> {
        self.series(true)
    }

    /// `√I`, for a zero-dimensional ideal.
    ///
    /// # Errors
    /// [`PolynomialRingError::Radical`], which says so when the ideal is not zero-dimensional.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn radical(&self) -> Result<Self, PolynomialRingError> {
        self.ideal(Operation::Radical)
    }

    /// Every point of the ideal's variety with coordinates in the coefficient field, each a
    /// constant of the ring for each variable. The order of the points is unspecified.
    ///
    /// # Errors
    /// [`PolynomialRingError::Solve`], which says so when the ideal is not zero-dimensional.
    #[cfg_attr(not(debug_assertions), inline)]
    pub fn solve(&self) -> Result<Vec<Vec<RingElement>>, PolynomialRingError> {
        let Answer::Points(points) = self.run(Operation::Solve)? else {
            unreachable!("solving answers with points")
        };
        Ok(points
            .into_iter()
            .map(|point| {
                point
                    .into_iter()
                    .map(|residue| {
                        let terms = if residue.is_empty() {
                            Vec::new()
                        } else {
                            vec![(vec![0; self.ring.width()], residue)]
                        };
                        self.ring.element(Plain { terms })
                    })
                    .collect()
            })
            .collect())
    }
}
