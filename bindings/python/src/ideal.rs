//! Ideal operations, dimension and Hilbert series (#2360, #2384, #2389): one generic function over the
//! field and the width, and the dispatch that picks them from a modulus and a variable count.
//!
//! Everything is under grevlex, the order the package's bases are in.

use pyo3::prelude::*;
use rand::rngs::OsRng;
use zeebra::grobner::differential::polynomial_to_string;
use zeebra::grobner::SolveError;
use zeebra::grobner::{
    affine_hilbert_series, classify_ideal, f4_with_options, ideal_contains, ideal_power,
    ideal_product, ideal_quotient, ideal_sum, ideals_equal, intersect, is_grobner_basis, is_proper,
    is_radical_zero_dimensional, is_subideal, krull_dimension, minimal_primes_zero_dimensional,
    primary_decomposition_zero_dimensional, radical_contains, radical_zero_dimensional, saturate,
    AffineHilbertError, F4Error, F4Options, FglmError, HilbertError, HilbertSeries, IdealClass,
    IdealOperationError, PrimaryError, PrimaryOptions, RadicalError, RadicalOptions, SpectralError,
    StopKind,
};
use zeebra::runtime_ring::{
    with_ring, Field, PolynomialRingError, RingError, RingJob, ServedField,
};
use zeebra::{BlockOrder, BlockOrderKind, KnownOrder, MonomialOrder, MultivariatePolynomial};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// The budget keywords an F4 stop can name.
const KEYWORDS: [&str; 4] = [
    "max_matrix_rows",
    "max_matrix_columns",
    "max_live_nonzeros",
    "max_live_bytes",
];

/// What to compute from the ideal `system` generates.
pub enum Operation<'a> {
    /// `I : g^∞`.
    Saturate(&'a str),
    /// `I : g`.
    Quotient(&'a str),
    /// `I ∩ J`.
    Intersect(&'a [String]),
    KrullDimension,
    Classify,
    /// Of the leading terms, or with `affine` of the ideal's homogenization.
    HilbertSeries {
        affine: bool,
    },
    /// The remainder of this polynomial on division by `system` as it stands.
    NormalForm(&'a str),
    /// Whether `system` as it stands is a Gröbner basis.
    IsGroebnerBasis,
    /// `I ∩ k[the other variables]`, the variables to eliminate by name. The answer is printed in
    /// the variables that remain.
    Eliminate(&'a [String]),
    /// Whether this polynomial is in `I`.
    Contains(&'a str),
    /// Whether this polynomial is in `√I`.
    RadicalContains(&'a str),
    /// Whether `I ⊆ J`.
    IsSubideal(&'a [String]),
    /// Whether `I = J`.
    Equal(&'a [String]),
    IsProper,
    /// `I + J`.
    Sum(&'a [String]),
    /// `I·J`.
    Product(&'a [String]),
    /// `I^exponent`.
    Power(u32),
    /// `√I`, for a zero-dimensional `I`.
    Radical,
    /// Whether a zero-dimensional `I` is radical.
    IsRadical,
    /// The primary components of a zero-dimensional `I`.
    PrimaryDecomposition,
    /// The minimal primes of a zero-dimensional `I`.
    MinimalPrimes,
}

pub struct Request<'a> {
    pub variables: &'a [String],
    pub system: &'a [String],
    pub operation: Operation<'a>,
    /// The limits of the radical and of the primary decomposition; `limits.f4` is what every
    /// operation computes its bases under.
    pub limits: &'a PrimaryOptions,
}

/// One primary component: the bases of the primary ideal and of its prime, the multiplicity and
/// the residue degree.
pub type Component = (Vec<String>, Vec<String>, usize, usize);

pub enum Answer {
    Basis(Vec<String>),
    Polynomial(String),
    Dimension(Option<usize>),
    Class(&'static str),
    Series(HilbertSeries),
    Flag(bool),
    Components(Vec<Component>),
    Bases(Vec<Vec<String>>),
}

/// Why there is no answer, as the exception the Python half raises.
pub enum Failure {
    Input(String),
    Unsupported(String),
    /// The operation needs a zero-dimensional ideal.
    PositiveDimensional(String),
    Budget {
        message: String,
        limit: Option<&'static str>,
    },
    Internal(String),
}

impl From<F4Error> for Failure {
    fn from(error: F4Error) -> Self {
        let message = error.to_string();
        match error.stop_kind() {
            StopKind::Time => Self::Budget {
                message,
                limit: Some("time_limit"),
            },
            StopKind::Resource | StopKind::Memory => Self::Budget {
                limit: KEYWORDS
                    .into_iter()
                    .find(|name| *name == error.limit_name()),
                message: format!("{message} ({})", error.limit_name()),
            },
            _ => Self::Internal(message),
        }
    }
}

impl From<IdealOperationError> for Failure {
    fn from(error: IdealOperationError) -> Self {
        match error {
            IdealOperationError::F4(error) => error.into(),
            other => Self::Internal(other.to_string()),
        }
    }
}

impl From<AffineHilbertError> for Failure {
    fn from(error: AffineHilbertError) -> Self {
        match error {
            AffineHilbertError::Hilbert(error) => error.into(),
            other => Self::Internal(other.to_string()),
        }
    }
}

/// The stage of a radical or of a primary decomposition that gave no answer.
enum Stage {
    PositiveDimensional,
    Grobner(F4Error),
    Fglm(FglmError),
    Spectral(SpectralError),
    /// The random elements drawn on one piece ran out.
    Draws,
}

impl Stage {
    fn failure(self, message: String) -> Failure {
        let budget = |limit: Option<&'static str>| Failure::Budget {
            message: match limit {
                Some(limit) => format!("{message} ({limit})"),
                None => message.clone(),
            },
            limit,
        };
        match self {
            Self::PositiveDimensional => Failure::PositiveDimensional(message),
            Self::Grobner(error) => error.into(),
            Self::Fglm(FglmError::QuotientDimensionExceeded { .. })
            | Self::Spectral(SpectralError::DimensionExceeded { .. }) => {
                budget(Some("max_quotient_dimension"))
            }
            Self::Spectral(SpectralError::WorkspaceExceeded { .. }) => {
                budget(Some("max_workspace_bytes"))
            }
            Self::Spectral(SpectralError::WorkExceeded { .. }) => budget(Some("max_work_units")),
            Self::Spectral(SpectralError::DeadlineExceeded) => budget(Some("time_limit")),
            Self::Spectral(SpectralError::InvalidVariable { .. } | SpectralError::SizeOverflow)
            | Self::Fglm(FglmError::NotAGrobnerBasis) => Failure::Internal(message),
            // A limit of the quotient algebra that no keyword raises.
            Self::Fglm(_) => budget(None),
            Self::Draws => budget(Some("max_element_draws")),
        }
    }
}

impl From<RadicalError> for Failure {
    fn from(error: RadicalError) -> Self {
        let stage = match error {
            RadicalError::PositiveDimensional => Stage::PositiveDimensional,
            RadicalError::Grobner(error) => Stage::Grobner(error),
            RadicalError::Fglm(error) => Stage::Fglm(error),
            RadicalError::Spectral(error) => Stage::Spectral(error),
        };
        stage.failure(error.to_string())
    }
}

impl From<PrimaryError> for Failure {
    fn from(error: PrimaryError) -> Self {
        let stage = match error {
            PrimaryError::PositiveDimensional => Stage::PositiveDimensional,
            PrimaryError::Grobner(error) => Stage::Grobner(error),
            PrimaryError::Fglm(error) => Stage::Fglm(error),
            PrimaryError::Spectral(error) => Stage::Spectral(error),
            PrimaryError::NotSeparated { .. } => Stage::Draws,
        };
        stage.failure(error.to_string())
    }
}

impl From<HilbertError> for Failure {
    fn from(error: HilbertError) -> Self {
        match error {
            HilbertError::Overflow => Self::Unsupported(error.to_string()),
            _ => Self::Budget {
                message: error.to_string(),
                limit: None,
            },
        }
    }
}

/// `M` is `N + 1`: saturation, quotient, intersection and radical membership add a variable.
fn run<const N: usize, const M: usize, F: ServedField>(
    request: &Request,
) -> Result<Answer, Failure> {
    let names: Vec<&str> = request.variables.iter().map(String::as_str).collect();
    let names: [&str; N] = names
        .try_into()
        .map_err(|_| Failure::Internal("dispatched at the wrong width".into()))?;
    let parse = |text: &str| {
        MultivariatePolynomial::<N, F>::parse(text, names)
            .map_err(|error| Failure::Input(format!("cannot parse a generator: {text}: {error}")))
    };
    let parsed = |texts: &[String]| -> Result<Vec<MultivariatePolynomial<N, F>>, Failure> {
        texts.iter().map(|text| parse(text)).collect()
    };
    let show = |polynomial: &MultivariatePolynomial<N, F>| {
        polynomial_to_string(polynomial, &names, GREVLEX)
    };
    let shown =
        |basis: Vec<MultivariatePolynomial<N, F>>| Answer::Basis(basis.iter().map(show).collect());
    let texts = |basis: &[MultivariatePolynomial<N, F>]| basis.iter().map(show).collect();
    let options = &request.limits.f4;
    let radical = || RadicalOptions {
        f4: request.limits.f4.clone(),
        fglm: request.limits.fglm,
        spectral: request.limits.spectral,
    };
    let system = parsed(request.system)?;
    let basis = || Ok::<_, Failure>(f4_with_options(&system, GREVLEX, options)?.0);

    Ok(match request.operation {
        Operation::Saturate(by) => {
            shown(saturate::<N, M, F>(&system, &parse(by)?, GREVLEX, options)?)
        }
        Operation::Quotient(by) => shown(ideal_quotient::<N, M, F>(
            &system,
            &parse(by)?,
            GREVLEX,
            options,
        )?),
        Operation::Intersect(second) => shown(intersect::<N, M, F>(
            &system,
            &parsed(second)?,
            GREVLEX,
            options,
        )?),
        Operation::KrullDimension => Answer::Dimension(krull_dimension(&basis()?, GREVLEX)),
        Operation::Classify => Answer::Class(match classify_ideal(&basis()?, GREVLEX) {
            IdealClass::Unit => "unit",
            IdealClass::ZeroDimensional => "zero_dimensional",
            IdealClass::PositiveDimensional => "positive_dimensional",
        }),
        Operation::HilbertSeries { affine: false } => {
            Answer::Series(HilbertSeries::of_basis(&basis()?, GREVLEX)?)
        }
        Operation::HilbertSeries { affine: true } => {
            Answer::Series(affine_hilbert_series(&basis()?, GREVLEX)?)
        }
        Operation::NormalForm(polynomial) => {
            // Dividing by zero removes nothing.
            let divisors: Vec<_> = system.into_iter().filter(|p| !p.is_zero()).collect();
            Answer::Polynomial(show(&parse(polynomial)?.normal_form(&divisors, GREVLEX)))
        }
        Operation::IsGroebnerBasis => Answer::Flag(is_grobner_basis(&system, GREVLEX)),
        Operation::Eliminate(eliminated) => {
            eliminate::<N, F>(request.system, names, eliminated, options)?
        }
        Operation::Contains(polynomial) => {
            Answer::Flag(ideal_contains(&system, &parse(polynomial)?, options)?)
        }
        Operation::RadicalContains(polynomial) => Answer::Flag(radical_contains::<N, M, F>(
            &system,
            &parse(polynomial)?,
            options,
        )?),
        Operation::IsSubideal(second) => {
            Answer::Flag(is_subideal(&system, &parsed(second)?, options)?)
        }
        Operation::Equal(second) => Answer::Flag(ideals_equal(&system, &parsed(second)?, options)?),
        Operation::IsProper => Answer::Flag(is_proper(&system, options)?),
        Operation::Sum(second) => shown(ideal_sum(&system, &parsed(second)?, GREVLEX, options)?),
        Operation::Product(second) => {
            shown(ideal_product(&system, &parsed(second)?, GREVLEX, options)?)
        }
        Operation::Power(exponent) => shown(ideal_power(&system, exponent, GREVLEX, options)?),
        Operation::Radical => shown(radical_zero_dimensional(&system, GREVLEX, &radical())?),
        Operation::IsRadical => Answer::Flag(is_radical_zero_dimensional(&system, &radical())?),
        // The draws choose the route and never the components, so the source is not the caller's.
        Operation::PrimaryDecomposition => Answer::Components(
            primary_decomposition_zero_dimensional(&system, GREVLEX, &mut OsRng, request.limits)?
                .components
                .iter()
                .map(|c| {
                    (
                        texts(&c.primary),
                        texts(&c.prime),
                        c.multiplicity,
                        c.residue_degree,
                    )
                })
                .collect(),
        ),
        Operation::MinimalPrimes => Answer::Bases(
            minimal_primes_zero_dimensional(&system, GREVLEX, &mut OsRng, request.limits)?
                .iter()
                .map(|prime| texts(prime))
                .collect(),
        ),
    })
}

/// `⟨system⟩ ∩ k[the variables not in eliminated]`, as its reduced grevlex basis.
///
/// The library's `eliminate::<N, K, _>` answers in a ring of `K` variables, which would need every
/// pair `(N, K)` compiled. This is its construction at the one width `N`: with the eliminated
/// variables first, the elements of the reduced basis under the two-block order that hold none of
/// them are the reduced grevlex basis of the elimination ideal. Their text names only the
/// variables that remain, so the Python half reads it in that ring.
fn eliminate<const N: usize, F: KnownOrder>(
    system: &[String],
    names: [&str; N],
    eliminated: &[String],
    options: &F4Options,
) -> Result<Answer, Failure> {
    let mut sources = Vec::with_capacity(N);
    for name in eliminated {
        let variable = names
            .iter()
            .position(|declared| declared == name)
            .ok_or_else(|| Failure::Input(format!("{name} is not a variable of the ring")))?;
        if sources.contains(&variable) {
            return Err(Failure::Input(format!("{name} is eliminated twice")));
        }
        sources.push(variable);
    }
    let split = sources.len();
    let kept: Vec<usize> = (0..N).filter(|v| !sources.contains(v)).collect();
    sources.extend(kept);
    let permuted: [&str; N] = std::array::from_fn(|i| names[sources[i]]);
    let generators: Vec<MultivariatePolynomial<N, F>> = system
        .iter()
        .map(|text| {
            MultivariatePolynomial::parse(text, permuted).map_err(|error| {
                Failure::Input(format!("cannot parse a generator: {text}: {error}"))
            })
        })
        .collect::<Result<_, _>>()?;
    let grevlex = BlockOrderKind::GradedReverseLexicographic;
    // With either block empty the order is grevlex itself.
    let order =
        BlockOrder::checked(N, split, grevlex, grevlex).map_or(GREVLEX, MonomialOrder::Block);
    let (basis, _) = f4_with_options(&generators, order, options)?;
    let free_of_the_eliminated = |p: &&MultivariatePolynomial<N, F>| {
        p.terms()
            .keys()
            .all(|m| m.exponents()[..split].iter().all(|&e| e == 0))
    };
    Ok(Answer::Basis(
        basis
            .iter()
            .filter(free_of_the_eliminated)
            .map(|p| polynomial_to_string(p, &permuted, GREVLEX))
            .collect(),
    ))
}

/// [`run`] at the width and field the library's dispatch picks.
struct Run<'a>(&'a Request<'a>);

impl RingJob for Run<'_> {
    type Output = Result<Answer, Failure>;

    fn run<const N: usize, const M: usize, F: ServedField>(self) -> Self::Output {
        run::<N, M, F>(self.0)
    }
}

/// Run `request` over `GF(modulus)`, the modulus in canonical decimal.
///
/// The fields are the solving tasks', less the 64-bit primes compiled at fixed widths.
pub fn dispatch(modulus: &str, request: &Request) -> Result<Answer, Failure> {
    let unsupported = || {
        Failure::Unsupported(format!(
            "GF({modulus}) with {} variables is not served by this operation; see \
             docs/guide/python.md",
            request.variables.len()
        ))
    };
    let field = Field::from_decimal(modulus).ok_or_else(unsupported)?;
    match with_ring(field, request.variables.len(), Run(request)) {
        Ok(answer) => answer,
        Err(RingError::Width { .. }) => Err(unsupported()),
        // A refused modulus.
        Err(error) => Err(Failure::Input(error.to_string())),
    }
}

/// The Hilbert series of a graded quotient ring, `numerator(t) / (1 - t)^variables`.
///
/// `zeebra.hilbert_series` builds one. Every value is exact.
#[pyclass(frozen, eq, module = "zeebra", name = "HilbertSeries")]
#[derive(PartialEq)]
pub struct PyHilbertSeries(pub HilbertSeries);

impl From<PolynomialRingError> for Failure {
    fn from(error: PolynomialRingError) -> Self {
        let message = error.to_string();
        match error {
            PolynomialRingError::Ring(RingError::Width { .. }) => Self::Unsupported(message),
            PolynomialRingError::Grobner(error) => error.into(),
            PolynomialRingError::Operation(error) => error.into(),
            PolynomialRingError::Radical(error) => error.into(),
            PolynomialRingError::Hilbert(error) => error.into(),
            PolynomialRingError::AffineHilbert(error) => error.into(),
            PolynomialRingError::Solve(SolveError::PositiveDimensional) => {
                Self::PositiveDimensional(message)
            }
            PolynomialRingError::Solve(SolveError::Grobner(error)) => error.into(),
            // The solver's other stops are limits of the conversion and of the search, which no
            // keyword raises.
            PolynomialRingError::Solve(_) => Self::Budget {
                message,
                limit: None,
            },
            // What is left says the caller's arguments do not fit the ring.
            _ => Self::Input(message),
        }
    }
}

/// The package's exception for `failure`.
pub fn raise(py: Python<'_>, failure: Failure) -> PyErr {
    let package = py.import("zeebra");
    let exception = |class: &str, message: String| {
        package
            .as_ref()
            .map_err(|error| error.clone_ref(py))
            .and_then(|package| package.getattr(class))
            .and_then(|class| class.call1((message,)))
    };
    let exception = match failure {
        Failure::Input(message) => exception("InputError", message),
        Failure::Unsupported(message) => exception("UnsupportedError", message),
        Failure::PositiveDimensional(message) => exception("PositiveDimensionalError", message),
        Failure::Internal(message) => exception("InternalError", message),
        Failure::Budget { message, limit } => exception("BudgetExceeded", message)
            .and_then(|exception| exception.setattr("limit", limit).map(|()| exception)),
    };
    match exception {
        Ok(exception) => PyErr::from_value(exception),
        Err(error) => error,
    }
}

/// The package's exception for a Hilbert computation that gave no value.
fn raise_hilbert(py: Python<'_>, error: HilbertError) -> PyErr {
    match Failure::from(error) {
        failure @ (Failure::Budget { .. } | Failure::Unsupported(_)) => raise(py, failure),
        Failure::Input(message)
        | Failure::Internal(message)
        | Failure::PositiveDimensional(message) => raise(py, Failure::Internal(message)),
    }
}

#[pymethods]
impl PyHilbertSeries {
    /// The numerator's coefficients, lowest degree first.
    #[getter]
    fn numerator(&self) -> Vec<i128> {
        self.0.numerator().to_vec()
    }

    /// The number of variables: the power of `1 - t` in the denominator.
    #[getter]
    fn variables(&self) -> usize {
        self.0.variables()
    }

    /// The Hilbert function at `degree`: the dimension of that graded piece of the quotient.
    fn function(&self, py: Python<'_>, degree: u64) -> PyResult<i128> {
        self.0.function(degree).map_err(|e| raise_hilbert(py, e))
    }

    /// The Hilbert function at `0, ..., up_to`.
    fn values(&self, py: Python<'_>, up_to: u64) -> PyResult<Vec<i128>> {
        self.0.values(up_to).map_err(|e| raise_hilbert(py, e))
    }

    /// The dimension of the ideal's own graded piece at `degree`.
    fn ideal_dimension(&self, py: Python<'_>, degree: u64) -> PyResult<i128> {
        self.0
            .ideal_dimension(degree)
            .map_err(|e| raise_hilbert(py, e))
    }

    /// `(numerator, pole_order)` with the common powers of `1 - t` cancelled: the series is
    /// `numerator(t) / (1 - t)^pole_order`.
    fn reduced(&self, py: Python<'_>) -> PyResult<(Vec<i128>, usize)> {
        let reduced = self.0.reduced().map_err(|e| raise_hilbert(py, e))?;
        Ok((reduced.numerator().to_vec(), reduced.pole_order()))
    }

    /// The Krull dimension of the quotient ring, or `None` for the zero ring.
    fn dimension(&self, py: Python<'_>) -> PyResult<Option<usize>> {
        self.0.dimension().map_err(|e| raise_hilbert(py, e))
    }

    /// The degree: the reduced numerator at 1. For a zero-dimensional ideal, the number of points
    /// over the algebraic closure, with multiplicity.
    fn degree(&self, py: Python<'_>) -> PyResult<i128> {
        self.0.degree().map_err(|e| raise_hilbert(py, e))
    }

    /// The Hilbert polynomial's coefficients as `fractions.Fraction`, lowest degree first; empty
    /// for the zero polynomial. It agrees with `function` from `index_of_regularity` on.
    fn hilbert_polynomial<'py>(&self, py: Python<'py>) -> PyResult<Vec<Bound<'py, PyAny>>> {
        let polynomial = self
            .0
            .hilbert_polynomial()
            .map_err(|e| raise_hilbert(py, e))?;
        let fraction = py.import("fractions")?.getattr("Fraction")?;
        polynomial
            .coefficients()
            .into_iter()
            .map(|coefficient| fraction.call1(coefficient))
            .collect()
    }

    /// The least degree from which `function` is the Hilbert polynomial.
    fn index_of_regularity(&self, py: Python<'_>) -> PyResult<u64> {
        self.0
            .index_of_regularity()
            .map_err(|e| raise_hilbert(py, e))
    }

    fn __str__(&self) -> String {
        self.0.to_string()
    }

    fn __repr__(&self) -> String {
        format!(
            "HilbertSeries(numerator={:?}, variables={})",
            self.0.numerator(),
            self.0.variables()
        )
    }
}
