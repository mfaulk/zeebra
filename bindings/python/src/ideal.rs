//! Ideal operations, dimension and Hilbert series (#2360): one generic function over the field and
//! the width, and the dispatch that picks them from a modulus and a variable count.
//!
//! Everything is under grevlex, the order the package's bases are in.

use pyo3::prelude::*;
use zeebra::fields::{
    Bls12_381Fr, Bn254Fr, RuntimePrimeField, Zp18446744069414584321, BLS12_381_FR_MODULUS_DECIMAL,
    BN254_FR_MODULUS_DECIMAL, MAX_RUNTIME_MODULUS,
};
use zeebra::grobner::differential::polynomial_to_string;
use zeebra::grobner::{
    classify_ideal, f4_with_options, ideal_quotient, intersect, is_grobner_basis, krull_dimension,
    saturate, F4Error, F4Options, HilbertError, HilbertSeries, IdealClass, IdealOperationError,
    StopKind,
};
use zeebra::{FiniteField, MonomialOrder, MultivariatePolynomial};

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
    HilbertSeries,
    /// The remainder of this polynomial on division by `system` as it stands.
    NormalForm(&'a str),
    /// Whether `system` as it stands is a Gröbner basis.
    IsGroebnerBasis,
}

pub struct Request<'a> {
    pub variables: &'a [String],
    pub system: &'a [String],
    pub operation: Operation<'a>,
    pub options: &'a F4Options,
}

pub enum Answer {
    Basis(Vec<String>),
    Polynomial(String),
    Dimension(Option<usize>),
    Class(&'static str),
    Series(HilbertSeries),
    Flag(bool),
}

/// Why there is no answer, as the exception the Python half raises.
pub enum Failure {
    Input(String),
    Unsupported(String),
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

/// `M` is `N + 1`: saturation, quotient and intersection add a variable.
fn run<const N: usize, const M: usize, F: FiniteField>(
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
    let show = |polynomial: &MultivariatePolynomial<N, F>| {
        polynomial_to_string(polynomial, &names, GREVLEX)
    };
    let shown =
        |basis: Vec<MultivariatePolynomial<N, F>>| Answer::Basis(basis.iter().map(show).collect());
    let system: Vec<MultivariatePolynomial<N, F>> = request
        .system
        .iter()
        .map(|text| parse(text))
        .collect::<Result<_, _>>()?;
    let options = request.options;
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
        Operation::Intersect(second) => {
            let second: Vec<_> = second
                .iter()
                .map(|text| parse(text))
                .collect::<Result<_, _>>()?;
            shown(intersect::<N, M, F>(&system, &second, GREVLEX, options)?)
        }
        Operation::KrullDimension => Answer::Dimension(krull_dimension(&basis()?, GREVLEX)),
        Operation::Classify => Answer::Class(match classify_ideal(&basis()?, GREVLEX) {
            IdealClass::Unit => "unit",
            IdealClass::ZeroDimensional => "zero_dimensional",
            IdealClass::PositiveDimensional => "positive_dimensional",
        }),
        Operation::HilbertSeries => Answer::Series(HilbertSeries::of_basis(&basis()?, GREVLEX)?),
        Operation::NormalForm(polynomial) => {
            // Dividing by zero removes nothing.
            let divisors: Vec<_> = system.into_iter().filter(|p| !p.is_zero()).collect();
            Answer::Polynomial(show(&parse(polynomial)?.normal_form(&divisors, GREVLEX)))
        }
        Operation::IsGroebnerBasis => Answer::Flag(is_grobner_basis(&system, GREVLEX)),
    })
}

/// [`run`] at the width of the request, or `None` past the last width listed.
macro_rules! widths {
    ($field:ty, $request:expr, $(($n:literal, $m:literal)),+) => {
        match $request.variables.len() {
            $( $n => Some(run::<$n, $m, $field>($request)), )+
            _ => None,
        }
    };
}

fn run_runtime(request: &Request) -> Option<Result<Answer, Failure>> {
    widths!(
        RuntimePrimeField,
        request,
        (1, 2),
        (2, 3),
        (3, 4),
        (4, 5),
        (5, 6),
        (6, 7),
        (7, 8),
        (8, 9),
        (9, 10),
        (10, 11),
        (11, 12),
        (12, 13),
        (13, 14),
        (14, 15)
    )
}

fn run_wide<F: FiniteField>(request: &Request) -> Option<Result<Answer, Failure>> {
    widths!(
        F,
        request,
        (1, 2),
        (2, 3),
        (3, 4),
        (4, 5),
        (5, 6),
        (6, 7),
        (7, 8),
        (8, 9),
        (9, 10),
        (10, 11)
    )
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
    let goldilocks = crate::wide::FIELDS[0].1;
    let answer = if modulus == goldilocks {
        run_wide::<Zp18446744069414584321>(request)
    } else if modulus == BN254_FR_MODULUS_DECIMAL {
        run_wide::<Bn254Fr>(request)
    } else if modulus == BLS12_381_FR_MODULUS_DECIMAL {
        run_wide::<Bls12_381Fr>(request)
    } else {
        let p = modulus
            .parse::<u64>()
            .ok()
            .filter(|p| *p <= u64::from(MAX_RUNTIME_MODULUS))
            .ok_or_else(unsupported)?;
        crate::with_modulus(p, || run_runtime(request))
            .map_err(|error| Failure::Input(error.to_string()))?
    };
    answer.ok_or_else(unsupported)?
}

/// The Hilbert series of a graded quotient ring, `numerator(t) / (1 - t)^variables`.
///
/// `zeebra.hilbert_series` builds one. Every value is exact.
#[pyclass(frozen, eq, module = "zeebra", name = "HilbertSeries")]
#[derive(PartialEq)]
pub struct PyHilbertSeries(pub HilbertSeries);

/// The package's exception for a Hilbert computation that gave no value.
fn raise(py: Python<'_>, error: HilbertError) -> PyErr {
    let (class, arguments) = match Failure::from(error) {
        Failure::Budget { message, .. } => ("BudgetExceeded", message),
        Failure::Unsupported(message) => ("UnsupportedError", message),
        Failure::Input(message) | Failure::Internal(message) => ("InternalError", message),
    };
    match py
        .import("zeebra")
        .and_then(|package| package.getattr(class))
        .and_then(|class| class.call1((arguments,)))
    {
        Ok(exception) => PyErr::from_value(exception),
        Err(error) => error,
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
        self.0.function(degree).map_err(|e| raise(py, e))
    }

    /// The Hilbert function at `0, ..., up_to`.
    fn values(&self, py: Python<'_>, up_to: u64) -> PyResult<Vec<i128>> {
        self.0.values(up_to).map_err(|e| raise(py, e))
    }

    /// The dimension of the ideal's own graded piece at `degree`.
    fn ideal_dimension(&self, py: Python<'_>, degree: u64) -> PyResult<i128> {
        self.0.ideal_dimension(degree).map_err(|e| raise(py, e))
    }

    /// `(numerator, pole_order)` with the common powers of `1 - t` cancelled: the series is
    /// `numerator(t) / (1 - t)^pole_order`.
    fn reduced(&self, py: Python<'_>) -> PyResult<(Vec<i128>, usize)> {
        let reduced = self.0.reduced().map_err(|e| raise(py, e))?;
        Ok((reduced.numerator().to_vec(), reduced.pole_order()))
    }

    /// The Krull dimension of the quotient ring, or `None` for the zero ring.
    fn dimension(&self, py: Python<'_>) -> PyResult<Option<usize>> {
        self.0.dimension().map_err(|e| raise(py, e))
    }

    /// The degree: the reduced numerator at 1. For a zero-dimensional ideal, the number of points
    /// over the algebraic closure, with multiplicity.
    fn degree(&self, py: Python<'_>) -> PyResult<i128> {
        self.0.degree().map_err(|e| raise(py, e))
    }

    /// The Hilbert polynomial's coefficients as `fractions.Fraction`, lowest degree first; empty
    /// for the zero polynomial. It agrees with `function` from `index_of_regularity` on.
    fn hilbert_polynomial<'py>(&self, py: Python<'py>) -> PyResult<Vec<Bound<'py, PyAny>>> {
        let polynomial = self.0.hilbert_polynomial().map_err(|e| raise(py, e))?;
        let fraction = py.import("fractions")?.getattr("Fraction")?;
        polynomial
            .coefficients()
            .into_iter()
            .map(|coefficient| fraction.call1(coefficient))
            .collect()
    }

    /// The least degree from which `function` is the Hilbert polynomial.
    fn index_of_regularity(&self, py: Python<'_>) -> PyResult<u64> {
        self.0.index_of_regularity().map_err(|e| raise(py, e))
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
