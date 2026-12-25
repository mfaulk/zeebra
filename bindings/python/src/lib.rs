//! The native half of the `zeebra` Python package: strings in, strings out.
//!
//! `python/zeebra/__init__.py` is the public API. It turns what [`solve`] returns into integers,
//! tuples and typed exceptions. The input format and the wide-field dispatch are the command line's
//! own modules, so the two front ends serve the same wide fields.

mod algebra;
mod ideal;
#[path = "../../../src/bin/zeebra/input.rs"]
#[allow(dead_code)]
mod input;
#[path = "../../../src/bin/zeebra/wide.rs"]
#[allow(dead_code)]
mod wide;

use std::sync::RwLock;
use std::time::Duration;

use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use zeebra::fields::{ModulusError, RuntimePrimeField, MAX_RUNTIME_MODULUS};
use zeebra::grobner::external::{
    ExternalSolver, FieldSpec, Instance, LimitStop, Limits, Measurement, RunFailure, RunStatus,
    Task, Unsupported, ZeebraSolver,
};
use zeebra::grobner::{F4Limits, F4Options, ParallelForward, ParallelSymbolic, PrimaryOptions};
use zeebra::integers::big_uint::BigUInt;
use zeebra::MonomialOrder;

use input::Field;

/// What a solve came to. `kind` is `ok`, or the exception the Python half raises.
#[derive(Default, IntoPyObject)]
struct Outcome {
    kind: &'static str,
    message: String,
    /// The budget that stopped the run, where the engine names one.
    limit: Option<String>,
    basis: Option<Vec<String>>,
    solutions: Option<Vec<Vec<String>>>,
    eliminant: Option<String>,
    /// What an ideal operation that returns no basis came to.
    value: Option<Py<PyAny>>,
}

impl Outcome {
    fn error(kind: &'static str, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
            ..Self::default()
        }
    }
}

/// The budgets an F4 error names in parentheses at the end of its text.
const LIMIT_NAMES: [&str; 6] = [
    "max_matrix_rows",
    "max_matrix_columns",
    "max_live_nonzeros",
    "max_live_bytes",
    "max_batches",
    "max_basis_elements",
];

impl From<RunStatus> for Outcome {
    fn from(status: RunStatus) -> Self {
        match status {
            RunStatus::Complete(answer) | RunStatus::Verified(answer, _) => Self {
                kind: "ok",
                basis: answer.basis,
                solutions: answer.solutions,
                eliminant: answer.eliminant,
                ..Self::default()
            },
            RunStatus::Unsupported(reason @ Unsupported::PositiveDimensional { .. }) => {
                Self::error("positive_dimensional", reason.to_string())
            }
            RunStatus::Unsupported(reason) => Self::error("unsupported", reason.to_string()),
            RunStatus::StoppedByLimit(stop) => {
                let message = stop.to_string();
                let limit = match &stop {
                    LimitStop::WallClock { .. } => Some("time_limit"),
                    _ => LIMIT_NAMES
                        .into_iter()
                        .find(|name| message.ends_with(&format!("({name})"))),
                };
                Self {
                    limit: limit.map(String::from),
                    ..Self::error("budget", message)
                }
            }
            RunStatus::Failed(RunFailure::Unparsable { value, .. }) => {
                Self::error("input", format!("cannot parse a generator: {value}"))
            }
            RunStatus::Failed(failure) => Self::error("internal", failure.to_string()),
        }
    }
}

/// Held shared while a solve uses [`RuntimePrimeField`], and exclusively to change its modulus.
///
/// Solves over one prime run side by side; a solve over another prime waits for them.
static RUNTIME_MODULUS: RwLock<()> = RwLock::new(());

/// Run `solve` with `p` as the runtime modulus.
fn with_modulus<T>(p: u64, solve: impl Fn() -> T) -> Result<T, ModulusError> {
    loop {
        {
            let _reading = RUNTIME_MODULUS.read().unwrap_or_else(|e| e.into_inner());
            if RuntimePrimeField::modulus().map(u64::from) == Some(p) {
                return Ok(solve());
            }
        }
        let _writing = RUNTIME_MODULUS.write().unwrap_or_else(|e| e.into_inner());
        // SAFETY: this module is the field's only user in the process, and it uses the field only
        // under the read lock. With the write lock held no solve is running. No element survives
        // one, because a solve returns strings and joins its worker threads before it returns.
        // Every later use takes the read lock, and so is ordered after this call.
        unsafe { RuntimePrimeField::replace_modulus(p) }?;
    }
}

/// `problem` over `GF(p)` for a prime up to [`MAX_RUNTIME_MODULUS`], or `None` at a width outside
/// the compiled range.
fn run_runtime(
    solver: &ZeebraSolver,
    problem: &wide::Problem,
    limits: &Limits,
) -> Option<(RunStatus, Measurement)> {
    macro_rules! widths {
        ($($n:literal),+) => {
            match problem.variables.len() {
                $( $n => Some(solver.run_over::<$n, RuntimePrimeField>(
                    problem.variables,
                    problem.system,
                    problem.order,
                    problem.task,
                    limits,
                )), )+
                _ => None,
            }
        };
    }
    widths!(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14)
}

fn dispatch(
    solver: &mut ZeebraSolver,
    modulus: &str,
    problem: &wide::Problem,
    limits: &Limits,
) -> Outcome {
    if let Some((status, _)) = wide::run(solver, modulus, problem, limits) {
        return status.into();
    }
    let unsupported = || {
        Outcome::error(
            "unsupported",
            format!(
                "GF({modulus}) with {} variables is not compiled into this package; see \
                 docs/guide/python.md",
                problem.variables.len()
            ),
        )
    };
    let Ok(p) = modulus.parse::<u64>() else {
        return unsupported();
    };
    if p <= u64::from(MAX_RUNTIME_MODULUS) {
        return match with_modulus(p, || run_runtime(solver, problem, limits)) {
            Ok(Some((status, _))) => status.into(),
            Ok(None) => unsupported(),
            Err(error) => Outcome::error("input", error.to_string()),
        };
    }
    // The other 64-bit primes the library compiles, at their fixed widths.
    let built_in = ZeebraSolver::built_in_instantiations()
        .iter()
        .any(|(q, widths)| *q == p && widths.contains(&problem.variables.len()));
    if !built_in {
        return unsupported();
    }
    let instance = Instance::new(
        "python",
        "input",
        FieldSpec::prime(p),
        problem.variables.to_vec(),
        problem.system.to_vec(),
        problem.order,
    );
    solver.run(&instance, problem.task, limits).status.into()
}

/// The modulus and the F4 limits of a call: `budgets` are F4 limits by name.
fn budgeted(
    modulus: &str,
    time_limit: Option<f64>,
    budgets: Vec<(String, usize)>,
) -> PyResult<(BigUInt, F4Limits)> {
    let bad = |what: String| PyValueError::new_err(what);
    let p = BigUInt::from_dec_str(modulus).map_err(|e| bad(format!("modulus: {e:?}")))?;
    let max_wall_time = time_limit
        .map(Duration::try_from_secs_f64)
        .transpose()
        .map_err(|e| bad(format!("time_limit: {e}")))?;
    let mut limits = F4Limits {
        max_wall_time,
        ..F4Limits::default()
    };
    for (name, value) in budgets {
        match name.as_str() {
            "max_matrix_rows" => limits.max_matrix_rows = value,
            "max_matrix_columns" => limits.max_matrix_columns = value,
            "max_live_nonzeros" => limits.max_live_nonzeros = value,
            "max_live_bytes" => limits.max_live_bytes = value,
            other => return Err(bad(format!("unknown budget {other:?}"))),
        }
    }
    Ok((p, limits))
}

fn available_threads(threads: Option<usize>) -> usize {
    threads.unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from))
}

/// Run `task` on `system`. The Python half validates its arguments.
#[pyfunction]
#[pyo3(signature = (task, variables, modulus, system, time_limit, threads, budgets))]
#[allow(clippy::too_many_arguments)]
fn solve(
    py: Python<'_>,
    task: &str,
    variables: Vec<String>,
    modulus: &str,
    system: Vec<String>,
    time_limit: Option<f64>,
    threads: Option<usize>,
    budgets: Vec<(String, usize)>,
) -> PyResult<Outcome> {
    let task = match task {
        "groebner_basis" => Task::ReducedGrobnerBasis,
        "lex_basis" => Task::LexBasisByConversion,
        "eliminant" => Task::UnivariateEliminant,
        "solutions" => Task::AllFiniteFieldSolutions,
        "one_solution" => Task::OneFiniteFieldSolution,
        other => return Err(PyValueError::new_err(format!("unknown task {other:?}"))),
    };
    let (p, limits) = budgeted(modulus, time_limit, budgets)?;
    let modulus = p.to_dec_str();
    let max_wall_time = limits.max_wall_time;
    let threads = available_threads(threads);
    // Without a time limit nothing stops the run on the clock; the contract still needs a value.
    let wall = max_wall_time.unwrap_or(Duration::from_secs(100 * 365 * 24 * 3600));

    Ok(py.detach(|| {
        let system: Vec<String> = system
            .iter()
            .map(|generator| input::reduce_coefficients(generator, &p))
            .collect();
        let mut solver = ZeebraSolver::new()
            .with_f4_options((F4Options::default()).configured(|options| {
                options.limits = limits;
            }))
            .serving_solution_tasks();
        let problem = wide::Problem {
            variables: &variables,
            system: &system,
            order: MonomialOrder::GradedReverseLexicographic,
            task,
        };
        let limits = Limits::wall(wall).with_workers(threads);
        dispatch(&mut solver, &modulus, &problem, &limits)
    }))
}

/// The default F4 options under `limits`, on at most `workers` threads: what the solving tasks run
/// with.
fn f4_options(limits: F4Limits, workers: usize) -> F4Options {
    let within = |max_workers: usize| match max_workers {
        0 => workers,
        cap => cap.min(workers),
    };
    F4Options::default().configured(|options| {
        options.limits = limits;
        options.parallel.forward = match options.parallel.forward {
            ParallelForward::Auto { .. } if workers == 1 => ParallelForward::Serial,
            ParallelForward::Auto { max_workers } => ParallelForward::Auto {
                max_workers: within(max_workers),
            },
            ParallelForward::Forced { workers: forced } => ParallelForward::Forced {
                workers: forced.min(workers),
            },
            ParallelForward::Serial => ParallelForward::Serial,
        };
        options.parallel.symbolic = match options.parallel.symbolic {
            ParallelSymbolic::Auto { .. } if workers == 1 => ParallelSymbolic::Serial,
            ParallelSymbolic::Auto { max_workers } => ParallelSymbolic::Auto {
                max_workers: within(max_workers),
            },
            ParallelSymbolic::Serial => ParallelSymbolic::Serial,
        };
    })
}

/// The options of the radical and of the primary decomposition, with their limits that are not
/// F4's taken out of `budgets`.
fn primary_options(budgets: &mut Vec<(String, usize)>) -> PrimaryOptions {
    let mut options = PrimaryOptions::default();
    budgets.retain(|(name, value)| {
        match name.as_str() {
            // One dimension, bounded once where the quotient is built and once where it is used.
            "max_quotient_dimension" => {
                options.fglm.max_quotient_dimension = *value;
                options.spectral.max_dimension = *value;
            }
            "max_workspace_bytes" => options.spectral.max_workspace_bytes = *value,
            "max_work_units" => options.spectral.max_work_units = *value,
            "max_form_draws" => options.max_form_draws = *value,
            "max_element_draws" => options.max_element_draws = *value,
            _ => return true,
        }
        false
    });
    options
}

/// Run an ideal operation on `system`. `other` is the operation's second argument: the polynomial
/// to saturate, divide, reduce or test, the second ideal's generators, the names of the variables
/// to eliminate, or the exponent of a power.
#[pyfunction]
#[pyo3(signature = (operation, variables, modulus, system, other, time_limit, threads, budgets))]
#[allow(clippy::too_many_arguments)]
fn operate(
    py: Python<'_>,
    operation: &str,
    variables: Vec<String>,
    modulus: &str,
    system: Vec<String>,
    other: Vec<String>,
    time_limit: Option<f64>,
    threads: Option<usize>,
    mut budgets: Vec<(String, usize)>,
) -> PyResult<Outcome> {
    let mut primary = primary_options(&mut budgets);
    let (p, limits) = budgeted(modulus, time_limit, budgets)?;
    // Without a time limit each minimal polynomial keeps the library's own.
    if let Some(time_limit) = limits.max_wall_time {
        primary.spectral.max_duration = time_limit;
    }
    primary.f4 = f4_options(limits, available_threads(threads).max(1));
    let reduce = |texts: &[String]| -> Vec<String> {
        texts
            .iter()
            .map(|text| input::reduce_coefficients(text, &p))
            .collect()
    };
    let system = reduce(&system);
    // Polynomials, except for the two operations whose second argument is not.
    let polynomials = match operation {
        "eliminate" | "ideal_power" => Vec::new(),
        _ => reduce(&other),
    };
    let one = || match polynomials.as_slice() {
        [polynomial] => Ok(polynomial.as_str()),
        _ => Err(PyValueError::new_err(format!(
            "{operation} takes one polynomial"
        ))),
    };
    let operation = match operation {
        "saturate" => ideal::Operation::Saturate(one()?),
        "ideal_quotient" => ideal::Operation::Quotient(one()?),
        "intersect" => ideal::Operation::Intersect(&polynomials),
        "krull_dimension" => ideal::Operation::KrullDimension,
        "classify_ideal" => ideal::Operation::Classify,
        "hilbert_series" => ideal::Operation::HilbertSeries { affine: false },
        "affine_hilbert_series" => ideal::Operation::HilbertSeries { affine: true },
        "normal_form" => ideal::Operation::NormalForm(one()?),
        "is_groebner_basis" => ideal::Operation::IsGroebnerBasis,
        "eliminate" => ideal::Operation::Eliminate(&other),
        "ideal_contains" => ideal::Operation::Contains(one()?),
        "radical_contains" => ideal::Operation::RadicalContains(one()?),
        "is_subideal" => ideal::Operation::IsSubideal(&polynomials),
        "ideals_equal" => ideal::Operation::Equal(&polynomials),
        "is_proper" => ideal::Operation::IsProper,
        "ideal_sum" => ideal::Operation::Sum(&polynomials),
        "ideal_product" => ideal::Operation::Product(&polynomials),
        "ideal_power" => {
            let exponent = match other.as_slice() {
                [exponent] => exponent.parse::<u32>().ok(),
                _ => None,
            };
            ideal::Operation::Power(
                exponent.ok_or_else(|| PyValueError::new_err("ideal_power takes one exponent"))?,
            )
        }
        "radical" => ideal::Operation::Radical,
        "is_radical" => ideal::Operation::IsRadical,
        "primary_decomposition" => ideal::Operation::PrimaryDecomposition,
        "minimal_primes" => ideal::Operation::MinimalPrimes,
        other => {
            return Err(PyValueError::new_err(format!(
                "unknown operation {other:?}"
            )))
        }
    };
    let request = ideal::Request {
        variables: &variables,
        system: &system,
        operation,
        limits: &primary,
    };
    let modulus = p.to_dec_str();
    let answer = py.detach(|| ideal::dispatch(&modulus, &request));

    let value = |value: Bound<'_, PyAny>| Outcome {
        kind: "ok",
        value: Some(value.unbind()),
        ..Outcome::default()
    };
    Ok(match answer {
        Ok(ideal::Answer::Basis(basis)) => Outcome {
            kind: "ok",
            basis: Some(basis),
            ..Outcome::default()
        },
        Ok(ideal::Answer::Polynomial(text)) => value(text.into_pyobject(py)?.into_any()),
        Ok(ideal::Answer::Dimension(dimension)) => value(dimension.into_pyobject(py)?),
        Ok(ideal::Answer::Class(class)) => value(class.into_pyobject(py)?.into_any()),
        Ok(ideal::Answer::Flag(flag)) => value(flag.into_pyobject(py)?.to_owned().into_any()),
        Ok(ideal::Answer::Components(components)) => value(components.into_pyobject(py)?),
        Ok(ideal::Answer::Bases(bases)) => value(bases.into_pyobject(py)?),
        Ok(ideal::Answer::Series(series)) => {
            value(Bound::new(py, ideal::PyHilbertSeries(series))?.into_any())
        }
        Err(ideal::Failure::Input(message)) => Outcome::error("input", message),
        Err(ideal::Failure::Unsupported(message)) => Outcome::error("unsupported", message),
        Err(ideal::Failure::PositiveDimensional(message)) => {
            Outcome::error("positive_dimensional", message)
        }
        Err(ideal::Failure::Internal(message)) => Outcome::error("internal", message),
        Err(ideal::Failure::Budget { message, limit }) => Outcome {
            limit: limit.map(String::from),
            ..Outcome::error("budget", message)
        },
    })
}

/// Run an operation on field elements, univariate polynomials or matrices over `GF(modulus)`.
///
/// `operands` are lists of residues in decimal: elements, the coefficients of a polynomial lowest
/// degree first, or the entries of a matrix by rows. `integers` are the arguments that are not
/// residues: an exponent, a degree, or the shape of each matrix. The answer comes back in
/// `Outcome::value` in the same form.
#[pyfunction]
fn compute(
    py: Python<'_>,
    operation: &str,
    modulus: &str,
    operands: Vec<Vec<String>>,
    integers: Vec<String>,
) -> PyResult<Outcome> {
    let answer = py.detach(|| algebra::dispatch(modulus, operation, &operands, &integers));
    let value = match answer {
        Ok(algebra::Answer::Nothing) => py.None().into_bound(py),
        Ok(algebra::Answer::Flag(flag)) => flag.into_pyobject(py)?.to_owned().into_any(),
        Ok(algebra::Answer::Integer(text)) => text.into_pyobject(py)?.into_any(),
        Ok(algebra::Answer::List(list)) => list.into_pyobject(py)?,
        Ok(algebra::Answer::Lists(lists)) => lists.into_pyobject(py)?,
        Ok(algebra::Answer::Factors(factors)) => factors.into_pyobject(py)?,
        Ok(algebra::Answer::Matrix(rows, columns, entries)) => {
            (rows, columns, entries).into_pyobject(py)?.into_any()
        }
        Err(algebra::Failure::Input(message)) => return Ok(Outcome::error("input", message)),
        Err(algebra::Failure::Unsupported(message)) => {
            return Ok(Outcome::error("unsupported", message))
        }
        Err(algebra::Failure::ZeroDivision(message)) => {
            return Ok(Outcome::error("zero_division", message))
        }
        Err(algebra::Failure::Budget(message)) => return Ok(Outcome::error("budget", message)),
        Err(algebra::Failure::Internal(message)) => return Ok(Outcome::error("internal", message)),
    };
    Ok(Outcome {
        kind: "ok",
        value: Some(value.unbind()),
        ..Outcome::default()
    })
}

/// msolve-format text as `(variables, characteristic, generators)`.
#[pyfunction]
fn parse_msolve(text: &str) -> PyResult<(Vec<String>, String, Vec<String>)> {
    let parsed = input::parse(text).map_err(PyValueError::new_err)?;
    let characteristic = match parsed.field {
        Field::Prime(p) => p.to_string(),
        Field::WidePrime(p) => p,
        Field::Zero | Field::Extension { .. } => {
            return Err(PyValueError::new_err(
                "only prime fields are served: line 2 must be a prime",
            ))
        }
    };
    Ok((parsed.variables, characteristic, parsed.system))
}

#[pymodule]
fn _native(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add("__version__", env!("CARGO_PKG_VERSION"))?;
    module.add("FIELDS", wide::FIELDS.to_vec())?;
    module.add_class::<ideal::PyHilbertSeries>()?;
    module.add_function(wrap_pyfunction!(solve, module)?)?;
    module.add_function(wrap_pyfunction!(operate, module)?)?;
    module.add_function(wrap_pyfunction!(compute, module)?)?;
    module.add_function(wrap_pyfunction!(parse_msolve, module)?)
}
