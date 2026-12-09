//! The native half of the `zeebra` Python package: strings in, strings out.
//!
//! `python/zeebra/__init__.py` is the public API. It turns what [`solve`] returns into integers,
//! tuples and typed exceptions. The input format and the wide-field dispatch are the command line's
//! own modules, so the two front ends serve the same wide fields.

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
use zeebra::grobner::{F4Limits, F4Options};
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

/// Run `task` on `system`. `budgets` are F4 limits by name; the Python half validates its arguments.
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
    let bad = |what: String| PyValueError::new_err(what);
    let p = BigUInt::from_dec_str(modulus).map_err(|e| bad(format!("modulus: {e:?}")))?;
    let modulus = p.to_dec_str();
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
    let threads =
        threads.unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from));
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
    module.add_function(wrap_pyfunction!(solve, module)?)?;
    module.add_function(wrap_pyfunction!(parse_msolve, module)?)
}
