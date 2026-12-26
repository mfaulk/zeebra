//! `zeebra`: a Gröbner basis and polynomial system solver over prime fields, in the style of
//! msolve. Reads msolve's input format and writes msolve's `-g 2` output layout.
//!
//! ```text
//! zeebra -f system.ms                 # reduced grevlex basis to stdout
//! zeebra -f system.ms --task lex -o lex.txt
//! zeebra -f system.ms --probabilistic --error-bound 1e-12
//! zeebra --help
//! ```
//!
//! See `docs/guide/cli.md` for the formats, flags and exit codes.

mod extension;
mod input;
mod output;
mod wide;

use std::{
    io::{Read, Write},
    process::ExitCode,
    time::{Duration, Instant},
};

use zeebra::fields::{ModulusError, RuntimePrimeField, MAX_RUNTIME_MODULUS};
use zeebra::grobner::external::{
    ExternalSolver, FieldSpec, Instance, LimitStop, Limits, RunFailure, RunStatus, Task,
    Unsupported, ZeebraSolver,
};
use zeebra::grobner::fglm::{ConversionStrategy, FglmOptions};
use zeebra::grobner::{
    parse_memory_size, F4Limits, F4Options, F4Reduction, F4Verification, GradedEngine,
    HilbertError, HilbertSeries, MonteCarloZeros, ZeroTestPolicy,
};
use zeebra::runtime_ring::{at_width, RingError, RingJob, ServedField};
use zeebra::{BlockOrder, BlockOrderKind, Monomial, MonomialOrder};

use input::Field;

/// The input could not be read or parsed, or the command line was malformed.
const EXIT_BAD_INPUT: u8 = 1;
/// The field, variable count or task is not one this build serves, or the ideal is not
/// zero-dimensional for a task that needs it to be.
const EXIT_UNSUPPORTED: u8 = 2;
/// A time limit or a computation budget stopped the run before it had an answer.
const EXIT_LIMIT: u8 = 3;
/// The engine failed. A defect: please report it with the input file.
const EXIT_FAILURE: u8 = 4;

/// The most variables a prime outside the built-in pairs is served at.
///
/// Each width is one more copy of F4 and FGLM over [`RuntimePrimeField`] in this binary, about
/// 10 s of release-build CPU and 0.6 MB apiece (#1315), so the range stops where the corpus does.
const MAX_RUNTIME_WIDTH: usize = zeebra::runtime_ring::MAX_WIDTH;

/// Serve `GF(p)` at `width` variables through [`RuntimePrimeField`], for a pair the library does
/// not compile.
fn serve_at_runtime(solver: ZeebraSolver, p: u64, width: usize) -> Result<ZeebraSolver, Exit> {
    let unsupported = |why: String| {
        Exit::new(
            EXIT_UNSUPPORTED,
            format!(
                "GF({}) with {} variables is not built into this binary, and {}; zeebra --help \
                 lists what it serves",
                p, width, why
            ),
        )
    };
    if p > u64::from(MAX_RUNTIME_MODULUS) {
        return Err(unsupported(format!(
            "other primes are served only up to {}",
            MAX_RUNTIME_MODULUS
        )));
    }
    if width > MAX_RUNTIME_WIDTH {
        return Err(unsupported(format!(
            "other primes are served only up to {} variables",
            MAX_RUNTIME_WIDTH
        )));
    }
    // SAFETY: the command is still single-threaded here. No worker exists until the solver runs,
    // and nothing has used the field yet.
    unsafe { RuntimePrimeField::set_modulus(p) }.map_err(|error| match error {
        ModulusError::NotPrime(_) => Exit::new(EXIT_BAD_INPUT, error.to_string()),
        _ => Exit::new(EXIT_FAILURE, error.to_string()),
    })?;
    struct Register(ZeebraSolver);
    impl RingJob for Register {
        type Output = Result<ZeebraSolver, RunFailure>;

        fn run<const N: usize, const M: usize, F: ServedField>(self) -> Self::Output {
            self.0.with_instantiation::<N, F>()
        }
    }
    // Not `with_ring`: the solver keeps the instantiation past this call, and this process set
    // its one modulus above.
    at_width::<RuntimePrimeField, _>(width, Register(solver))
        .expect("the width was checked against MAX_RUNTIME_WIDTH")
        .map_err(|failure| Exit::new(EXIT_FAILURE, failure.to_string()))
}

/// A task the command line answers from a basis, beyond the contract's [`Task`]s (#1357).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Derived {
    /// `--task eliminate --eliminate <k>`: `I ∩ k[x_{k+1}, ...]`, from the basis under the
    /// two-block order that eliminates the first `k` variables.
    Eliminate(usize),
    /// `--task dimension`: Krull dimension and degree, from the grevlex leading-term ideal.
    Dimension,
    /// `--task saturate --by <g>`: `I : g^∞`, by eliminating `t` from `I + ⟨1 − t·g⟩`.
    Saturate,
}

/// What the command was asked to do.
struct Arguments {
    file: String,
    output: Option<String>,
    /// The contract task run. A [`Derived`] task runs [`Task::ReducedGrobnerBasis`].
    task: Task,
    derived: Option<Derived>,
    /// `--by`: the polynomial `--task saturate` saturates by.
    saturate_by: Option<String>,
    threads: usize,
    time_limit: Option<Duration>,
    /// `--memory-ceiling`, in bytes: every memory limit is derived from it (#1730).
    memory_ceiling: Option<usize>,
    conversion: ConversionStrategy,
    /// `--engine`: conventional F4, or the dispatcher between it and the signature engine (#1566).
    engine: GradedEngine,
    verbose: bool,
    /// `--probabilistic`: the screened basis, its whole-call bound and its seed (#1336).
    monte_carlo: Option<MonteCarloZeros>,
}

/// The largest `k` in `--error-bound 2^-k`: `2^-k` is then still a normal `f64`.
const MAX_BOUND_BITS: u32 = 1022;

/// `--error-bound`'s value as `-log2` of the bound: `2^-k` exactly, or a probability `p` in
/// `(0, 1)`, rounded down to the next power of two at or below it.
fn bound_bits(text: &str) -> Option<u32> {
    let bits = match text.strip_prefix("2^-") {
        Some(k) => k.parse::<u32>().ok()?,
        None => {
            let p: f64 = text.parse().ok().filter(|p: &f64| *p > 0.0 && *p < 1.0)?;
            let bits = (-p.log2()).ceil();
            if bits > f64::from(MAX_BOUND_BITS) {
                return None;
            }
            bits as u32
        }
    };
    (1..=MAX_BOUND_BITS).contains(&bits).then_some(bits)
}

/// How a run ended, as the process reports it.
struct Exit {
    code: u8,
    message: String,
}

impl Exit {
    fn new(code: u8, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

fn usage() -> String {
    let mut fields = String::new();
    for (characteristic, widths) in ZeebraSolver::built_in_instantiations() {
        fields.push_str(&format!(
            "        GF({}): {:?} variables\n",
            characteristic, widths
        ));
    }
    let mut wide_fields = String::new();
    for (name, modulus) in wide::FIELDS {
        wide_fields.push_str(&format!("        {}: GF({})\n", name, modulus));
    }
    format!(
        "\
zeebra {version} — Gröbner bases and polynomial system solving over prime fields

USAGE
    zeebra [OPTIONS] -f <input> [-o <output>]

INPUT (msolve's format)
    line 1     the variables, comma-separated, greatest first: x1,x2,x3
    line 2     the characteristic, a prime p; or p^k/m for GF(p^k) modulo the polynomial whose
               base-p digits are m: 2^8/283 is GF(2)[a]/(a^8+a^4+a^3+a+1). A coefficient is
               then the element whose base-p digits are its coordinates: 87 is a^6+a^4+a^2+a+1
    the rest   the generators, comma-separated, any number per line: x1^2-3*x2, x1*x2+1

OPTIONS
    -f, --file <path>          Input file, or - for standard input. Required.
    -o, --output <path>        Write the answer here instead of standard output.
        --task <task>          gb            reduced Gröbner basis, grevlex (default)
                               lex           reduced lex basis, by FGLM from grevlex
                               eliminant     univariate eliminant in the last variable
                               solutions     every solution over GF(p)
                               one-solution  one solution over GF(p), if there is one
                               eliminate     reduced basis of the elimination ideal of the
                                             first k variables; needs --eliminate <k>
                               dimension     Krull dimension, degree and Hilbert series
                               saturate      reduced basis of the saturation I : g^inf;
                                             needs --by <g>
        --eliminate <k>        With --task eliminate: how many leading variables to eliminate,
                               from 1 to one fewer than the variable count.
        --by <g>               With --task saturate: the polynomial to saturate by, in the
                               input's variables, such as x1*x2-1.
    -t, --threads <n>          Worker threads. Default: every available core.
        --time-limit <s>       Stop after this many seconds, with exit status 3.
        --memory-ceiling <n>   The resident memory the run may reach: bytes, or a number with
                               K, M, G or T (binary), such as 64G. The matrix, live-entry,
                               quotient-dimension and operator limits are derived from it, and a
                               run that would pass it stops with exit status 3, naming the
                               limit. Default: the library's fixed limits.
        --conversion <s>       adaptive (default) | classical | wiedemann. How FGLM converts;
                               every route's answer is certified, so none is probabilistic.
        --engine <e>           adaptive (default) | f4. How a graded basis is computed: the
                               dispatcher, which takes the signature engine where it expects
                               it to win, or conventional F4 always. Both are exact.
        --probabilistic        Compute the basis by Monte Carlo F4 (gb, lex, eliminant): wrong
                               with probability at most the error bound, which the output
                               states. For one-solution the point is checked by substitution,
                               so the answer stays exact. Not for solutions.
        --error-bound <p>      With --probabilistic: the whole-call bound, a probability such
                               as 1e-12, or 2^-k. Default: 2^-32.
        --seed <n>             With --probabilistic: a fixed seed, for a reproducible run; the
                               bound then holds for inputs not chosen against it. Default: drawn
                               from the operating system.
    -v, --verbose              Stage timings on standard error.
    -V, --version              Print the version.
    -h, --help                 Print this help.

FIELDS AND VARIABLE COUNTS THIS BUILD SERVES
    Any prime up to {max_runtime}: 1 to {max_width} variables.
    These fields: 1 to {wide_width} variables.
{wide_fields}    Built in at these pairs, including other primes above that bound:
{fields}    GF(p^k) for a prime p up to {max_runtime} and k up to {max_degree}, written p^k/m with m below
    2^64: 1 to {wide_width} variables.
    Characteristic 0 is not served.

EXIT STATUS
    0  answer written
    1  bad input or command line
    2  unsupported field, variable count or task, or not zero-dimensional where required
    3  stopped by --time-limit or a computation budget
    4  internal failure; please report it with the input file
",
        version = env!("CARGO_PKG_VERSION"),
        fields = fields,
        wide_fields = wide_fields,
        wide_width = wide::MAX_WIDTH,
        max_runtime = MAX_RUNTIME_MODULUS,
        max_width = MAX_RUNTIME_WIDTH,
        max_degree = zeebra::fields::MAX_RUNTIME_EXTENSION_DEGREE,
    )
}

/// The basis and conversion options the command line asks for. Without `--memory-ceiling` the
/// limits are the library's defaults.
fn engine_options(arguments: &Arguments) -> (F4Options, FglmOptions) {
    let f4 = F4Options::default().configured(|options| {
        options.limits = F4Limits {
            max_wall_time: arguments.time_limit,
            ..F4Limits::default()
        };
        options.verification = F4Verification {
            monte_carlo: arguments.monte_carlo,
            ..F4Verification::default()
        };
        options.reduction = F4Reduction {
            graded_engine: arguments.engine,
            ..F4Reduction::default()
        };
    });
    let fglm = FglmOptions {
        conversion_strategy: arguments.conversion,
        ..FglmOptions::default()
    };
    match arguments.memory_ceiling {
        Some(bytes) => (
            f4.with_memory_ceiling(bytes),
            fglm.with_memory_ceiling(bytes),
        ),
        None => (f4, fglm),
    }
}

/// The command line, or the exit to take instead. `Ok(None)` is `--help` or `--version`.
fn parse_arguments(arguments: &[String]) -> Result<Option<Arguments>, Exit> {
    let bad =
        |message: String| Exit::new(EXIT_BAD_INPUT, format!("{}\nTry zeebra --help.", message));
    let mut file = None;
    let mut parsed = Arguments {
        file: String::new(),
        output: None,
        task: Task::ReducedGrobnerBasis,
        derived: None,
        saturate_by: None,
        threads: std::thread::available_parallelism().map_or(1, usize::from),
        time_limit: None,
        memory_ceiling: None,
        conversion: ConversionStrategy::default(),
        engine: GradedEngine::Adaptive,
        verbose: false,
        monte_carlo: None,
    };
    let (mut probabilistic, mut bound, mut seed) = (false, None, None);
    let mut dispatcher_asked = false;
    let (mut eliminating, mut eliminate) = (false, None);
    let mut iter = arguments.iter();
    while let Some(flag) = iter.next() {
        let mut value = || {
            iter.next()
                .cloned()
                .ok_or_else(|| bad(format!("{} needs a value", flag)))
        };
        match flag.as_str() {
            "-h" | "--help" => {
                print!("{}", usage());
                return Ok(None);
            }
            "-V" | "--version" => {
                println!("zeebra {}", env!("CARGO_PKG_VERSION"));
                return Ok(None);
            }
            "-f" | "--file" => file = Some(value()?),
            "-o" | "--output" => parsed.output = Some(value()?),
            "--task" => {
                let task = value()?;
                (parsed.derived, eliminating) = match task.as_str() {
                    "eliminate" => (None, true),
                    "dimension" => (Some(Derived::Dimension), false),
                    "saturate" => (Some(Derived::Saturate), false),
                    _ => (None, false),
                };
                parsed.task = match task.as_str() {
                    "eliminate" | "dimension" | "saturate" => Task::ReducedGrobnerBasis,
                    "gb" => Task::ReducedGrobnerBasis,
                    "lex" => Task::LexBasisByConversion,
                    "eliminant" => Task::UnivariateEliminant,
                    "solutions" => Task::AllFiniteFieldSolutions,
                    "one-solution" => Task::OneFiniteFieldSolution,
                    other => return Err(bad(format!("unknown task {:?}", other))),
                }
            }
            "--by" => parsed.saturate_by = Some(value()?),
            "--eliminate" => {
                let text = value()?;
                eliminate = Some(text.parse::<usize>().ok().filter(|&k| k > 0).ok_or_else(
                    || {
                        bad(format!(
                            "--eliminate takes a positive number of variables, not {:?}",
                            text
                        ))
                    },
                )?);
            }
            "-t" | "--threads" => {
                let text = value()?;
                parsed.threads = text
                    .parse()
                    .ok()
                    .filter(|&n: &usize| n > 0)
                    .ok_or_else(|| {
                        bad(format!(
                            "--threads takes a positive integer, not {:?}",
                            text
                        ))
                    })?;
            }
            "--time-limit" => {
                let text = value()?;
                let seconds: f64 = text
                    .parse()
                    .ok()
                    .filter(|s: &f64| s.is_finite() && *s > 0.0)
                    .ok_or_else(|| {
                        bad(format!(
                            "--time-limit takes positive seconds, not {:?}",
                            text
                        ))
                    })?;
                parsed.time_limit = Some(Duration::from_secs_f64(seconds));
            }
            "--memory-ceiling" => {
                let text = value()?;
                parsed.memory_ceiling = Some(parse_memory_size(&text).ok_or_else(|| {
                    bad(format!(
                        "--memory-ceiling takes a positive size in bytes or with K, M, G or T, \
                         not {:?}",
                        text
                    ))
                })?);
            }
            "--conversion" => {
                parsed.conversion = match value()?.as_str() {
                    "adaptive" => ConversionStrategy::Adaptive,
                    "classical" => ConversionStrategy::Classical,
                    "wiedemann" => ConversionStrategy::Wiedemann,
                    other => return Err(bad(format!("unknown conversion {:?}", other))),
                }
            }
            "--engine" => {
                parsed.engine = match value()?.as_str() {
                    "f4" => GradedEngine::Conventional,
                    "adaptive" => GradedEngine::Adaptive,
                    other => return Err(bad(format!("unknown engine {:?}", other))),
                };
                dispatcher_asked = parsed.engine == GradedEngine::Adaptive;
            }
            "-v" | "--verbose" => parsed.verbose = true,
            "--probabilistic" => probabilistic = true,
            "--error-bound" => {
                let text = value()?;
                bound = Some(bound_bits(&text).ok_or_else(|| {
                    bad(format!(
                        "--error-bound takes a probability between 0 and 1, or 2^-k for k from 1 \
                         to {}, not {:?}",
                        MAX_BOUND_BITS, text
                    ))
                })?);
            }
            "--seed" => {
                let text = value()?;
                seed = Some(text.parse::<u64>().map_err(|_| {
                    bad(format!(
                        "--seed takes an unsigned 64-bit integer, not {:?}",
                        text
                    ))
                })?);
            }
            other => return Err(bad(format!("unknown argument {:?}", other))),
        }
    }
    parsed.file = file.ok_or_else(|| bad("an input file is required: -f <path>".to_string()))?;
    match (eliminating, eliminate) {
        (true, Some(k)) => parsed.derived = Some(Derived::Eliminate(k)),
        (true, None) => {
            return Err(bad(
                "--task eliminate needs --eliminate <k>, the number of leading variables to \
                 eliminate"
                    .to_string(),
            ))
        }
        (false, Some(_)) => return Err(bad("--eliminate needs --task eliminate".to_string())),
        (false, None) => {}
    }
    match (
        parsed.derived == Some(Derived::Saturate),
        &parsed.saturate_by,
    ) {
        (true, None) => {
            return Err(bad(
                "--task saturate needs --by <g>, the polynomial to saturate by".to_string(),
            ))
        }
        (false, Some(_)) => return Err(bad("--by needs --task saturate".to_string())),
        _ => {}
    }
    if probabilistic && dispatcher_asked {
        return Err(bad(
            "--engine adaptive is exact; --probabilistic runs Monte Carlo F4".to_string(),
        ));
    }
    if probabilistic {
        parsed.engine = GradedEngine::Conventional;
    }
    if probabilistic {
        if parsed.task == Task::AllFiniteFieldSolutions {
            return Err(bad(
                "--probabilistic serves gb, lex, eliminant and one-solution; solutions is always \
                 exact"
                    .to_string(),
            ));
        }
        let zeros = seed.map_or_else(MonteCarloZeros::from_entropy, MonteCarloZeros::new);
        parsed.monte_carlo = Some(MonteCarloZeros {
            policy: ZeroTestPolicy::FailureIndexed {
                bound_bits: bound.unwrap_or(MonteCarloZeros::DEFAULT_BOUND_BITS),
            },
            ..zeros
        });
    } else if bound.is_some() || seed.is_some() {
        return Err(bad(
            "--error-bound and --seed need --probabilistic".to_string()
        ));
    }
    Ok(Some(parsed))
}

fn read_input(path: &str) -> Result<String, Exit> {
    let mut text = String::new();
    let read = if path == "-" {
        std::io::stdin().read_to_string(&mut text).map(|_| ())
    } else {
        std::fs::read_to_string(path).map(|read| text = read)
    };
    read.map_err(|error| Exit::new(EXIT_BAD_INPUT, format!("cannot read {}: {}", path, error)))?;
    Ok(text)
}

/// The command's own stage clocks (#1800): consecutive laps that cover the process from `main`
/// to the written answer, with the solver's stages nested under its call.
struct Clocks {
    started: Instant,
    at: Instant,
    laps: Vec<(&'static str, Duration)>,
    call: Vec<(String, Duration)>,
}

impl Clocks {
    fn new() -> Self {
        let now = Instant::now();
        Self {
            started: now,
            at: now,
            laps: Vec::new(),
            call: Vec::new(),
        }
    }

    /// Close the lap that ends now under `name`.
    fn lap(&mut self, name: &'static str) -> Duration {
        let now = Instant::now();
        let elapsed = now - self.at;
        self.laps.push((name, elapsed));
        self.at = now;
        elapsed
    }

    /// `-v`'s `[zeebra] cli ...` lines. Named apart from the solver's own `[zeebra] <stage>` and
    /// `[zeebra] total` lines, which the panel scripts read as the engine clock.
    fn report(&self) {
        let ms = |elapsed: &Duration| elapsed.as_secs_f64() * 1e3;
        for (name, elapsed) in &self.laps {
            eprintln!("[zeebra] cli {}: {:.3} ms", name, ms(elapsed));
            if *name == "call" {
                let mut inside = Duration::ZERO;
                for (stage, elapsed) in &self.call {
                    eprintln!("[zeebra] cli call/{}: {:.3} ms", stage, ms(elapsed));
                    inside += *elapsed;
                }
                let rest = elapsed.saturating_sub(inside);
                eprintln!("[zeebra] cli call/unstaged: {:.3} ms", ms(&rest));
            }
        }
        eprintln!(
            "[zeebra] cli process: {:.3} ms",
            ms(&self.started.elapsed())
        );
    }
}

/// Solve, returning the text to write.
fn run(arguments: &Arguments, clocks: &mut Clocks) -> Result<String, Exit> {
    let text = read_input(&arguments.file)?;
    clocks.lap("read");
    let parsed = input::parse(&text)
        .map_err(|error| Exit::new(EXIT_BAD_INPUT, format!("{}: {}", arguments.file, error)))?;
    clocks.lap("parse input");
    // The dispatch's field and its characteristic, for an extension.
    let mut served_extension = None;
    // The modulus in decimal names every field; the `u64` exists only below 2^64.
    let (modulus, small) = match parsed.field {
        Field::Prime(p) => (p.to_string(), Some(p)),
        Field::WidePrime(p) => (p, None),
        Field::Zero => {
            return Err(Exit::new(
                EXIT_UNSUPPORTED,
                "characteristic 0 is not supported: Zeebra computes over finite fields",
            ))
        }
        Field::Extension {
            characteristic,
            degree,
            modulus,
        } => {
            let field = extension::field(characteristic, degree, modulus).map_err(|refusal| {
                let (status, reason) = match refusal {
                    extension::Refusal::Unserved(reason) => (EXIT_UNSUPPORTED, reason),
                    extension::Refusal::Malformed(reason) => (EXIT_BAD_INPUT, reason),
                };
                Exit::new(
                    status,
                    format!("GF({}^{}): {}", characteristic, degree, reason),
                )
            })?;
            served_extension = Some((field, characteristic));
            (format!("{}^{}/{}", characteristic, degree, modulus), None)
        }
    };
    let characteristic = modulus.as_str();
    let variables = parsed.variables;
    let mut run_variables = variables.clone();
    let mut system = parsed.system;
    let mut order = MonomialOrder::GradedReverseLexicographic;
    if let Some(Derived::Eliminate(k)) = arguments.derived {
        if k >= variables.len() {
            return Err(Exit::new(
                EXIT_BAD_INPUT,
                format!(
                    "--eliminate {} leaves no variable of the {}; it takes 1 to {}",
                    k,
                    variables.len(),
                    variables.len().saturating_sub(1)
                ),
            ));
        }
        let grevlex = BlockOrderKind::GradedReverseLexicographic;
        let blocks = BlockOrder::checked(variables.len(), k, grevlex, grevlex)
            .map_err(|error| Exit::new(EXIT_FAILURE, error.to_string()))?;
        order = MonomialOrder::Block(blocks);
    }
    if arguments.derived == Some(Derived::Saturate) {
        // Rabinowitsch: I : g^∞ = (I + <1 - t*g>) ∩ k[x], with t first so the two-block order
        // eliminates it as `--task eliminate --eliminate 1` would.
        let by = arguments.saturate_by.as_deref().unwrap_or_default();
        let t = fresh_variable(&variables);
        let generator = rabinowitsch(&t, by)
            .map_err(|error| Exit::new(EXIT_BAD_INPUT, format!("--by {:?}: {}", by, error)))?;
        run_variables.insert(0, t);
        system.push(
            match zeebra::integers::big_uint::BigUInt::from_dec_str(&modulus) {
                Ok(p) => input::reduce_coefficients(&generator, &p),
                Err(_) => generator,
            },
        );
        let grevlex = BlockOrderKind::GradedReverseLexicographic;
        let blocks = BlockOrder::checked(run_variables.len(), 1, grevlex, grevlex)
            .map_err(|error| Exit::new(EXIT_FAILURE, error.to_string()))?;
        order = MonomialOrder::Block(blocks);
    }
    // The width the solver runs at: one more than the input's for saturation.
    let width = run_variables.len();

    let (f4_options, fglm_options) = engine_options(arguments);
    let mut solver = ZeebraSolver::new()
        .with_f4_options(f4_options)
        .with_fglm_options(fglm_options)
        .serving_solution_tasks()
        // #1824: the basis written in the layout printed here, on the run's workers, and not
        // the quotient dimension, which nothing here prints.
        .answering_in_msolve_layout()
        .skipping_the_quotient_dimension();
    // Without --time-limit nothing stops the run on the clock; the contract still needs a value.
    let wall = arguments
        .time_limit
        .unwrap_or(Duration::from_secs(100 * 365 * 24 * 3600));
    let limits = Limits::wall(wall).with_workers(arguments.threads);
    clocks.lap("set up");
    let problem = wide::Problem {
        variables: &run_variables,
        system: &system,
        order,
        task: arguments.task,
    };
    let finished = match served_extension {
        Some((field, _)) => Some(wide::run_in(field, &solver, &problem, &limits).map_err(
            |error| match error {
                RingError::Width { .. } => Exit::new(
                    EXIT_UNSUPPORTED,
                    format!(
                        "GF({}) with {} variables is not built into this binary; zeebra --help \
                         lists what it serves",
                        modulus, width
                    ),
                ),
                refused => Exit::new(EXIT_BAD_INPUT, format!("GF({}): {}", modulus, refused)),
            },
        )?),
        None => wide::run(&solver, &modulus, &problem, &limits),
    };
    let (status, measurement) = match (finished, small) {
        (Some(finished), _) => finished,
        (None, Some(p)) => {
            let built_in = ZeebraSolver::built_in_instantiations()
                .iter()
                .any(|(q, widths)| *q == p && widths.contains(&width));
            if !built_in {
                solver = serve_at_runtime(solver, p, width)?;
            }
            let instance = Instance::new(
                arguments.file.as_str(),
                "input",
                FieldSpec::prime(p),
                run_variables.clone(),
                system,
                order,
            );
            let report = solver.run(&instance, arguments.task, &limits);
            (report.status, report.measurement)
        }
        (None, None) => {
            return Err(Exit::new(
                EXIT_UNSUPPORTED,
                format!(
                    "GF({}) with {} variables is not built into this binary; zeebra --help lists \
                     what it serves",
                    modulus, width
                ),
            ))
        }
    };
    clocks.lap("call");
    clocks.call = measurement.stages.clone();

    if arguments.verbose {
        for (stage, elapsed) in &measurement.stages {
            eprintln!("[zeebra] {}: {:.3} ms", stage, elapsed.as_secs_f64() * 1e3);
        }
        eprintln!(
            "[zeebra] total: {:.3} ms",
            measurement.wall.as_secs_f64() * 1e3
        );
    }

    let answer = match status {
        RunStatus::Complete(answer) | RunStatus::Verified(answer, _) => answer,
        RunStatus::Unsupported(Unsupported::Representation { .. }) => {
            return Err(Exit::new(
                EXIT_UNSUPPORTED,
                format!(
                    "GF({}) with {} variables is not built into this binary; zeebra --help lists \
                     the pairs it serves",
                    characteristic, width
                ),
            ))
        }
        RunStatus::Unsupported(reason) => {
            return Err(Exit::new(EXIT_UNSUPPORTED, reason.to_string()))
        }
        RunStatus::StoppedByLimit(LimitStop::WallClock { limit, .. }) => {
            return Err(Exit::new(
                EXIT_LIMIT,
                format!("stopped by the time limit of {:.3} s", limit.as_secs_f64()),
            ))
        }
        RunStatus::StoppedByLimit(stop) => {
            return Err(Exit::new(
                EXIT_LIMIT,
                format!("stopped by a budget: {}", stop),
            ))
        }
        RunStatus::Failed(RunFailure::Unparsable { value, .. }) => {
            return Err(Exit::new(
                EXIT_BAD_INPUT,
                format!("{}: cannot parse a generator: {}", arguments.file, value),
            ))
        }
        RunStatus::Failed(failure) => return Err(Exit::new(EXIT_FAILURE, failure.to_string())),
    };

    // Over an extension the solver writes an element as its coordinates; the answer is in the
    // input's convention, the element's index.
    let answer = match served_extension {
        Some((_, p)) => {
            let indexed = |text: String| {
                extension::indexed(&text, p).map_err(|error| Exit::new(EXIT_FAILURE, error))
            };
            let mut answer = answer;
            if let Some(basis) = answer.basis.take() {
                answer.basis = Some(basis.into_iter().map(indexed).collect::<Result<_, _>>()?);
            }
            if let Some(points) = answer.solutions.take() {
                let points = points
                    .into_iter()
                    .map(|point| point.into_iter().map(indexed).collect::<Result<_, _>>())
                    .collect::<Result<_, _>>()?;
                answer.solutions = Some(points);
            }
            if let Some(eliminant) = answer.eliminant.take() {
                answer.eliminant = Some(indexed(eliminant)?);
            }
            answer
        }
        None => answer,
    };
    let missing = |what: &str| Exit::new(EXIT_FAILURE, format!("the engine reported no {}", what));
    let guarantee = answer.probabilistic;
    let render_failed =
        |error: String| Exit::new(EXIT_FAILURE, format!("cannot render the answer: {}", error));
    match arguments.derived {
        Some(Derived::Eliminate(k)) => {
            // Under an elimination order the basis elements free of the eliminated block are a
            // Gröbner basis of the elimination ideal, reduced and under grevlex in what is left.
            let mut kept = Vec::new();
            for element in answer.basis.ok_or_else(|| missing("basis"))? {
                if output::free_of_first(&element, &variables, k).map_err(render_failed)? {
                    kept.push(element);
                }
            }
            return Ok(output::elimination(
                &kept,
                &variables[k..],
                &variables[..k],
                characteristic,
                guarantee.as_ref(),
            ));
        }
        Some(Derived::Saturate) => {
            let mut kept = Vec::new();
            for element in answer.basis.ok_or_else(|| missing("basis"))? {
                if output::free_of_first(&element, &run_variables, 1).map_err(render_failed)? {
                    kept.push(element);
                }
            }
            let by = arguments.saturate_by.as_deref().unwrap_or_default();
            return Ok(output::saturation(
                &kept,
                &variables,
                by,
                characteristic,
                guarantee.as_ref(),
            ));
        }
        Some(Derived::Dimension) => {
            let leading = answer
                .invariants
                .leading_monomials
                .ok_or_else(|| missing("leading monomials"))?;
            let numerator = hilbert_numerator(&leading, &variables)?;
            return Ok(output::dimension(
                &output::Dimension::from_series(&numerator, variables.len()),
                &variables,
                characteristic,
                guarantee.as_ref(),
            ));
        }
        None => {}
    }
    let rendered = match arguments.task {
        Task::ReducedGrobnerBasis => Ok(output::basis(
            &answer.basis.ok_or_else(|| missing("basis"))?,
            &variables,
            characteristic,
            MonomialOrder::GradedReverseLexicographic,
            guarantee.as_ref(),
        )),
        Task::LexBasisByConversion => Ok(output::basis(
            &answer.basis.ok_or_else(|| missing("basis"))?,
            &variables,
            characteristic,
            MonomialOrder::Lexicographic,
            guarantee.as_ref(),
        )),
        Task::UnivariateEliminant => output::eliminant(
            &answer.eliminant.ok_or_else(|| missing("eliminant"))?,
            &variables,
            characteristic,
            guarantee.as_ref(),
        ),
        _ => Ok(output::solutions(
            &answer.solutions.ok_or_else(|| missing("solutions"))?,
            &variables,
            characteristic,
        )),
    };
    rendered
        .map_err(|error| Exit::new(EXIT_FAILURE, format!("cannot render the answer: {}", error)))
}

/// A variable name the input does not use, for the `t` of the Rabinowitsch construction: `t`, or
/// else the first free `t1`, `t2`, ... (letters and digits only, as the polynomial parser reads).
fn fresh_variable(variables: &[String]) -> String {
    let mut name = "t".to_string();
    let mut suffix = 0;
    while variables.contains(&name) {
        suffix += 1;
        name = format!("t{}", suffix);
    }
    name
}

/// `1 - t*g`, written out term by term because the input grammar has no parentheses.
///
/// `g` is a sum of terms in the input's grammar, where `+` and `-` only ever separate terms: an
/// exponent is a non-negative integer, so neither sign can appear inside a term.
fn rabinowitsch(t: &str, g: &str) -> Result<String, String> {
    let g: String = g.chars().filter(|c| !c.is_whitespace()).collect();
    if g.is_empty() {
        return Err("an empty polynomial".to_string());
    }
    if let Some(c) = g.chars().find(|c| matches!(c, '(' | ')' | ',')) {
        return Err(format!("{:?} is not part of the input grammar", c));
    }
    // The term's sign flips: 1 - t*(+a) is 1 - a*t, and 1 - t*(-a) is 1 + a*t. A leading
    // coefficient stays first, where the grammar expects it.
    let flush = |sign: char, term: &str, generator: &mut String| {
        if term.is_empty() {
            return Err("a sign with no term after it".to_string());
        }
        generator.push(if sign == '-' { '+' } else { '-' });
        match term.split_once('*') {
            Some((coefficient, rest)) if coefficient.chars().all(|c| c.is_ascii_digit()) => {
                generator.push_str(&format!("{}*{}*{}", coefficient, t, rest))
            }
            None if term.chars().all(|c| c.is_ascii_digit()) => {
                generator.push_str(&format!("{}*{}", term, t))
            }
            _ => generator.push_str(&format!("{}*{}", t, term)),
        }
        Ok(())
    };
    let mut generator = "1".to_string();
    let mut sign = '+';
    let mut term = String::new();
    for (i, c) in g.chars().enumerate() {
        if c == '+' || c == '-' {
            if i > 0 {
                flush(sign, &term, &mut generator)?;
                term.clear();
            }
            sign = c;
        } else {
            term.push(c);
        }
    }
    flush(sign, &term, &mut generator)?;
    Ok(generator)
}

/// The Hilbert series numerator of the monomial ideal the `leading` monomials generate.
fn hilbert_numerator(leading: &[String], variables: &[String]) -> Result<Vec<i128>, Exit> {
    let mut exponents = Vec::with_capacity(leading.len());
    for monomial in leading {
        let vector = output::exponents(monomial, variables)
            .map_err(|error| Exit::new(EXIT_FAILURE, error))?;
        let vector: Vec<u32> = vector
            .into_iter()
            .map(u32::try_from)
            .collect::<Result<_, _>>()
            .map_err(|_| {
                Exit::new(
                    EXIT_FAILURE,
                    format!("{} has an exponent past u32", monomial),
                )
            })?;
        exponents.push(vector);
    }
    struct Series<'a>(&'a [Vec<u32>]);
    impl RingJob for Series<'_> {
        type Output = Result<HilbertSeries, HilbertError>;

        fn run<const N: usize, const M: usize, F: ServedField>(self) -> Self::Output {
            let monomials: Vec<Monomial<N>> = self.0.iter().map(|e| Monomial::new(e)).collect();
            HilbertSeries::of_monomial_ideal(&monomials)
        }
    }
    // A monomial ideal has no coefficient field, and the dispatch wants one named. The job
    // makes no element of it.
    let series = at_width::<RuntimePrimeField, _>(variables.len(), Series(&exponents))
        .ok_or_else(|| {
            Exit::new(
                EXIT_UNSUPPORTED,
                format!(
                    "--task dimension serves 1 to 14 variables, not {}",
                    variables.len()
                ),
            )
        })?
        .map_err(|error| Exit::new(EXIT_LIMIT, format!("the Hilbert series: {}", error)))?;
    Ok(series.numerator().to_vec())
}

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let outcome = parse_arguments(&arguments).and_then(|parsed| match parsed {
        None => Ok(()),
        Some(parsed) => {
            let mut clocks = Clocks::new();
            let text = run(&parsed, &mut clocks)?;
            clocks.lap("render");
            let written = match &parsed.output {
                Some(path) => std::fs::write(path, &text),
                None => std::io::stdout().lock().write_all(text.as_bytes()),
            };
            clocks.lap("write");
            drop(text);
            clocks.lap("release");
            if parsed.verbose {
                clocks.report();
            }
            written.map_err(|error| {
                Exit::new(
                    EXIT_BAD_INPUT,
                    format!("cannot write the answer: {}", error),
                )
            })
        }
    });
    match outcome {
        Ok(()) => ExitCode::SUCCESS,
        Err(exit) => {
            eprintln!("zeebra: {}", exit.message);
            ExitCode::from(exit.code)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn arguments(list: &[&str]) -> Result<Option<Arguments>, Exit> {
        parse_arguments(&list.iter().map(|s| s.to_string()).collect::<Vec<_>>())
    }

    #[test]
    fn test_arguments_parse_and_default() {
        let parsed = arguments(&["-f", "in.ms", "--task", "lex", "-t", "3"])
            .ok()
            .flatten()
            .unwrap();
        assert_eq!(parsed.file, "in.ms");
        assert_eq!(parsed.task, Task::LexBasisByConversion);
        assert_eq!(parsed.threads, 3);
        assert!(parsed.time_limit.is_none());
        let parsed = arguments(&["-f", "in.ms"]).ok().flatten().unwrap();
        assert_eq!(parsed.task, Task::ReducedGrobnerBasis);
        assert!(parsed.monte_carlo.is_none());
    }

    // #1357: the derived tasks run the basis task, and eliminate carries its count.
    #[test]
    fn test_derived_tasks_parse() {
        let parsed = |list: &[&str]| arguments(list).ok().flatten().unwrap();
        let eliminate = parsed(&["-f", "x", "--eliminate", "2", "--task", "eliminate"]);
        assert_eq!(eliminate.derived, Some(Derived::Eliminate(2)));
        assert_eq!(eliminate.task, Task::ReducedGrobnerBasis);
        let dimension = parsed(&["-f", "x", "--task", "dimension"]);
        assert_eq!(dimension.derived, Some(Derived::Dimension));
        assert_eq!(parsed(&["-f", "x", "--task", "lex"]).derived, None);
        let saturate = parsed(&["-f", "x", "--task", "saturate", "--by", "x*y-1"]);
        assert_eq!(saturate.derived, Some(Derived::Saturate));
        assert_eq!(saturate.saturate_by.as_deref(), Some("x*y-1"));
    }

    // 1 - t*g term by term, each sign flipped and each coefficient kept first.
    #[test]
    fn test_rabinowitsch_writes_one_minus_t_g() {
        assert_eq!(rabinowitsch("t", "x").unwrap(), "1-t*x");
        assert_eq!(
            rabinowitsch("t", "x^2 - 3*y + 5").unwrap(),
            "1-t*x^2+3*t*y-5*t"
        );
        assert_eq!(rabinowitsch("t", "-x*y").unwrap(), "1+t*x*y");
        for bad in ["", "x+", "x+-y", "(x)", "x,y"] {
            assert!(rabinowitsch("t", bad).is_err(), "{:?}", bad);
        }
        let names = |list: &[&str]| list.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        assert_eq!(fresh_variable(&names(&["x", "y"])), "t");
        assert_eq!(fresh_variable(&names(&["t", "t1", "x"])), "t2");
    }

    // #1336: --probabilistic sets the whole-call bound and the seed it was given.
    #[test]
    fn test_probabilistic_flags_set_the_bound_and_seed() {
        use zeebra::grobner::SeedSource;
        let zeros = |list: &[&str]| {
            arguments(list)
                .ok()
                .flatten()
                .unwrap()
                .monte_carlo
                .expect("probabilistic")
        };
        let bits = |zeros: MonteCarloZeros| match zeros.policy {
            ZeroTestPolicy::FailureIndexed { bound_bits } => bound_bits,
            other => panic!("{:?}", other),
        };
        let default = zeros(&["-f", "x", "--probabilistic"]);
        assert_eq!(bits(default), 32);
        assert_eq!(default.seed_source, SeedSource::Entropy);
        let given = zeros(&["-f", "x", "--probabilistic", "--seed", "7"]);
        assert_eq!((given.seed, given.seed_source), (7, SeedSource::Fixed));
        for (text, expected) in [("2^-40", 40), ("1e-12", 40), ("0.25", 2), ("0.3", 2)] {
            let list = ["-f", "x", "--probabilistic", "--error-bound", text];
            assert_eq!(bits(zeros(&list)), expected, "{}", text);
        }
    }

    // #1566, #1354: --engine picks the dispatcher, the default, or conventional F4; Monte Carlo
    // F4 is conventional, and is refused only beside an explicit --engine adaptive.
    #[test]
    fn test_engine_flag_picks_the_graded_engine() {
        let engine = |list: &[&str]| arguments(list).ok().flatten().unwrap().engine;
        assert_eq!(engine(&["-f", "x"]), GradedEngine::Adaptive);
        assert_eq!(
            engine(&["-f", "x", "--probabilistic"]),
            GradedEngine::Conventional
        );
        assert_eq!(
            engine(&["-f", "x", "--engine", "f4"]),
            GradedEngine::Conventional
        );
        assert_eq!(
            engine(&["-f", "x", "--engine", "adaptive"]),
            GradedEngine::Adaptive
        );
    }

    // #1730: --memory-ceiling derives the basis and conversion limits from one size and keeps
    // --time-limit; without it both are the library defaults.
    #[test]
    fn test_memory_ceiling_flag_derives_the_engine_limits() {
        use zeebra::grobner::ResourcePolicy;
        let parsed = |list: &[&str]| arguments(list).ok().flatten().unwrap();
        let (f4, fglm) = engine_options(&parsed(&["-f", "x"]));
        assert_eq!(f4.limits, F4Limits::default());
        assert_eq!(fglm, FglmOptions::default());

        let stated = parsed(&["-f", "x", "--memory-ceiling", "64G", "--time-limit", "5"]);
        assert_eq!(stated.memory_ceiling, Some(64 << 30));
        let policy = ResourcePolicy::from_memory_ceiling(64 << 30);
        let (f4, fglm) = engine_options(&stated);
        assert_eq!(f4.limits.memory_ceiling, Some(64 << 30));
        assert_eq!(f4.limits.max_live_bytes, policy.live_bytes());
        assert_eq!(f4.limits.max_matrix_rows, policy.matrix_rows());
        assert_eq!(f4.limits.max_wall_time, Some(Duration::from_secs(5)));
        assert_eq!(fglm.max_quotient_dimension, policy.quotient_dimension());
        assert_eq!(fglm.max_operator_bytes, policy.operator_bytes());
        for bad in ["0", "64GB", "lots"] {
            let Err(exit) = arguments(&["-f", "x", "--memory-ceiling", bad]) else {
                panic!("{:?} should be refused", bad)
            };
            assert_eq!(exit.code, EXIT_BAD_INPUT);
        }
    }

    #[test]
    fn test_malformed_arguments_are_bad_input() {
        for list in [
            &[][..],
            &["-f"],
            &["-f", "x", "--memory-ceiling"],
            &["-f", "x", "--task", "groebner"],
            &["-f", "x", "--threads", "0"],
            &["-f", "x", "--time-limit", "-1"],
            &["-f", "x", "--frobnicate"],
            &["-f", "x", "--seed", "7"],
            &["-f", "x", "--error-bound", "1e-9"],
            &["-f", "x", "--probabilistic", "--error-bound", "0"],
            &["-f", "x", "--probabilistic", "--error-bound", "1"],
            &["-f", "x", "--probabilistic", "--error-bound", "2^-0"],
            &["-f", "x", "--probabilistic", "--error-bound", "2^-1023"],
            &["-f", "x", "--probabilistic", "--seed", "-1"],
            &["-f", "x", "--probabilistic", "--task", "solutions"],
            &["-f", "x", "--engine", "sig"],
            &["-f", "x", "--engine", "adaptive", "--probabilistic"],
            &["-f", "x", "--task", "eliminate"],
            &["-f", "x", "--task", "eliminate", "--eliminate", "0"],
            &["-f", "x", "--eliminate", "1"],
            &["-f", "x", "--task", "gb", "--eliminate", "1"],
            &["-f", "x", "--task", "saturate"],
            &["-f", "x", "--by", "y"],
            &["-f", "x", "--task", "dimension", "--by", "y"],
        ] {
            let Err(exit) = arguments(list) else {
                panic!("{:?} should be refused", list)
            };
            assert_eq!(exit.code, EXIT_BAD_INPUT, "{:?}", list);
        }
    }
}
