//! Differential testing of Zeebra's zero-dimensional pipeline against Singular.
//!
//! Generates deterministic polynomial systems, asks Singular about each one, and compares every
//! intermediate result: the grevlex Gröbner basis, the quotient dimension, the standard monomials,
//! the normal form of each border monomial, each multiplication-operator column, and the lex
//! basis.
//!
//! ```text
//! cargo run --release --features differential-tool --bin zeebra-differential -- --systems 500
//! cargo run --release --features differential-tool --bin zeebra-differential -- --help
//! ```
//!
//! Exits non-zero if anything disagreed *or* if the oracle failed to answer about any system. A
//! sweep that could not consult its oracle has validated nothing, and must not look like a pass.

use std::{
    io::Write,
    path::PathBuf,
    process::ExitCode,
    time::{Duration, Instant},
};

use zeebra::grobner::fglm::{FglmOptions, OperatorConstruction, OperatorStorage};
use zeebra::grobner::F4Options;

use zeebra::grobner::differential::{
    check::{SUPPORTED_FIELDS, SUPPORTED_VARIABLES},
    check_ideal_operations, emit_failure, emit_named_fixture_module, run_sweep, CaseField, Failure,
    IdealOperationCase, SingularOracle, SweepOptions, SweepReport, SystemOutcome,
    OPERATION_VARIABLES,
};

/// Per-system Singular time limit when `--timeout` is not given.
///
/// Named so that [`sweep_flags`] can tell a given value from the default and echo only the former
/// into a committed fixture header.
const DEFAULT_TIMEOUT: Duration = Duration::from_secs(30);

/// What the command was asked to do.
struct Arguments {
    sweep: SweepOptions,
    singular: String,
    timeout: Duration,
    work_dir: PathBuf,
    keep_files: bool,
    fixtures: Option<PathBuf>,
    fixture_table: String,
    failures: PathBuf,
    quiet: bool,
    ideal_operations: bool,
}

const USAGE: &str = "\
zeebra-differential — compare Zeebra's zero-dimensional pipeline against Singular

USAGE
    cargo run --release --features differential-tool --bin zeebra-differential -- [OPTIONS]

OPTIONS
    --oracle <name>          Oracle to compare against. Only `singular` is implemented.
    --singular <path>        Singular executable. Default: Singular
    --seed <n>               Base seed; system i is generated from seed + i. Default: 12345
    --systems <n>            Systems to check. Default: 48
    --min-variables <n>      Smallest variable count. Default: 2
    --max-variables <n>      Largest variable count. Default: 5
    --fields <csv>           Fields to sweep, as `p` or `2^m/modulus` — so `2` is GF(2) and
                             `2^8/283` is GF(2^8) modulo x^8+x^4+x^3+x+1.
                             Default: every supported one.
                             `--characteristics` is accepted as the old name.
    --max-degree <d>         Largest total degree of a generated term. Default: 3
    --max-terms <t>          Largest number of terms in a generated polynomial. Default: 4
    --timeout <seconds>      Per-system Singular time limit. Default: 30
    --operator-construction <s>
                             per-column | deduplicated-border | batched-border.
                             Default: batched-border, the `FglmOptions` default
    --operator-storage <s>   sparse | adaptive | dense.
                             Default: adaptive, the `FglmOptions` default
    --minimize-attempts <n>  Shrink candidates per failing system, 0 to disable. Default: 40
    --minimize-seconds <s>   Wall-clock for shrinking one failing system. Default: 20
    --jobs <n>               Systems to check concurrently, one Singular each. Default: 1.
                             The report does not depend on this: the systems are independent
                             and it is assembled in index order whatever finishes first.
    --ideal-operations       Compare saturation, ideal quotients and intersections instead of the
                             zero-dimensional pipeline, at 2 to 4 variables. Reads --seed,
                             --systems, --fields, the variable range, --timeout, --work-dir,
                             --keep-files, --quiet and --fixtures (a text table); the rest
                             is ignored.
    --fixtures <path>        Write the agreeing cases as a Rust fixture module.
    --fixture-table <name>   Constant the fixture module declares. Default: FIXTURES
    --failures <dir>         Where to write failing cases. Default: target/differential-failures
    --work-dir <dir>         Scratch directory for Singular scripts. Default: a temporary one
    --keep-files             Keep every Singular script and its output, not only failures'.
    --quiet                  Only print the summary.
    -h, --help               This.

EXIT STATUS
    0  every system agreed, or was explicitly skipped as an unsupported shape
    1  something disagreed, Zeebra could not finish, or the oracle did not answer
    2  the arguments were not understood
";

fn main() -> ExitCode {
    let arguments = match parse_arguments() {
        Ok(Some(arguments)) => arguments,
        Ok(None) => {
            print!("{}", USAGE);
            return ExitCode::SUCCESS;
        }
        Err(message) => {
            eprintln!("{}\n\n{}", message, USAGE);
            return ExitCode::from(2);
        }
    };

    if arguments.ideal_operations {
        return match run_ideal_operations(arguments) {
            Ok(true) => ExitCode::SUCCESS,
            Ok(false) => ExitCode::FAILURE,
            Err(message) => {
                eprintln!("{}", message);
                ExitCode::FAILURE
            }
        };
    }

    match run(arguments) {
        Ok(report) if report.clean() => ExitCode::SUCCESS,
        Ok(_) => ExitCode::FAILURE,
        Err(message) => {
            eprintln!("{}", message);
            ExitCode::FAILURE
        }
    }
}

fn run(arguments: Arguments) -> Result<SweepReport, String> {
    // One oracle per job, each with its own scratch subdirectory: `interrogate` takes `&mut self`
    // and the scratch names come from a per-oracle counter.
    let mut oracles = SingularOracle::fleet(
        &arguments.singular,
        &arguments.work_dir,
        arguments.timeout,
        arguments.keep_files,
        arguments.sweep.jobs,
    )
    .map_err(|e| format!("cannot prepare the oracle: {}", e))?;

    // Before the sweep rather than per system: the alternative is discovering that Singular is
    // absent once for each of five hundred systems.
    let version = oracles[0]
        .version()
        .map_err(|e| format!("cannot run Singular: {}", e))?;

    println!(
        "# Zeebra against Singular build {}, seed {}, {} systems",
        version, arguments.sweep.seed, arguments.sweep.systems
    );
    let fields: Vec<String> = arguments
        .sweep
        .fields
        .iter()
        .map(|field| field.to_string())
        .collect();
    println!(
        "# variables {:?}, fields {:?}, degree <= {}, terms <= {}",
        arguments.sweep.variables, fields, arguments.sweep.max_degree, arguments.sweep.max_terms
    );
    println!(
        "# operator construction: {:?}, storage: {:?}",
        arguments.sweep.fglm.operator_construction, arguments.sweep.fglm.operator_storage
    );
    println!(
        "# scratch in {}, {} job(s)",
        arguments.work_dir.display(),
        arguments.sweep.jobs
    );
    println!();

    let started = Instant::now();
    let quiet = arguments.quiet;
    let mut report = run_sweep(
        &arguments.sweep,
        &mut oracles,
        &mut |index, system, outcome| {
            if quiet && outcome.agreed() {
                return;
            }
            let prefix = match outcome {
                SystemOutcome::Agreed { .. } => "ok  ",
                SystemOutcome::Disagreed { .. } => "FAIL",
                SystemOutcome::OracleFailed { .. } => "ERR ",
                SystemOutcome::ZeebraFailed { .. } => "ERR ",
                SystemOutcome::Unsupported { .. } => "skip",
            };
            println!(
                "{} [{:>4}] {:<22} {}",
                prefix,
                index,
                system.name(),
                outcome.summary()
            );
            std::io::stdout().flush().expect("stdout");
        },
    );
    let elapsed = started.elapsed();

    for failure in &report.failures {
        match save_failure(&arguments.failures, failure) {
            Ok(path) => println!("\nsaved {} to {}", failure.original.name(), path.display()),
            Err(e) => println!("\ncould not save {}: {}", failure.original.name(), e),
        }
    }

    if let Some(path) = &arguments.fixtures {
        // Sorted so that regenerating with the same arguments gives the same file, byte for byte,
        // rather than a diff that depends on the order the sweep happened to finish in.
        report.agreed_cases.sort_by(|a, b| a.name.cmp(&b.name));
        let module = emit_named_fixture_module(
            &report.agreed_cases,
            &version,
            &sweep_flags(&arguments),
            &arguments.fixture_table,
            &path.display().to_string(),
        );
        std::fs::write(path, module)
            .map_err(|e| format!("cannot write {}: {}", path.display(), e))?;
        println!(
            "\nwrote {} fixtures to {}; run `cargo fmt` over it",
            report.agreed_cases.len(),
            path.display()
        );
    }

    summarize(&report, elapsed);
    Ok(report)
}

/// Sweep the ideal operations, and say whether every system agreed.
///
/// System `i` takes seed `seed + i` and walks fields within variable counts, as [`run_sweep`]'s
/// systems do, so a multiple of their product covers every pair equally.
fn run_ideal_operations(arguments: Arguments) -> Result<bool, String> {
    let sweep = &arguments.sweep;
    let variables: Vec<usize> = OPERATION_VARIABLES
        .iter()
        .copied()
        .filter(|count| sweep.variables.contains(count))
        .collect();
    if variables.is_empty() {
        return Err(format!(
            "the ideal operations are checked at {:?} variables",
            OPERATION_VARIABLES
        ));
    }
    let mut oracle = SingularOracle::new(
        &arguments.singular,
        &arguments.work_dir,
        arguments.timeout,
        arguments.keep_files,
    )
    .map_err(|e| format!("cannot prepare the oracle: {}", e))?;
    let version = oracle
        .version()
        .map_err(|e| format!("cannot run Singular: {}", e))?;

    let mut agreed: Vec<IdealOperationCase> = Vec::new();
    let mut failed = 0;
    for index in 0..sweep.systems {
        let seed = sweep.seed + index as u64;
        let count = variables[index % variables.len()];
        let field = sweep.fields[index / variables.len() % sweep.fields.len()];
        let name = format!("{}-v{}-{}", seed, count, field);
        match check_ideal_operations(seed, count, field, &mut oracle, &sweep.f4) {
            Ok(case) => {
                if !arguments.quiet {
                    println!("ok   [{:>4}] {}", index, name);
                }
                agreed.push(case);
            }
            Err(failure) => {
                failed += 1;
                println!("FAIL [{:>4}] {} {}", index, name, failure);
                if let Ok(question) = IdealOperationCase::draw(seed, count, field) {
                    println!("{}", question);
                }
            }
        }
    }

    if let Some(path) = &arguments.fixtures {
        let fields: Vec<String> = sweep.fields.iter().map(|f| f.to_string()).collect();
        let timeout = match arguments.timeout {
            DEFAULT_TIMEOUT => String::new(),
            given => format!(" --timeout {}", given.as_secs()),
        };
        let mut text = format!(
            "# Singular build {}. Written by\n# zeebra-differential --ideal-operations --seed {} \
             --systems {} --min-variables {} --max-variables {} --fields {}{} --fixtures {}\n",
            version,
            sweep.seed,
            sweep.systems,
            variables[0],
            variables[variables.len() - 1],
            fields.join(","),
            timeout,
            path.display()
        );
        for case in &agreed {
            text.push_str(&format!("\n{}", case));
        }
        std::fs::write(path, text)
            .map_err(|e| format!("cannot write {}: {}", path.display(), e))?;
    }
    println!(
        "Singular build {}: {} agreed, {} did not, of {}",
        version,
        agreed.len(),
        failed,
        sweep.systems
    );
    Ok(failed == 0)
}

/// The flags that reproduce this sweep, for the generated fixture module's header.
///
/// Spelled out rather than taken from `std::env::args`, so that a table regenerated through a
/// wrapper script still records flags the tool itself accepts. Only the ones that change which
/// systems are generated, *plus `--timeout`*: the oracle's path, the scratch directory and
/// `--jobs` do not, and including any of them would make the committed fixture header turn over on
/// a change that cannot alter a single recorded answer.
///
/// `--timeout` is the exception because it does not change which systems are **generated** and does
/// change which are **recorded**: `FIXTURES_GF256MQ`'s seed yields 39 fixtures at the default 30 s
/// and 40 at 300 s, because one five-variable system takes Singular longer than the default allows.
/// A header that omitted it would not reproduce its own table (#421). Echoed only when it differs
/// from the default, so the existing headers do not turn over.
fn sweep_flags(arguments: &Arguments) -> String {
    let sweep = &arguments.sweep;
    let fields: Vec<String> = sweep.fields.iter().map(|f| f.to_string()).collect();
    let mut flags = format!(
        "--seed {} --systems {} --min-variables {} --max-variables {} --max-degree {} \
         --max-terms {} --fields {}",
        sweep.seed,
        sweep.systems,
        sweep.variables.iter().min().copied().unwrap_or(0),
        sweep.variables.iter().max().copied().unwrap_or(0),
        sweep.max_degree,
        sweep.max_terms,
        fields.join(","),
    );
    if arguments.timeout != DEFAULT_TIMEOUT {
        flags.push_str(&format!(" --timeout {}", arguments.timeout.as_secs()));
    }
    if arguments.fixture_table != "FIXTURES" {
        flags.push_str(&format!(" --fixture-table {}", arguments.fixture_table));
    }
    flags
}

fn summarize(report: &SweepReport, elapsed: Duration) {
    println!();
    println!("## Summary");
    println!();
    println!("| outcome                  | systems |");
    println!("|--------------------------|---------|");
    println!("| agreed                   | {:>7} |", report.agreed);
    println!(
        "|   of which zero-dim      | {:>7} |",
        report.zero_dimensional
    );
    println!("|   of which unit ideal    | {:>7} |", report.unit_ideals);
    println!(
        "|   of which positive-dim  | {:>7} |",
        report.positive_dimensional
    );
    println!(
        "| disagreed                | {:>7} |",
        report.failures.len()
    );
    println!(
        "| oracle did not answer    | {:>7} |",
        report.oracle_failures.len()
    );
    println!(
        "| Zeebra could not finish  | {:>7} |",
        report.zeebra_failures.len()
    );
    println!(
        "| skipped, unsupported     | {:>7} |",
        report.unsupported.len()
    );
    println!("| attempted                | {:>7} |", report.attempted);
    println!();
    println!("Took {:.1}s.", elapsed.as_secs_f64());

    for (name, reason) in &report.oracle_failures {
        println!("oracle failure: {}: {}", name, reason);
    }
    for (name, reason) in &report.zeebra_failures {
        println!("Zeebra failure: {}: {}", name, reason);
    }

    if report.clean() {
        println!("\nEverything compared agreed.");
    } else {
        println!("\nNot clean. An oracle that did not answer is not agreement.");
    }
}

/// Write a failing case where it can be reproduced and committed.
fn save_failure(directory: &PathBuf, failure: &Failure) -> std::io::Result<PathBuf> {
    std::fs::create_dir_all(directory)?;
    let path = directory.join(format!(
        "{}-{}.rs",
        failure.original.name(),
        failure.disagreement.check.name()
    ));
    std::fs::write(
        &path,
        emit_failure(
            &failure.case,
            &failure.disagreement.to_string(),
            &provenance(failure),
        ),
    )?;
    Ok(path)
}

/// How to get back to a failure: the seed, the original system, and what the shrinking did.
fn provenance(failure: &Failure) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "seed {}, GF({}), {} variables\n",
        failure.original.seed,
        failure.original.field,
        failure.original.variables.len()
    ));
    out.push_str(&format!(
        "as generated: {}\n",
        failure.original.render().join(", ")
    ));
    out.push_str(&format!(
        "minimized to: {}\n",
        failure.minimized.render().join(", ")
    ));
    out.push_str(&format!(
        "{} shrinks accepted of {} candidates tried\n",
        failure.shrinks, failure.attempts
    ));
    out
}

fn parse_arguments() -> Result<Option<Arguments>, String> {
    let mut sweep = SweepOptions {
        seed: 12_345,
        systems: 48,
        variables: SUPPORTED_VARIABLES.to_vec(),
        fields: SUPPORTED_FIELDS.to_vec(),
        max_degree: 3,
        max_terms: 4,
        minimize_attempts: 40,
        minimize_budget: Duration::from_secs(20),
        jobs: 1,
        fglm: FglmOptions::default(),
        f4: F4Options::default(),
    };
    let mut singular = "Singular".to_string();
    let mut timeout = DEFAULT_TIMEOUT;
    let mut work_dir = default_work_dir();
    let mut keep_files = false;
    let mut fixtures: Option<PathBuf> = None;
    let mut fixture_table = "FIXTURES".to_string();
    let mut failures = PathBuf::from("target/differential-failures");
    let mut quiet = false;
    let mut ideal_operations = false;
    let mut min_variables = *SUPPORTED_VARIABLES.first().expect("a supported count");
    let mut max_variables = *SUPPORTED_VARIABLES.last().expect("a supported count");

    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let mut index = 0;
    while index < arguments.len() {
        let flag = arguments[index].as_str();
        let mut value = || -> Result<String, String> {
            index += 1;
            arguments
                .get(index)
                .cloned()
                .ok_or_else(|| format!("{} needs a value", flag))
        };

        match flag {
            "-h" | "--help" => return Ok(None),
            "--quiet" => quiet = false_to(&mut quiet),
            "--ideal-operations" => ideal_operations = false_to(&mut ideal_operations),
            "--keep-files" => keep_files = false_to(&mut keep_files),
            "--oracle" => {
                let name = value()?;
                if name != "singular" {
                    return Err(format!(
                        "{:?} is not an implemented oracle; only `singular` is",
                        name
                    ));
                }
            }
            "--singular" => singular = value()?,
            "--seed" => sweep.seed = number(&value()?, flag)?,
            "--systems" => sweep.systems = number(&value()?, flag)?,
            "--min-variables" => min_variables = number(&value()?, flag)?,
            "--max-variables" => max_variables = number(&value()?, flag)?,
            "--max-degree" => sweep.max_degree = number(&value()?, flag)?,
            "--max-terms" => sweep.max_terms = number(&value()?, flag)?,
            "--timeout" => timeout = Duration::from_secs(number(&value()?, flag)?),
            "--operator-storage" => {
                let name = value()?;
                sweep.fglm.operator_storage = match name.as_str() {
                    "sparse" => OperatorStorage::Sparse,
                    "adaptive" => OperatorStorage::Adaptive,
                    "dense" => OperatorStorage::Dense,
                    other => {
                        return Err(format!(
                            "{:?} is not an operator-storage strategy; use sparse, adaptive or \
                             dense",
                            other
                        ))
                    }
                };
            }
            "--operator-construction" => {
                let name = value()?;
                sweep.fglm.operator_construction = match name.as_str() {
                    "per-column" => OperatorConstruction::PerColumn,
                    "deduplicated-border" => OperatorConstruction::DeduplicatedBorder,
                    "batched-border" => OperatorConstruction::BatchedBorder,
                    other => {
                        return Err(format!(
                            "{:?} is not an operator-construction strategy; use per-column, \
                             deduplicated-border or batched-border",
                            other
                        ))
                    }
                };
            }
            "--jobs" => sweep.jobs = number(&value()?, flag)?,
            "--minimize-attempts" => sweep.minimize_attempts = number(&value()?, flag)?,
            "--minimize-seconds" => {
                sweep.minimize_budget = Duration::from_secs(number(&value()?, flag)?)
            }
            // `--characteristics` is the name the committed fixture headers were written with, so
            // it stays accepted: a table whose own regeneration command no longer runs is a table
            // of unknown provenance.
            "--fields" | "--characteristics" => {
                let list = value()?;
                sweep.fields = list
                    .split(',')
                    .map(|f| f.trim().parse::<CaseField>())
                    .collect::<Result<Vec<CaseField>, String>>()?;
            }
            "--fixtures" => fixtures = Some(PathBuf::from(value()?)),
            "--fixture-table" => fixture_table = value()?,
            "--failures" => failures = PathBuf::from(value()?),
            "--work-dir" => work_dir = PathBuf::from(value()?),
            other => return Err(format!("{:?} is not an option", other)),
        }
        index += 1;
    }

    sweep.variables = SUPPORTED_VARIABLES
        .iter()
        .copied()
        .filter(|count| *count >= min_variables && *count <= max_variables)
        .collect();
    if sweep.variables.is_empty() {
        return Err(format!(
            "no supported variable count is between {} and {}; the supported counts are {:?}",
            min_variables, max_variables, SUPPORTED_VARIABLES
        ));
    }
    if sweep.fields.is_empty() {
        return Err("--fields was empty".to_string());
    }
    for field in &sweep.fields {
        if !SUPPORTED_FIELDS.contains(field) {
            return Err(format!(
                "GF({}) is not instantiated; the supported fields are {:?}",
                field, SUPPORTED_FIELDS
            ));
        }
    }
    if sweep.max_terms == 0 {
        return Err("--max-terms must be at least one".to_string());
    }
    if sweep.jobs == 0 {
        return Err("--jobs must be at least one".to_string());
    }

    Ok(Some(Arguments {
        sweep,
        singular,
        timeout,
        work_dir,
        keep_files,
        fixtures,
        fixture_table,
        failures,
        quiet,
        ideal_operations,
    }))
}

/// Set a flag, returning the new value. Exists only so the match arms above stay one line each.
fn false_to(flag: &mut bool) -> bool {
    *flag = true;
    true
}

fn number<T: std::str::FromStr>(value: &str, flag: &str) -> Result<T, String> {
    value
        .parse()
        .map_err(|_| format!("{} does not take {:?}", flag, value))
}

/// A scratch directory unique to this process, under the system temporary directory.
fn default_work_dir() -> PathBuf {
    std::env::temp_dir().join(format!("zeebra-differential-{}", std::process::id()))
}
