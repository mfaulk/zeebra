//! #2603: #2010's arm (`research/2010-extension-field-compare/extfield_arm.rs`) with one more engine,
//! `zeebra-f4`: `ZeebraSolver` under `GradedEngine::Conventional`, so the cell runs conventional F4;
//! one more field, `p2147483647`, for `overshoot_inputs`'s prime rows; and width 13, Katsura-12's.
//!
//! #2010: one engine, one attempt, one fixture cell. `run.py` starts one process per attempt, so
//! the process's wall, CPU and peak RSS are that attempt's and nothing else's.
//!
//!     extfield_arm <cell.sys> --engine zeebra|zeebra-f4|openf4|singular [--workers W] [--wall-s S]
//!                  [--rss-bytes B] [--work DIR] [--basis-out FILE]
//!
//! Prints one JSON line (`schema: extfield-arm-v1`) and writes the basis, one generator a line in
//! the instance's own text, to `--basis-out`. Nothing is verified here: OpenF4 runs through
//! `OpenF4Solver::unverified`, and `run.py` checks every basis outside the attempt.
//!
//! Limits, the same three for every engine: `--wall-s` is Zeebra's F4 `max_wall_time` and the
//! supervisor's kill for OpenF4 and Singular; `--rss-bytes` is Zeebra's `memory_ceiling` (which
//! also derives its live budget and matrix caps) and the supervisor's ceiling for OpenF4 (on Linux,
//! where it can read the child's RSS). `run.py` puts the whole attempt in a capped cgroup on the
//! bench host. `--workers` is Zeebra's thread bound and OpenF4's `--threads`; Singular refuses
//! more than one.
//!
//! Copy into `examples/` to build (this directory's README). The OpenF4 driver is read from
//! `ZEEBRA_OPENF4_DRIVER` or the prefix, Singular from `ZEEBRA_SINGULAR` or `PATH`.
use std::{
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

use zeebra::{
    fields::{Zp2147483647, Zp31, X4_X_1, X8_X4_X3_X2_1, X8_X4_X3_X_1},
    grobner::{
        external::{
            ExternalSolver, FieldSpec, Instance, LimitStop, Limits, OpenF4Solver, RunFailure,
            RunReport, RunStatus, SingularSolver, Task, ZeebraSolver,
        },
        F4Options, GradedEngine,
    },
    MonomialOrder,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

struct Args {
    fixture: PathBuf,
    engine: String,
    workers: usize,
    wall: Duration,
    rss_bytes: Option<u64>,
    work: PathBuf,
    basis_out: Option<PathBuf>,
}

fn parse_args() -> Args {
    let usage = "usage: extfield_arm <cell.sys> --engine E [--workers W] [--wall-s S] \
                 [--rss-bytes B] [--work DIR] [--basis-out FILE]";
    let mut args = std::env::args().skip(1);
    let fixture = PathBuf::from(args.next().expect(usage));
    let mut parsed = Args {
        fixture,
        engine: String::new(),
        workers: 1,
        wall: Duration::from_secs(600),
        rss_bytes: None,
        work: std::env::temp_dir().join("extfield-arm"),
        basis_out: None,
    };
    while let Some(flag) = args.next() {
        let value = args.next().expect(usage);
        match flag.as_str() {
            "--engine" => parsed.engine = value,
            "--workers" => parsed.workers = value.parse().expect(usage),
            "--wall-s" => parsed.wall = Duration::from_secs_f64(value.parse().expect(usage)),
            "--rss-bytes" => parsed.rss_bytes = Some(value.parse().expect(usage)),
            "--work" => parsed.work = PathBuf::from(value),
            "--basis-out" => parsed.basis_out = Some(PathBuf::from(value)),
            _ => panic!("{usage}"),
        }
    }
    assert!(!parsed.engine.is_empty(), "{usage}");
    parsed
}

/// The fixture's field label, variable count and instance.
fn read_fixture(path: &Path) -> (String, usize, Instance) {
    let text = std::fs::read_to_string(path).expect("a readable fixture");
    let (mut row, mut label, mut field, mut variables) = (None, None, None, Vec::new());
    let mut system = Vec::new();
    for line in text.lines() {
        let (key, rest) = line.split_once(' ').unwrap_or((line, ""));
        match key {
            "row" => row = Some(rest.to_string()),
            "field" => {
                let parts: Vec<&str> = rest.split(' ').collect();
                let characteristic: u64 = parts[1].parse().expect("a characteristic");
                let degree: u32 = parts[2].parse().expect("a degree");
                label = Some(parts[0].to_string());
                field = Some(match degree {
                    1 => FieldSpec::prime(characteristic),
                    _ => FieldSpec::extension(characteristic, degree, parts[3]),
                });
            }
            "variables" => variables = rest.split(' ').map(str::to_string).collect(),
            "g" => system.push(rest.to_string()),
            _ => {}
        }
    }
    let label = label.expect("a field line");
    let row = row.expect("a row line");
    let n = variables.len();
    let instance = Instance::new(
        row.clone(),
        row.split('-').next().unwrap_or("planted"),
        field.expect("a field line"),
        variables,
        system,
        ORDER,
    );
    (label, n, instance)
}

/// A Zeebra solver compiled for the fixture's field at width `N`.
fn zeebra_at<const N: usize>(label: &str) -> Result<ZeebraSolver, RunFailure> {
    let solver = ZeebraSolver::new();
    match label {
        "gf16" => solver.with_binary_instantiation::<N, X4_X_1>(),
        "gf256-0x11d" => solver.with_binary_instantiation::<N, X8_X4_X3_X2_1>(),
        "gf256-0x11b" => solver.with_binary_instantiation::<N, X8_X4_X3_X_1>(),
        "gf31" => solver.with_instantiation::<N, Zp31>(),
        "p2147483647" => solver.with_instantiation::<N, Zp2147483647>(),
        other => panic!("no field {other} in the manifest"),
    }
}

fn zeebra(label: &str, n: usize) -> Result<ZeebraSolver, RunFailure> {
    match n {
        8 => zeebra_at::<8>(label),
        10 => zeebra_at::<10>(label),
        12 => zeebra_at::<12>(label),
        13 => zeebra_at::<13>(label),
        14 => zeebra_at::<14>(label),
        16 => zeebra_at::<16>(label),
        18 => zeebra_at::<18>(label),
        20 => zeebra_at::<20>(label),
        22 => zeebra_at::<22>(label),
        other => panic!("no width {other} compiled; add it beside the manifest's sizes"),
    }
}

fn quote(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn optional<T: ToString>(value: Option<T>) -> String {
    value.map_or("null".to_string(), |v| v.to_string())
}

/// (outcome, limit, detail), in `comparand-arm-v3`'s vocabulary where it applies.
fn outcome(status: &RunStatus) -> (&'static str, Option<String>, String) {
    match status {
        RunStatus::Complete(_) | RunStatus::Verified(..) => ("completed", None, String::new()),
        RunStatus::StoppedByLimit(LimitStop::WallClock { limit, .. }) => (
            "timeout",
            Some(format!("wall_seconds={}", limit.as_secs_f64())),
            status_text(status),
        ),
        RunStatus::StoppedByLimit(LimitStop::Memory { limit, .. }) => (
            "memory",
            Some(format!("rss_bytes={limit}")),
            status_text(status),
        ),
        RunStatus::StoppedByLimit(LimitStop::ToolCap { detail }) => {
            ("tool-cap", None, detail.clone())
        }
        RunStatus::Unsupported(reason) => ("refused", None, reason.to_string()),
        RunStatus::Failed(failure) => ("error", None, format!("{failure:?}")),
    }
}

fn status_text(status: &RunStatus) -> String {
    match status {
        RunStatus::StoppedByLimit(stop) => stop.to_string(),
        other => format!("{other:?}"),
    }
}

fn run(args: &Args, n: usize, label: &str, instance: &Instance) -> RunReport {
    let mut limits = Limits::wall(args.wall).with_workers(args.workers);
    // The supervisor enforces a comparand's ceiling only where it can read the child's RSS, and
    // refuses to start one elsewhere; on macOS the ceiling is Zeebra's own and nothing else's.
    if let (Some(bytes), true) = (args.rss_bytes, cfg!(target_os = "linux")) {
        limits = limits.with_max_rss_bytes(bytes);
    }
    let task = Task::ReducedGrobnerBasis;
    match args.engine.as_str() {
        "zeebra" | "zeebra-f4" => {
            let mut options = F4Options::default();
            if args.engine == "zeebra-f4" {
                options.reduction.graded_engine = GradedEngine::Conventional;
            }
            options.limits.max_wall_time = Some(args.wall);
            if let Some(bytes) = args.rss_bytes {
                options = options.with_memory_ceiling(bytes as usize);
            }
            match zeebra(label, n) {
                Ok(solver) => solver
                    .measuring_one_row()
                    .with_f4_options(options)
                    .run(instance, task, &limits),
                Err(failure) => panic!("cannot compile the instantiation: {failure:?}"),
            }
        }
        "openf4" => OpenF4Solver::from_env(args.work.join("openf4"))
            .expect("a scratch directory")
            .unverified()
            .run(instance, task, &limits),
        "singular" => {
            let binary = std::env::var("ZEEBRA_SINGULAR").unwrap_or_else(|_| "Singular".into());
            let mut solver =
                SingularSolver::with_binary(binary, args.work.join("singular"), args.wall)
                    .expect("a scratch directory");
            let version = solver.probe_version().ok();
            let report = solver.run(instance, task, &limits);
            match version {
                Some(version) if report.version.is_none() => report.with_version(version),
                _ => report,
            }
        }
        other => panic!("no engine {other}"),
    }
}

fn main() {
    let args = parse_args();
    std::fs::create_dir_all(&args.work).expect("a scratch directory");
    let start = Instant::now();
    let (label, n, instance) = read_fixture(&args.fixture);
    let parsed = start.elapsed();
    let report = if args.engine == "singular" && args.workers > 1 {
        None
    } else {
        Some(run(&args, n, &label, &instance))
    };
    let solved = start.elapsed();
    let basis = report
        .as_ref()
        .and_then(|r| r.status.answer())
        .and_then(|answer| answer.basis.clone());
    if let (Some(path), Some(basis)) = (&args.basis_out, &basis) {
        std::fs::write(path, basis.join("\n") + "\n").expect("a writable basis file");
    }
    let (outcome, limit, detail) = match &report {
        Some(report) => outcome(&report.status),
        None => (
            "refused",
            None,
            "Singular's std is single-threaded: one worker only".to_string(),
        ),
    };
    let stages = report.as_ref().map_or(String::new(), |r| {
        r.measurement
            .stages
            .iter()
            .map(|(name, d)| format!("{}:{:.6}", quote(name), d.as_secs_f64()))
            .collect::<Vec<_>>()
            .join(",")
    });
    let measurement = report.as_ref().map(|r| &r.measurement);
    println!(
        "{{\"schema\":\"extfield-arm-v1\",\"cell\":{},\"row\":{},\"field\":{},\"variables\":{n},\
         \"equations\":{},\"digest\":{},\"engine\":{},\"workers\":{},\"wall_limit_s\":{},\
         \"rss_limit_bytes\":{},\"outcome\":{},\"limit\":{},\"detail\":{},\"engine_wall_s\":{},\
         \"engine_cpu_s\":{},\"peak_rss_bytes\":{},\"rss_basis\":{},\"stages\":{{{stages}}},\
         \"parse_s\":{:.6},\"arm_s\":{:.6},\"basis_size\":{},\"version\":{},\"command\":{}}}",
        quote(&format!("{}@{label}", instance.name)),
        quote(&instance.name),
        quote(&label),
        instance.system.len(),
        quote(&instance.digest()),
        quote(&args.engine),
        args.workers,
        args.wall.as_secs_f64(),
        optional(args.rss_bytes),
        quote(outcome),
        limit.as_deref().map_or("null".to_string(), quote),
        quote(&detail),
        optional(
            measurement
                .filter(|m| !m.is_unmeasured())
                .map(|m| format!("{:.6}", m.wall.as_secs_f64()))
        ),
        optional(
            measurement
                .and_then(|m| m.cpu)
                .map(|c| format!("{:.6}", c.as_secs_f64()))
        ),
        optional(measurement.and_then(|m| m.peak_rss_bytes)),
        measurement.map_or("null".to_string(), |m| quote(&format!("{:?}", m.rss_basis))),
        parsed.as_secs_f64(),
        solved.as_secs_f64(),
        optional(basis.as_ref().map(Vec::len)),
        report
            .as_ref()
            .and_then(|r| r.version.as_ref())
            .map_or("null".to_string(), |v| quote(&format!(
                "{} {} {}",
                v.tool,
                v.version,
                v.build.clone().unwrap_or_default()
            ))),
        report
            .as_ref()
            .and_then(|r| r.command_line.as_deref())
            .map_or("null".to_string(), quote),
    );
}
