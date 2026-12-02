//! The `zeebra` binary driven as a subprocess comparand (#1316), beside the in-process
//! [`ZeebraSolver`].
//!
//! **What its rows measure.** The in-process adapter times the library call alone. This one times
//! what a user of the command line gets: process start, reading and parsing the msolve-format
//! file, the same computation, and writing the answer. It runs under the same [`Supervisor`] and
//! RSS accounting as msolve, so a `zeebra-cli` row and an `msolve` row are measured the same way,
//! and the gap between a `zeebra-cli` row and the `zeebra` row of the same instance is the
//! command line's overhead. The binary computes with `ZeebraSolver` at its default options, so
//! the two agree on every basis.
//!
//! Only [`Task::ReducedGrobnerBasis`] is served. Its output is msolve's `-g 2` layout byte for byte
//! (`docs/guide/cli.md`), so it is read by msolve's own parser and checked against its header.

use std::{path::PathBuf, time::Duration};

use super::{
    contract::{
        order_is_unsupported_externally, ExternalSolver, Instance, LimitStop, Limits, Measurement,
        RunFailure, RunReport, RunStatus, Support, Task, ToolVersion, Unsupported,
    },
    msolve::{input_file, parse_basis},
    process::{read_output, CpuBasis, Invocation, Supervisor},
    ZeebraSolver,
};
use crate::MonomialOrder;

/// The largest prime the binary serves at every width from 1 to [`MAX_RUNTIME_WIDTH`]; above it,
/// only [`ZeebraSolver::built_in_instantiations`] and Goldilocks.
pub const MAX_RUNTIME_CHARACTERISTIC: u64 = (1 << 31) - 1;

/// The most variables the binary serves at a prime outside the built-in pairs.
pub const MAX_RUNTIME_WIDTH: usize = 14;

/// Goldilocks, the one wide field the binary compiles that an [`Instance`] can name (#1345), and
/// the most variables it is served at.
const GOLDILOCKS: (u64, usize) = (18_446_744_069_414_584_321, 10);

/// The binary's exit statuses, from `docs/guide/cli.md`.
const EXIT_BAD_INPUT: i32 = 1;
const EXIT_UNSUPPORTED: i32 = 2;
const EXIT_LIMIT: i32 = 3;

/// The `zeebra` binary driven as a competitive solver.
///
/// One per worker with its own `work_dir`, as for msolve: scratch filenames are numbered per
/// solver.
#[derive(Clone, Debug)]
pub struct ZeebraCliSolver {
    binary: String,
    work_dir: PathBuf,
    version: Option<ToolVersion>,
    runs: u64,
}

impl ZeebraCliSolver {
    /// A solver over `binary`, with scratch files under `work_dir`. Neither is touched here; an
    /// absent binary surfaces from [`Self::probe_version`] or [`ExternalSolver::run`] as
    /// [`RunFailure::Unavailable`].
    pub fn new(binary: impl Into<String>, work_dir: impl Into<PathBuf>) -> Self {
        Self {
            binary: binary.into(),
            work_dir: work_dir.into(),
            version: None,
            runs: 0,
        }
    }

    /// The binary this solver drives.
    pub fn binary(&self) -> &str {
        &self.binary
    }

    /// Input, output and log paths for the next run, numbered so runs keep their evidence.
    fn paths(&mut self) -> (PathBuf, PathBuf, PathBuf) {
        self.runs += 1;
        let stem = format!("zeebra-cli-{}-{}", std::process::id(), self.runs);
        (
            self.work_dir.join(format!("{}.ms", stem)),
            self.work_dir.join(format!("{}.out", stem)),
            self.work_dir.join(format!("{}.log", stem)),
        )
    }
}

/// Whether the binary serves `GF(p)` at `width` variables.
fn serves(p: u64, width: usize) -> bool {
    (p <= MAX_RUNTIME_CHARACTERISTIC && (1..=MAX_RUNTIME_WIDTH).contains(&width))
        || (p == GOLDILOCKS.0 && (1..=GOLDILOCKS.1).contains(&width))
        || ZeebraSolver::built_in_instantiations()
            .iter()
            .any(|(q, widths)| *q == p && widths.contains(&width))
}

impl ExternalSolver for ZeebraCliSolver {
    fn id(&self) -> &str {
        "zeebra-cli"
    }

    fn probe_version(&mut self) -> Result<ToolVersion, RunFailure> {
        let (_, _, log) = self.paths();
        let invocation = Invocation::new(&self.binary, &self.work_dir, &log).arg("-V");
        let measurement = Supervisor::new(Duration::from_secs(30)).run(&invocation)?;
        let output = read_output(&log);
        if !measurement.succeeded() {
            return Err(RunFailure::Incomplete {
                detail: format!(
                    "zeebra -V exited {:?} rather than cleanly: {:?}",
                    measurement.exit_code,
                    output.trim()
                ),
            });
        }
        // `zeebra -V` prints `zeebra <version>` and nothing else.
        let version = output
            .lines()
            .find_map(|line| line.trim().strip_prefix("zeebra "))
            .map(str::trim)
            .ok_or(RunFailure::MissingMarker {
                marker: "a `zeebra <version>` line from zeebra -V".to_string(),
            })?;
        let version = ToolVersion::new("zeebra-cli", version).with_raw(output.clone());
        self.version = Some(version.clone());
        Ok(version)
    }

    fn supports(&self, instance: &Instance, task: Task) -> Support {
        if task != Task::ReducedGrobnerBasis {
            return Support::No(Unsupported::Task { task });
        }
        if order_is_unsupported_externally(instance.order)
            || instance.order != MonomialOrder::GradedReverseLexicographic
        {
            return Support::No(Unsupported::Order {
                order: instance.order,
            });
        }
        if !instance.field.is_prime_field() {
            return Support::No(Unsupported::ExtensionField {
                characteristic: instance.field.characteristic,
                extension_degree: instance.field.extension_degree,
            });
        }
        let (p, width) = (instance.field.characteristic, instance.variables.len());
        if p < 2 || !serves(p, width) {
            return Support::No(Unsupported::Representation {
                detail: format!(
                    "the zeebra binary does not serve GF({}) with {} variables: any prime up to \
                     {} at 1 to {} variables, and above that Goldilocks and its built-in pairs",
                    p, width, MAX_RUNTIME_CHARACTERISTIC, MAX_RUNTIME_WIDTH
                ),
            });
        }
        if instance.system.is_empty() {
            return Support::No(Unsupported::Representation {
                detail: "the input format needs at least one generator".to_string(),
            });
        }
        // The msolve input format has no quoting: commas and newlines delimit.
        if instance
            .system
            .iter()
            .any(|g| g.contains(',') || g.contains('\n'))
        {
            return Support::No(Unsupported::Representation {
                detail: "the input format separates generators by commas and newlines, so a \
                         generator may contain neither"
                    .to_string(),
            });
        }
        for (i, name) in instance.variables.iter().enumerate() {
            if name.is_empty() || name.contains(',') || name.contains('\n') {
                return Support::No(Unsupported::Representation {
                    detail: format!("{:?} is not a usable variable name", name),
                });
            }
            if instance.variables[i + 1..].contains(name) {
                return Support::No(Unsupported::Representation {
                    detail: format!("{:?} appears twice in the variable order", name),
                });
            }
        }
        Support::Yes
    }

    fn run(&mut self, instance: &Instance, task: Task, limits: &Limits) -> RunReport {
        let known_version = self.version.clone();
        let finish = |status: RunStatus,
                      measurement: Measurement,
                      command: Option<String>,
                      log: Option<PathBuf>| {
            let mut report =
                RunReport::new("zeebra-cli", instance, task, limits, status, measurement);
            if let Some(version) = &known_version {
                report = report.with_version(version.clone());
            }
            if let Some(command) = command {
                report = report.with_command_line(command);
            }
            if let Some(log) = log {
                report = report.with_log_path(log);
            }
            report
        };
        if let Support::No(reason) = self.supports(instance, task) {
            return finish(
                RunStatus::Unsupported(reason),
                Measurement::unmeasured(),
                None,
                None,
            );
        }

        let (input_path, output_path, log_path) = self.paths();
        // The binary's own `--time-limit` stops F4 cleanly with status 3 just as the supervisor
        // would kill it, so a limit stop is reported by the tool rather than inferred.
        let mut invocation = Invocation::new(&self.binary, &self.work_dir, &log_path)
            .arg("-f")
            .arg(&input_path)
            .arg("-o")
            .arg(&output_path)
            .arg("-t")
            .arg(limits.workers.max(1).to_string())
            .arg("--time-limit")
            .arg(format!("{}", limits.wall.as_secs_f64()));
        for cap in &limits.tool_caps {
            invocation = invocation.args(cap.split_whitespace());
        }
        let command = invocation.command_line();
        if let Some(absent) = invocation.unavailable() {
            return finish(
                RunStatus::Failed(RunFailure::from(absent)),
                Measurement::unmeasured(),
                Some(command),
                None,
            );
        }
        // The harness's own writes: a failure is a skipped row, not a failed solve (#610).
        let written = std::fs::create_dir_all(&self.work_dir)
            .and_then(|()| std::fs::write(&input_path, input_file(instance)));
        if let Err(e) = written {
            return finish(
                RunStatus::Failed(RunFailure::Harness {
                    detail: format!("{}: {}", input_path.display(), e),
                }),
                Measurement::unmeasured(),
                None,
                None,
            );
        }
        // A file left by an earlier crashed run must never be read as this run's answer.
        let _ = std::fs::remove_file(&output_path);

        let process = match Supervisor::new(limits.wall).run(&invocation) {
            Ok(process) => process,
            Err(e) => {
                return finish(
                    RunStatus::Failed(RunFailure::from(e)),
                    Measurement::unmeasured(),
                    Some(command),
                    Some(log_path),
                )
            }
        };
        let log = read_output(&log_path);
        let measurement = Measurement::of_process(&process);
        let wall_stop = |measurement: Measurement| {
            let elapsed = measurement.wall;
            (
                RunStatus::StoppedByLimit(LimitStop::WallClock {
                    limit: limits.wall,
                    elapsed,
                }),
                Measurement {
                    cpu: None,
                    cpu_basis: CpuBasis::Unavailable,
                    wall: limits.wall,
                    ..measurement
                },
            )
        };
        if process.timed_out {
            let (status, measurement) = wall_stop(measurement);
            return finish(status, measurement, Some(command), Some(log_path));
        }
        let message = || log.trim().trim_start_matches("zeebra: ").to_string();
        let status = match process.exit_code {
            Some(0) => match parse_basis(&read_output(&output_path), instance, "") {
                // `Complete`, never `Verified`: promotion is the harness's job.
                Ok(answer) => RunStatus::Complete(answer),
                Err(failure) => RunStatus::Failed(failure),
            },
            Some(EXIT_LIMIT) if message().starts_with("stopped by the time limit") => {
                let (status, measurement) = wall_stop(measurement);
                return finish(status, measurement, Some(command), Some(log_path));
            }
            Some(EXIT_LIMIT) => RunStatus::StoppedByLimit(LimitStop::ToolCap { detail: message() }),
            Some(EXIT_UNSUPPORTED) => {
                RunStatus::Unsupported(Unsupported::Representation { detail: message() })
            }
            Some(EXIT_BAD_INPUT) => RunStatus::Failed(RunFailure::Reported { message: message() }),
            code => RunStatus::Failed(RunFailure::Reported {
                message: format!("zeebra exited {:?}: {}", code, message()),
            }),
        };
        finish(status, measurement, Some(command), Some(log_path))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::grobner::external::{
        corpus::{instance, REFERENCE_CHARACTERISTIC},
        FieldSpec,
    };

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    fn solver() -> ZeebraCliSolver {
        ZeebraCliSolver::new("absent-zeebra-binary", std::env::temp_dir())
    }

    fn with(field: FieldSpec, variables: &[&str], system: &[&str]) -> Instance {
        Instance::new(
            "probe",
            "test",
            field,
            variables.iter().map(|s| s.to_string()).collect(),
            system.iter().map(|s| s.to_string()).collect(),
            GREVLEX,
        )
    }

    // Only the basis task under grevlex, over the pairs the binary serves.
    #[test]
    fn test_supports_only_what_the_binary_serves() {
        let katsura = instance("katsura-4", REFERENCE_CHARACTERISTIC, GREVLEX).unwrap();
        let solver = solver();
        assert_eq!(
            solver.supports(&katsura, Task::ReducedGrobnerBasis),
            Support::Yes
        );
        for task in [
            Task::LexBasis,
            Task::LexBasisByConversion,
            Task::UnivariateEliminant,
            Task::AllFiniteFieldSolutions,
        ] {
            assert_eq!(
                solver.supports(&katsura, task),
                Support::No(Unsupported::Task { task })
            );
        }
        let mut lex = katsura.clone();
        lex.order = MonomialOrder::Lexicographic;
        assert!(!solver
            .supports(&lex, Task::ReducedGrobnerBasis)
            .is_supported());

        let refused = |field, variables: &[&str], system: &[&str]| {
            !solver
                .supports(&with(field, variables, system), Task::ReducedGrobnerBasis)
                .is_supported()
        };
        let mut extension = FieldSpec::prime(13);
        extension.extension_degree = 4;
        assert!(refused(extension, &["x"], &["x-1"]));
        assert!(refused(FieldSpec::prime(0), &["x"], &["x-1"]));
        let wide: Vec<String> = (0..15).map(|i| format!("x{}", i)).collect();
        let wide: Vec<&str> = wide.iter().map(String::as_str).collect();
        assert!(refused(FieldSpec::prime(13), &wide, &["x0-1"]));
        assert!(!refused(FieldSpec::prime(13), &wide[..14], &["x0-1"]));
        // A prime above 2^31 - 1 only at a built-in pair; 2^61 - 1 is at none.
        assert!(refused(
            FieldSpec::prime((1 << 61) - 1),
            &["x", "y"],
            &["x-1"]
        ));
        // Goldilocks, which the binary compiles at 1 to 10 variables and the library does not.
        let goldilocks = || FieldSpec::prime(GOLDILOCKS.0);
        assert!(!refused(goldilocks(), &wide[..10], &["x0-1"]));
        assert!(refused(goldilocks(), &wide[..11], &["x0-1"]));
        let (wide_prime, widths) = ZeebraSolver::built_in_instantiations()
            .into_iter()
            .find(|(p, _)| *p > MAX_RUNTIME_CHARACTERISTIC)
            .expect("a built-in prime above 2^31 - 1");
        let names: Vec<String> = (0..widths[0]).map(|i| format!("x{}", i)).collect();
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        assert!(!refused(FieldSpec::prime(wide_prime), &names, &["x0-1"]));
        assert!(refused(FieldSpec::prime(13), &["x"], &[]));
        assert!(refused(FieldSpec::prime(13), &["x", "x"], &["x-1"]));
        assert!(refused(FieldSpec::prime(13), &["x"], &["x-1,x"]));
    }

    // An absent binary is a row not attempted, from the probe and from a run.
    #[test]
    fn test_an_absent_binary_is_unavailable() {
        let mut solver = solver();
        assert!(matches!(
            solver.probe_version(),
            Err(RunFailure::Unavailable { .. })
        ));
        let katsura = instance("katsura-4", REFERENCE_CHARACTERISTIC, GREVLEX).unwrap();
        let report = solver.run(
            &katsura,
            Task::ReducedGrobnerBasis,
            &Limits::wall(Duration::from_secs(5)),
        );
        assert!(
            matches!(
                report.status,
                RunStatus::Failed(RunFailure::Unavailable { .. })
            ),
            "{:?}",
            report.status
        );
        assert_eq!(report.solver, "zeebra-cli");
    }
}
