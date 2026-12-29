//! OpenF4 (#2006) as an [`ExternalSolver`].
//!
//! OpenF4 (Joux, Vitse, Coladon) is GPL-3.0-or-later. It runs here as a subprocess behind
//! `tools/external/openf4-driver`, which `tools/external/provision-openf4.sh` builds at
//! [`PINNED_REVISION`]; no OpenF4 source is reused (`docs/research/external-provenance-policy.md`).
//!
//! OpenF4 takes a binary extension's defining polynomial as input, so unlike Singular and M4GB it
//! computes in whichever ring the instance names. The adapter still admits a short list,
//! [`ADMITTED_MODULI`], each checked against the crate's own field type
//! (`docs/research/2006-openf4-binary-extensions.md`).
//!
//! Capabilities, all refused rather than approximated:
//! - the reduced degree-reverse-lexicographic basis only;
//! - prime fields up to [`MAX_CHARACTERISTIC`], the bound of OpenF4's native 64-bit element.
//!   `GF(2)` is served: OpenF4 adds no field equations there;
//! - GF(16) modulo t^4 + t + 1 and GF(256) modulo both t^8 + t^4 + t^3 + t^2 + 1 (`Gf256Mq`) and
//!   AES's t^8 + t^4 + t^3 + t + 1 (`Gf256`). Verifying such a basis needs a reference registered
//!   with [`ZeebraSolver::with_binary_instantiation`] at the instance's width;
//! - exponents up to 255, which is OpenF4's one byte per variable.
//!
//! # What the adapter does to the text
//!
//! OpenF4's parsers misread three things the contract's text allows, each silently
//! (the note's §3). The adapter therefore never sends an instance's text as written:
//! - variables are renamed to fixed-width names (`v000`, `v001`, ...), since a name that is a
//!   prefix of another (`x1`, `x10`) is dropped from a monomial;
//! - terms on one monomial are merged, since a repeated monomial keeps only its first term;
//! - over an extension a coefficient's bit pattern is written as a polynomial in `t`, and read
//!   back from one.
//!
//! OpenF4 returns a monic reduced basis with coefficients in the centred range; the adapter maps
//! them to `0..p` and does no other normalization.
use super::{
    binary,
    contract::{canonical_generator, generators_agree},
    process::{Invocation, Supervisor},
    Answer, ExternalSolver, FieldSpec, Instance, Invariants, LimitStop, Limits, Measurement,
    RunFailure, RunReport, RunStatus, Support, Task, ToolVersion, Unsupported, Verification,
    ZeebraSolver,
};
use crate::MonomialOrder;
use std::{
    collections::{BTreeMap, HashMap},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

/// The upstream commit `tools/external/provision-openf4.sh` builds.
pub const PINNED_REVISION: &str = "7155c6ec4e5f776e0e12202716dc7da58469e77b";

/// The largest characteristic admitted: the largest prime below 2^32, which is the bound of
/// OpenF4's `groebnerBasisF4`. Above it OpenF4 needs Givaro, which the pinned build leaves out.
pub const MAX_CHARACTERISTIC: u64 = 4_294_967_291;

/// The binary-extension moduli admitted, as bit patterns: `Gf16`'s, `Gf256Mq`'s and `Gf256`'s.
pub const ADMITTED_MODULI: [u64; 3] = [0b1_0011, 0x11D, 0x11B];

/// The largest exponent OpenF4 stores: one byte per variable.
pub const MAX_EXPONENT: u32 = 255;

/// The coefficient field of an admitted instance.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Coefficients {
    /// A prime field of this characteristic.
    Prime(u64),
    /// GF(2)\[t\] modulo this bit pattern.
    Binary(u64),
}

impl Coefficients {
    fn of(field: &FieldSpec) -> Result<Self, Unsupported> {
        if field.is_prime_field() {
            let p = field.characteristic;
            if !(2..=MAX_CHARACTERISTIC).contains(&p) {
                return Err(Unsupported::Characteristic {
                    characteristic: p,
                    supported_below: MAX_CHARACTERISTIC + 1,
                });
            }
            return Ok(Self::Prime(p));
        }
        let modulus = binary::stated_modulus(field)?;
        if !ADMITTED_MODULI.contains(&modulus) {
            return Err(Unsupported::Representation {
                detail: format!(
                    "the modulus {modulus:#x} is not one the OpenF4 adapter has checked against \
                     a Zeebra field type; admitted: t^4+t+1, t^8+t^4+t^3+t^2+1 (0x11d) and \
                     t^8+t^4+t^3+t+1 (0x11b)"
                ),
            });
        }
        Ok(Self::Binary(modulus))
    }

    /// The driver's `field` line.
    fn field_line(self) -> String {
        match self {
            Self::Prime(2) => "field gf2".to_string(),
            Self::Prime(p) => format!("field prime {p}"),
            Self::Binary(modulus) => format!("field gf2ext {}", polynomial_in_t(modulus)),
        }
    }

    /// A nonzero coefficient as OpenF4 reads it.
    fn written(self, coefficient: u64) -> String {
        match self {
            Self::Prime(_) => coefficient.to_string(),
            Self::Binary(_) => format!("({})", polynomial_in_t(coefficient)),
        }
    }
}

/// A nonzero bit pattern as a polynomial in `t`, highest power first: `0b1011` is `t^3+t+1`.
fn polynomial_in_t(bits: u64) -> String {
    (0..64)
        .rev()
        .filter(|power| bits >> power & 1 == 1)
        .map(|power| match power {
            0 => "1".to_string(),
            1 => "t".to_string(),
            _ => format!("t^{power}"),
        })
        .collect::<Vec<_>>()
        .join("+")
}

/// A polynomial in `t` as OpenF4 prints one (`t^3+t^2+1`, `+t+1`, `+1`), as a bit pattern.
fn bits_of(text: &str) -> Option<u64> {
    let mut bits = 0u64;
    for term in text.split('+').filter(|term| !term.is_empty()) {
        let power = match term {
            "1" => 0,
            "t" => 1,
            _ => term.strip_prefix("t^")?.parse::<u32>().ok()?,
        };
        if power >= 64 || bits >> power & 1 == 1 {
            return None;
        }
        bits |= 1 << power;
    }
    (bits != 0).then_some(bits)
}

/// The names the driver is given: fixed width, so none is a prefix of another, and without a `t`.
fn engine_names(count: usize) -> Vec<String> {
    let width = count.saturating_sub(1).to_string().len().max(3);
    (0..count).map(|i| format!("v{i:0width$}")).collect()
}

fn invalid(detail: impl Into<String>) -> RunFailure {
    RunFailure::SelfInconsistent {
        detail: detail.into(),
    }
}

fn unrepresentable(detail: impl Into<String>) -> Unsupported {
    Unsupported::Representation {
        detail: detail.into(),
    }
}

/// One generator in the driver's text: terms merged, variables renamed, coefficients rewritten.
///
/// `Ok(None)` for a generator that is zero in the field.
fn engine_generator(
    text: &str,
    coefficients: Coefficients,
    index_of: &HashMap<&str, usize>,
    names: &[String],
) -> Result<Option<String>, Unsupported> {
    let canonical = match coefficients {
        Coefficients::Prime(p) => canonical_generator(text, p),
        Coefficients::Binary(modulus) => binary::canonical_generator(text, modulus),
    };
    let mut terms: BTreeMap<Vec<u32>, u64> = BTreeMap::new();
    for term in canonical.split('+').filter(|term| !term.is_empty()) {
        let (coefficient, monomial) = term
            .split_once('*')
            .ok_or_else(|| unrepresentable(format!("cannot read the term {term:?}")))?;
        let coefficient: u64 = coefficient
            .parse()
            .map_err(|_| unrepresentable(format!("cannot read the coefficient of {term:?}")))?;
        let mut exponents = vec![0u32; names.len()];
        if monomial != "1" {
            for factor in monomial.split('*') {
                let (name, exponent) = match factor.split_once('^') {
                    Some((name, exponent)) => (name, exponent.parse::<u32>().ok()),
                    None => (factor, Some(1)),
                };
                let (Some(&index), Some(exponent)) = (index_of.get(name), exponent) else {
                    return Err(unrepresentable(format!(
                        "{factor:?} is not a power of a declared variable"
                    )));
                };
                exponents[index] = exponents[index].saturating_add(exponent);
                if exponents[index] > MAX_EXPONENT {
                    return Err(unrepresentable(format!(
                        "an exponent above {MAX_EXPONENT}, OpenF4's one byte per variable"
                    )));
                }
            }
        }
        let sum = terms.entry(exponents).or_insert(0);
        *sum = match coefficients {
            Coefficients::Prime(p) => {
                ((u128::from(*sum) + u128::from(coefficient)) % u128::from(p)) as u64
            }
            Coefficients::Binary(_) => *sum ^ coefficient,
        };
    }
    let written: Vec<String> = terms
        .into_iter()
        .filter(|(_, coefficient)| *coefficient != 0)
        .map(|(exponents, coefficient)| {
            let mut term = coefficients.written(coefficient);
            for (name, exponent) in names.iter().zip(exponents) {
                if exponent != 0 {
                    term.push_str(&format!("*{name}^{exponent}"));
                }
            }
            term
        })
        .collect();
    Ok((!written.is_empty()).then(|| written.join("+")))
}

/// The driver's input: field, renamed variables, one generator per line.
fn input_text(instance: &Instance) -> Result<String, Unsupported> {
    let coefficients = Coefficients::of(&instance.field)?;
    let names = engine_names(instance.variables.len());
    let index_of: HashMap<&str, usize> = instance
        .variables
        .iter()
        .enumerate()
        .map(|(index, name)| (name.as_str(), index))
        .collect();
    if index_of.len() != instance.variables.len() {
        return Err(unrepresentable("a variable is declared twice"));
    }
    let mut text = format!("{}\nvars {}\n", coefficients.field_line(), names.join(" "));
    let mut generators = 0;
    for generator in &instance.system {
        if let Some(line) = engine_generator(generator, coefficients, &index_of, &names)? {
            text.push_str(&line);
            text.push('\n');
            generators += 1;
        }
    }
    if generators == 0 {
        return Err(unrepresentable(
            "no nonzero generator: OpenF4 has no answer for the zero ideal",
        ));
    }
    Ok(text)
}

/// One basis element as OpenF4 prints it, `(c*m) + (c*m)`, in the contract's text.
fn parse_polynomial(
    line: &str,
    coefficients: Coefficients,
    variables: &[String],
    names: &[String],
) -> Result<String, RunFailure> {
    let unreadable = || invalid(format!("cannot read the basis element {line:?}"));
    let inner = line
        .trim()
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
        .ok_or_else(unreadable)?;
    let mut terms: Vec<String> = Vec::new();
    for term in inner.split(") + (") {
        let (coefficient, monomial) = match coefficients {
            Coefficients::Prime(p) => {
                let (value, monomial) = term.split_once('*').ok_or_else(unreadable)?;
                let value: i128 = value.parse().map_err(|_| unreadable())?;
                (value.rem_euclid(i128::from(p)) as u64, monomial)
            }
            Coefficients::Binary(modulus) => {
                let (value, monomial) = term
                    .strip_prefix('(')
                    .and_then(|rest| rest.split_once(")*"))
                    .ok_or_else(unreadable)?;
                let bits = bits_of(value).ok_or_else(unreadable)?;
                if bits.ilog2() >= modulus.ilog2() {
                    return Err(invalid(format!(
                        "the coefficient {value} is not reduced modulo {modulus:#x}"
                    )));
                }
                (bits, monomial)
            }
        };
        if coefficient == 0 {
            return Err(invalid(format!("a zero coefficient in {line:?}")));
        }
        let mut written = coefficient.to_string();
        if monomial != "1" {
            for factor in monomial.split('*') {
                let (name, exponent) = factor.split_once('^').ok_or_else(unreadable)?;
                let index = names
                    .iter()
                    .position(|candidate| candidate == name)
                    .ok_or_else(unreadable)?;
                let exponent: u32 = exponent.parse().map_err(|_| unreadable())?;
                written.push('*');
                written.push_str(&variables[index]);
                if exponent != 1 {
                    written.push_str(&format!("^{exponent}"));
                }
            }
        }
        terms.push(written);
    }
    Ok(terms.join("+"))
}

/// The basis file: one polynomial per line.
fn parse_basis(text: &str, instance: &Instance) -> Result<Vec<String>, RunFailure> {
    let coefficients =
        Coefficients::of(&instance.field).map_err(|reason| invalid(reason.to_string()))?;
    let names = engine_names(instance.variables.len());
    let basis = text
        .lines()
        .filter(|line| !line.trim().is_empty())
        .map(|line| parse_polynomial(line, coefficients, &instance.variables, &names))
        .collect::<Result<Vec<_>, _>>()?;
    if basis.is_empty() {
        return Err(invalid("empty basis file"));
    }
    Ok(basis)
}

/// The driver's own clock around the library call, from its `solve_ns` line.
fn engine_stages(log: &str) -> Vec<(String, Duration)> {
    log.lines()
        .find_map(|line| line.strip_prefix("solve_ns ")?.trim().parse::<u64>().ok())
        .map(|ns| ("engine-solve".to_string(), Duration::from_nanos(ns)))
        .into_iter()
        .collect()
}

/// The sidecar's `revision=` line, which must name [`PINNED_REVISION`].
fn sidecar_identity(text: &str) -> Result<String, RunFailure> {
    let revision = text
        .lines()
        .find_map(|line| line.strip_prefix("revision="))
        .ok_or_else(|| invalid("build sidecar names no revision"))?;
    if revision.trim() != PINNED_REVISION {
        return Err(invalid(format!("unpinned OpenF4 revision {revision}")));
    }
    Ok(text.lines().collect::<Vec<_>>().join(";"))
}

fn sidecar_path(binary: &Path) -> PathBuf {
    let mut name = binary.as_os_str().to_owned();
    name.push(".build");
    PathBuf::from(name)
}

/// Whether two generator lists are the same multiset of polynomials over `field`, compared by
/// the field's arithmetic: over GF(16), `2*9*x` is `x` and `20` is `7`.
///
/// For checking a third engine's basis against one this adapter returned.
///
/// # Errors
/// `field` is not one the adapter admits.
pub fn bases_agree(
    field: &FieldSpec,
    left: &[String],
    right: &[String],
) -> Result<bool, Unsupported> {
    Ok(match Coefficients::of(field)? {
        Coefficients::Binary(modulus) => binary::generators_agree(left, right, modulus).is_ok(),
        Coefficients::Prime(p) => generators_agree(left, right, p).is_ok(),
    })
}

fn verify_basis(
    basis: Vec<String>,
    trusted: &Answer,
    field: &FieldSpec,
) -> Result<RunStatus, RunFailure> {
    let reference = trusted
        .basis
        .as_ref()
        .ok_or_else(|| invalid("missing trusted basis for verification"))?;
    if !bases_agree(field, reference, &basis).map_err(|reason| invalid(reason.to_string()))? {
        return Err(invalid(
            "full reduced basis disagrees with independent Zeebra computation",
        ));
    }
    let answer = Answer::from_invariants(trusted.invariants.clone()).with_basis(basis);
    let verification = Verification::of("zeebra", &answer.invariants, &trusted.invariants)
        .map_err(|_| invalid("invariants disagree with the trusted basis"))?
        .with_note("full monic reduced basis agrees coefficient for coefficient with Zeebra; verification excluded from child solve time");
    Ok(RunStatus::Verified(answer, verification))
}

/// The pinned OpenF4 driver.
#[derive(Debug, Clone)]
pub struct OpenF4Solver {
    binary: PathBuf,
    work_dir: PathBuf,
    runs: u64,
    reference: ZeebraSolver,
    verifying: bool,
}

impl OpenF4Solver {
    /// The driver at `binary`; scratch files go to `work_dir`.
    /// # Errors
    /// Returns a harness failure if the scratch directory cannot be created.
    pub fn new(
        binary: impl Into<PathBuf>,
        work_dir: impl Into<PathBuf>,
    ) -> Result<Self, RunFailure> {
        let work_dir = work_dir.into();
        std::fs::create_dir_all(&work_dir)?;
        // The driver runs with the scratch directory as its working directory, so the paths it
        // is handed must not be relative to the caller's.
        let work_dir = std::fs::canonicalize(&work_dir)?;
        Ok(Self {
            binary: binary.into(),
            work_dir,
            runs: 0,
            reference: ZeebraSolver::new(),
            verifying: true,
        })
    }

    /// Read `ZEEBRA_OPENF4_DRIVER`, defaulting to `$ZEEBRA_EXT_PREFIX/bin/openf4-driver` (or
    /// `~/.local/opt/zeebra-ext/bin/openf4-driver`).
    /// # Errors
    /// As [`Self::new`].
    pub fn from_env(work_dir: impl Into<PathBuf>) -> Result<Self, RunFailure> {
        let binary = std::env::var("ZEEBRA_OPENF4_DRIVER").unwrap_or_else(|_| {
            let prefix = std::env::var("ZEEBRA_EXT_PREFIX").unwrap_or_else(|_| {
                format!(
                    "{}/.local/opt/zeebra-ext",
                    std::env::var("HOME").unwrap_or_default()
                )
            });
            format!("{prefix}/bin/openf4-driver")
        });
        Self::new(binary, work_dir)
    }

    /// The Zeebra solver every basis is verified against, for fields and widths the stock adapter
    /// lacks.
    pub fn with_reference(mut self, reference: ZeebraSolver) -> Self {
        self.reference = reference;
        self
    }

    /// Return OpenF4's basis as [`RunStatus::Complete`] without computing Zeebra's (#2010).
    ///
    /// For a harness that checks the basis itself, outside the attempt: a comparison at the
    /// largest rungs, where Zeebra may not finish inside the same wall, and where a reference solve
    /// inside the attempt would be charged to its memory cap. The answer's only invariant is the
    /// basis cardinality.
    pub fn unverified(mut self) -> Self {
        self.verifying = false;
        self
    }

    /// The pinned build identity, from the driver's sidecar.
    /// # Errors
    /// The sidecar is missing or names another revision.
    pub fn version(&self) -> Result<ToolVersion, RunFailure> {
        let sidecar = sidecar_path(&self.binary);
        let text = std::fs::read_to_string(&sidecar)
            .map_err(|_| invalid(format!("no build sidecar at {}", sidecar.display())))?;
        Ok(ToolVersion::new(self.id(), "1.0.1").with_build(sidecar_identity(&text)?))
    }

    fn report(
        &self,
        instance: &Instance,
        task: Task,
        limits: &Limits,
        status: RunStatus,
        measurement: Measurement,
        command: Option<String>,
    ) -> RunReport {
        let mut report = RunReport::new(self.id(), instance, task, limits, status, measurement);
        if let Ok(version) = self.version() {
            report = report.with_version(version);
        }
        if let Some(command) = command {
            report = report.with_command_line(command);
        }
        report
    }
}

impl ExternalSolver for OpenF4Solver {
    fn id(&self) -> &str {
        "openf4"
    }

    fn probe_version(&mut self) -> Result<ToolVersion, RunFailure> {
        self.version()
    }

    fn supports(&self, instance: &Instance, task: Task) -> Support {
        if task != Task::ReducedGrobnerBasis {
            return Support::No(Unsupported::Task { task });
        }
        if instance.order != MonomialOrder::GradedReverseLexicographic {
            return Support::No(Unsupported::Order {
                order: instance.order,
            });
        }
        match input_text(instance) {
            Ok(_) => Support::Yes,
            Err(reason) => Support::No(reason),
        }
    }

    fn run(&mut self, instance: &Instance, task: Task, limits: &Limits) -> RunReport {
        let unsupported = |solver: &Self, reason| {
            solver.report(
                instance,
                task,
                limits,
                RunStatus::Unsupported(reason),
                Measurement::unmeasured(),
                None,
            )
        };
        if let Support::No(reason) = self.supports(instance, task) {
            return unsupported(self, reason);
        }
        let input_text = match input_text(instance) {
            Ok(text) => text,
            Err(reason) => return unsupported(self, reason),
        };
        self.runs += 1;
        let input = self.work_dir.join(format!("{}.in", self.runs));
        let basis_path = self.work_dir.join(format!("{}.basis", self.runs));
        let log = self.work_dir.join(format!("{}.log", self.runs));
        let invocation = Invocation::new(self.binary.to_string_lossy(), &self.work_dir, &log)
            .arg("--threads")
            .arg(limits.workers.max(1).to_string())
            .arg(&input)
            .arg(&basis_path);
        let command = Some(invocation.command_line());
        let mut measurement = Measurement::unmeasured();
        let result = (|| -> Result<RunStatus, RunFailure> {
            if let Some(absent) = invocation.unavailable() {
                return Err(absent.into());
            }
            self.version()?;
            std::fs::write(&input, input_text)?;
            let process = Supervisor::new(limits.wall)
                .with_max_rss_bytes(limits.max_rss_bytes)
                .run(&invocation)?;
            measurement = Measurement::of_process(&process);
            if process.memory_limited {
                return Ok(RunStatus::StoppedByLimit(LimitStop::Memory {
                    limit: limits.max_rss_bytes.unwrap_or(0),
                    observed: process.peak_rss_bytes,
                }));
            }
            if process.timed_out {
                return Ok(RunStatus::StoppedByLimit(LimitStop::WallClock {
                    limit: limits.wall,
                    elapsed: process.wall,
                }));
            }
            let text = super::read_output(&log);
            if !process.succeeded() {
                return Err(
                    match text.lines().find(|l| l.starts_with("openf4-driver:")) {
                        Some(line) => RunFailure::Reported {
                            message: line.to_string(),
                        },
                        None => RunFailure::NonZeroExit {
                            code: process.exit_code,
                        },
                    },
                );
            }
            measurement.stages = engine_stages(&text);
            let basis = parse_basis(&std::fs::read_to_string(&basis_path)?, instance)?;
            if !self.verifying {
                let invariants = Invariants::none().with_basis_cardinality(basis.len());
                return Ok(RunStatus::Complete(
                    Answer::from_invariants(invariants).with_basis(basis),
                ));
            }
            let start = Instant::now();
            let trusted = self.reference.clone().run(
                instance,
                task,
                &Limits {
                    workers: 1,
                    ..limits.clone()
                },
            );
            let status = match trusted.status.answer() {
                Some(reference) => verify_basis(basis, reference, &instance.field),
                None => Err(RunFailure::Incomplete {
                    detail: format!("independent verification unavailable: {:?}", trusted.status),
                }),
            };
            measurement
                .stages
                .push(("independent-verification".into(), start.elapsed()));
            status
        })();
        self.report(
            instance,
            task,
            limits,
            result.unwrap_or_else(RunStatus::Failed),
            measurement,
            command,
        )
        .with_log_path(log)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::{Gf16, Gf256, Gf256Mq, X4_X_1, X8_X4_X3_X2_1, X8_X4_X3_X_1};

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    fn gf16() -> FieldSpec {
        FieldSpec::extension(2, 4, "t^4+t+1")
    }

    fn gf256_mq() -> FieldSpec {
        FieldSpec::extension(2, 8, "t^8+t^4+t^3+t^2+1")
    }

    fn gf256_aes() -> FieldSpec {
        FieldSpec::extension(2, 8, "t^8+t^4+t^3+t+1")
    }

    fn instance(field: FieldSpec, variables: &[&str], system: &[&str]) -> Instance {
        Instance::new(
            "openf4-test",
            "control",
            field,
            variables.iter().map(|v| v.to_string()).collect(),
            system.iter().map(|g| g.to_string()).collect(),
            GREVLEX,
        )
    }

    // Variables are renamed to fixed-width names, so `x1` and `x10` cannot be confused, and the
    // coefficients of a prime field pass through reduced.
    #[test]
    fn test_the_input_renames_variables_and_reduces_coefficients() {
        let text = input_text(&instance(
            FieldSpec::prime(31),
            &["x1", "x10"],
            &["x10*x1+34", "x1^2 - x10"],
        ))
        .unwrap();
        assert_eq!(
            text,
            "field prime 31\nvars v000 v001\n3+1*v000^1*v001^1\n30*v001^1+1*v000^2\n"
        );
    }

    // OpenF4 keeps only the first of two terms on one monomial, so the adapter merges them; a
    // generator that merges to zero is dropped, and a system of only such generators is refused.
    #[test]
    fn test_repeated_monomials_are_merged_before_sending() {
        let text = input_text(&instance(
            FieldSpec::prime(31),
            &["a", "b"],
            &["40*a+a+b", "a*b+30*b*a+a", "b-b"],
        ))
        .unwrap();
        assert_eq!(
            text,
            "field prime 31\nvars v000 v001\n1*v001^1+10*v000^1\n1*v000^1\n"
        );
        assert!(matches!(
            input_text(&instance(FieldSpec::prime(31), &["a"], &["a-a"])),
            Err(Unsupported::Representation { .. })
        ));
    }

    // Over an extension the modulus is named on the field line and a bit pattern becomes a
    // parenthesised polynomial in t. GF(2) takes OpenF4's own entry point.
    #[test]
    fn test_binary_coefficients_are_written_as_polynomials_in_t() {
        let text = input_text(&instance(gf16(), &["x", "y"], &["9*x^2+13*y+1", "x*y+5"])).unwrap();
        assert_eq!(
            text,
            "field gf2ext t^4+t+1\nvars v000 v001\n(1)+(t^3+t^2+1)*v001^1+(t^3+1)*v000^2\n\
             (t^2+1)+(1)*v000^1*v001^1\n"
        );
        assert!(input_text(&instance(gf256_aes(), &["x"], &["87*x+1"]))
            .unwrap()
            .starts_with("field gf2ext t^8+t^4+t^3+t+1\nvars v000\n(1)+(t^6+t^4+t^2+t+1)*v000^1"));
        assert!(
            input_text(&instance(FieldSpec::prime(2), &["x"], &["3*x+1"]))
                .unwrap()
                .starts_with("field gf2\n")
        );
    }

    // OpenF4's output, centred coefficients included, is read back in the instance's names.
    #[test]
    fn test_the_basis_is_read_back_in_the_instances_text() {
        let prime = instance(FieldSpec::prime(31), &["x1", "x10"], &["x1"]);
        assert_eq!(
            parse_basis("(1*v000^2) + (-3*v000^1*v001^1) + (-1*1)\n(1*1)\n", &prime).unwrap(),
            vec!["1*x1^2+28*x1*x10+30", "1"]
        );
        let binary = instance(gf16(), &["x", "y"], &["x"]);
        assert_eq!(
            parse_basis(
                "((+1)*v000^2) + ((t^3+t^2+1)*v001^1) + ((+t+1)*1)\n",
                &binary
            )
            .unwrap(),
            vec!["1*x^2+13*y+3"]
        );
    }

    // Text that is not OpenF4's, or a coefficient outside the field, is a failure and not a basis.
    #[test]
    fn test_unreadable_output_is_refused() {
        let binary = instance(gf16(), &["x"], &["x"]);
        for bad in [
            "",
            "x^2+1",
            "((t^4)*v000^1)",
            "((s+1)*v000^1)",
            "((+1)*w000^1)",
            "(()*1)",
        ] {
            assert!(parse_basis(bad, &binary).is_err(), "{bad:?}");
        }
        let prime = instance(FieldSpec::prime(31), &["x"], &["x"]);
        assert!(parse_basis("(31*v000^1)", &prime).is_err());
    }

    // Lex, other tasks, primes past 2^32, unchecked moduli and exponents past a byte are refused.
    #[test]
    fn test_unsupported_shapes_are_refused() {
        let solver = OpenF4Solver::new("/missing", std::env::temp_dir()).unwrap();
        let basis = Task::ReducedGrobnerBasis;
        for field in [
            FieldSpec::prime(2),
            FieldSpec::prime(31),
            FieldSpec::prime(MAX_CHARACTERISTIC),
            gf16(),
            gf256_mq(),
            gf256_aes(),
        ] {
            let name = field.name.clone();
            let supported = solver.supports(&instance(field, &["x", "y"], &["x*y+1"]), basis);
            assert_eq!(supported, Support::Yes, "{name}");
        }
        for field in [
            FieldSpec::prime(18_446_744_069_414_584_321),
            FieldSpec::extension(2, 4, "t^4+t^3+1"),
            FieldSpec::extension(2, 5, "t^5+t^2+1"),
            FieldSpec::extension(13, 2, "t^2+2"),
            FieldSpec {
                defining_polynomial: None,
                ..gf16()
            },
        ] {
            let name = field.name.clone();
            let supported = solver.supports(&instance(field, &["x", "y"], &["x*y+1"]), basis);
            assert!(matches!(supported, Support::No(_)), "{name}");
        }
        let ok = instance(FieldSpec::prime(31), &["x", "y"], &["x*y+1"]);
        assert!(matches!(
            solver.supports(&ok, Task::LexBasis),
            Support::No(Unsupported::Task { .. })
        ));
        let mut lex = ok.clone();
        lex.order = MonomialOrder::Lexicographic;
        assert!(matches!(
            solver.supports(&lex, basis),
            Support::No(Unsupported::Order { .. })
        ));
        for system in [["x^256+1"], ["x*z+1"], ["x^128*x^128"]] {
            let refused = instance(FieldSpec::prime(31), &["x", "y"], &system);
            assert!(
                matches!(
                    solver.supports(&refused, basis),
                    Support::No(Unsupported::Representation { .. })
                ),
                "{system:?}"
            );
        }
    }

    // Each admitted modulus is the crate's field of that name, by arithmetic and not by label.
    #[test]
    fn test_each_admitted_modulus_is_a_crate_field() {
        use crate::grobner::differential::CaseField;
        assert!(CaseField::binary(ADMITTED_MODULI[0]).matches::<Gf16>());
        assert!(CaseField::binary(ADMITTED_MODULI[1]).matches::<Gf256Mq>());
        assert!(CaseField::binary(ADMITTED_MODULI[2]).matches::<Gf256>());
        for (modulus, text) in
            ADMITTED_MODULI
                .iter()
                .zip(["t^4+t+1", "t^8+t^4+t^3+t^2+1", "t^8+t^4+t^3+t+1"])
        {
            assert_eq!(polynomial_in_t(*modulus), text);
            assert_eq!(bits_of(text), Some(*modulus));
        }
        assert_eq!(bits_of("+t+1"), Some(3));
        assert_eq!(bits_of("t+t"), None);
        assert_eq!(bits_of(""), None);
    }

    // A wrong coefficient fails verification, over a prime field and over GF(16).
    #[test]
    fn test_the_full_basis_must_agree() {
        let trusted = Answer::from_invariants(
            Invariants::none().with_leading_monomials(vec!["x1".into(), "x2^2".into()]),
        )
        .with_basis(vec!["x1+20*x2".into(), "x2^2+22".into()]);
        let good = vec!["1*x1+20*x2".to_string(), "1*x2^2+22".to_string()];
        assert!(verify_basis(good, &trusted, &FieldSpec::prime(31)).is_ok());
        let wrong = vec!["1*x1+21*x2".to_string(), "1*x2^2+22".to_string()];
        assert!(verify_basis(wrong.clone(), &trusted, &FieldSpec::prime(31)).is_err());
        // 20 = t^4 + t^2 is not a GF(16) element, and reduces to t^2 + t + 1 = 7.
        let reduced = vec!["1*x1+7*x2".to_string(), "1*x2^2+5".to_string()];
        assert!(verify_basis(reduced, &trusted, &gf16()).is_ok());
        assert!(verify_basis(wrong, &trusted, &gf16()).is_err());
    }

    // A sidecar must name the pinned revision, and the driver's clock is read from its log.
    #[test]
    fn test_the_sidecar_pins_the_revision() {
        let pinned = format!("revision={PINNED_REVISION}\nvariant=serial\n");
        assert!(sidecar_identity(&pinned)
            .unwrap()
            .contains("variant=serial"));
        assert!(sidecar_identity("revision=deadbeef\n").is_err());
        assert!(sidecar_identity("variant=serial\n").is_err());
        assert_eq!(
            engine_stages("solve_ns 1500\nthreads 1\n"),
            vec![("engine-solve".to_string(), Duration::from_nanos(1500))]
        );
        assert!(engine_stages("nothing").is_empty());
    }

    // An absent driver is unavailable, not a resource stop.
    #[test]
    fn test_a_missing_binary_is_unavailable() {
        let dir = std::env::temp_dir().join(format!("openf4-missing-{}", std::process::id()));
        let mut solver = OpenF4Solver::new("/missing/openf4-driver", &dir).unwrap();
        let report = solver.run(
            &instance(FieldSpec::prime(31), &["x", "y"], &["x*y+1"]),
            Task::ReducedGrobnerBasis,
            &Limits::wall(Duration::ZERO),
        );
        assert!(
            matches!(
                report.status,
                RunStatus::Failed(RunFailure::Unavailable { .. })
            ),
            "{:?}",
            report.status
        );
        let _ = std::fs::remove_dir_all(dir);
    }

    /// The pinned driver, or `None` (with `ZEEBRA_REQUIRE_OPENF4` making its absence a failure).
    fn pinned(dir: &Path, reference: ZeebraSolver) -> Option<OpenF4Solver> {
        let solver = OpenF4Solver::from_env(dir)
            .unwrap()
            .with_reference(reference);
        if solver.version().is_err() {
            assert!(
                std::env::var_os("ZEEBRA_REQUIRE_OPENF4").is_none(),
                "OpenF4 coverage is required"
            );
            eprintln!("NOT CHECKED: no pinned OpenF4 driver");
            return None;
        }
        Some(solver)
    }

    fn limits() -> Limits {
        Limits::wall(Duration::from_secs(120)).with_workers(1)
    }

    /// Planted dense MQ at GF(16) and both GF(256) moduli through the pinned driver, verified
    /// coefficient for coefficient against Zeebra over `Gf16`, `Gf256Mq` and `Gf256`.
    #[test]
    fn test_real_planted_binary_rows_verify() {
        let dir = std::env::temp_dir().join(format!("openf4-binary-{}", std::process::id()));
        let reference = ZeebraSolver::new()
            .with_binary_instantiation::<6, X4_X_1>()
            .unwrap()
            .with_binary_instantiation::<6, X8_X4_X3_X2_1>()
            .unwrap()
            .with_binary_instantiation::<6, X8_X4_X3_X_1>()
            .unwrap();
        let Some(mut solver) = pinned(&dir, reference) else {
            return;
        };
        let rows = [
            binary::planted_dense_mq::<6, Gf16>(2006, gf16()).0,
            binary::planted_dense_mq::<6, Gf256Mq>(2006, gf256_mq()).0,
            binary::planted_dense_mq::<6, Gf256>(2006, gf256_aes()).0,
        ];
        for row in rows {
            let report = solver.run(&row, Task::ReducedGrobnerBasis, &limits());
            let label = row.field.defining_polynomial.clone().unwrap();
            assert!(report.status.is_verified(), "{label}: {:?}", report.status);
            let answer = report.status.answer().unwrap();
            assert_eq!(answer.invariants.quotient_dimension, Some(1), "{label}");
        }
        let _ = std::fs::remove_dir_all(dir);
    }

    /// A deliberately mismatched encoding is caught: the same coefficient text posed over one
    /// GF(256) modulus and verified against the other fails, in both directions.
    #[test]
    fn test_a_mismatched_modulus_fails_verification() {
        let dir = std::env::temp_dir().join(format!("openf4-mismatch-{}", std::process::id()));
        let reference = ZeebraSolver::new()
            .with_binary_instantiation::<6, X8_X4_X3_X2_1>()
            .unwrap()
            .with_binary_instantiation::<6, X8_X4_X3_X_1>()
            .unwrap();
        let Some(mut solver) = pinned(&dir, reference.clone()) else {
            return;
        };
        let (aes, _) = binary::planted_dense_mq::<6, Gf256>(2006, gf256_aes());
        let mut relabelled = aes.clone();
        relabelled.field = gf256_mq();
        for (posed, checked, modulus) in
            [(&aes, &relabelled, "0x11d"), (&relabelled, &aes, "0x11b")]
        {
            let trusted = reference
                .clone()
                .run(checked, Task::ReducedGrobnerBasis, &limits());
            let report = solver.run(posed, Task::ReducedGrobnerBasis, &limits());
            assert!(report.status.is_verified(), "{:?}", report.status);
            let basis = report.status.answer().unwrap().basis.clone().unwrap();
            assert!(
                verify_basis(basis, trusted.status.answer().unwrap(), &checked.field).is_err(),
                "a basis over the other modulus passed against {modulus}"
            );
        }
        let _ = std::fs::remove_dir_all(dir);
    }

    /// Unverified, the adapter returns OpenF4's basis as `Complete` without running Zeebra, so a
    /// reference that cannot serve the row's width is not consulted; the basis is the one the
    /// verified run returns.
    #[test]
    fn test_an_unverified_run_returns_the_basis_without_a_reference() {
        let dir = std::env::temp_dir().join(format!("openf4-unverified-{}", std::process::id()));
        let reference = ZeebraSolver::new()
            .with_binary_instantiation::<6, X4_X_1>()
            .unwrap();
        let Some(mut verified) = pinned(&dir, reference) else {
            return;
        };
        let mut unverified = OpenF4Solver::from_env(dir.join("unverified"))
            .unwrap()
            .unverified();
        let (row, _) = binary::planted_dense_mq::<6, Gf16>(2010, gf16());
        let checked = verified.run(&row, Task::ReducedGrobnerBasis, &limits());
        let report = unverified.run(&row, Task::ReducedGrobnerBasis, &limits());
        let RunStatus::Complete(answer) = &report.status else {
            panic!("{:?}", report.status);
        };
        assert_eq!(answer.basis, checked.status.answer().unwrap().basis);
        assert_eq!(
            answer.invariants.basis_cardinality,
            answer.basis.as_ref().map(Vec::len)
        );
        assert!(report
            .measurement
            .stages
            .iter()
            .all(|(stage, _)| stage != "independent-verification"));
        let _ = std::fs::remove_dir_all(dir);
    }

    /// Prime-field controls through the pinned driver: a 31-bit prime, GF(2) without field
    /// equations, a system whose variable names are prefixes of each other, and the unit ideal.
    #[test]
    fn test_real_prime_field_controls_verify() {
        use crate::fields::{Zp2, Zp2147483647, Zp31};
        let dir = std::env::temp_dir().join(format!("openf4-prime-{}", std::process::id()));
        let reference = ZeebraSolver::new()
            .with_instantiation::<3, Zp31>()
            .unwrap()
            .with_instantiation::<3, Zp2>()
            .unwrap()
            .with_instantiation::<3, Zp2147483647>()
            .unwrap();
        let Some(mut solver) = pinned(&dir, reference) else {
            return;
        };
        let cyclic = ["x1+x10+x100", "x1*x10+x10*x100+x100*x1", "x1*x10*x100-1"];
        let names = ["x1", "x10", "x100"];
        let rows = [
            (instance(FieldSpec::prime(31), &names, &cyclic), Some(6)),
            (
                instance(FieldSpec::prime(2_147_483_647), &names, &cyclic),
                Some(6),
            ),
            // Over GF(2) with no field equations, x1^2 + x10 and x1*x10 + 1 leave x10^3 = 1.
            (
                instance(
                    FieldSpec::prime(2),
                    &names,
                    &["x1^2+x10", "x1*x10+1", "x100+x1"],
                ),
                Some(3),
            ),
            (
                instance(FieldSpec::prime(31), &names, &["x1", "x1+1", "x10*x100"]),
                None,
            ),
        ];
        for (row, dimension) in rows {
            let report = solver.run(&row, Task::ReducedGrobnerBasis, &limits());
            let label = format!("{} {:?}", row.field.name, row.system);
            assert!(report.status.is_verified(), "{label}: {:?}", report.status);
            let answer = report.status.answer().unwrap();
            assert_eq!(answer.invariants.quotient_dimension, dimension, "{label}");
            if dimension.is_none() {
                assert_eq!(
                    answer.basis.as_deref(),
                    Some(&["1".to_string()][..]),
                    "{label}"
                );
            }
        }
        let _ = std::fs::remove_dir_all(dir);
    }
}
