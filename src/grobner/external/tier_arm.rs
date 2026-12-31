//! A comparand's attempt at one rung under a campaign tier's limits (#1907).
//!
//! The frontier's comparand rule: a comparand runs the rung Zeebra attempted under the same wall,
//! memory ceiling and a stated worker count, and its record is one of five outcomes. The
//! [`ExternalSolver`](super::ExternalSolver) adapters answer a different question (a board row
//! at one worker, parsed and cross-checked), so this drives the two binaries directly through
//! the same [`Supervisor`], whose wall and resident-size stops are what make `timeout` and
//! `memory` typed and not inferred from an exit status. The wall bounds the comparand's solve and
//! not its process (#2163): see [`attempt`].

use std::{
    path::{Path, PathBuf},
    time::Duration,
};

use super::{
    contract::{order_tag, FieldSpec, Instance, Limits},
    msolve::{input_file, MAX_CHARACTERISTIC},
    process::{read_output, Invocation, ProcessMeasurement, SpawnError, Supervisor},
};
use crate::{poly::MonomialOrder, util::Json};

/// The engine an arm runs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Comparand {
    /// `grobx-driver` (`tools/external/grobx-driver`), with `exact_reduction` set.
    Grobx,
    /// `msolve -g 2 -l 2`: the reduced grevlex basis by exact linear algebra.
    Msolve,
    /// `msolve -g 2 -l 2 --signature-f4 0`: the same with msolve 0.12.0's signature-based F4
    /// off, so its plain F4 can be read apart from the engine it runs by default.
    MsolveF4,
}

impl Comparand {
    /// `grobx`, `msolve` or `msolve-f4`.
    pub fn tag(self) -> &'static str {
        match self {
            Self::Grobx => "grobx",
            Self::Msolve => "msolve",
            Self::MsolveF4 => "msolve-f4",
        }
    }

    /// The comparand a tag names.
    pub fn from_tag(tag: &str) -> Option<Self> {
        [Self::Grobx, Self::Msolve, Self::MsolveF4]
            .into_iter()
            .find(|c| c.tag() == tag)
    }

    /// Whether the arm runs the msolve binary.
    pub fn is_msolve(self) -> bool {
        matches!(self, Self::Msolve | Self::MsolveF4)
    }
}

impl Comparand {
    /// The name of the figure [`EngineClock::solve`] is, in the comparand's own words.
    pub fn engine_clock(self) -> &'static str {
        match self {
            Self::Grobx => "solve_ns",
            Self::Msolve | Self::MsolveF4 => MSOLVE_F4,
        }
    }
}

const MSOLVE_F4: &str = "f4/overall(elapsed)";

/// The comparand's own clock (#2027): grobx's `solve_ns`, msolve's F4 `overall(elapsed)`, the
/// figures M41 and M42 set beside Zeebra's `call_ns`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct EngineClock {
    /// The solve, when it returned.
    pub solve: Option<Duration>,
    /// Every figure the comparand printed, under its own name: grobx's `parse_ns`, `solve_ns`
    /// and `basis_m33_ns` (the digest), msolve's `TIMINGS` lines as `f4/<label>`.
    pub stages: Vec<(String, Duration)>,
    /// `Some(false)` when the comparand reported its own stop inside the solve, `Some(true)` when
    /// it reported a finished solve, `None` when what it wrote does not say: a process the
    /// supervisor killed before grobx's driver replied, or msolve before its F4 block was flushed.
    pub solve_returned: Option<bool>,
}

/// What a comparand's log says of its solve while it runs (#2163): grobx's driver announces the
/// start and the return on request, and msolve prints its F4 block, unbuffered, when F4 returns.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct SolveSeen {
    /// The comparand said its solve started. msolve never does.
    announced: bool,
    /// The solve's own clock, once the comparand reported the solve finished.
    returned: Option<Duration>,
    /// The comparand reported its solve ended at its own limit.
    stopped: bool,
}

impl SolveSeen {
    /// The solve returned with its own clock inside `wall`.
    fn inside(&self, wall: Duration) -> bool {
        self.returned.is_some_and(|solve| solve <= wall)
    }
}

/// A line of `grobx-driver`'s `announce_solve` stream.
fn grobx_event(line: &str) -> Option<Json> {
    let json = Json::parse(line.trim()).ok()?;
    json.get("event").is_some().then_some(json)
}

/// grobx's reply: its log without the announcements, which share the file.
fn grobx_reply(log: &str) -> String {
    let lines = log.lines().filter(|line| grobx_event(line).is_none());
    lines.collect::<Vec<_>>().join("\n")
}

fn solve_seen(comparand: Comparand, log: &str) -> SolveSeen {
    let mut seen = SolveSeen::default();
    match comparand {
        Comparand::Grobx => {
            for event in log.lines().filter_map(grobx_event) {
                match event.get("event").and_then(Json::as_str) {
                    Some("solve_started") => seen.announced = true,
                    Some("solve_returned") => {
                        let ns = event.get("solve_ns").and_then(Json::as_int);
                        let ns = ns.and_then(|ns| u64::try_from(ns).ok());
                        seen.stopped = event.get("stopped").is_some_and(|s| *s != Json::Null);
                        seen.returned = ns.map(Duration::from_nanos).filter(|_| !seen.stopped);
                    }
                    _ => {}
                }
            }
        }
        Comparand::Msolve | Comparand::MsolveF4 => {
            let stages = super::msolve::parse_stages(log);
            seen.returned = stages
                .iter()
                .find(|(name, _)| name == MSOLVE_F4)
                .map(|&(_, d)| d);
        }
    }
    seen
}

/// The comparand's clock from `reply` (grobx's JSON) or `log` (msolve's `-v 1` output, grobx's
/// announcements when it was killed before it replied).
fn engine_clock(comparand: Comparand, reply: &str, log: &str) -> EngineClock {
    match comparand {
        Comparand::Grobx => {
            let Ok(json) = Json::parse(reply) else {
                let seen = solve_seen(comparand, log);
                let ended = seen.returned.is_some() || seen.stopped;
                return EngineClock {
                    solve: seen.returned,
                    stages: seen
                        .returned
                        .map(|d| ("solve_ns".to_string(), d))
                        .into_iter()
                        .collect(),
                    solve_returned: (seen.announced || ended).then_some(seen.returned.is_some()),
                };
            };
            let stages: Vec<(String, Duration)> = ["parse_ns", "solve_ns", "basis_m33_ns"]
                .into_iter()
                .filter_map(|key| {
                    let ns = u64::try_from(json.get(key)?.as_int()?).ok()?;
                    Some((key.to_string(), Duration::from_nanos(ns)))
                })
                .collect();
            let returned = json.get("stopped").is_none_or(|s| *s == Json::Null);
            let solve = stages
                .iter()
                .find(|(name, _)| name == "solve_ns")
                .map(|&(_, d)| d)
                .filter(|_| returned);
            EngineClock {
                solve,
                stages,
                solve_returned: Some(returned),
            }
        }
        Comparand::Msolve | Comparand::MsolveF4 => {
            let stages = super::msolve::parse_stages(log);
            let solve = stages
                .iter()
                .find(|(name, _)| name == MSOLVE_F4)
                .map(|&(_, d)| d);
            EngineClock {
                solve,
                stages,
                solve_returned: solve.map(|_| true),
            }
        }
    }
}

/// How a comparand's attempt ended.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Outcome {
    /// The comparand returned a basis inside the limits.
    Completed,
    /// The wall passed with the solve not returned: the supervisor's kill at the wall, or the
    /// comparand's own deadline.
    Timeout,
    /// The solve returned inside the wall and the process was still writing its answer when its
    /// output grace ended (#2163). Not a time stop: [`EngineClock::solve`] has the solve's time.
    OutputUnfinished,
    /// The memory ceiling was crossed: the supervisor's kill, or the comparand's own budget.
    Memory,
    /// The comparand does not take the rung; [`Attempt::limit`] names the bound that excludes it.
    Refused,
    /// Anything else: an absent binary, a non-zero exit, a reply that cannot be read.
    Error,
}

impl Outcome {
    /// The record's `outcome`.
    pub fn tag(self) -> &'static str {
        match self {
            Self::Completed => "completed",
            Self::Timeout => "timeout",
            Self::OutputUnfinished => "output-unfinished",
            Self::Memory => "memory",
            Self::Refused => "refused",
            Self::Error => "error",
        }
    }
}

/// One attempt's record.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Attempt {
    pub outcome: Outcome,
    /// The limit that ended or excluded the attempt: `wall_seconds=N` or `rss_bytes=N` for a
    /// stop, `output_grace_seconds=N` for an unfinished output, the comparand's bound for a
    /// refusal. `None` for a completion or an error.
    pub limit: Option<String>,
    /// What the comparand or the supervisor said, for a stop, a refusal or an error.
    pub detail: Option<String>,
    /// The comparand process's wall, zero when it did not run. It holds work outside the solve,
    /// grobx's digest of the basis among it, so it is not comparable with Zeebra's `call_ns`;
    /// [`Attempt::engine`] is (#2027).
    pub wall: Duration,
    /// The comparand's own clock, read from what it wrote.
    pub engine: EngineClock,
    pub peak_rss_bytes: Option<u64>,
    /// Elements of the basis returned, where the reply states them (msolve's header).
    pub basis_elements: Option<usize>,
    /// The basis's `reduced-basis-v1` digest, where the comparand computes it (grobx's
    /// `basis_reduced_v1`): the digest `m34_matrix` reports as `basis_sha256`.
    pub basis_sha256: Option<String>,
    /// `exact` for both comparands as this arm runs them; grobx's own word when it replies.
    pub guarantee: Option<String>,
    pub version: Option<String>,
    pub command_line: Option<String>,
}

impl Attempt {
    fn unrun(outcome: Outcome, limit: Option<String>, detail: String) -> Self {
        Self {
            outcome,
            limit,
            detail: Some(detail),
            wall: Duration::ZERO,
            engine: EngineClock::default(),
            peak_rss_bytes: None,
            basis_elements: None,
            basis_sha256: None,
            guarantee: None,
            version: None,
            command_line: None,
        }
    }
}

/// Why a catalog record is not an [`Instance`]: a bound that refuses the rung for every
/// comparand of this arm (`limit`, as [`Attempt::limit`] names it), or a record that cannot be
/// read at all (`limit` is `None`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NoInstance {
    pub limit: Option<String>,
    pub detail: String,
}

impl NoInstance {
    fn unreadable(detail: impl Into<String>) -> Self {
        Self {
            limit: None,
            detail: detail.into(),
        }
    }

    /// The attempt this is recorded as: a refusal naming the bound, or an error.
    pub fn attempt(self) -> Attempt {
        let outcome = match self.limit {
            Some(_) => Outcome::Refused,
            None => Outcome::Error,
        };
        Attempt::unrun(outcome, self.limit, self.detail)
    }
}

/// One term of a `corpus-instance-v1` equation in the comparands' input syntax.
fn term_text(term: &Json, variables: &[String]) -> Option<String> {
    let [coefficient] = term.get("coefficient")?.items() else {
        return None;
    };
    let coefficient = coefficient.as_str()?;
    if coefficient.is_empty() || !coefficient.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let exponents = term.get("exponents")?.items();
    if exponents.len() != variables.len() {
        return None;
    }
    let mut text = coefficient.to_string();
    for (variable, exponent) in variables.iter().zip(exponents) {
        match exponent.as_int()? {
            0 => {}
            1 => text.push_str(&format!("*{variable}")),
            e if e > 1 => text.push_str(&format!("*{variable}^{e}")),
            _ => return None,
        }
    }
    Some(text)
}

/// The `corpus-instance-v1` record `m34_matrix` reads, as the instance a comparand is given: the
/// same variables in the same order, each equation's terms in the record's order.
///
/// # Errors
/// A characteristic at or above 2^64 or an extension field refuses the rung, naming the bound;
/// anything else is a record that cannot be read.
pub fn instance_of(record: &Json) -> Result<Instance, NoInstance> {
    fn text<'a>(json: Option<&'a Json>, what: &str) -> Result<&'a str, NoInstance> {
        let value = json.and_then(Json::as_str);
        value.ok_or_else(|| NoInstance::unreadable(format!("the record has no {what}")))
    }
    let id = text(record.get("id"), "id")?;
    if text(record.get("schema"), "schema")? != "corpus-instance-v1" {
        return Err(NoInstance::unreadable(format!(
            "{id}: not a corpus-instance-v1 record"
        )));
    }
    if text(record.get("order"), "order")? != "grevlex" {
        return Err(NoInstance::unreadable(format!(
            "{id}: only grevlex records are read"
        )));
    }
    let field = record.get("field");
    if field
        .and_then(|f| f.get("extension_degree"))
        .and_then(Json::as_int)
        != Some(1)
    {
        return Err(NoInstance {
            limit: Some("prime-field".to_string()),
            detail: format!("{id}: the comparand arms take prime fields only"),
        });
    }
    let digits = text(
        field.and_then(|f| f.get("characteristic")),
        "characteristic",
    )?;
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err(NoInstance::unreadable(format!(
            "{id}: characteristic {digits:?}"
        )));
    }
    let Ok(characteristic) = digits.parse::<u64>() else {
        return Err(NoInstance {
            limit: Some("characteristic<2^64".to_string()),
            detail: format!("{id}: grobx and msolve take primes below 2^64, not {digits}"),
        });
    };
    let variables: Option<Vec<String>> = record
        .get("variables")
        .map_or(&[][..], Json::items)
        .iter()
        .map(|v| v.as_str().map(str::to_string))
        .collect();
    let variables = variables
        .filter(|v| !v.is_empty())
        .ok_or_else(|| NoInstance::unreadable(format!("{id}: no variables")))?;
    let mut system = Vec::new();
    for equation in record.get("equations").map_or(&[][..], Json::items) {
        let terms: Option<Vec<String>> = equation
            .items()
            .iter()
            .map(|term| term_text(term, &variables))
            .collect();
        let terms =
            terms.ok_or_else(|| NoInstance::unreadable(format!("{id}: a malformed term")))?;
        if !terms.is_empty() {
            system.push(terms.join("+"));
        }
    }
    if system.is_empty() {
        return Err(NoInstance::unreadable(format!("{id}: no equations")));
    }
    Ok(Instance::new(
        id,
        "campaign",
        FieldSpec::prime(characteristic),
        variables,
        system,
        MonomialOrder::GradedReverseLexicographic,
    ))
}

/// The bound that excludes `instance` from `comparand`, decided without running it: the limit's
/// name and the sentence that explains it.
pub fn refusal(comparand: Comparand, instance: &Instance) -> Option<(String, String)> {
    let field = &instance.field;
    if !field.is_prime_field() {
        return Some((
            "prime-field".to_string(),
            format!("{} takes prime fields only", comparand.tag()),
        ));
    }
    if instance.order != MonomialOrder::GradedReverseLexicographic {
        return Some((
            "order=grevlex".to_string(),
            "a tier arm reads the grevlex basis".to_string(),
        ));
    }
    if comparand.is_msolve() && field.characteristic >= MAX_CHARACTERISTIC {
        return Some((
            format!("characteristic<{MAX_CHARACTERISTIC}"),
            format!(
                "msolve takes primes below 2^62, and this rung is over GF({})",
                field.characteristic
            ),
        ));
    }
    None
}

fn seconds(limits: &Limits) -> String {
    format!("wall_seconds={}", limits.wall.as_secs())
}

fn bytes(limits: &Limits) -> Option<String> {
    limits.max_rss_bytes.map(|b| format!("rss_bytes={b}"))
}

fn tail(text: &str) -> String {
    let line = text.lines().rev().find(|l| !l.trim().is_empty());
    line.unwrap_or("no output")
        .trim()
        .chars()
        .take(240)
        .collect()
}

/// msolve's `#length of basis:      N elements ...` header.
fn msolve_elements(output: &str) -> Option<usize> {
    let rest = output.split("#length of basis:").nth(1)?;
    rest.split_whitespace().next()?.parse().ok()
}

/// The typed outcome of a supervised process and what it wrote: `reply` is grobx's JSON, or
/// msolve's output file, and `seen` what the log said of the solve when the process ended.
///
/// The wall bounds the solve (#2163). A process killed with its solve returned inside the wall
/// is [`Outcome::OutputUnfinished`]; a timeout is a kill with the solve not returned. A grobx
/// driver that announced no solve cannot be told apart, and is an error.
fn classify(
    comparand: Comparand,
    process: &ProcessMeasurement,
    limits: &Limits,
    output_grace: Duration,
    seen: &SolveSeen,
    reply: &str,
    log: &str,
) -> (Outcome, Option<String>, Option<String>) {
    if process.memory_limited {
        let seen = process.peak_rss_bytes.unwrap_or(0);
        let detail = format!("the supervisor stopped it at {seen} resident bytes");
        return (Outcome::Memory, bytes(limits), Some(detail));
    }
    if process.timed_out {
        if seen.inside(limits.wall) {
            let grace = format!("output_grace_seconds={}", output_grace.as_secs());
            let detail = "the solve returned inside the wall; the supervisor stopped the process \
                          at the end of its output grace"
                .to_string();
            return (Outcome::OutputUnfinished, Some(grace), Some(detail));
        }
        if comparand == Comparand::Grobx && !seen.announced && !seen.stopped {
            let detail = "the supervisor stopped it at the wall and grobx-driver had announced \
                          no solve: a build without announce_solve (#2163) cannot be attributed"
                .to_string();
            return (Outcome::Error, None, Some(detail));
        }
        let detail = "the supervisor stopped it at the wall, its solve not returned".to_string();
        return (Outcome::Timeout, Some(seconds(limits)), Some(detail));
    }
    if process.exit_code != Some(0) {
        let detail = format!("exit {:?}: {}", process.exit_code, tail(log));
        return (Outcome::Error, None, Some(detail));
    }
    if comparand.is_msolve() {
        return match msolve_elements(reply) {
            Some(_) => (Outcome::Completed, None, None),
            None => {
                let detail = format!("msolve wrote no basis: {}", tail(log));
                (Outcome::Error, None, Some(detail))
            }
        };
    }
    let Ok(json) = Json::parse(reply) else {
        let detail = format!("grobx-driver's reply is not JSON: {}", tail(reply));
        return (Outcome::Error, None, Some(detail));
    };
    match json.get("stopped").and_then(Json::as_str) {
        None => (Outcome::Completed, None, None),
        Some("deadline") => {
            let detail = "grobx stopped at its own deadline".to_string();
            (Outcome::Timeout, Some(seconds(limits)), Some(detail))
        }
        Some("memory") => {
            let detail = "grobx stopped at its own memory budget".to_string();
            (Outcome::Memory, bytes(limits), Some(detail))
        }
        // No limit of the tier: a cancellation, or a stop this arm does not know.
        Some(other) => (
            Outcome::Error,
            None,
            Some(format!("grobx stopped: {other}")),
        ),
    }
}

fn grobx_request(instance: &Instance, limits: &Limits) -> Json {
    Json::object([
        (
            "variables",
            Json::Array(instance.variables.iter().map(Json::string).collect()),
        ),
        ("modulus", Json::int(instance.field.characteristic)),
        ("order", Json::string(order_tag(instance.order))),
        ("workers", Json::size(limits.workers)),
        ("mode", Json::string("raw")),
        ("exact_reduction", Json::Bool(true)),
        ("digest_only", Json::Bool(true)),
        ("announce_solve", Json::Bool(true)),
        (
            "generators",
            Json::Array(instance.system.iter().map(Json::string).collect()),
        ),
        (
            "wall_ns",
            Json::int(limits.wall.as_nanos().min(u64::MAX as u128) as u64),
        ),
        (
            "rss_bytes",
            limits.max_rss_bytes.map_or(Json::Null, Json::int),
        ),
    ])
}

/// What an arm writes into `work_dir` and runs: the invocation, and the file its answer is in.
fn prepare(
    comparand: Comparand,
    binary: &str,
    work_dir: &Path,
    instance: &Instance,
    limits: &Limits,
) -> std::io::Result<(Invocation, PathBuf)> {
    std::fs::create_dir_all(work_dir)?;
    let log = work_dir.join("comparand.log");
    match comparand {
        Comparand::Grobx => {
            let request = work_dir.join("request.json");
            std::fs::write(&request, grobx_request(instance, limits).to_json())?;
            // The driver's reply is its standard output, which is the log.
            Ok((Invocation::new(binary, work_dir, &log).arg(&request), log))
        }
        Comparand::Msolve | Comparand::MsolveF4 => {
            let (input, output) = (work_dir.join("in.ms"), work_dir.join("out.ms"));
            std::fs::write(&input, input_file(instance))?;
            let _ = std::fs::remove_file(&output);
            let invocation = Invocation::new(binary, work_dir, &log)
                .arg("-f")
                .arg(&input)
                .arg("-o")
                .arg(&output)
                .args(["-v", "1", "-g", "2", "-l", "2", "-t"])
                .arg(limits.workers.max(1).to_string());
            let invocation = if comparand == Comparand::MsolveF4 {
                invocation.args(["--signature-f4", "0"])
            } else {
                invocation
            };
            Ok((invocation, output))
        }
    }
}

/// Runs `comparand` on `instance` under `limits`: its wall, its worker count and its memory
/// ceiling, the last enforced on the comparand's own process by the supervisor's sampling. A
/// bound the comparand states refuses the rung before anything is spawned.
///
/// The wall bounds the solve (#2163). At the wall the supervisor reads the comparand's log: a
/// solve that has not returned is killed there, and one that has gets `output_grace` more to
/// write its answer (grobx's digest, msolve's basis text).
pub fn attempt(
    comparand: Comparand,
    binary: &str,
    work_dir: &Path,
    instance: &Instance,
    limits: &Limits,
    output_grace: Duration,
) -> Attempt {
    if let Some((limit, detail)) = refusal(comparand, instance) {
        return Attempt::unrun(Outcome::Refused, Some(limit), detail);
    }
    let (invocation, answer) = match prepare(comparand, binary, work_dir, instance, limits) {
        Ok(prepared) => prepared,
        Err(error) => {
            return Attempt::unrun(Outcome::Error, None, format!("{work_dir:?}: {error}"))
        }
    };
    let supervisor = Supervisor::new(limits.wall).with_max_rss_bytes(limits.max_rss_bytes);
    let log_path = invocation.output_path.clone();
    let solve_returned = || solve_seen(comparand, &read_output(&log_path)).inside(limits.wall);
    let process = match supervisor.run_with_output_grace(&invocation, output_grace, solve_returned)
    {
        Ok(process) => process,
        Err(SpawnError::Unavailable { binary, reason }) => {
            let detail = format!("{binary} is unavailable: {reason}");
            return Attempt::unrun(Outcome::Error, None, detail);
        }
        Err(error) => return Attempt::unrun(Outcome::Error, None, format!("{error:?}")),
    };
    let log = read_output(&invocation.output_path);
    let reply = match comparand {
        Comparand::Grobx => grobx_reply(&log),
        Comparand::Msolve | Comparand::MsolveF4 => read_output(&answer),
    };
    let seen = solve_seen(comparand, &log);
    let (outcome, limit, detail) = classify(
        comparand,
        &process,
        limits,
        output_grace,
        &seen,
        &reply,
        &log,
    );
    let mut engine = engine_clock(comparand, &reply, &log);
    if outcome == Outcome::Timeout && engine.solve_returned.is_none() {
        // msolve's F4 block is unbuffered and was not in the log the supervisor read at the wall.
        engine.solve_returned = Some(false);
    }
    let json = (comparand == Comparand::Grobx)
        .then(|| Json::parse(&reply).ok())
        .flatten();
    let text = |key: &str| {
        let value = json.as_ref()?.get(key)?.as_str()?;
        Some(value.to_string())
    };
    let completed = outcome == Outcome::Completed;
    let (basis_elements, guarantee) = match comparand {
        Comparand::Msolve | Comparand::MsolveF4 => (
            msolve_elements(&reply).filter(|_| completed),
            completed.then(|| "exact".to_string()),
        ),
        Comparand::Grobx => (None, text("guarantee")),
    };
    let own_peak = json
        .as_ref()
        .and_then(|j| j.get("kernel_peak_rss_bytes"))
        .and_then(Json::as_int)
        .map(|n| n as u64);
    Attempt {
        outcome,
        limit,
        detail,
        wall: process.wall,
        engine,
        peak_rss_bytes: process.peak_rss_bytes.max(own_peak),
        basis_elements,
        basis_sha256: text("basis_reduced_v1").filter(|_| completed),
        guarantee,
        version: text("version"),
        command_line: Some(invocation.command_line()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::grobner::external::{
        contract::FieldSpec,
        process::{CpuBasis, RssBasis},
    };

    fn instance(characteristic: u64) -> Instance {
        Instance::new(
            "two",
            "test",
            FieldSpec::prime(characteristic),
            vec!["x".to_string(), "y".to_string()],
            vec!["x^2+y".to_string(), "y^2-1".to_string()],
            MonomialOrder::GradedReverseLexicographic,
        )
    }

    fn limits() -> Limits {
        Limits::wall(Duration::from_secs(1800))
            .with_workers(8)
            .with_max_rss_bytes(64 << 30)
    }

    fn process(
        exit_code: Option<i32>,
        timed_out: bool,
        memory_limited: bool,
    ) -> ProcessMeasurement {
        ProcessMeasurement {
            wall: Duration::from_secs(3),
            cpu: None,
            cpu_basis: CpuBasis::Unavailable,
            peak_rss_bytes: Some(1 << 20),
            rss_basis: RssBasis::Unavailable,
            exit_code,
            timed_out,
            memory_limited,
            output_grace_entered: false,
        }
    }

    fn scratch(name: &str) -> PathBuf {
        let dir =
            std::env::temp_dir().join(format!("zeebra-tier-arm-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    /// A script standing in for a comparand's binary.
    #[cfg(unix)]
    fn script(dir: &Path, body: &str) -> String {
        use std::os::unix::fs::PermissionsExt;
        let path = dir.join("comparand.sh");
        std::fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        path.to_string_lossy().into_owned()
    }

    const GRACE: Duration = Duration::from_secs(60);

    // msolve 0.11.0's `-v 1` block, copied from a run with the figures changed.
    const MSOLVE_TIMINGS: &str = "---------------- TIMINGS ----------------\noverall(elapsed)        12.34 sec\noverall(cpu)            40.00 sec\nselect                  0.10 sec   2.6%\nconvert                 0.20 sec  18.1%\n-----------------------------------------\nmsolve overall time           13.00 sec (elapsed) /  41.00 sec (cpu)\n";

    const RECORD: &str = r#"{"schema":"corpus-instance-v1","id":"x@p31","order":"grevlex",
        "field":{"characteristic":"2147483647","extension_degree":1,"defining_polynomial":[]},
        "variables":["x1","x2"],"normalized_input_digest":"d",
        "equations":[[{"exponents":[2,0],"coefficient":["3"]},{"exponents":[1,1],"coefficient":["1"]}],
                     [{"exponents":[0,2],"coefficient":["1"]},{"exponents":[0,0],"coefficient":["2147483646"]}]]}"#;

    /// A catalog record becomes the comparands' input with its variables and terms in order.
    #[test]
    fn test_a_record_is_read_as_the_comparands_input() {
        let instance = instance_of(&Json::parse(RECORD).unwrap()).unwrap();
        assert_eq!(instance.name, "x@p31");
        assert_eq!(instance.field.characteristic, 2147483647);
        assert_eq!(instance.variables, ["x1", "x2"]);
        assert_eq!(instance.system, ["3*x1^2+1*x1*x2", "1*x2^2+2147483646"]);
        assert_eq!(input_file(&instance).lines().next(), Some("x1,x2"));
    }

    /// A prime at or above 2^64 and an extension field refuse the rung by name, and a record of
    /// another schema is an error.
    #[test]
    fn test_a_record_outside_the_arms_is_refused_or_unreadable() {
        let bn254 = "21888242871839275222246405745257275088548364400416034343698204186575808495617";
        let wide = Json::parse(&RECORD.replace("2147483647\"", &format!("{bn254}\""))).unwrap();
        let refused = instance_of(&wide).unwrap_err();
        assert_eq!(refused.limit.as_deref(), Some("characteristic<2^64"));
        assert_eq!(refused.attempt().outcome, Outcome::Refused);
        let extension = RECORD.replace("\"extension_degree\":1", "\"extension_degree\":2");
        let refused = instance_of(&Json::parse(&extension).unwrap()).unwrap_err();
        assert_eq!(refused.limit.as_deref(), Some("prime-field"));
        let other = RECORD.replace("corpus-instance-v1", "corpus-instance-v0");
        let unreadable = instance_of(&Json::parse(&other).unwrap()).unwrap_err();
        assert_eq!(unreadable.limit, None);
        assert_eq!(unreadable.attempt().outcome, Outcome::Error);
    }

    /// msolve is refused above its prime bound, naming the bound, and grobx is not.
    #[test]
    fn test_a_refusal_names_the_limit() {
        let goldilocks = instance(18446744069414584321);
        let (limit, detail) = refusal(Comparand::Msolve, &goldilocks).unwrap();
        assert_eq!(limit, "characteristic<4611686018427387904");
        assert!(detail.contains("2^62"), "{detail}");
        assert_eq!(refusal(Comparand::MsolveF4, &goldilocks).unwrap().0, limit);
        assert_eq!(refusal(Comparand::Grobx, &goldilocks), None);
        assert_eq!(refusal(Comparand::Msolve, &instance(2147483647)), None);
        assert_eq!(refusal(Comparand::Msolve, &instance(4294967311)), None);
        let lex = Instance::new(
            "two",
            "test",
            FieldSpec::prime(31),
            vec!["x".to_string()],
            vec!["x^2-1".to_string()],
            MonomialOrder::Lexicographic,
        );
        assert_eq!(refusal(Comparand::Grobx, &lex).unwrap().0, "order=grevlex");
    }

    /// The F4-only arm is msolve's invocation with its signature-based F4 switched off, and the
    /// default arm does not pass the option.
    #[test]
    fn test_the_f4_only_arm_switches_the_signature_engine_off() {
        assert_eq!(Comparand::from_tag("msolve-f4"), Some(Comparand::MsolveF4));
        assert_eq!(Comparand::MsolveF4.engine_clock(), MSOLVE_F4);
        let dir = std::env::temp_dir().join(format!("zb-tier-arm-f4-{}", std::process::id()));
        let line = |comparand| {
            prepare(comparand, "msolve", &dir, &instance(31), &limits())
                .expect("a writable scratch directory")
                .0
                .command_line()
        };
        assert!(line(Comparand::MsolveF4).ends_with("--signature-f4 0"));
        assert!(!line(Comparand::Msolve).contains("--signature-f4"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The supervisor's two stops are a memory stop and a timeout naming the tier's limits, ahead
    /// of whatever exit status the kill left.
    #[test]
    fn test_supervised_stops_are_typed_by_the_limit_crossed() {
        let l = limits();
        let seen = solve_seen(Comparand::Grobx, "{\"event\":\"solve_started\"}\n");
        for comparand in [Comparand::Grobx, Comparand::Msolve] {
            let of = |p: &ProcessMeasurement| classify(comparand, p, &l, GRACE, &seen, "", "");
            let (outcome, limit, _) = of(&process(None, false, true));
            assert_eq!(outcome, Outcome::Memory);
            assert_eq!(limit.as_deref(), Some("rss_bytes=68719476736"));
            let (outcome, limit, _) = of(&process(None, true, false));
            assert_eq!(outcome, Outcome::Timeout);
            assert_eq!(limit.as_deref(), Some("wall_seconds=1800"));
        }
    }

    /// A kill at the wall is a timeout only when the solve had not returned: a returned solve is
    /// `output-unfinished` naming the grace, and a grobx driver that announced nothing is an error.
    #[test]
    fn test_a_kill_is_typed_by_whether_the_solve_had_returned() {
        let (l, killed) = (limits(), process(None, true, false));
        let of = |comparand, log: &str| {
            let seen = solve_seen(comparand, log);
            classify(comparand, &killed, &l, GRACE, &seen, "", log)
        };
        let started = "{\"event\":\"solve_started\"}\n";
        let returned =
            format!("{started}{{\"event\":\"solve_returned\",\"solve_ns\":7,\"stopped\":null}}\n");
        let (outcome, limit, _) = of(Comparand::Grobx, &returned);
        assert_eq!(outcome, Outcome::OutputUnfinished);
        assert_eq!(limit.as_deref(), Some("output_grace_seconds=60"));
        assert_eq!(of(Comparand::Grobx, started).0, Outcome::Timeout);
        let (outcome, limit, detail) = of(Comparand::Grobx, "");
        assert_eq!((outcome, limit), (Outcome::Error, None));
        assert!(detail.unwrap().contains("announce_solve"));
        let stopped = format!(
            "{started}{{\"event\":\"solve_returned\",\"solve_ns\":7,\"stopped\":\"deadline\"}}\n"
        );
        assert_eq!(of(Comparand::Grobx, &stopped).0, Outcome::Timeout);
        assert_eq!(of(Comparand::Msolve, "").0, Outcome::Timeout);
        assert_eq!(
            of(Comparand::Msolve, MSOLVE_TIMINGS).0,
            Outcome::OutputUnfinished
        );
        // A solve clock past the wall is not a solve inside it.
        let late = MSOLVE_TIMINGS.replace("12.34", "1800.01");
        assert_eq!(of(Comparand::Msolve, &late).0, Outcome::Timeout);
    }

    /// A killed grobx driver's announcements give the solve clock its reply never did, and the
    /// reply is read past them.
    #[test]
    fn test_grobx_announcements_carry_the_clock_of_a_killed_driver() {
        let started = "{\"event\":\"solve_started\"}\n";
        let clock = engine_clock(Comparand::Grobx, "", started);
        assert_eq!((clock.solve, clock.solve_returned), (None, Some(false)));
        let log = format!(
            "{started}{{\"event\":\"solve_returned\",\"solve_ns\":19000000000,\"stopped\":null}}\n"
        );
        let clock = engine_clock(Comparand::Grobx, "", &log);
        assert_eq!(clock.solve, Some(Duration::from_secs(19)));
        assert_eq!(clock.solve_returned, Some(true));
        assert_eq!(clock.stages.len(), 1);
        let whole = format!("{log}{{\"stopped\":null,\"solve_ns\":19000000000}}\n");
        assert_eq!(
            grobx_reply(&whole).trim(),
            "{\"stopped\":null,\"solve_ns\":19000000000}"
        );
        assert_eq!(grobx_reply(&log).trim(), "");
    }

    /// grobx's own deadline and memory stops are typed by their kind, and any other stop is an
    /// error.
    #[test]
    fn test_grobx_stops_are_typed_by_kind() {
        let (l, done) = (limits(), process(Some(0), false, false));
        let none = SolveSeen::default();
        let of = |reply: &str| classify(Comparand::Grobx, &done, &l, GRACE, &none, reply, "");
        assert_eq!(of(r#"{"stopped":null}"#).0, Outcome::Completed);
        assert_eq!(of(r#"{"stopped":"deadline"}"#).0, Outcome::Timeout);
        let (outcome, limit, _) = of(r#"{"stopped":"memory"}"#);
        assert_eq!(
            (outcome, limit.as_deref()),
            (Outcome::Memory, Some("rss_bytes=68719476736"))
        );
        let (outcome, limit, _) = of(r#"{"stopped":"cancel"}"#);
        assert_eq!((outcome, limit), (Outcome::Error, None));
        assert_eq!(of("panicked").0, Outcome::Error);
    }

    /// A non-zero exit and a run that wrote no basis are errors that quote the log.
    #[test]
    fn test_a_failed_process_is_an_error_with_its_log() {
        let l = limits();
        let failed = process(Some(3), false, false);
        let none = SolveSeen::default();
        let classify = |c, p: &ProcessMeasurement, l: &Limits, reply: &str, log: &str| {
            super::classify(c, p, l, GRACE, &none, reply, log)
        };
        let (outcome, limit, detail) = classify(Comparand::Msolve, &failed, &l, "", "bad\ninput\n");
        assert_eq!((outcome, limit), (Outcome::Error, None));
        assert_eq!(detail.as_deref(), Some("exit Some(3): input"));
        let silent = process(Some(0), false, false);
        assert_eq!(
            classify(Comparand::Msolve, &silent, &l, "", "").0,
            Outcome::Error
        );
        // msolve 0.11.0's own header, copied from a run.
        let basis = "#Reduced Groebner basis data\n#---\n#length of basis:      12 elements sorted by increasing leading monomials\n#---\n[x,\ny]:\n";
        assert_eq!(
            classify(Comparand::Msolve, &silent, &l, basis, "").0,
            Outcome::Completed
        );
        assert_eq!(msolve_elements(basis), Some(12));
    }

    /// grobx's reply gives its own solve clock and stages apart from the process wall, and a reply
    /// that stopped at its own limit says the solve did not return.
    #[test]
    fn test_grobx_reply_carries_its_own_clock() {
        let reply =
            r#"{"stopped":null,"parse_ns":5,"solve_ns":19000000000,"basis_m33_ns":69000000000}"#;
        let clock = engine_clock(Comparand::Grobx, reply, "");
        assert_eq!(clock.solve, Some(Duration::from_secs(19)));
        assert_eq!(clock.solve_returned, Some(true));
        let names: Vec<_> = clock.stages.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["parse_ns", "solve_ns", "basis_m33_ns"]);
        assert_eq!(clock.stages[2].1, Duration::from_secs(69));
        let stopped = engine_clock(
            Comparand::Grobx,
            r#"{"stopped":"deadline","solve_ns":7}"#,
            "",
        );
        assert_eq!((stopped.solve, stopped.solve_returned), (None, Some(false)));
        assert_eq!(
            stopped.stages,
            [("solve_ns".to_string(), Duration::from_nanos(7))]
        );
        assert_eq!(
            engine_clock(Comparand::Grobx, "", ""),
            EngineClock::default()
        );
    }

    /// msolve's clock is its F4 block's `overall(elapsed)` from the log, which also shows the solve
    /// returned; a log without the block says nothing.
    #[test]
    fn test_msolve_log_carries_its_f4_clock() {
        let log = MSOLVE_TIMINGS;
        let clock = engine_clock(Comparand::Msolve, "", log);
        assert_eq!(clock.solve, Some(Duration::from_millis(12340)));
        assert_eq!(clock.solve_returned, Some(true));
        assert_eq!(clock.stages[0].0, "f4/overall(elapsed)");
        assert_eq!(
            engine_clock(Comparand::Msolve, "", "killed"),
            EngineClock::default()
        );
    }

    /// The grobx request states the tier's wall, ceiling and worker count and asks for the exact
    /// reduction and the solve's announcements.
    #[test]
    fn test_the_grobx_request_states_the_limits() {
        let request = grobx_request(&instance(31), &limits());
        let int = |k: &str| request.get(k).and_then(Json::as_int).expect(k);
        assert_eq!(int("workers"), 8);
        assert_eq!(int("wall_ns"), 1_800_000_000_000);
        assert_eq!(int("rss_bytes"), 64 << 30);
        assert_eq!(request.get("exact_reduction"), Some(&Json::Bool(true)));
        assert_eq!(request.get("announce_solve"), Some(&Json::Bool(true)));
        assert_eq!(request.get("order").unwrap().as_str(), Some("grevlex"));
    }

    /// An attempt runs the binary under the supervisor: a reply is a completion with its digest, a
    /// run past the wall a timeout, a failing or absent binary an error, and a refused rung spawns
    /// nothing.
    #[cfg(unix)]
    #[test]
    fn test_an_attempt_records_each_outcome() {
        let dir = scratch("outcomes");
        let l = Limits::wall(Duration::from_secs(20)).with_workers(2);
        let reply = r#"{"stopped":null,"basis_reduced_v1":"ab12","guarantee":"exact","version":"0.202.1","solve_ns":42}"#;
        let done = script(&dir, &format!("echo '{reply}'"));
        let a = attempt(
            Comparand::Grobx,
            &done,
            &dir.join("done"),
            &instance(31),
            &l,
            GRACE,
        );
        assert_eq!(
            (a.outcome, a.limit.clone()),
            (Outcome::Completed, None),
            "{a:?}"
        );
        assert_eq!(a.basis_sha256.as_deref(), Some("ab12"));
        assert_eq!(a.guarantee.as_deref(), Some("exact"));
        assert_eq!(a.version.as_deref(), Some("0.202.1"));
        assert_eq!(a.engine.solve, Some(Duration::from_nanos(42)));
        assert_eq!(a.engine.solve_returned, Some(true));
        let request = std::fs::read_to_string(dir.join("done/request.json")).unwrap();
        assert_eq!(
            Json::parse(&request)
                .unwrap()
                .get("workers")
                .unwrap()
                .as_int(),
            Some(2)
        );

        let short = Limits::wall(Duration::from_millis(200));
        let slow = script(&dir, "sleep 30");
        let a = attempt(
            Comparand::Msolve,
            &slow,
            &dir.join("slow"),
            &instance(31),
            &short,
            GRACE,
        );
        assert_eq!(a.outcome, Outcome::Timeout, "{a:?}");
        assert_eq!(a.limit.as_deref(), Some("wall_seconds=0"));
        assert_eq!(
            a.engine.solve_returned,
            Some(false),
            "killed at the wall with no solve clock in its log"
        );

        let broken = script(&dir, "echo no such option >&2; exit 2");
        let a = attempt(
            Comparand::Msolve,
            &broken,
            &dir.join("broken"),
            &instance(31),
            &l,
            GRACE,
        );
        assert_eq!(a.outcome, Outcome::Error, "{a:?}");
        assert!(a.detail.unwrap().contains("no such option"));

        let absent = dir.join("absent").to_string_lossy().into_owned();
        let a = attempt(
            Comparand::Grobx,
            &absent,
            &dir.join("none"),
            &instance(31),
            &l,
            GRACE,
        );
        assert_eq!(a.outcome, Outcome::Error, "{a:?}");

        let wide = instance(18446744069414584321);
        let a = attempt(
            Comparand::Msolve,
            &absent,
            &dir.join("wide"),
            &wide,
            &l,
            GRACE,
        );
        assert_eq!(a.outcome, Outcome::Refused);
        assert_eq!(
            a.limit.as_deref(),
            Some("characteristic<4611686018427387904")
        );
        assert!(!dir.join("wide").exists());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The wall bounds the solve: a driver still writing after a returned solve finishes inside
    /// the grace or is `output-unfinished` with its solve clock, one inside its solve is a
    /// timeout, and one that announces nothing is an error.
    #[cfg(unix)]
    #[test]
    fn test_an_attempt_separates_the_solve_from_the_output() {
        let dir = scratch("grace");
        // The supervisor reads the log at the wall, so an arm that announces needs its script
        // started and its first lines written by then. A 300 ms wall lost that race once on a
        // loaded machine (#2419); these arms get seconds and run side by side.
        let wall = Limits::wall(Duration::from_secs(5)).with_workers(1);
        let short = Limits::wall(Duration::from_millis(300)).with_workers(1);
        let run = |name: &str, body: &str, limits: &Limits, grace: Duration| {
            let work = dir.join(name);
            std::fs::create_dir_all(&work).unwrap();
            let binary = script(&work, body);
            // #2521: the script is written and executed at once; under the parallel test runner
            // another thread's fork can hold the write descriptor open across this spawn, which
            // is ETXTBSY. The holder exits, so a short sleep and a retry clears it.
            for attempt_number in 0..4 {
                let a = attempt(
                    Comparand::Grobx,
                    &binary,
                    &work,
                    &instance(31),
                    limits,
                    grace,
                );
                let busy = a
                    .detail
                    .as_deref()
                    .is_some_and(|detail| detail.contains("Text file busy"));
                if !busy {
                    return a;
                }
                std::thread::sleep(Duration::from_millis(50 * (attempt_number + 1)));
            }
            unreachable!("the script stayed busy through four spawn attempts")
        };
        let started = r#"echo '{"event":"solve_started"}' >&2"#;
        let returned = r#"echo '{"event":"solve_returned","solve_ns":42,"stopped":null}' >&2"#;
        let reply = r#"echo '{"stopped":null,"basis_reduced_v1":"ab12","solve_ns":42}'"#;

        // The sleep outlasts the wall, which started no later than the script did.
        let late_body = format!("{started}; {returned}; sleep 6; {reply}");
        let digesting_body = format!("{started}; {returned}; sleep 30; {reply}");
        let solving_body = format!("{started}; sleep 30");
        let (late, digesting, solving) = std::thread::scope(|scope| {
            let late = scope.spawn(|| run("late-reply", &late_body, &wall, GRACE));
            let digesting = scope.spawn(|| {
                let grace = Duration::from_millis(200);
                run("digesting", &digesting_body, &wall, grace)
            });
            let solving = scope.spawn(|| run("solving", &solving_body, &wall, GRACE));
            (
                late.join().unwrap(),
                digesting.join().unwrap(),
                solving.join().unwrap(),
            )
        });

        let a = late;
        assert_eq!(a.outcome, Outcome::Completed, "{a:?}");
        assert_eq!(a.basis_sha256.as_deref(), Some("ab12"));
        assert!(a.wall > wall.wall, "the reply came inside the grace");

        let a = digesting;
        assert_eq!(a.outcome, Outcome::OutputUnfinished, "{a:?}");
        assert_eq!(a.limit.as_deref(), Some("output_grace_seconds=0"));
        assert_eq!(a.engine.solve, Some(Duration::from_nanos(42)));
        assert_eq!(a.engine.solve_returned, Some(true));
        assert_eq!(a.basis_sha256, None);

        let a = solving;
        assert_eq!(a.outcome, Outcome::Timeout, "{a:?}");
        assert_eq!(a.engine.solve_returned, Some(false));
        assert!(a.wall < Duration::from_secs(25), "killed at the wall");

        // Nothing is announced, so this arm has no line to wait for.
        let a = run("silent", "sleep 30", &short, GRACE);
        assert_eq!(a.outcome, Outcome::Error, "{a:?}");
        assert_eq!(a.engine.solve_returned, None);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
