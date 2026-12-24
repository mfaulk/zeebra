//! One comparand's attempt at one campaign rung under a tier's limits (#1907; M43 plan §6, the
//! comparand rule), as one JSON line.
//!
//! cargo run --release --example comparand_arm -- --catalog FILE --id ID --arm grobx|msolve|msolve-f4
//!     --workers N --wall-s S --output-grace-s G [--rss-bytes B] [--tier NAME] [--binary PATH]
//!     [--work-dir DIR]
//!
//! The record is the `corpus-instance-v1` one `m34_matrix` reads. `--wall-s` and `--rss-bytes` are
//! the tier's (`tools/campaign_manifest.py comparand-arms` writes them); both are enforced on the
//! comparand's own process by `zeebra::grobner::external::Supervisor`, and grobx is given them as
//! its own deadline and budget too. `--wall-s` bounds the comparand's solve (#2163): a solve that
//! has returned at the wall gets `--output-grace-s` more to write its answer. `--binary` defaults
//! to `$ZEEBRA_GROBX_DRIVER` or `grobx-driver`, and to `msolve`. `outcome` is `completed`,
//! `timeout`, `output-unfinished`, `memory`, `refused` or `error`; `limit` names the limit that
//! stopped or excluded the attempt. Exit 0 with a typed outcome, 2 for `error`, 64 for a bad
//! command line.

use std::{path::PathBuf, time::Duration};

use zeebra::{
    grobner::external::{
        tier_arm::{attempt, instance_of, Attempt, Comparand, Outcome},
        Limits,
    },
    util::Json,
};

#[derive(Debug, PartialEq)]
struct Args {
    catalog: String,
    id: String,
    arm: Comparand,
    workers: usize,
    wall: Duration,
    output_grace: Duration,
    rss_bytes: Option<u64>,
    tier: Option<String>,
    binary: Option<String>,
    work_dir: Option<PathBuf>,
}

fn parse_args(raw: &[String]) -> Result<Args, String> {
    let (mut catalog, mut id, mut arm, mut wall) = (None, None, None, None);
    let mut output_grace = None;
    let (mut workers, mut rss_bytes, mut tier, mut binary, mut work_dir) =
        (1, None, None, None, None);
    let mut words = raw.iter();
    while let Some(flag) = words.next() {
        let mut value = || words.next().cloned().ok_or(format!("{flag} needs a value"));
        match flag.as_str() {
            "--catalog" => catalog = Some(value()?),
            "--id" => id = Some(value()?),
            "--arm" => {
                let tag = value()?;
                arm = Some(
                    Comparand::from_tag(&tag)
                        .ok_or(format!("--arm {tag}: grobx, msolve or msolve-f4"))?,
                );
            }
            "--workers" => {
                workers = value()?
                    .parse()
                    .ok()
                    .filter(|&n| n > 0)
                    .ok_or("--workers")?;
            }
            "--wall-s" => {
                let seconds: u64 = value()?.parse().ok().filter(|&s| s > 0).ok_or("--wall-s")?;
                wall = Some(Duration::from_secs(seconds));
            }
            "--output-grace-s" => {
                let seconds: u64 = value()?.parse().ok().ok_or("--output-grace-s")?;
                output_grace = Some(Duration::from_secs(seconds));
            }
            "--rss-bytes" => {
                rss_bytes = Some(
                    value()?
                        .parse()
                        .ok()
                        .filter(|&b| b > 0)
                        .ok_or("--rss-bytes")?,
                );
            }
            "--tier" => tier = Some(value()?),
            "--binary" => binary = Some(value()?),
            "--work-dir" => work_dir = Some(PathBuf::from(value()?)),
            other => return Err(format!("unknown flag {other}")),
        }
    }
    Ok(Args {
        catalog: catalog.ok_or("--catalog is required")?,
        id: id.ok_or("--id is required")?,
        arm: arm.ok_or("--arm is required")?,
        workers,
        wall: wall.ok_or("--wall-s is required: an arm states its tier's wall")?,
        output_grace: output_grace.ok_or(
            "--output-grace-s is required: an arm states how long a returned solve may take to \
             write its answer (0 for none)",
        )?,
        rss_bytes,
        tier,
        binary,
        work_dir,
    })
}

fn binary(args: &Args) -> String {
    if let Some(binary) = &args.binary {
        return binary.clone();
    }
    match args.arm {
        Comparand::Grobx => {
            std::env::var("ZEEBRA_GROBX_DRIVER").unwrap_or_else(|_| "grobx-driver".into())
        }
        Comparand::Msolve | Comparand::MsolveF4 => "msolve".into(),
    }
}

/// `selection-outcome-v1`'s word for a typed outcome, which `tools/bench-job` reads from a child;
/// an error has none and is a `failed` status there.
fn selection_outcome(outcome: Outcome) -> Option<&'static str> {
    match outcome {
        Outcome::Completed => Some("complete"),
        Outcome::Timeout => Some("time-stop"),
        Outcome::OutputUnfinished => Some("output-unfinished"),
        Outcome::Memory => Some("memory-refusal"),
        Outcome::Refused => Some("unsupported"),
        Outcome::Error => None,
    }
}

fn text(value: &Option<String>) -> Json {
    value.as_deref().map_or(Json::Null, Json::string)
}

fn reply(args: &Args, record: Option<&Json>, done: &Attempt) -> Json {
    let of = |key: &str| {
        let value = record.and_then(|r| r.get(key)).and_then(Json::as_str);
        value.map_or(Json::Null, Json::string)
    };
    let characteristic = record
        .and_then(|r| r.get("field"))
        .and_then(|f| f.get("characteristic"))
        .and_then(Json::as_str);
    let mut fields = vec![
        ("schema", Json::string("comparand-arm-v3")),
        ("id", Json::string(&args.id)),
        ("digest", of("normalized_input_digest")),
        (
            "characteristic",
            characteristic.map_or(Json::Null, Json::string),
        ),
        ("arm", Json::string(args.arm.tag())),
        ("task", Json::string("gb")),
        ("workers", Json::size(args.workers)),
        ("tier", text(&args.tier)),
        (
            "limits",
            Json::object([
                ("wall_seconds", Json::int(args.wall.as_secs())),
                (
                    "output_grace_seconds",
                    Json::int(args.output_grace.as_secs()),
                ),
                ("rss_bytes", args.rss_bytes.map_or(Json::Null, Json::int)),
            ]),
        ),
        ("outcome", Json::string(done.outcome.tag())),
        ("limit", text(&done.limit)),
        ("detail", text(&done.detail)),
        // v1's `call_ns` was this process wall; renamed so it cannot be read as Zeebra's call.
        ("process_wall_ns", Json::nanos(done.wall)),
        ("engine_clock", Json::string(args.arm.engine_clock())),
        (
            "engine_solve_ns",
            done.engine.solve.map_or(Json::Null, Json::nanos),
        ),
        (
            "solve_returned",
            done.engine.solve_returned.map_or(Json::Null, Json::Bool),
        ),
        (
            "engine_stages",
            Json::object(
                done.engine
                    .stages
                    .iter()
                    .map(|(name, d)| (name.as_str(), Json::nanos(*d))),
            ),
        ),
        (
            "peak_rss_bytes",
            done.peak_rss_bytes.map_or(Json::Null, Json::int),
        ),
        ("basis_sha256", text(&done.basis_sha256)),
        (
            "basis_elements",
            done.basis_elements.map_or(Json::Null, Json::size),
        ),
        ("guarantee", text(&done.guarantee)),
        ("version", text(&done.version)),
        ("command", text(&done.command_line)),
    ];
    match selection_outcome(done.outcome) {
        Some(outcome) => {
            fields.push(("selection_outcome", Json::string(outcome)));
            fields.push(("reason", text(&done.limit)));
        }
        None => fields.push(("status", Json::string("failed"))),
    }
    Json::object(fields)
}

fn run(args: &Args) -> (Option<Json>, Attempt) {
    let unreadable = |detail: String| zeebra::grobner::external::tier_arm::NoInstance {
        limit: None,
        detail,
    };
    let catalog = match std::fs::read_to_string(&args.catalog) {
        Ok(text) => text,
        Err(e) => return (None, unreadable(format!("{}: {e}", args.catalog)).attempt()),
    };
    let Ok(records) = Json::parse(&catalog) else {
        return (
            None,
            unreadable(format!("{}: not JSON", args.catalog)).attempt(),
        );
    };
    let found = records
        .items()
        .iter()
        .find(|r| r.get("id").and_then(Json::as_str) == Some(args.id.as_str()));
    let Some(record) = found.cloned() else {
        return (None, unreadable(format!("no record {}", args.id)).attempt());
    };
    let instance = match instance_of(&record) {
        Ok(instance) => instance,
        Err(none) => return (Some(record), none.attempt()),
    };
    let mut limits = Limits::wall(args.wall).with_workers(args.workers);
    if let Some(bytes) = args.rss_bytes {
        limits = limits.with_max_rss_bytes(bytes);
    }
    let work_dir = args.work_dir.clone().unwrap_or_else(|| {
        std::env::temp_dir().join(format!("comparand-arm-{}", std::process::id()))
    });
    let done = attempt(
        args.arm,
        &binary(args),
        &work_dir,
        &instance,
        &limits,
        args.output_grace,
    );
    // A basis written as text can be gigabytes, and the default directory is often a tmpfs.
    if args.work_dir.is_none() {
        let _ = std::fs::remove_dir_all(&work_dir);
    }
    (Some(record), done)
}

fn main() {
    let raw: Vec<String> = std::env::args().skip(1).collect();
    let args = parse_args(&raw).unwrap_or_else(|problem| {
        eprintln!("comparand_arm: {problem}");
        std::process::exit(64);
    });
    let (record, done) = run(&args);
    let line = reply(&args, record.as_ref(), &done).to_json();
    println!("{}", line.replace('\n', ""));
    std::process::exit(if done.outcome == Outcome::Error { 2 } else { 0 });
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(extra: &[&str]) -> Result<Args, String> {
        let mut raw = vec!["--catalog", "c.json", "--id", "x@p31"];
        raw.extend_from_slice(extra);
        if !extra.contains(&"--no-grace") {
            raw.extend_from_slice(&["--output-grace-s", "360"]);
        }
        raw.retain(|word| *word != "--no-grace");
        parse_args(&raw.iter().map(|s| s.to_string()).collect::<Vec<_>>())
    }

    /// An arm states its comparand, its wall and its output grace; the worker count, ceiling and
    /// tier are parsed.
    #[test]
    fn the_arm_and_the_wall_are_required() {
        assert!(args(&["--arm", "grobx"]).is_err());
        assert!(args(&["--wall-s", "1800"]).is_err());
        assert!(args(&["--arm", "magma", "--wall-s", "1800"]).is_err());
        assert!(args(&["--arm", "grobx", "--wall-s", "0"]).is_err());
        let undeclared = args(&["--arm", "grobx", "--wall-s", "1800", "--no-grace"]);
        assert!(undeclared.unwrap_err().contains("--output-grace-s"));
        let stated = [
            "--arm",
            "msolve",
            "--wall-s",
            "13920",
            "--workers",
            "32",
            "--rss-bytes",
            "274877906944",
            "--tier",
            "selected",
        ];
        let a = args(&stated).unwrap();
        assert_eq!(a.arm, Comparand::Msolve);
        assert_eq!((a.workers, a.wall), (32, Duration::from_secs(13920)));
        assert_eq!(a.rss_bytes, Some(274877906944));
        assert_eq!(a.tier.as_deref(), Some("selected"));
    }

    /// A reply carries the typed outcome, the limit it names and the tier's limits, with the word
    /// `tools/bench-job` reads; an error has a `failed` status in place of that word.
    #[test]
    fn a_reply_names_the_outcome_and_its_limit() {
        let a = args(&["--arm", "msolve", "--wall-s", "1740", "--rss-bytes", "64"]).unwrap();
        let none = zeebra::grobner::external::tier_arm::NoInstance {
            limit: Some("characteristic<2^64".into()),
            detail: "too wide".into(),
        };
        let out = reply(&a, None, &none.attempt());
        let word = |k: &str| out.get(k).and_then(Json::as_str).map(str::to_string);
        assert_eq!(word("outcome").as_deref(), Some("refused"));
        assert_eq!(word("limit").as_deref(), Some("characteristic<2^64"));
        assert_eq!(word("selection_outcome").as_deref(), Some("unsupported"));
        assert_eq!(word("reason").as_deref(), Some("characteristic<2^64"));
        let limits = out.get("limits").unwrap();
        assert_eq!(limits.get("wall_seconds").unwrap().as_int(), Some(1740));
        let grace = limits.get("output_grace_seconds").unwrap().as_int();
        assert_eq!(grace, Some(360));
        assert_eq!(limits.get("rss_bytes").unwrap().as_int(), Some(64));
        let (record, failed) = run(&a);
        assert!(record.is_none());
        let out = reply(&a, None, &failed);
        assert_eq!(out.get("outcome").unwrap().as_str(), Some("error"));
        assert_eq!(out.get("status").unwrap().as_str(), Some("failed"));
        assert!(out.get("selection_outcome").is_none());
    }

    /// A reply keeps the comparand's process wall and its own solve clock apart, under names that
    /// cannot be read as Zeebra's library call.
    #[test]
    fn a_reply_separates_the_process_wall_from_the_engine_clock() {
        let a = args(&["--arm", "grobx", "--wall-s", "1740"]).unwrap();
        let mut done = zeebra::grobner::external::tier_arm::NoInstance {
            limit: None,
            detail: String::new(),
        }
        .attempt();
        done.outcome = Outcome::Completed;
        done.wall = Duration::from_secs(88);
        done.engine.solve = Some(Duration::from_secs(19));
        done.engine.solve_returned = Some(true);
        done.engine.stages = vec![
            ("solve_ns".into(), Duration::from_secs(19)),
            ("basis_m33_ns".into(), Duration::from_secs(69)),
        ];
        let out = reply(&a, None, &done);
        let int = |k: &str| out.get(k).and_then(Json::as_int);
        assert_eq!(
            out.get("schema").unwrap().as_str(),
            Some("comparand-arm-v3")
        );
        assert!(out.get("call_ns").is_none());
        assert_eq!(int("process_wall_ns"), Some(88_000_000_000));
        assert_eq!(int("engine_solve_ns"), Some(19_000_000_000));
        assert_eq!(out.get("engine_clock").unwrap().as_str(), Some("solve_ns"));
        assert_eq!(out.get("solve_returned"), Some(&Json::Bool(true)));
        let stages = out.get("engine_stages").unwrap();
        assert_eq!(
            stages.get("basis_m33_ns").unwrap().as_int(),
            Some(69_000_000_000)
        );
        done.engine = Default::default();
        let out = reply(&a, None, &done);
        assert_eq!(out.get("engine_solve_ns"), Some(&Json::Null));
        assert_eq!(out.get("solve_returned"), Some(&Json::Null));
    }

    /// Every typed outcome has one of the selection schema's words, and an error has none.
    #[test]
    fn typed_outcomes_map_to_selection_words() {
        let words: Vec<_> = [
            Outcome::Completed,
            Outcome::Timeout,
            Outcome::OutputUnfinished,
            Outcome::Memory,
            Outcome::Refused,
            Outcome::Error,
        ]
        .into_iter()
        .map(selection_outcome)
        .collect();
        let expected = [
            Some("complete"),
            Some("time-stop"),
            Some("output-unfinished"),
            Some("memory-refusal"),
            Some("unsupported"),
            None,
        ];
        assert_eq!(words, expected);
    }

    /// The default work directory is removed after the attempt, and a named one is kept.
    #[test]
    fn only_a_named_work_directory_outlives_the_attempt() {
        let record = r#"[{"schema":"corpus-instance-v1","id":"x@p31","order":"grevlex",
            "field":{"characteristic":"2147483647","extension_degree":1,"defining_polynomial":[]},
            "variables":["x1","x2"],"normalized_input_digest":"d",
            "equations":[[{"exponents":[2,0],"coefficient":["3"]}],
                         [{"exponents":[0,2],"coefficient":["1"]}]]}]"#;
        let root = std::env::temp_dir().join(format!("comparand-arm-test-{}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        let catalog = root.join("c.json");
        std::fs::write(&catalog, record).unwrap();
        let run_with = |extra: &[&str]| {
            let mut raw = vec!["--catalog", catalog.to_str().unwrap(), "--id", "x@p31"];
            raw.extend_from_slice(&["--arm", "msolve", "--wall-s", "5"]);
            raw.extend_from_slice(&["--output-grace-s", "0"]);
            raw.extend_from_slice(&["--binary", "/nonexistent/msolve"]);
            raw.extend_from_slice(extra);
            let raw: Vec<String> = raw.iter().map(|s| s.to_string()).collect();
            run(&parse_args(&raw).unwrap()).1
        };
        assert_eq!(run_with(&[]).outcome, Outcome::Error);
        let default = std::env::temp_dir().join(format!("comparand-arm-{}", std::process::id()));
        assert!(!default.exists());
        let named = root.join("work");
        assert_eq!(
            run_with(&["--work-dir", named.to_str().unwrap()]).outcome,
            Outcome::Error
        );
        assert!(named.join("in.ms").exists());
        std::fs::remove_dir_all(&root).unwrap();
    }
}
