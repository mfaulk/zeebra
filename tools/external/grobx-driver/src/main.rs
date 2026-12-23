use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    num::NonZeroUsize,
    time::{Duration, Instant},
};
const REVISION: &str = "4062aef6b7e226675071e2732f1f9d59ed50969d";
#[global_allocator]
static GLOBAL: grobx::Allocator = grobx::Allocator;
fn identity() -> Value {
    json!({"contract":2,"revision":REVISION,"version":grobx::VERSION,
        "build":env!("GROBX_DRIVER_ID"),"build_metadata":env!("GROBX_DRIVER_BUILD"),
        "allocator":"system (grobx::Allocator forwards to std::alloc::System)",
        "isa":if cfg!(all(target_feature="avx2",target_feature="bmi2",target_feature="fma")){"x86-64-v3"}else{"other"}})
}
fn peak_rss() -> Option<u64> {
    std::fs::read_to_string("/proc/self/status")
        .ok()?
        .lines()
        .find_map(|s| {
            s.strip_prefix("VmHWM:")?
                .split_whitespace()
                .next()?
                .parse::<u64>()
                .ok()?
                .checked_mul(1024)
        })
}
fn strings(input: &Value, key: &str) -> Result<Vec<String>, String> {
    input[key]
        .as_array()
        .ok_or_else(|| format!("missing {key}"))?
        .iter()
        .map(|v| {
            v.as_str()
                .map(str::to_owned)
                .ok_or_else(|| format!("invalid {key}"))
        })
        .collect()
}
// `m33-basis-v1`, ported from `tools/external/basis_digest.py` (its `canonical_polynomial` and
// `digest_canonical`, over the elements `research/m33-baseline/admission.py::grobx_digest` splits
// out of a reply), so a digest-only reply is compared with the reference as a full one is.
#[cfg(test)]
fn basis_m33(text: &str, modulus: u64, variables: &[String]) -> Result<String, String> {
    Ok(basis_digests(text, modulus, variables, "grevlex")?.0)
}
// Both digests of one basis text from one parse: `m33-basis-v1` as above, and `reduced-basis-v1`,
// exactly `tools/m34_public_corpus.py basis_digest` over `parse_grobx_basis` (#1476), which is the
// digest the scoreboards compare with Zeebra's `basis_sha256`.
fn basis_digests(
    text: &str,
    modulus: u64,
    variables: &[String],
    order: &str,
) -> Result<(String, String), String> {
    let p = u128::from(modulus);
    let mul = |a: u128, b: u128| a * b % p;
    let pow = |mut b: u128, mut e: u64| {
        let mut r = 1 % p;
        while e > 0 {
            if e & 1 == 1 {
                r = mul(r, b);
            }
            b = mul(b, b);
            e >>= 1;
        }
        r
    };
    let index: std::collections::HashMap<&str, usize> = variables
        .iter()
        .enumerate()
        .map(|(i, v)| (v.as_str(), i))
        .collect();
    let mut elements = Vec::new();
    let mut reduced = Vec::new();
    for element in text.split([',', '\n', '[', ']', ':']) {
        if element.trim().is_empty() {
            continue;
        }
        let compact: String = element.split_whitespace().collect();
        let mut terms = std::collections::BTreeMap::<Vec<u64>, u128>::new();
        for term in compact.replace('-', "+-").split('+') {
            if term.is_empty() {
                continue;
            }
            let mut coefficient = if term.starts_with('-') { p - 1 } else { 1 };
            let mut exponents = vec![0u64; variables.len()];
            for factor in term.trim_start_matches('-').split('*') {
                let invalid = || format!("invalid polynomial factor: {factor}");
                let (base, power) = match factor.split_once('^') {
                    Some((b, e)) if !e.is_empty() && e.bytes().all(|c| c.is_ascii_digit()) => {
                        (b, e.parse::<u64>().map_err(|_| invalid())?)
                    }
                    Some(_) => return Err(invalid()),
                    None => (factor, 1),
                };
                if !base.is_empty() && base.bytes().all(|c| c.is_ascii_digit()) {
                    let value = base
                        .bytes()
                        .fold(0, |v, d| (v * 10 + u128::from(d - b'0')) % p);
                    coefficient = mul(coefficient, pow(value, power));
                } else if base.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)
                    && base.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
                {
                    let i = *index
                        .get(base)
                        .ok_or_else(|| format!("unknown polynomial variable: {base}"))?;
                    exponents[i] = exponents[i].checked_add(power).ok_or_else(invalid)?;
                } else {
                    return Err(invalid());
                }
            }
            let sum = terms.entry(exponents).or_insert(0);
            *sum = (*sum + coefficient) % p;
        }
        terms.retain(|_, c| *c != 0);
        let Some(leading) = terms.iter().max_by(|a, b| {
            let degree = |m: &[u64]| m.iter().map(|&e| u128::from(e)).sum::<u128>();
            degree(a.0)
                .cmp(&degree(b.0))
                .then_with(|| b.0.iter().rev().cmp(a.0.iter().rev()))
        }) else {
            continue;
        };
        // The leading coefficient's inverse by the extended Euclidean algorithm, as Python's
        // `pow(c, -1, p)`; a reduced basis over a prime field always has one.
        let (mut r0, mut r1, mut t0, mut t1) = (p as i128, *leading.1 as i128, 0i128, 1i128);
        while r1 != 0 {
            let q = r0 / r1;
            (r0, r1) = (r1, r0 - q * r1);
            (t0, t1) = (t1, t0 - q * t1);
        }
        if r0 != 1 {
            return Err("leading coefficient has no inverse".into());
        }
        let scale = t0.rem_euclid(p as i128) as u128;
        let mut bytes = Vec::new();
        let mut json = String::from("[");
        for (monomial, c) in &terms {
            json.push_str(if json.len() == 1 { "[[" } else { ",[[" });
            let exponents: Vec<String> = monomial.iter().map(u64::to_string).collect();
            json.push_str(&exponents.join(","));
            json.push_str(&format!("],[\"{}\"]]", mul(*c, scale)));
            for &e in monomial {
                let mut e = e;
                while e >= 0x80 {
                    bytes.push((e as u8 & 0x7f) | 0x80);
                    e >>= 7;
                }
                bytes.push(e as u8);
            }
            bytes.extend_from_slice(format!("{};", mul(*c, scale)).as_bytes());
        }
        elements.push(bytes);
        json.push(']');
        reduced.push(json);
    }
    elements.sort_unstable();
    reduced.sort_unstable();
    let hex = |h: Sha256| -> String { h.finalize().iter().map(|b| format!("{b:02x}")).collect() };
    let quoted: Vec<String> = variables.iter().map(|v| format!("\"{v}\"")).collect();
    let mut document = Sha256::new();
    document.update(b"{\"basis\":[");
    for (i, element) in reduced.iter().enumerate() {
        if i > 0 {
            document.update(b",");
        }
        document.update(element.as_bytes());
    }
    document.update(
        format!(
            "],\"field\":{{\"characteristic\":\"{modulus}\",\"defining_polynomial\":[],\"extension_degree\":1}},\"format\":\"reduced-basis-v1\",\"order\":\"{order}\",\"variables\":[{}]}}",
            quoted.join(",")
        )
        .as_bytes(),
    );
    let mut hasher = Sha256::new();
    hasher.update(format!("m33-basis-v1 {modulus} {}\n", variables.len()).as_bytes());
    for element in &elements {
        hasher.update((element.len() as u32).to_le_bytes());
        hasher.update(element);
    }
    Ok((hex(hasher), hex(document)))
}
// The guarantee classes of `research/m36-scoreboard/scoreboard.py` (`GUARANTEE`): a table never
// puts two in one column (#1222). `failure_bound` is the stated whole-call bound, as Zeebra's
// probabilistic arm reports it (#1326), and is null where none is stated.
const EXACT: &str = "exact";
const STATED: &str = "probabilistic, bound stated";
const UNSTATED: &str = "probabilistic, no bound stated";
// The checker grobx ran, the reply's class and its bound. A bounded checker certifies a wrong
// result with probability at most ε, so over the default reduction the answer is wrong with at
// most that. Exact reduction rules nothing zero by a draw: its answer is exact with or without
// a checker. `from_error` already made a bound below 2^-256 the exact checker.
fn guarantee(
    mode: &str,
    exact_reduction: bool,
    checker: grobx::CheckerMode,
) -> (Option<&'static str>, &'static str, Option<f64>) {
    match (mode, checker) {
        ("certified", grobx::CheckerMode::Exact) => (Some("exact"), EXACT, None),
        ("certified", grobx::CheckerMode::Bounded(_)) if exact_reduction => {
            (Some("bounded"), EXACT, None)
        }
        ("certified", grobx::CheckerMode::Bounded(bound)) => {
            (Some("bounded"), STATED, Some(bound.error()))
        }
        _ if exact_reduction => (None, EXACT, None),
        _ => (None, UNSTATED, None),
    }
}
fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}
struct Reply {
    basis: Option<String>,
    cofactors: Option<String>,
    certified: Option<bool>,
    flaw: Option<String>,
    stopped: Option<&'static str>,
    stats: grobx::Stats,
    report: Option<String>,
}
// #2163: with `announce_solve` the driver says on stderr, one JSON line each, that the solve
// started and that it returned. A supervisor that kills the process during the digest then knows
// the solve had finished, and one that kills it inside the solve knows it had not.
fn announce(event: Value) {
    eprintln!("{event}");
}
fn solve(input: &Value) -> Result<Value, String> {
    run(input, false, &mut announce)
}
// `--parse-only` (#2151): every check and parse a solve makes, then grobx's own read of the whole
// system, and no computation. The reply carries counts and digests, not the input or its echoes.
fn parse(input: &Value) -> Result<Value, String> {
    run(input, true, &mut announce)
}
fn run(input: &Value, parse_only: bool, announce: &mut dyn FnMut(Value)) -> Result<Value, String> {
    let start = Instant::now();
    let variables = strings(input, "variables")?;
    // No upper bound: grobx states none, and the 128 this had was the adapter's own (#1855).
    if variables.is_empty()
        || variables.iter().any(|v| {
            v.is_empty()
                || !v.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                || v.as_bytes()[0].is_ascii_digit()
        })
    {
        return Err("invalid ordered variables".into());
    }
    let modulus = input["modulus"]
        .as_u64()
        .filter(|p| *p >= 2)
        .ok_or("invalid modulus")?;
    let generators = strings(input, "generators")?;
    if generators
        .iter()
        .any(|g| g.contains([',', '\n', '\r', '[', ']', ':']))
    {
        return Err("invalid generator separators".into());
    }
    let order = match input["order"].as_str() {
        Some("grevlex") => grobx::MonomialOrder::Grevlex,
        Some("lex") => grobx::MonomialOrder::Lex,
        _ => return Err("unsupported order".into()),
    };
    // #1127: `Block(vec![1; n - 1])` is exactly lex (one variable per block), and grobx runs a
    // block order by F4 in that order: no grevlex run, no FGLM.
    let lex_route = match input.get("lex_route") {
        None => "auto",
        Some(v) => match v.as_str() {
            Some("auto") => "auto",
            Some("f4") if order == grobx::MonomialOrder::Lex && variables.len() > 1 => "f4",
            Some("f4") => {
                return Err("lex_route f4 needs order lex and two or more variables".into());
            }
            _ => return Err("invalid lex_route".into()),
        },
    };
    let order = if lex_route == "f4" {
        grobx::MonomialOrder::Block(vec![1; variables.len() - 1])
    } else {
        order
    };
    let grobx_order = order.to_string();
    // #1549: grobx's own default is every thread of the machine, so the count is always stated.
    let workers = input["workers"]
        .as_u64()
        .and_then(|n| NonZeroUsize::new(n as usize))
        .ok_or("workers must be a positive thread count")?;
    let mode = input["mode"].as_str().ok_or("missing mode")?;
    let digest_only = match input.get("digest_only") {
        None => false,
        Some(v) => v.as_bool().ok_or("invalid digest_only")?,
    };
    let announce_solve = match input.get("announce_solve") {
        None => false,
        Some(v) => v.as_bool().ok_or("invalid announce_solve")?,
    };
    if !matches!(mode, "raw" | "certified") {
        return Err("unsupported objective".into());
    }
    // #1332: false is the public plain-only route (`Params.signatures`), unmodified grobx.
    let signatures = match input.get("signatures") {
        None => true,
        Some(v) => v.as_bool().ok_or("invalid signatures")?,
    };
    // #1549: `Options::exact_reduction` rules no row zero by a random draw, in unmodified grobx.
    let exact_reduction = match input.get("exact_reduction") {
        None => false,
        Some(v) => v.as_bool().ok_or("invalid exact_reduction")?,
    };
    // The checker's error bound: 0, the default, is the exact checker.
    let checker_error = match input.get("checker_error") {
        None => 0.0,
        Some(_) if mode != "certified" => return Err("checker_error needs mode certified".into()),
        Some(v) => v.as_f64().ok_or("invalid checker_error")?,
    };
    let checker = grobx::CheckerMode::from_error(checker_error).ok_or("invalid checker_error")?;
    // #1566: the checker rules on the derivation at this pin, so it needs no cofactors. False
    // checks without tracking them, which also leaves grobx free to hand over to plain F4.
    let cofactors = match input.get("cofactors") {
        None => mode == "certified",
        Some(_) if mode != "certified" => return Err("cofactors needs mode certified".into()),
        Some(v) => v.as_bool().ok_or("invalid cofactors")?,
    };
    let (checker_name, guarantee, failure_bound) = guarantee(mode, exact_reduction, checker);
    let header = format!("{}\n{modulus}\n", variables.join(","));
    let mut engine_echo = Vec::new();
    for generator in &generators {
        let text = format!("{header}{generator}\n");
        engine_echo.push(grobx::text::generators(&text).map_err(|e| e.to_string())?);
    }
    let text = format!(
        "{header}{}\n",
        if generators.is_empty() {
            "0".into()
        } else {
            generators.join(",\n")
        }
    );
    let mut params = grobx::Params::new(order, grobx::Threads::Count(workers), 0);
    let options = &mut params.options;
    options.report = true;
    options.deadline = Some(Duration::from_nanos(
        input["wall_ns"].as_u64().ok_or("missing deadline")?,
    ));
    options.memory = input["rss_bytes"].as_u64();
    options.signatures = signatures;
    options.exact_reduction = exact_reduction;
    if mode == "certified" {
        options.checker = Some(checker);
        options.cofactors = cofactors;
    }
    let parse_ns = start.elapsed().as_nanos() as u64;
    if parse_only {
        let start = Instant::now();
        let engine = grobx::text::generators(&text).map_err(|e| e.to_string())?;
        let engine_parse_ns = start.elapsed().as_nanos() as u64;
        let mut output = identity();
        output["parse_only"] = json!(true);
        output["input_sha256"] = json!(sha256_hex(text.as_bytes()));
        output["input_bytes"] = json!(text.len());
        output["variables"] = json!(variables.len());
        output["generators"] = json!(generators.len());
        output["generator_echoes"] = json!(engine_echo.len());
        output["engine_generators_sha256"] = json!(sha256_hex(engine.as_bytes()));
        output["lex_route"] = json!(lex_route);
        output["grobx_order"] = json!(grobx_order);
        output["threads"] = json!(workers.get());
        output["parse_ns"] = json!(parse_ns);
        output["engine_parse_ns"] = json!(engine_parse_ns);
        output["kernel_peak_rss_bytes"] = json!(peak_rss());
        return Ok(output);
    }
    if announce_solve {
        announce(json!({"event":"solve_started"}));
    }
    let start = Instant::now();
    let result = grobx::groebner(&text, &params);
    let solve_ns = start.elapsed().as_nanos() as u64;
    if announce_solve {
        let stopped = match &result {
            Err(grobx::Error::Stopped { stop, .. }) => Some(stop.name()),
            _ => None,
        };
        announce(json!({"event":"solve_returned","solve_ns":solve_ns,"stopped":stopped}));
    }
    // #1476: the peak before a digest-only reply parses the basis, which a full reply never does.
    let call_peak = peak_rss();
    // At this pin a stop and a rejection are errors that carry the report; the reply keeps
    // contract 1's `stopped`, `certified` and `flaw` so one reader takes both pins.
    let outcome = match result {
        Ok(o) => Reply {
            basis: Some(o.basis),
            cofactors: o.cofactors,
            certified: (mode == "certified").then_some(true),
            flaw: None,
            stopped: None,
            stats: o.stats,
            report: o.report,
        },
        Err(grobx::Error::Stopped {
            stop,
            stats,
            report,
            ..
        }) => Reply {
            basis: None,
            cofactors: None,
            certified: None,
            flaw: None,
            stopped: Some(stop.name()),
            stats,
            report,
        },
        Err(grobx::Error::Rejected {
            flaw,
            stats,
            report,
            ..
        }) => Reply {
            basis: None,
            cofactors: None,
            certified: Some(false),
            flaw: Some(flaw),
            stopped: None,
            stats,
            report,
        },
        Err(e) => return Err(e.to_string()),
    };
    let mut output = identity();
    output["input"] = input.clone();
    output["input_text"] = json!(text);
    output["input_sha256"] = json!(sha256_hex(text.as_bytes()));
    output["lex_route"] = json!(lex_route);
    output["grobx_order"] = json!(grobx_order);
    output["generator_echoes"] = json!(engine_echo);
    output["threads"] = json!(workers.get());
    output["exact_reduction"] = json!(exact_reduction);
    // The requested bound as sent, null when none was: the exact default's 0.0 is a float, which
    // Zeebra's adapter does not parse, and `checker` already names the exact checker (#2135).
    output["checker_error"] = input.get("checker_error").cloned().unwrap_or(Value::Null);
    output["checker"] = json!(checker_name);
    output["cofactor_tracking"] = json!(cofactors);
    output["guarantee"] = json!(guarantee);
    output["failure_bound"] = json!(failure_bound);
    output["stats"] = json!({"rounds":outcome.stats.rounds,"reduced":outcome.stats.reduced,
        "zero":outcome.stats.zero});
    if digest_only {
        // #1020: Eco-12's certified texts gzip to 1.7 GB, past the journal's output budget.
        let start = Instant::now();
        let digests = match &outcome.basis {
            Some(basis) => Some(basis_digests(
                basis,
                modulus,
                &variables,
                input["order"].as_str().unwrap_or("grevlex"),
            )?),
            None => None,
        };
        output["basis_m33"] = json!(digests.as_ref().map(|d| &d.0));
        output["basis_reduced_v1"] = json!(digests.as_ref().map(|d| &d.1));
        output["basis_m33_ns"] = json!(start.elapsed().as_nanos() as u64);
        output["basis_bytes"] = json!(outcome.basis.as_ref().map(String::len));
        output["cofactors_bytes"] = json!(outcome.cofactors.as_ref().map(String::len));
        output["basis"] = Value::Null;
        output["cofactors"] = Value::Null;
    } else {
        output["basis"] = json!(outcome.basis);
        output["cofactors"] = json!(outcome.cofactors);
    }
    output["certified"] = json!(outcome.certified);
    output["flaw"] = json!(outcome.flaw);
    output["stopped"] = json!(outcome.stopped);
    output["report"] = json!(outcome.report);
    output["parse_ns"] = json!(parse_ns);
    output["solve_ns"] = json!(solve_ns);
    output["call_peak_rss_bytes"] = json!(call_peak);
    output["kernel_peak_rss_bytes"] = json!(peak_rss());
    Ok(output)
}
// The ceiling on a request file when `--max-input-bytes` is not given. A fixed 8 MiB refused the
// AIR chain at height 3 (#2151). The reply echoes the request and its text, and the engine holds
// its own copy, so a request costs a few times its size before grobx computes anything.
const DEFAULT_MAX_INPUT_BYTES: u64 = 1 << 30;
#[derive(Debug, PartialEq)]
enum Command {
    Identity,
    Request {
        path: String,
        max_input_bytes: u64,
        parse_only: bool,
    },
}
const USAGE: &str =
    "usage: grobx-driver [--max-input-bytes N] [--parse-only] REQUEST | --version | --startup";
fn parse_args(args: &[String]) -> Result<Command, String> {
    if let [only] = args
        && (only == "--version" || only == "--startup")
    {
        return Ok(Command::Identity);
    }
    let (mut path, mut max_input_bytes, mut parse_only) = (None, DEFAULT_MAX_INPUT_BYTES, false);
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--parse-only" => parse_only = true,
            "--max-input-bytes" => {
                max_input_bytes = args
                    .next()
                    .and_then(|n| n.parse::<u64>().ok())
                    .filter(|n| *n > 0)
                    .ok_or("--max-input-bytes takes a positive byte count")?;
            }
            flag if flag.starts_with("--") => return Err(format!("unknown flag {flag}; {USAGE}")),
            _ if path.is_some() => return Err(format!("more than one request path; {USAGE}")),
            _ => path = Some(arg.clone()),
        }
    }
    Ok(Command::Request {
        path: path.ok_or(USAGE)?,
        max_input_bytes,
        parse_only,
    })
}
// Reads at most `max + 1` bytes whatever the file's length says, so an oversized or growing input
// is refused without being held, and decodes the request.
fn read_request(path: &str, max: u64) -> Result<Value, String> {
    use std::io::Read;
    let file = std::fs::File::open(path).map_err(|e| format!("{path}: {e}"))?;
    let hint = file.metadata().map_or(0, |m| m.len()).min(max);
    let mut bytes = Vec::with_capacity(usize::try_from(hint).unwrap_or(0));
    file.take(max.saturating_add(1))
        .read_to_end(&mut bytes)
        .map_err(|e| format!("{path}: {e}"))?;
    if bytes.len() as u64 > max {
        return Err(format!(
            "input exceeds the {max}-byte driver limit; raise it with --max-input-bytes"
        ));
    }
    let text = String::from_utf8(bytes).map_err(|_| "input is not UTF-8".to_string())?;
    serde_json::from_str(&text).map_err(|e| format!("invalid request JSON: {e}"))
}
fn execute(command: &Command) -> Result<Value, String> {
    match command {
        Command::Identity => Ok(identity()),
        Command::Request {
            path,
            max_input_bytes,
            parse_only,
        } => {
            let input = read_request(path, *max_input_bytes)?;
            if *parse_only {
                parse(&input)
            } else {
                solve(&input)
            }
        }
    }
}
fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut result = execute(&parse_args(&args)?)?;
    std::hint::black_box(serde_json::to_vec(&result).map_err(|e| e.to_string())?);
    result["kernel_peak_rss_bytes"] = json!(peak_rss());
    println!(
        "{}",
        serde_json::to_string(&result).map_err(|e| e.to_string())?
    );
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    // The independent parsers preserve generator positions, prefixes, zeroes and wide residues.
    #[test]
    fn parses_ordered_wide_generators() {
        let p = 18_446_744_073_709_551_557u64;
        let input = json!({"variables":["x10","x1"],"modulus":p,"order":"grevlex","workers":1,
            "mode":"raw","wall_ns":10000000000u64,"rss_bytes":1073741824u64,
            "generators":["2*x10-2*x1","0","x1^2-1","x1^2-1"]});
        let output = solve(&input).unwrap();
        assert_eq!(output["input"], input);
        assert_eq!(output["generator_echoes"].as_array().unwrap().len(), 4);
        assert_eq!(output["generator_echoes"][1], "[]:\n");
        assert!(output.get("checker_echoes").is_none());
        assert_eq!(output["threads"], 1);
        assert!(output["basis"].as_str().unwrap().ends_with(":\n"));
        assert!(
            output["report"]
                .as_str()
                .unwrap()
                .contains("characteristic=18446744073709551557")
        );
    }
    // A system in more than 128 variables is solved, not refused as "invalid ordered variables" (#1855).
    #[test]
    fn solves_a_system_in_314_variables() {
        let variables: Vec<String> = (0..314).map(|i| format!("v{i}")).collect();
        let mut generators: Vec<String> = (1..314).map(|i| format!("v{i}-v{}", i - 1)).collect();
        generators.push("v0^2-1".into());
        for order in ["grevlex", "lex"] {
            let output = solve(
                &json!({"variables":variables,"modulus":2013265921u64,"order":order,
                "workers":1,"mode":"raw","wall_ns":10000000000u64,"rss_bytes":1073741824u64,
                "generators":generators}),
            )
            .unwrap();
            assert!(output["stopped"].is_null(), "{order}");
            let basis = output["basis"].as_str().unwrap();
            assert!(basis.contains("v313"), "{order}");
            assert!(basis_m33(basis, 2013265921, &variables).is_ok(), "{order}");
        }
    }
    // Exact certification requires a successful independent checker and returns the certificate data.
    #[test]
    fn certifies_nonradical_and_unit_ideals() {
        for generators in [vec!["x^2"], vec!["x", "x-1"], vec!["0"]] {
            let output=solve(&json!({"variables":["x"],"modulus":32003,"order":"grevlex","workers":1,
                "mode":"certified","wall_ns":10000000000u64,"rss_bytes":1073741824u64,"generators":generators})).unwrap();
            assert_eq!(output["certified"], true);
            assert!(output["cofactors"].is_string());
        }
    }
    // A certified reply without a requested bound carries no float, which Zeebra's adapter cannot parse (#2135).
    #[test]
    fn an_exact_certified_reply_echoes_no_checker_error() {
        let output = solve(&json!({"variables":["x"],"modulus":32003,"order":"grevlex","workers":1,
            "mode":"certified","wall_ns":10000000000u64,"rss_bytes":1073741824u64,"generators":["x"]}))
        .unwrap();
        assert_eq!(output["checker"], "exact");
        assert!(
            output["checker_error"].is_null(),
            "{}",
            output["checker_error"]
        );
        let floats: Vec<_> = output
            .as_object()
            .unwrap()
            .iter()
            .filter(|(_, v)| v.is_f64())
            .collect();
        assert!(floats.is_empty(), "{floats:?}");
    }
    // Unsupported objectives and worker requests fail rather than silently changing the computation.
    #[test]
    fn refuses_bad_parameters() {
        let base = json!({"variables":["x"],"modulus":32003,"order":"grevlex","workers":1,
            "mode":"raw","wall_ns":10000000000u64,"rss_bytes":1073741824u64,"generators":["x"]});
        for (key, value) in [
            ("workers", json!(0)),
            ("workers", Value::Null),
            ("order", json!("grlex")),
            ("mode", json!("cheap")),
            ("modulus", json!(15)),
            ("generators", json!(["z"])),
            ("exact_reduction", json!("yes")),
            ("checker_error", json!(0.5)),
            ("cofactors", json!(false)),
        ] {
            let mut input = base.clone();
            input[key] = value;
            assert!(solve(&input).is_err(), "{key}");
        }
        let mut certified = base.clone();
        certified["mode"] = json!("certified");
        for bound in [json!(1.0), json!(-0.5), json!("small")] {
            certified["checker_error"] = bound;
            assert!(solve(&certified).is_err(), "{}", certified["checker_error"]);
        }
        certified["checker_error"] = json!(0);
        certified["cofactors"] = json!("no");
        assert!(solve(&certified).is_err());
    }
    // #1566: the bounded checker arm. Over the default reduction, a bounded checker without
    // cofactors returns the default call's basis, certified, in the class Zeebra's probabilistic
    // route is in, with the bound stated. Every other arm says which class it is in.
    #[test]
    fn the_bounded_checker_arm_states_its_bound_and_its_class() {
        let bound = 2f64.powi(-30);
        for modulus in [65521u64, 2147483647, 18446744073709551557] {
            let base = json!({"variables":["x","y","z"],"modulus":modulus,"order":"grevlex",
                "workers":1,"mode":"raw","wall_ns":10000000000u64,"rss_bytes":1073741824u64,
                "generators":["x^2+y*z-1","x*y+z^2-2","x*z+y^2-3"],"digest_only":true});
            let default = solve(&base).unwrap();
            assert_eq!(default["guarantee"], UNSTATED);
            assert!(default["failure_bound"].is_null() && default["checker"].is_null());
            let mut request = base.clone();
            request["mode"] = json!("certified");
            request["checker_error"] = json!(bound);
            request["cofactors"] = json!(false);
            let checked = solve(&request).unwrap();
            assert_eq!(checked["basis_reduced_v1"], default["basis_reduced_v1"]);
            assert_eq!(checked["certified"], true);
            assert_eq!(checked["checker"], "bounded");
            assert_eq!(checked["cofactor_tracking"], false);
            assert!(checked["cofactors_bytes"].is_null());
            assert_eq!(checked["guarantee"], STATED);
            assert_eq!(checked["failure_bound"], bound);
            let report = checked["report"].as_str().unwrap();
            assert!(report.contains(" checker=bounded "), "{report}");
            assert!(report.contains(" cofactors=off "), "{report}");
            // The same bound over exact reduction is exact, and so is the exact checker.
            let mut exact = request.clone();
            exact["exact_reduction"] = json!(true);
            let exact = solve(&exact).unwrap();
            assert_eq!(
                (&exact["guarantee"], &exact["failure_bound"]),
                (&json!(EXACT), &Value::Null)
            );
            let mut certified = request.clone();
            certified["checker_error"] = json!(0);
            let certified = solve(&certified).unwrap();
            assert_eq!(certified["checker"], "exact");
            assert_eq!(certified["guarantee"], EXACT);
            assert_eq!(certified["basis_reduced_v1"], default["basis_reduced_v1"]);
            // Certified mode still tracks cofactors unless asked not to, as before #1566.
            certified_tracks_cofactors_by_default(&base);
        }
        // A bound below 2^-256 is grobx's exact checker, and the reply says so.
        let tiny = json!({"variables":["x"],"modulus":65521,"order":"grevlex","workers":1,
            "mode":"certified","wall_ns":10000000000u64,"generators":["x^2-1"],
            "checker_error":1e-300});
        let reply = solve(&tiny).unwrap();
        assert_eq!(
            (&reply["checker"], &reply["guarantee"]),
            (&json!("exact"), &json!(EXACT))
        );
        // Raw exact reduction is exact; raw default reduction states no bound (above).
        let raw = json!({"variables":["x"],"modulus":65521,"order":"grevlex","workers":1,
            "mode":"raw","wall_ns":10000000000u64,"generators":["x^2-1"],"exact_reduction":true});
        assert_eq!(solve(&raw).unwrap()["guarantee"], EXACT);
    }
    fn certified_tracks_cofactors_by_default(base: &Value) {
        let mut request = base.clone();
        request["mode"] = json!("certified");
        let reply = solve(&request).unwrap();
        assert_eq!(reply["cofactor_tracking"], true);
        assert!(reply["cofactors_bytes"].as_u64().unwrap() > 0);
    }
    // #1549: any stated thread count, exact reduction and a bounded checker each return the
    // default call's basis, and the reply says which arm ran.
    #[test]
    fn threads_exact_reduction_and_a_bounded_checker_return_the_same_basis() {
        for modulus in [32003u64, 2147483647, 18446744073709551557] {
            let base = json!({"variables":["x","y","z"],"modulus":modulus,"order":"grevlex",
                "workers":1,"mode":"raw","wall_ns":10000000000u64,"rss_bytes":1073741824u64,
                "generators":["x^2+y*z-1","x*y+z^2-2","x*z+y^2-3"]});
            let default = solve(&base).unwrap();
            assert_eq!(default["exact_reduction"], false);
            assert!(default["checker_error"].is_null());
            assert!(default["stats"]["rounds"].as_u64().unwrap() > 0);
            let mut threaded = base.clone();
            threaded["workers"] = json!(4);
            let threaded = solve(&threaded).unwrap();
            assert_eq!(threaded["basis"], default["basis"]);
            assert_eq!(threaded["threads"], 4);
            assert!(threaded["report"].as_str().unwrap().contains(" threads=4 "));
            let mut exact = base.clone();
            exact["exact_reduction"] = json!(true);
            let exact = solve(&exact).unwrap();
            assert_eq!(exact["basis"], default["basis"]);
            assert_eq!(exact["exact_reduction"], true);
            let mut bounded = base.clone();
            bounded["mode"] = json!("certified");
            bounded["checker_error"] = json!(1e-9);
            let bounded = solve(&bounded).unwrap();
            assert_eq!(bounded["basis"], default["basis"]);
            assert_eq!(bounded["certified"], true);
            assert_eq!(bounded["checker_error"], 1e-9);
        }
    }
    // The digest equals `basis_digest.py`'s on grobx's manual example, the unit and the zero ideal.
    #[test]
    fn basis_digest_matches_the_python_digest() {
        let xy = ["x".to_string(), "y".to_string()];
        assert_eq!(
            basis_m33("[y^2+x,\nx*y+6,\nx^2+y]:\n", 7, &xy).unwrap(),
            "d9920af7738a99cecec9464694df0e803b22f1abbee0358091a635d263ade3cf"
        );
        let x12 = ["x1".to_string(), "x2".to_string()];
        let shared = "8fb196a0f7de4f7d36d2d8c6b34fb80eebd5f04658fcc799e1f2583781e5fefc";
        for text in [
            "[2*x1*x2+4,\nx2^2+32002,\nx1^2+3*x2]:\n",
            "[1*x1^2+3*x2^1,x2^2-1,x1*x2+2]",
        ] {
            assert_eq!(basis_m33(text, 32003, &x12).unwrap(), shared);
        }
        let x = ["x".to_string()];
        assert_eq!(
            basis_m33("[1]:\n", 32003, &x).unwrap(),
            "353bd285ccd03dbd555af7ac297f05056ad28d6b1f297679e8118bcaf7044eb6"
        );
        assert_eq!(
            basis_m33("[]:\n", 32003, &x).unwrap(),
            "862b98973014a66352e21298112d0faa088fc9470804751af9f004147fee8410"
        );
        assert!(basis_m33("[z]:\n", 32003, &x).is_err());
    }
    // The second digest equals `m34_public_corpus.py basis_digest` over grevlex and lex bases, a
    // rescaled and reordered print of one basis, the unit ideal and a 64-bit prime.
    #[test]
    fn reduced_basis_digest_matches_the_python_digest() {
        let named = |names: &[&str]| names.iter().map(|v| v.to_string()).collect::<Vec<_>>();
        let digest = |text, modulus, names: &[&str], order| {
            basis_digests(text, modulus, &named(names), order)
                .unwrap()
                .1
        };
        assert_eq!(
            digest("[y^2+x,\nx*y+6,\nx^2+y]:\n", 7, &["x", "y"], "grevlex"),
            "12c8cc5d646e5d5f6be290e1302cdfc25c55f578fe92b4358a0dab078fa00222"
        );
        for text in [
            "[2*x1*x2+4,\nx2^2+32002,\nx1^2+3*x2]:\n",
            "[1*x1^2+3*x2^1,x2^2-1,x1*x2+2]",
        ] {
            assert_eq!(
                digest(text, 32003, &["x1", "x2"], "grevlex"),
                "14d1d4aee13d14401ccfa0010077c5e72090fe716ef7b152cc8a78d119594009"
            );
        }
        assert_eq!(
            digest("[1]:\n", 32003, &["x"], "grevlex"),
            "5e5066e7fe8251552e35e35d8a85e2784148b95f59c023bc54575c24baf9f558"
        );
        assert_eq!(
            digest(
                "[z^3+5*z,y+2*z^2,x-z]",
                18446744073709551557,
                &["x", "y", "z"],
                "lex"
            ),
            "0da1d37b0eb05e069738fb2b1fa03bf03af0ce0d300dbb742c462beb8f3a4ff5"
        );
    }
    // A digest-only certified reply drops the basis and cofactor texts and carries the full reply's digest.
    #[test]
    fn digest_only_reply_carries_the_full_replys_digest() {
        let mut input = json!({"variables":["x","y","z"],"modulus":32003,"order":"grevlex","workers":1,
            "mode":"certified","wall_ns":10000000000u64,"rss_bytes":1073741824u64,
            "generators":["x+y+z","x*y+y*z+z*x","x*y*z-1"]});
        let full = solve(&input).unwrap();
        let variables = strings(&input, "variables").unwrap();
        let expected = basis_m33(full["basis"].as_str().unwrap(), 32003, &variables).unwrap();
        assert!(full.get("basis_m33").is_none(), "a full reply is unchanged");
        input["digest_only"] = json!(true);
        let digest = solve(&input).unwrap();
        assert_eq!(digest["basis_m33"], expected);
        let reduced = basis_digests(
            full["basis"].as_str().unwrap(),
            32003,
            &variables,
            "grevlex",
        );
        assert_eq!(digest["basis_reduced_v1"], reduced.unwrap().1);
        assert!(full.get("basis_reduced_v1").is_none());
        let (call, kernel) = (
            full["call_peak_rss_bytes"].as_u64().unwrap(),
            full["kernel_peak_rss_bytes"].as_u64().unwrap(),
        );
        // `VmHWM` is the larger of a stored mark and a resident count the kernel keeps in
        // per-thread batches, so with the other tests' threads running a later read can come out
        // a page or two lower (4–8 KiB observed, #1549).
        assert!(call <= kernel + 65536, "call {call} kernel {kernel}");
        assert_eq!(digest["certified"], true);
        assert!(digest["basis"].is_null() && digest["cofactors"].is_null());
        assert_eq!(digest["basis_bytes"], full["basis"].as_str().unwrap().len());
        input["digest_only"] = json!("yes");
        assert!(solve(&input).is_err());
    }
    // #1127: `lex_route: "f4"` runs F4 in the exact-lex block order, so it skips FGLM and returns
    // the same lex basis as the default route.
    #[test]
    fn forced_f4_lex_route_skips_fglm_and_returns_the_lex_basis() {
        let mut input = json!({"variables":["x","y","z"],"modulus":32003,"order":"lex","workers":1,
            "mode":"raw","wall_ns":10000000000u64,"rss_bytes":1073741824u64,
            "generators":["x^2+y*z-3","y^2-x*z+z","z^3+x*y-2"]});
        let variables = strings(&input, "variables").unwrap();
        let auto = solve(&input).unwrap();
        let auto_report = auto["report"].as_str().unwrap();
        assert!(
            auto_report.contains(" fglm "),
            "the default route is FGLM: {auto_report}"
        );
        assert_eq!(auto["lex_route"], "auto");
        input["lex_route"] = json!("f4");
        let forced = solve(&input).unwrap();
        let report = forced["report"].as_str().unwrap();
        assert!(!report.contains(" fglm "), "{report}");
        assert!(report.contains("order=block"), "{report}");
        assert!(
            !report.contains("order=grevlex"),
            "no grevlex prelude: {report}"
        );
        assert_eq!(forced["lex_route"], "f4");
        assert_eq!(forced["grobx_order"], "block:1,1");
        assert_eq!(
            basis_m33(forced["basis"].as_str().unwrap(), 32003, &variables).unwrap(),
            basis_m33(auto["basis"].as_str().unwrap(), 32003, &variables).unwrap()
        );
        input["mode"] = json!("certified");
        assert_eq!(solve(&input).unwrap()["certified"], true);
    }
    // A forced route is refused where it cannot mean F4 in lex.
    #[test]
    fn refuses_a_forced_route_it_cannot_honour() {
        let base = json!({"variables":["x","y"],"modulus":32003,"order":"lex","workers":1,
            "mode":"raw","wall_ns":10000000000u64,"rss_bytes":1073741824u64,
            "generators":["x^2-y","y^2-1"],"lex_route":"f4"});
        assert!(solve(&base).is_ok());
        for (key, value) in [
            ("order", json!("grevlex")),
            ("lex_route", json!("fglm")),
            ("lex_route", json!(1)),
            ("variables", json!(["x"])),
        ] {
            let mut input = base.clone();
            input[key] = value;
            if key == "variables" {
                input["generators"] = json!(["x^2-1"]);
            }
            assert!(solve(&input).is_err(), "{key}={}", input[key]);
        }
    }
    // An exhausted internal budget returns a stop with no usable answer or certification.
    #[test]
    fn reports_stops_without_success() {
        let result = solve(
            &json!({"variables":["x"],"modulus":32003,"order":"grevlex","workers":1,
            "mode":"certified","wall_ns":0,"rss_bytes":1073741824u64,"generators":["x^2"]}),
        )
        .unwrap();
        assert!(result["stopped"].is_string());
        assert!(result["certified"].is_null());
        assert!(result["basis"].is_null());
    }
    // #2163: with `announce_solve` the solve's start and its return are announced before the
    // digest, a stop is named in the second, and a request without it announces nothing.
    #[test]
    fn an_announced_solve_reports_its_start_and_its_return() {
        let mut input = small_request();
        let mut events = Vec::new();
        run(&input, false, &mut |e| events.push(e)).unwrap();
        assert!(events.is_empty(), "silent unless asked");
        input["announce_solve"] = json!(true);
        let reply = run(&input, false, &mut |e| events.push(e)).unwrap();
        assert_eq!(events[0], json!({"event":"solve_started"}));
        assert_eq!(events[1]["event"], "solve_returned");
        assert_eq!(events[1]["solve_ns"], reply["solve_ns"]);
        assert!(events[1]["stopped"].is_null() && events.len() == 2);
        input["wall_ns"] = json!(0);
        events.clear();
        let reply = run(&input, false, &mut |e| events.push(e)).unwrap();
        assert_eq!(events[1]["stopped"], reply["stopped"]);
        assert!(events[1]["stopped"].is_string());
        events.clear();
        run(&input, true, &mut |e| events.push(e)).unwrap();
        assert!(events.is_empty(), "a parse-only request solves nothing");
        input["announce_solve"] = json!("yes");
        assert!(solve(&input).is_err());
    }
    // #1332: `signatures: false` is grobx's public plain-only route, with the same basis.
    #[test]
    fn signatures_off_is_the_plain_route_with_the_same_basis() {
        let runs = |out: &Value| -> Vec<String> {
            out["report"]
                .as_str()
                .unwrap()
                .lines()
                .filter(|l| l.contains(" run number="))
                .map(str::to_owned)
                .collect()
        };
        for modulus in [32003u64, 2147483647, 18446744073709551557] {
            let base = json!({"variables":["x","y","z"],"modulus":modulus,"order":"grevlex",
                "workers":1,"mode":"raw","wall_ns":10000000000u64,"rss_bytes":1073741824u64,
                "generators":["x^2+y*z-1","x*y+z^2-2","x*z+y^2-3"]});
            let default = solve(&base).unwrap();
            let mut plain = base.clone();
            plain["signatures"] = json!(false);
            let plain = solve(&plain).unwrap();
            assert_eq!(plain["basis"], default["basis"]);
            assert!(
                runs(&default)
                    .iter()
                    .any(|l| l.contains("engine=signature"))
            );
            assert!(!runs(&plain).is_empty());
            assert!(
                runs(&plain)
                    .iter()
                    .all(|l| l.contains("engine=plain engine-by=signatures-off"))
            );
        }
        let mut bad = json!({"variables":["x"],"modulus":32003,"order":"grevlex","workers":1,
            "mode":"raw","wall_ns":10000000000u64,"rss_bytes":1073741824u64,"generators":["x^2"]});
        bad["signatures"] = json!("false");
        assert!(solve(&bad).is_err());
    }
    fn request_file(name: &str, bytes: &[u8]) -> String {
        let dir = std::env::temp_dir().join(format!("grobx-driver-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join(name);
        std::fs::write(&path, bytes).unwrap();
        path.to_str().unwrap().to_owned()
    }
    fn small_request() -> Value {
        json!({"variables":["x","y","z"],"modulus":2013265921u64,"order":"grevlex","workers":1,
            "mode":"raw","wall_ns":10000000000u64,"rss_bytes":1073741824u64,"digest_only":true,
            "exact_reduction":true,"generators":["x^2+y*z-1","x*y+z^2-2","x*z+y^2-3"]})
    }
    // The default ceiling is above the 8 MiB that refused the AIR chain at height 3 (#2151).
    const _: () = assert!(DEFAULT_MAX_INPUT_BYTES > 8 * 1024 * 1024);
    // Without flags a request path is read under the default ceiling.
    #[test]
    fn a_bare_path_is_read_under_the_default_ceiling() {
        let args = vec!["in.json".to_string()];
        let expected = Command::Request {
            path: "in.json".into(),
            max_input_bytes: DEFAULT_MAX_INPUT_BYTES,
            parse_only: false,
        };
        assert_eq!(parse_args(&args), Ok(expected));
        for flag in ["--version", "--startup"] {
            assert_eq!(parse_args(&[flag.to_string()]), Ok(Command::Identity));
        }
    }
    // `--max-input-bytes` and `--parse-only` are read in any order, and bad uses are refused.
    #[test]
    fn flags_set_the_ceiling_and_the_parse_only_path() {
        let args: Vec<String> = ["--parse-only", "--max-input-bytes", "4096", "in.json"]
            .map(String::from)
            .into();
        let expected = Command::Request {
            path: "in.json".into(),
            max_input_bytes: 4096,
            parse_only: true,
        };
        assert_eq!(parse_args(&args), Ok(expected));
        for bad in [
            vec![],
            vec!["--max-input-bytes", "0", "in.json"],
            vec!["--max-input-bytes", "lots", "in.json"],
            vec!["in.json", "--max-input-bytes"],
            vec!["--fast", "in.json"],
            vec!["a.json", "b.json"],
            vec!["--parse-only"],
        ] {
            let args: Vec<String> = bad.iter().map(|s| s.to_string()).collect();
            assert!(parse_args(&args).is_err(), "{bad:?}");
        }
    }
    // A request one byte below and exactly at the ceiling is read; one byte above it is refused.
    #[test]
    fn reads_up_to_and_at_the_ceiling_and_refuses_above_it() {
        let mut bytes = small_request().to_string().into_bytes();
        bytes.resize(4096, b' ');
        let path = request_file("boundary.json", &bytes);
        assert_eq!(read_request(&path, 4097).unwrap(), small_request());
        assert_eq!(read_request(&path, 4096).unwrap(), small_request());
        let error = read_request(&path, 4095).unwrap_err();
        assert!(
            error.contains("exceeds the 4095-byte driver limit"),
            "{error}"
        );
    }
    // Malformed, truncated, non-UTF-8 and missing inputs are errors, never an empty request.
    #[test]
    fn refuses_malformed_truncated_and_missing_inputs() {
        let text = small_request().to_string();
        let cases = [
            ("truncated.json", text.as_bytes()[..text.len() / 2].to_vec()),
            ("malformed.json", b"{\"variables\":[\"x\"],}".to_vec()),
            ("empty.json", Vec::new()),
            ("binary.json", vec![b'{', 0xff, 0xfe, b'}']),
        ];
        for (name, bytes) in cases {
            let path = request_file(name, &bytes);
            assert!(read_request(&path, 1 << 20).is_err(), "{name}");
        }
        assert!(read_request("/nonexistent/grobx-request.json", 1 << 20).is_err());
    }
    // A request read from a file at a tight ceiling replies with the in-memory solve's basis digests.
    #[test]
    fn a_file_request_keeps_the_basis_digests() {
        let text = small_request().to_string();
        let path = request_file("parity.json", text.as_bytes());
        let reference = solve(&small_request()).unwrap();
        for max_input_bytes in [text.len() as u64, DEFAULT_MAX_INPUT_BYTES] {
            let command = Command::Request {
                path: path.clone(),
                max_input_bytes,
                parse_only: false,
            };
            let reply = execute(&command).unwrap();
            for key in ["basis_reduced_v1", "basis_m33", "input_sha256"] {
                assert!(reply[key].is_string(), "{key}");
                assert_eq!(reply[key], reference[key], "{key}");
            }
        }
    }
    // The parse-only path parses every generator and the whole system and computes no basis.
    #[test]
    fn parse_only_reads_the_system_without_solving_it() {
        let reference = solve(&small_request()).unwrap();
        let reply = parse(&small_request()).unwrap();
        assert_eq!(reply["parse_only"], true);
        assert_eq!(reply["input_sha256"], reference["input_sha256"]);
        assert_eq!(reply["variables"], 3);
        assert_eq!(reply["generators"], 3);
        assert_eq!(reply["generator_echoes"], 3);
        assert!(reply["engine_generators_sha256"].is_string());
        assert!(reply.get("basis").is_none() && reply.get("basis_reduced_v1").is_none());
        assert!(reply.get("input").is_none() && reply.get("input_text").is_none());
        let mut bad = small_request();
        bad["generators"] = json!(["w"]);
        assert!(parse(&bad).is_err());
        bad = small_request();
        bad["workers"] = json!(0);
        assert!(parse(&bad).is_err());
    }
}
