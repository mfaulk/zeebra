//! #1354, M40 package D: one fresh-process solve of a row of D's panel that `m34_matrix` cannot
//! read, under the default options or under conventional F4, for `tools/bench-job`
//! (`research/1354-default-engine/manifest.py`). Fields GF(32003), GF(65521) and 2³¹ − 1; grevlex,
//! graded-lex, lex and a two-block order.
//!
//! cargo run --release --example default_engine_panel -- --row katsura-8 --field gf65521
//!     [--order grevlex|grlex|lex|block] [--engine default|conventional|adaptive]
//!     [--workers N] [--wall-s S]
//!
//! `default` is `F4Options::default()`, `conventional` is `F4Options::conventional()` and
//! `adaptive` sets `GradedEngine::Adaptive` whatever the default is. The last stdout line is the
//! JSON report `bench-job` reads; `basis_sha256` is the SHA-256 of the basis rendered one element
//! a line under the row's order, so it compares arms of this binary and nothing else.

use std::time::{Duration, Instant};
use zeebra::{
    fields::{PrimeFieldElement32, Zp2147483647, Zp32003},
    grobner::{
        benchmark_systems::{cyclic, eco, katsura, noon, reimer},
        differential::polynomial_to_string,
        f4_reported, F4Limits, F4Options, F4Parallel, F4Reduction, GradedEngine, ParallelForward,
        ParallelSymbolic, SignatureRoute,
    },
    util::{peak_resident_bytes, sha256_hex},
    BlockOrder, BlockOrderKind, FiniteField, MonomialOrder, MultivariatePolynomial,
};

type Zp65521 = PrimeFieldElement32<65521>;

struct Args {
    row: String,
    field: String,
    order: String,
    engine: String,
    workers: usize,
    wall: Duration,
}

fn parse(list: &[String]) -> Result<Args, String> {
    let mut args = Args {
        row: String::new(),
        field: String::new(),
        order: "grevlex".into(),
        engine: "default".into(),
        workers: 1,
        wall: Duration::from_secs(300),
    };
    let mut iter = list.iter();
    while let Some(flag) = iter.next() {
        let value = iter
            .next()
            .ok_or_else(|| format!("{flag} needs a value"))?
            .clone();
        let number = || {
            value
                .parse::<u64>()
                .map_err(|_| format!("{flag} {value}: not a number"))
        };
        match flag.as_str() {
            "--row" => args.row = value,
            "--field" => args.field = value,
            "--order" => args.order = value,
            "--engine" => args.engine = value,
            "--workers" => args.workers = number()?.max(1) as usize,
            "--wall-s" => args.wall = Duration::from_secs(number()?),
            other => return Err(format!("unknown flag {other}")),
        }
    }
    if !["default", "conventional", "adaptive"].contains(&args.engine.as_str()) {
        return Err(format!("unknown engine {}", args.engine));
    }
    Ok(args)
}

fn options(args: &Args) -> F4Options {
    let base = match args.engine.as_str() {
        "conventional" => F4Options::conventional(),
        "adaptive" => (F4Options::default()).configured(|options| {
            options.reduction = F4Reduction {
                graded_engine: GradedEngine::Adaptive,
                ..F4Reduction::default()
            };
        }),
        _ => F4Options::default(),
    };
    let w = args.workers;
    (base).configured(|options| {
        options.limits = F4Limits {
            max_wall_time: Some(args.wall),
            ..options.limits
        };
        options.parallel = F4Parallel {
            forward: if w == 1 {
                ParallelForward::Serial
            } else {
                ParallelForward::Auto { max_workers: w }
            },
            symbolic: if w == 1 {
                ParallelSymbolic::Serial
            } else {
                ParallelSymbolic::Auto { max_workers: w }
            },
        };
    })
}

fn order<const N: usize>(label: &str) -> Result<MonomialOrder, String> {
    Ok(match label {
        "grevlex" => MonomialOrder::GradedReverseLexicographic,
        "grlex" => MonomialOrder::GradedLexicographic,
        "lex" => MonomialOrder::Lexicographic,
        "block" => MonomialOrder::Block(
            BlockOrder::checked(
                N,
                N / 2,
                BlockOrderKind::GradedReverseLexicographic,
                BlockOrderKind::GradedReverseLexicographic,
            )
            .map_err(|e| format!("{e:?}"))?,
        ),
        other => return Err(format!("unknown order {other}")),
    })
}

fn run<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    args: &Args,
) -> Result<String, String> {
    let order = order::<N>(&args.order)?;
    let options = options(args);
    let started = Instant::now();
    let (result, statistics) = f4_reported(system, order, &options);
    let call_ns = started.elapsed().as_nanos();
    let route = match statistics.graded_route.as_ref().map(|d| &d.route) {
        None => "conventional".to_string(),
        Some(SignatureRoute::Signature) => "Signature".to_string(),
        Some(SignatureRoute::Shipping(reason)) => format!("{reason:?}"),
        Some(_) => "unknown".to_string(),
    };
    let head = format!(
        "\"row\":\"{}\",\"field\":\"{}\",\"order\":\"{}\",\"engine\":\"{}\",\"workers\":{},\
         \"call_ns\":{call_ns},\"route\":{route:?},\"batches\":{},\"max_matrix_rows\":{},\
         \"max_matrix_columns\":{},\"peak_rss_bytes\":{},\"build_profile\":{:?}",
        args.row,
        args.field,
        args.order,
        args.engine,
        args.workers,
        statistics.batches,
        statistics.max_matrix_rows,
        statistics.max_matrix_columns,
        peak_resident_bytes().map_or("null".to_string(), |b| b.to_string()),
        zeebra::util::build_profile(),
    );
    Ok(match result {
        Ok(basis) => {
            let names: Vec<String> = (1..=N).map(|i| format!("x{i}")).collect();
            let refs: Vec<&str> = names.iter().map(String::as_str).collect();
            let text: Vec<String> = basis
                .iter()
                .map(|p| polynomial_to_string(p, &refs, order))
                .collect();
            format!(
                "{{\"status\":\"ok\",{head},\"elements\":{},\"basis_sha256\":\"{}\"}}",
                basis.len(),
                sha256_hex(text.join("\n").as_bytes())
            )
        }
        Err(error) => format!(
            "{{\"status\":\"stopped\",{head},\"error\":{:?}}}",
            format!("{error:?}")
        ),
    })
}

/// The row at `F`: a family of `benchmark_systems` and a variable count this build compiles.
fn solve<F: FiniteField>(args: &Args) -> Result<String, String> {
    let (family, n) = args
        .row
        .rsplit_once('-')
        .ok_or_else(|| format!("--row {}: expected family-N", args.row))?;
    let n: usize = n.parse().map_err(|_| format!("--row {}", args.row))?;
    macro_rules! sized {
        ($($k:literal)*) => {
            match (family, n) {
                $(("katsura", $k) => run(&katsura::<$k, F>(), args),
                  ("cyclic", $k) => run(&cyclic::<$k, F>(), args),
                  ("eco", $k) => run(&eco::<$k, F>(), args),
                  ("noon", $k) => run(&noon::<$k, F>(), args),
                  ("reimer", $k) => run(&reimer::<$k, F>(), args),)*
                _ => Err(format!("--row {}: not compiled", args.row)),
            }
        };
    }
    sized!(4 5 6 7 8 9 10 11 12 13)
}

fn main() {
    let list: Vec<String> = std::env::args().skip(1).collect();
    let report = parse(&list).and_then(|args| match args.field.as_str() {
        "gf32003" => solve::<Zp32003>(&args),
        "gf65521" => solve::<Zp65521>(&args),
        "m31" => solve::<Zp2147483647>(&args),
        other => Err(format!("unknown field {other}")),
    });
    match report {
        Ok(line) => println!("{line}"),
        Err(message) => {
            eprintln!("default_engine_panel: {message}");
            std::process::exit(2);
        }
    }
}
