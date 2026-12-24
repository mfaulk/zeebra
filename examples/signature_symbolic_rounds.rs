//! #1960's count: where the signature engine's symbolic preprocessing spends its wall, round by
//! round, at 2³¹ − 1 (`docs/research/1960-symbolic-rounds.md`).
//!
//! ```text
//! cargo run --release --features research-symbolic-rounds --example signature_symbolic_rounds -- \
//!     <system> [--workers 1] [--plain]
//!     system: mq-full-12 | mq-full-14 | eco-13 | katsura-12 | katsura-13 | katsura-7
//! ```
//!
//! Runs the signature engine (`sig_f4_reported`, the dispatcher's settings for the route:
//! default tuning, the parallel cascade above one worker) with `sigf4::round_clock` armed, and
//! prints JSON lines: one per round, one per batch, and a summary. A round's `ns` is the calling
//! thread's time by part and sums, with its batch's `tail_ns`, to the batch's `wall_ns`;
//! `team_ns` is every worker's time inside a scan or a fix. Armed, one worker takes the round
//! loop with every round on the shipped lookups. `--plain` runs unarmed and prints the summary
//! alone: the shipped stage's clock, to hold the armed one against.
//!
//! `mq-full-N` is `examples/m33_qualify.rs`'s `full_mq` at seed 0, the panel's `mq-full-N-s0`.
//! Times are of one unpinned process.

use rand::{rngs::StdRng, SeedableRng};
use std::time::Instant;
use zeebra::{
    fields::Mersenne31,
    grobner::{
        benchmark_systems::{eco, katsura},
        sigf4::{
            round_clock::{self, Batch, Class, Part, Round},
            sig_f4_reported, SigF4Options,
        },
    },
    util::{sha256_hex, Json},
    FiniteField, MonomialOrder, MultivariatePolynomial,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

type System<const N: usize> = Vec<MultivariatePolynomial<N, Mersenne31>>;

/// Dense MQ with every coefficient of degree at most two nonzero: `examples/m33_qualify.rs`'s
/// `full_mq`, generator and seed unchanged.
fn full_mq<const N: usize, F: FiniteField>(seed: u64) -> Vec<MultivariatePolynomial<N, F>> {
    let names: Vec<_> = (1..=N).map(|i| format!("x{i}")).collect();
    let refs: [&str; N] = std::array::from_fn(|i| names[i].as_str());
    let mut rng = StdRng::seed_from_u64(0x73800000 + N as u64 + (seed << 32));
    let mut coefficient = || loop {
        let c = F::random(&mut rng);
        if !c.is_zero() {
            break c;
        }
    };
    (0..N)
        .map(|_| {
            let mut terms = vec![coefficient().to_string()];
            for i in 0..N {
                terms.push(format!("{}*x{}", coefficient(), i + 1));
                for j in i..N {
                    terms.push(format!("{}*x{}*x{}", coefficient(), i + 1, j + 1));
                }
            }
            MultivariatePolynomial::parse(&terms.join("+"), refs).expect("dense polynomial")
        })
        .collect()
}

/// A digest of a system that does not depend on the order of a polynomial's terms.
fn digest<const N: usize>(system: &[MultivariatePolynomial<N, Mersenne31>]) -> String {
    let mut rows = Vec::new();
    for p in system {
        let mut terms: Vec<_> = p
            .terms()
            .iter()
            .map(|(m, c)| (m.exponents(), c.to_string()))
            .collect();
        terms.sort();
        rows.push(sha256_hex(format!("{terms:?}").as_bytes()));
    }
    sha256_hex(rows.join("").as_bytes())
}

/// The nonzero entries of a per-part array, by part name.
fn by_part(nanos: &[u64]) -> Json {
    let parts = Part::ALL.into_iter().zip(nanos);
    Json::object(
        parts
            .filter(|(_, &n)| n > 0)
            .map(|(part, &n)| (part.name(), Json::int(n))),
    )
}

fn round_line(batch: usize, k: usize, round: &Round, floor: usize) -> Json {
    Json::object([
        ("kind", Json::string("round")),
        ("batch", Json::size(batch)),
        ("round", Json::size(k)),
        ("class", Json::string(round.class(floor).name())),
        ("rows", Json::size(round.rows)),
        ("terms", Json::size(round.terms)),
        ("columns", Json::size(round.columns)),
        ("pieces", Json::size(round.pieces)),
        ("ns", by_part(&round.nanos)),
        ("team_ns", by_part(&round.team_nanos)),
    ])
}

fn batch_line(k: usize, batch: &Batch) -> Json {
    Json::object([
        ("kind", Json::string("batch")),
        ("batch", Json::size(k)),
        ("rounds", Json::size(batch.rounds.len())),
        ("rows", Json::size(batch.rows)),
        ("columns", Json::size(batch.columns())),
        ("wall_ns", Json::int(batch.wall_nanos)),
        ("tail_ns", by_part(&batch.tail)),
    ])
}

/// Per class: rounds, rows, terms, columns and the calling thread's nanoseconds.
fn classes(batches: &[Batch]) -> Json {
    Json::object(Class::ALL.into_iter().map(|class| {
        let of = batches
            .iter()
            .flat_map(|b| b.rounds.iter().filter(|r| r.class(b.floor) == class));
        let mut sum = [0u64; 5];
        for round in of {
            let add = [1, round.rows, round.terms, round.columns];
            for (total, n) in sum.iter_mut().zip(add) {
                *total += n as u64;
            }
            sum[4] += round.wall_nanos();
        }
        let names = ["rounds", "rows", "terms", "columns", "ns"];
        let fields = names.into_iter().zip(sum.map(Json::int));
        (class.name(), Json::object(fields))
    }))
}

fn report<const N: usize>(
    name: &str,
    system: System<N>,
    workers: usize,
    armed: bool,
) -> Result<Vec<Json>, String> {
    let options = SigF4Options::default().configured(|o| {
        o.workers = workers;
        o.parallel_cascade = workers > 1;
    });
    let input = digest(&system);
    if armed {
        round_clock::start();
    }
    let clock = Instant::now();
    let (basis, stats) = sig_f4_reported(&system, ORDER, &options);
    let call = clock.elapsed();
    let batches = round_clock::finish();
    let basis = basis.map_err(|error| format!("{name}: {error:?}"))?;

    let mut lines = Vec::new();
    let mut parts = [0u64; Part::ALL.len()];
    let mut team = [0u64; Part::ALL.len()];
    for (b, batch) in batches.iter().enumerate() {
        for (k, round) in batch.rounds.iter().enumerate() {
            lines.push(round_line(b, k, round, batch.floor));
            for part in Part::ALL {
                parts[part as usize] += round.nanos(part);
                team[part as usize] += round.team_nanos(part);
            }
        }
        for part in Part::ALL {
            parts[part as usize] += batch.tail_nanos(part);
        }
        lines.push(batch_line(b, batch));
    }
    let rounds: usize = batches.iter().map(|b| b.rounds.len()).sum();
    let stage: u64 = batches.iter().map(|b| b.wall_nanos).sum();
    lines.push(Json::object([
        ("kind", Json::string("summary")),
        ("system", Json::string(name)),
        ("field", Json::string("2^31-1")),
        ("workers", Json::size(workers)),
        ("armed", Json::Bool(armed)),
        ("input", Json::string(input)),
        ("basis", Json::string(digest(&basis))),
        ("basis_elements", Json::size(basis.len())),
        ("call_ns", Json::nanos(call)),
        ("symbolic_ns", Json::nanos(stats.symbolic)),
        ("stage_ns", Json::int(stage)),
        ("batches", Json::size(stats.batches)),
        ("reducer_rows", Json::size(stats.reducer_rows)),
        ("symbolic_pieces", Json::size(stats.symbolic_pieces)),
        ("rounds", Json::size(rounds)),
        (
            "floor",
            batches.first().map_or(Json::Null, |b| Json::size(b.floor)),
        ),
        ("parts_ns", by_part(&parts)),
        ("team_ns", by_part(&team)),
        ("classes", classes(&batches)),
    ]));
    Ok(lines)
}

fn dispatch(system: &str, workers: usize, armed: bool) -> Result<Vec<Json>, String> {
    match system {
        "katsura-7" => report(system, katsura::<8, Mersenne31>(), workers, armed),
        "katsura-12" => report(system, katsura::<13, Mersenne31>(), workers, armed),
        "katsura-13" => report(system, katsura::<14, Mersenne31>(), workers, armed),
        "eco-13" => report(system, eco::<13, Mersenne31>(), workers, armed),
        "mq-full-12" => report(system, full_mq::<12, Mersenne31>(0), workers, armed),
        "mq-full-14" => report(system, full_mq::<14, Mersenne31>(0), workers, armed),
        _ => Err(format!("unknown system {system}")),
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let usage = "usage: signature_symbolic_rounds <system> [--workers N] [--plain]";
    let (mut system, mut workers, mut armed) = (None, Some(1), true);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--workers" => workers = args.next().and_then(|n| n.parse().ok()).filter(|&n| n > 0),
            "--plain" => armed = false,
            _ if system.is_none() && !arg.starts_with('-') => system = Some(arg),
            _ => workers = None,
        }
    }
    let lines = match (system, workers) {
        (Some(system), Some(workers)) => dispatch(&system, workers, armed),
        _ => Err(usage.to_string()),
    };
    match lines {
        Ok(lines) => {
            for line in lines {
                println!("{}", line.to_json().replace('\n', ""));
            }
        }
        Err(message) => {
            eprintln!("{message}");
            std::process::exit(64);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(line: &Json, key: &str) -> i128 {
        line.get(key).and_then(Json::as_int).expect("an integer")
    }

    fn sum(object: &Json, key: &str) -> i128 {
        let object = object.get(key).expect("an object");
        let Json::Object(fields) = object else {
            panic!("{key} is not an object")
        };
        fields
            .iter()
            .map(|(_, n)| n.as_int().expect("a count"))
            .sum()
    }

    fn parsed(lines: &[Json]) -> Vec<Json> {
        let parse = |line: &Json| Json::parse(&line.to_json()).expect("the line parses");
        lines.iter().map(parse).collect()
    }

    fn kind<'a>(lines: &'a [Json], kind: &'a str) -> impl Iterator<Item = &'a Json> {
        let is = move |line: &&Json| line.get("kind").and_then(Json::as_str) == Some(kind);
        lines.iter().filter(is)
    }

    /// The lines of a run add up: a batch's rounds and tail to its wall, the batches to the
    /// summary's stage, the summary's parts to the stage, and its classes to its rounds.
    #[test]
    fn test_the_lines_of_a_run_add_up() {
        for workers in [1, 4] {
            let lines = parsed(&dispatch("katsura-7", workers, true).expect("a run"));
            let summary = lines.last().expect("a summary");
            assert_eq!(kind(&lines, "summary").count(), 1);
            let mut stage = 0;
            for batch in kind(&lines, "batch") {
                let b = int(batch, "batch");
                let rounds: Vec<_> = kind(&lines, "round")
                    .filter(|r| int(r, "batch") == b)
                    .collect();
                assert_eq!(rounds.len() as i128, int(batch, "rounds"));
                let ns: i128 = rounds.iter().map(|r| sum(r, "ns")).sum();
                assert_eq!(ns + sum(batch, "tail_ns"), int(batch, "wall_ns"));
                let rows: i128 = rounds.iter().map(|r| int(r, "rows")).sum();
                assert_eq!(rows, int(batch, "rows"));
                stage += int(batch, "wall_ns");
            }
            assert_eq!(stage, int(summary, "stage_ns"));
            assert_eq!(sum(summary, "parts_ns"), stage);
            assert_eq!(
                kind(&lines, "batch").count() as i128,
                int(summary, "batches")
            );
            let classes = summary.get("classes").expect("classes");
            let count = |key: &str| -> i128 {
                let per = |class: Class| int(classes.get(class.name()).expect("a class"), key);
                Class::ALL.into_iter().map(per).sum()
            };
            assert_eq!(count("rounds"), int(summary, "rounds"));
            assert_eq!(count("rounds"), kind(&lines, "round").count() as i128);
            // What the rounds do not hold of the stage is the tails.
            let tails: i128 = kind(&lines, "batch").map(|b| sum(b, "tail_ns")).sum();
            assert_eq!(count("ns") + tails, stage);
            // The armed clock is the engine's own, begun and ended a call apart.
            let engine = int(summary, "symbolic_ns");
            assert!(stage <= engine, "{stage} against {engine}");
        }
    }

    /// Unarmed, a run prints its summary alone and has the armed run's basis.
    #[test]
    fn test_a_plain_run_is_the_summary_alone() {
        let plain = parsed(&dispatch("katsura-7", 4, false).expect("a run"));
        let armed = parsed(&dispatch("katsura-7", 4, true).expect("a run"));
        assert_eq!(plain.len(), 1);
        let (plain, armed) = (&plain[0], armed.last().expect("a summary"));
        assert_eq!(int(plain, "rounds"), 0);
        assert!(int(armed, "rounds") > 0);
        for key in ["input", "basis"] {
            assert_eq!(plain.get(key), armed.get(key), "{key}");
        }
    }

    #[test]
    fn test_an_unknown_system_is_refused() {
        assert!(dispatch("katsura-99", 1, true).is_err());
    }
}
