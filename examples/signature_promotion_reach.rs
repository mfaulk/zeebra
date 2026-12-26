//! #1918's count: for each batch the parallel cascade gives up at a promotion, the promotion
//! depth, the rows a promotion reaches as the cascade's outcomes foresee them against the rows
//! the redo shows, and whether a row the redo did not reach ends as the cascade left it.
//!
//! ```text
//! cargo run --release --features research-promotion-reach --example signature_promotion_reach -- \
//!     <KxL> [--workers 8]
//!     KxL: 3x3 | 4x4 | 5x5 | 6x6 | 7x7 | 4x12
//! ```
//!
//! The system is `bilinear-KxL-s1@babybear`, #1034's census row: `K + L` planted affine bilinear
//! quadrics with full support in `K + L` variables, seed 1, over BabyBear. Runs the default
//! graded route (`F4Options::recommended()`, on `--workers` threads) with
//! `SignatureTuning::ranked_on_bilinear` off, refuses a system that route does not send to the
//! signature engine, and prints one JSON line per abandoned batch, then one line for the run. The
//! ranked cascade, the default on these shapes since #2378, admits a promotion and abandons no
//! batch, so the kept cascade is what this counts. The definitions are those of
//! `zeebra::grobner::sigf4::promotion_reach`.
//!
//! Counts only. Nothing here is timed.

use zeebra::{
    fields::BabyBear,
    grobner::{
        benchmark_systems::{bilinear, BilinearSpec},
        f4_reported,
        sigf4::{
            dispatch::SignatureRoute,
            promotion_reach::{self, BatchCount, Escape},
        },
        F4Options, F4Parallel, ParallelForward, ParallelSymbolic,
    },
    util::Json,
    MonomialOrder,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// The census rows' seed (`bilinear-KxL-s1`).
const SEED: u64 = 1;

fn options(workers: usize) -> F4Options {
    F4Options::recommended().configured(|options| {
        options.signature.ranked_on_bilinear = false;
        options.parallel = if workers == 1 {
            F4Parallel {
                forward: ParallelForward::Serial,
                symbolic: ParallelSymbolic::Serial,
            }
        } else {
            F4Parallel {
                forward: ParallelForward::Auto {
                    max_workers: workers,
                },
                symbolic: ParallelSymbolic::Auto {
                    max_workers: workers,
                },
            }
        };
    })
}

fn sizes(values: impl IntoIterator<Item = usize>) -> Json {
    Json::Array(values.into_iter().map(Json::size).collect())
}

fn reason(escape: Escape) -> &'static str {
    match escape {
        Escape::UnforeseenPromotion => "unforeseen_promotion",
        Escape::MovedPromotion => "moved_promotion",
        Escape::MovedTarget => "moved_target",
        Escape::Inherited => "inherited",
        Escape::Other => "other",
    }
}

fn batch(system: &str, workers: usize, c: &BatchCount) -> Json {
    let waves = c.waves.iter().map(|w| {
        Json::Array(vec![
            Json::size(w.promoted),
            Json::size(w.promoted_elements),
            Json::size(w.targets),
            Json::int(w.products),
        ])
    });
    let first_escapes = c
        .first_escapes
        .iter()
        .map(|&(target, why)| Json::Array(vec![Json::int(target), Json::string(reason(why))]));
    Json::object([
        ("record", Json::string("batch")),
        ("system", Json::string(system)),
        ("workers_asked", Json::size(workers)),
        ("batch", Json::size(c.batch)),
        ("degree", Json::int(c.degree)),
        ("team", Json::size(c.team)),
        ("columns", Json::size(c.columns)),
        ("reducers", Json::size(c.reducers)),
        ("targets", Json::size(c.targets)),
        ("promoted", Json::size(c.promoted)),
        ("promoted_elements", Json::size(c.promoted_elements)),
        ("pass_products", Json::int(c.pass_products)),
        ("replay_mismatches", Json::size(c.replay_mismatches)),
        ("reached_targets", Json::size(c.reached_targets)),
        ("reached_products", Json::int(c.reached_products)),
        ("changed_targets", Json::size(c.changed_targets)),
        ("changed_products", Json::int(c.changed_products)),
        ("changed_unreached", Json::size(c.changed_unreached)),
        ("reached_unchanged", Json::size(c.reached_unchanged)),
        ("depth", Json::int(c.depth)),
        ("waves", Json::Array(waves.collect())),
        ("triggers", sizes(c.triggers)),
        ("foreseen_promoted", Json::size(c.foreseen_promoted)),
        (
            "foreseen_promoted_right",
            Json::size(c.foreseen_promoted_right),
        ),
        ("foreseen_targets", Json::size(c.foreseen_targets)),
        ("foreseen_products", Json::int(c.foreseen_products)),
        ("escaped", Json::size(c.escaped)),
        ("escaped_products", Json::int(c.escaped_products)),
        ("escaped_changed", Json::size(c.escaped_changed)),
        ("escapes", sizes(c.escapes)),
        ("first_escapes", Json::Array(first_escapes.collect())),
        ("over_reach", Json::size(c.over_reach)),
        ("over_reach_products", Json::int(c.over_reach_products)),
        ("frontier_targets", Json::size(c.frontier_targets)),
        ("frontier_products", Json::int(c.frontier_products)),
        ("frontier_misses", Json::size(c.frontier_misses)),
        ("prefix_targets", Json::size(c.prefix_targets)),
        ("prefix_products", Json::int(c.prefix_products)),
    ])
}

/// The run's lines: one per abandoned batch, then the run's own.
fn run<const N: usize>(shape: &str, x: usize, workers: usize) -> Result<Vec<Json>, String> {
    let system = format!("bilinear-{shape}-s{SEED}@babybear");
    let spec = BilinearSpec {
        x_variables: x,
        equations: N,
        affine: true,
        support_per_mille: 1000,
        perturbation: 0,
        planted: true,
        seed: SEED,
    };
    let generators = bilinear::<N, BabyBear>(&spec).generators;
    promotion_reach::take();
    let (basis, stats) = f4_reported(&generators, ORDER, &options(workers));
    let counts = promotion_reach::take();
    let basis = basis.map_err(|error| format!("{system}: {error:?}"))?;
    let dispatch = stats
        .graded_route
        .as_ref()
        .ok_or_else(|| format!("{system}: no graded route"))?;
    if dispatch.route != SignatureRoute::Signature {
        return Err(format!(
            "{system}: the default route is {:?}",
            dispatch.route
        ));
    }
    let mut lines: Vec<Json> = counts.iter().map(|c| batch(&system, workers, c)).collect();
    lines.push(Json::object([
        ("record", Json::string("run")),
        ("system", Json::string(system)),
        ("workers_asked", Json::size(workers)),
        ("workers", Json::size(dispatch.workers)),
        ("cascade", Json::string(format!("{:?}", dispatch.cascade))),
        ("basis_elements", Json::size(basis.len())),
        ("batches_run", Json::size(stats.batches)),
        ("batches_abandoned", Json::size(counts.len())),
    ]));
    Ok(lines)
}

fn dispatch(shape: &str, workers: usize) -> Result<Vec<Json>, String> {
    match shape {
        "3x3" => run::<6>(shape, 3, workers),
        "4x4" => run::<8>(shape, 4, workers),
        "5x5" => run::<10>(shape, 5, workers),
        "6x6" => run::<12>(shape, 6, workers),
        "7x7" => run::<14>(shape, 7, workers),
        "4x12" => run::<16>(shape, 4, workers),
        _ => Err(format!("unknown shape {shape}")),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let workers = match args.get(1..3) {
        Some([flag, n]) if flag == "--workers" => n.parse().ok().filter(|&n| n > 0),
        None | Some([]) if args.len() == 1 => Some(8),
        _ => None,
    };
    let lines = match (args.first(), workers) {
        (Some(shape), Some(workers)) => dispatch(shape, workers),
        _ => Err("usage: signature_promotion_reach <KxL> [--workers 8]".to_string()),
    };
    match lines {
        Ok(lines) => {
            for line in lines {
                let text = line.to_json();
                println!("{}", text.lines().map(str::trim).collect::<String>());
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

    /// The only test that runs the engine, since the counts are process-wide. Bilinear 4x4 at two
    /// workers abandons batches, and every identity the note leans on holds on each.
    #[test]
    fn test_a_run_counts_its_abandoned_batches() {
        let lines = dispatch("4x4", 2).expect("the signature route");
        let lines: Vec<Json> = lines
            .iter()
            .map(|line| Json::parse(&line.to_json()).expect("a line parses"))
            .collect();
        let (run, batches) = lines.split_last().expect("the run's line");
        let int = |line: &Json, key: &str| line.get(key).and_then(Json::as_int).expect(key);
        assert_eq!(int(run, "batches_abandoned"), batches.len() as i128);
        assert!(!batches.is_empty(), "bilinear 4x4 abandons a batch");
        for b in batches {
            let batch = int(b, "batch");
            assert!(int(b, "promoted_elements") > 0, "batch {batch}");
            assert!(int(b, "depth") >= 1, "batch {batch}");
            assert_eq!(int(b, "replay_mismatches"), 0, "batch {batch}");
            assert_eq!(int(b, "changed_unreached"), 0, "batch {batch}");
            assert_eq!(int(b, "frontier_misses"), 0, "batch {batch}");
            let waves = b.get("waves").expect("waves").items();
            assert_eq!(waves.len() as i128, int(b, "depth"), "batch {batch}");
            let column = |k: usize| -> i128 {
                waves
                    .iter()
                    .map(|w| w.items()[k].as_int().expect("a count"))
                    .sum()
            };
            assert_eq!(column(0), int(b, "promoted"), "batch {batch}");
            assert_eq!(column(2), int(b, "reached_targets"), "batch {batch}");
            assert_eq!(column(3), int(b, "reached_products"), "batch {batch}");
            assert!(int(b, "changed_products") <= int(b, "reached_products"));
            assert!(int(b, "reached_products") <= int(b, "pass_products"));
            assert_eq!(
                int(b, "reached_targets") + int(b, "over_reach"),
                int(b, "foreseen_targets") + int(b, "escaped"),
                "batch {batch}"
            );
        }
    }
}
