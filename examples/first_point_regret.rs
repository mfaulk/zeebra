//! The first-point orchestrator against its own complete route alone, and how far a stop overruns
//! the wall it was given (#1981).
//!
//! cargo run --release --features external-runners --example first_point_regret -- \
//!     regret AIR_DIRECTORY CATALOG REPS
//! cargo run --release --features external-runners --example first_point_regret -- \
//!     slack AIR_DIRECTORY CATALOG REPS
//!
//! `regret` runs `complete` (`probe_limit` zero) and `orchestrated` (`Options::new`) in rotating
//! order on each fixture and prints `row | arm | min ms | median ms | outcome | attempts`, then
//! `row | ratio | min | median`. `slack` gives the orchestrator a wall of 1, 4 and 16 ms and of
//! 10%, 50% and 90% of the row's complete median, and prints `row | wall ms | elapsed ms | overrun
//! ms | outcome | attempts` for the worst of REPS runs. `once` runs it once with a wall of REPS ms.
//! `ROWS=a,b` keeps rows whose label contains `a` or `b`. Strategy: grevlex F4 then FGLM.
//! Every point is checked against the original generators.

use rand::{rngs::StdRng, SeedableRng};
use std::{env, fs, path::Path, time::Duration, time::Instant};
use zeebra::{
    air::{Air, ConstantForm, TraceShape},
    fields::{BabyBear, KoalaBear, Zp18446744069414584321 as Goldilocks, Zp31},
    grobner::{
        external::corpus::dense_mq_instance,
        first_point::{solve, Complete, Options, Report},
        transform::satisfies,
        SolveStrategy,
    },
    r1cs::ImportLimits,
    util::Json,
    FiniteField, KnownOrder, Monomial, MonomialOrder, MultivariatePolynomial, One,
};

const WALL: Duration = Duration::from_secs(600);

fn options(complete_only: bool, wall: Duration) -> Options {
    let mut options = Options::new(wall);
    options.solve.strategy = SolveStrategy::GrevlexF4ThenFglm;
    if complete_only {
        options.probe_limit = Duration::ZERO;
    }
    options
}

fn ms(d: Duration) -> f64 {
    d.as_secs_f64() * 1e3
}

fn describe<const N: usize, F: KnownOrder>(
    system: &[MultivariatePolynomial<N, F>],
    report: &Report<N, F>,
) -> (String, String) {
    let outcome = match &report.outcome {
        Complete::Found(p) => {
            assert!(satisfies(system, p.point()));
            "point".to_string()
        }
        other => format!("{other:?}"),
    };
    let attempts = report
        .attempts
        .iter()
        .map(|a| {
            let outcome = match a.outcome {
                Complete::Found(_) => "Found".to_string(),
                other => format!("{other:?}"),
            };
            format!("{}={:.2}:{outcome}", a.route, ms(a.wall))
        })
        .collect::<Vec<_>>()
        .join(" ");
    (outcome, attempts)
}

fn timed<const N: usize, F: KnownOrder>(
    system: &[MultivariatePolynomial<N, F>],
    options: &Options,
    seed: u64,
) -> (f64, String, String) {
    let mut rng = StdRng::seed_from_u64(seed);
    let start = Instant::now();
    let report = solve(system, options, &mut rng);
    let wall = ms(start.elapsed());
    let (outcome, attempts) = describe(system, &report);
    (wall, outcome, attempts)
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

/// Rotating arm order; returns the complete arm's median for `slack`.
fn regret<const N: usize, F: KnownOrder>(
    row: &str,
    system: &[MultivariatePolynomial<N, F>],
    reps: usize,
) -> f64 {
    let arms = [
        ("complete", options(true, WALL)),
        ("orchestrated", options(false, WALL)),
    ];
    let mut walls = [Vec::new(), Vec::new()];
    let mut notes = [
        (String::new(), String::new()),
        (String::new(), String::new()),
    ];
    for rep in 0..reps {
        for k in 0..arms.len() {
            let i = (k + rep) % arms.len();
            let (wall, outcome, attempts) = timed(system, &arms[i].1, rep as u64);
            walls[i].push(wall);
            notes[i] = (outcome, attempts);
        }
    }
    let mins: Vec<f64> = walls
        .iter()
        .map(|w| w.iter().copied().fold(f64::INFINITY, f64::min))
        .collect();
    let medians: Vec<f64> = walls.iter().map(|w| median(w.clone())).collect();
    for i in 0..arms.len() {
        println!(
            "{row} | {} | {:.2} | {:.2} | {} | {}",
            arms[i].0, mins[i], medians[i], notes[i].0, notes[i].1
        );
    }
    println!(
        "{row} | ratio | {:.3} | {:.3}",
        mins[1] / mins[0],
        medians[1] / medians[0]
    );
    medians[0]
}

fn slack<const N: usize, F: KnownOrder>(
    row: &str,
    system: &[MultivariatePolynomial<N, F>],
    reps: usize,
) {
    let complete = regret(row, system, 3);
    let mut walls: Vec<f64> = vec![1.0, 4.0, 16.0];
    walls.extend([0.1, 0.5, 0.9].map(|f| f * complete));
    for wall in walls {
        let budget = Duration::from_secs_f64(wall / 1e3);
        let mut worst = (f64::NEG_INFINITY, String::new(), String::new());
        for rep in 0..reps {
            let (elapsed, outcome, attempts) = timed(system, &options(false, budget), rep as u64);
            if elapsed - wall > worst.0 {
                worst = (elapsed - wall, outcome, attempts);
            }
        }
        println!(
            "{row} | {wall:.2} | {:.2} | {:.3} | {} | {}",
            wall + worst.0,
            worst.0,
            worst.1,
            worst.2
        );
    }
}

const WIDTH: usize = 298;
const PUBLIC: usize = 16;

fn air<const N: usize>(
    directory: &Path,
    height: usize,
) -> Vec<MultivariatePolynomial<N, BabyBear>> {
    let limits = ImportLimits {
        max_wires: N + 1,
        max_constraints: 1_300,
        max_products: 4_000_000,
        max_expanded_terms: 4_000_000,
        timeout: Duration::from_secs(300),
        ..ImportLimits::default()
    };
    let air = Air::<BabyBear>::parse(
        &fs::read_to_string(directory.join("poseidon2_chain.json")).expect("read the AIR export"),
        ConstantForm::Montgomery32,
        &limits,
    )
    .expect("parse the AIR export");
    let lowered = air
        .lower(
            &TraceShape {
                height,
                width: WIDTH,
                public_values: PUBLIC,
                preprocessed: vec![],
                periodic: vec![],
            },
            &limits,
        )
        .expect("lower the AIR");
    let mut system = lowered
        .ccs()
        .expand_within::<N>(&limits)
        .expect("expand the AIR")
        .polynomials;
    for i in 0..PUBLIC {
        system.push(MultivariatePolynomial::new(&[
            (Monomial::univariate(i, 1), BabyBear::one()),
            (Monomial::one(), -BabyBear::new(i as u64)),
        ]));
    }
    system
}

fn mq<const N: usize>(seed: u64, planted: bool) -> Vec<MultivariatePolynomial<N, Zp31>> {
    let mq = dense_mq_instance(
        N,
        seed,
        31,
        MonomialOrder::GradedReverseLexicographic,
        planted,
    );
    let vars = std::array::from_fn(|i| mq.variables[i].as_str());
    mq.system
        .iter()
        .map(|p| MultivariatePolynomial::<N, Zp31>::parse(p, vars).unwrap())
        .collect()
}

fn row_equations<const N: usize, F: FiniteField>(row: &Json) -> Vec<MultivariatePolynomial<N, F>> {
    row.get("equations")
        .unwrap()
        .items()
        .iter()
        .map(|p| {
            let terms: Vec<_> = p
                .items()
                .iter()
                .map(|t| {
                    let exponents = t.get("exponents").unwrap().items();
                    assert_eq!(exponents.len(), N);
                    let powers: [u32; N] = std::array::from_fn(|i| {
                        u32::try_from(exponents[i].as_int().unwrap()).unwrap()
                    });
                    let c: u64 = t.get("coefficient").unwrap().items()[0]
                        .as_str()
                        .unwrap()
                        .parse()
                        .unwrap();
                    (Monomial::<N>::new(&powers), F::new(c))
                })
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let usage = "usage: first_point_regret regret|slack AIR_DIRECTORY CATALOG REPS";
    let [mode, directory, catalog, reps] = args.as_slice() else {
        panic!("{usage}")
    };
    let (directory, reps): (&Path, usize) = (Path::new(directory), reps.parse().expect(usage));
    let only = env::var("ROWS").ok();
    let wanted = |row: &str| {
        only.as_deref()
            .is_none_or(|o| o.split(',').any(|w| row.contains(w)))
    };
    let run = |row: &str, f: &dyn Fn(&str)| {
        if wanted(row) {
            f(row)
        }
    };
    macro_rules! go {
        ($row:expr, $system:expr) => {
            run($row, &|row| {
                let system = $system;
                if mode == "slack" {
                    slack(row, &system, reps)
                } else if mode == "once" {
                    // `reps` is the wall in milliseconds.
                    let wall = Duration::from_millis(reps as u64);
                    let (elapsed, outcome, attempts) = timed(&system, &options(false, wall), 0);
                    println!(
                        "{row} | {} | {elapsed:.2} | {outcome} | {attempts}",
                        ms(wall)
                    );
                } else {
                    regret(row, &system, reps);
                }
            })
        };
    }
    go!("air chain 1", air::<{ PUBLIC + WIDTH }>(directory, 1));
    go!("air chain 2", air::<{ PUBLIC + 2 * WIDTH }>(directory, 2));
    go!("mq gf31 n8 planted", mq::<8>(0, true));
    go!("mq gf31 n10 planted", mq::<10>(0, true));
    go!("mq gf31 n10 unplanted", mq::<10>(0, false));
    go!("mq gf31 n14 planted", mq::<14>(0, true));
    let catalog = Json::parse(&fs::read_to_string(catalog).expect("catalog")).unwrap();
    for row in catalog.items() {
        let id = row.get("id").unwrap().as_str().unwrap().to_string();
        if id.ends_with("@koalabear") {
            go!(&id, row_equations::<20, KoalaBear>(row));
        } else if id.ends_with("@goldilocks") {
            go!(&id, row_equations::<11, Goldilocks>(row));
        }
    }
}
