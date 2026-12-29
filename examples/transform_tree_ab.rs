//! #606: what a `KnownOrder` transform buys the subproduct tree, measured before it is specialized.
//!
//! Three arms per size, in one binary, interleaved and checked equal before the clock starts:
//!
//! - `shipped` — `subproduct_interpolate_unstable`, the Karatsuba tree `lagrange_interpolate`
//!   dispatches to;
//! - `control` — the research `TransformTree` with a kernel whose threshold is `usize::MAX`, so
//!   every product and remainder takes the shipped Karatsuba / long-division / Newton route. It is
//!   the same tree code as the transform arm, so the transform arm's ratio is read against this
//!   and not against `shipped`, whose data layout differs;
//! - `t=<d>` — the same tree with every product of degree at least `d` through the transform,
//!   kernel construction (root sampling and every twiddle table) included in the timing.
//!
//! Then a stage breakdown — build, `M'` down the tree, combine — for `control` and the fastest
//! threshold, because a whole-route ratio does not say where the gain or loss sits.
//!
//! ```text
//! cargo run --release --example transform_tree_ab -- all
//! cargo run --release --example transform_tree_ab -- koalabear sizes=13123,16384 thresholds=256,1024
//! cargo run --release --example transform_tree_ab -- goldilocks mode=dispatch sizes=129,512,4096 rounds=5
//! ```
//!
//! `mode=dispatch` (#2595) times the routes the library dispatches to against the flat tree
//! forced, interpolation and evaluation, rather than the research arms against each other. Its
//! fields are `goldilocks`, `p64`, `koalabear`, and the wide tier's `bn254`, `bls12-381` and
//! `pallas` (#2598).

use std::time::{Duration, Instant};

use rand::{prelude::StdRng, SeedableRng};
use zeebra::{
    fields::{Bls12_381Fr, Bn254Fr, KoalaBear, PallasFr, PrimeFieldElement64},
    product_of_factors_unstable, subproduct_evaluate_unstable, subproduct_interpolate_unstable,
    transform_tree_interpolate_unstable, tree_evaluate_unstable, tree_interpolate_unstable,
    KnownOrder, Polynomial, TransformKernel, TransformTree, UnivariatePolynomial,
};

type Goldilocks = PrimeFieldElement64<18_446_744_069_414_584_321>;

/// `2^64 - 59`: the same 8-byte tier, with no transform root past order four.
type P64 = PrimeFieldElement64<18_446_744_073_709_551_557>;

fn points<F: KnownOrder>(n: usize, seed: u64) -> Vec<(F, F)> {
    let mut rng = StdRng::seed_from_u64(seed);
    let mut seen = std::collections::HashSet::new();
    let mut out = Vec::with_capacity(n);
    while out.len() < n {
        let x = F::random(&mut rng);
        if seen.insert(x) {
            out.push((x, F::random(&mut rng)));
        }
    }
    out
}

/// One whole interpolation through the research tree, kernel construction included.
fn research<F: KnownOrder>(
    sample: &[(F, F)],
    threshold: usize,
    rng: &mut StdRng,
) -> UnivariatePolynomial<F> {
    let kernel = TransformKernel::<F>::new(sample.len() + 1, threshold, rng)
        .expect("the field hosts the domain");
    transform_tree_interpolate_unstable(sample, &kernel)
}

/// `[kernel, build, M' down the tree, combine]` for one pass.
fn stages<F: KnownOrder>(sample: &[(F, F)], threshold: usize, rng: &mut StdRng) -> [Duration; 4] {
    let start = Instant::now();
    let kernel = TransformKernel::<F>::new(sample.len() + 1, threshold, rng).expect("domain");
    let setup = start.elapsed();
    let xs: Vec<F> = sample.iter().map(|(x, _)| *x).collect();
    let start = Instant::now();
    let tree = TransformTree::build(&xs, &kernel);
    let build = start.elapsed();
    let start = Instant::now();
    let mut denominators = std::hint::black_box(tree.derivative_values());
    let evaluate = start.elapsed();
    zeebra::fields::batch_invert(&mut denominators);
    let scaled: Vec<F> = sample
        .iter()
        .zip(&denominators)
        .map(|((_, y), d)| *y * *d)
        .collect();
    let start = Instant::now();
    std::hint::black_box(tree.combine(&scaled));
    let combine = start.elapsed();
    [setup, build, evaluate, combine]
}

/// `[build, M' down the tree, combine]` for the shipped tree, read off its public arms: the build
/// is `from_zeros`'s tree, `M'` down the tree is the evaluation arm less a build, and combine is a
/// whole interpolation less the evaluation arm (so it carries the batch inversion, which is small).
fn shipped_stages<F: KnownOrder>(sample: &[(F, F)]) -> [Duration; 3] {
    let xs: Vec<F> = sample.iter().map(|(x, _)| *x).collect();
    let start = Instant::now();
    let root = std::hint::black_box(product_of_factors_unstable(&xs));
    let build = start.elapsed();
    let derivative: Vec<F> = root
        .coefficients()
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, c)| F::new(i as u64) * *c)
        .collect();
    let derivative = UnivariatePolynomial::new(&derivative);
    let start = Instant::now();
    std::hint::black_box(subproduct_evaluate_unstable(&derivative, &xs));
    let evaluate = start.elapsed();
    let start = Instant::now();
    std::hint::black_box(subproduct_interpolate_unstable(sample));
    let whole = start.elapsed();
    [
        build,
        evaluate.saturating_sub(build),
        whole.saturating_sub(evaluate),
    ]
}

fn field<F: KnownOrder>(name: &str, sizes: &[usize], thresholds: &[usize], reps: usize) {
    println!("\n## {name} ({} B element)\n", std::mem::size_of::<F>());
    let mut rng = StdRng::seed_from_u64(0x606);
    let mut header = String::from("| n | shipped/s | control/s |");
    let mut rule = String::from("|---:|---:|---:|");
    for t in thresholds {
        header.push_str(&format!(" t={t}/s |"));
        rule.push_str("---:|");
    }
    header.push_str(" best t | control/best |");
    rule.push_str("---:|---:|");
    println!("{header}\n{rule}");

    let mut best_by_size = Vec::new();
    for &n in sizes {
        let sample = points::<F>(n, 0x606 ^ n as u64);
        let expected = subproduct_interpolate_unstable(&sample);
        assert_eq!(
            research(&sample, usize::MAX, &mut rng),
            expected,
            "control, n = {n}"
        );
        for &t in thresholds {
            assert_eq!(research(&sample, t, &mut rng), expected, "t = {t}, n = {n}");
        }

        // Arm 0 shipped, 1 control, 2.. thresholds; the order rotates each repetition so no arm
        // always runs first after the agreement check warmed the caches.
        let arms = 2 + thresholds.len();
        let mut best = vec![Duration::MAX; arms];
        for rep in 0..reps {
            for k in 0..arms {
                let arm = (k + rep) % arms;
                let start = Instant::now();
                match arm {
                    0 => drop(std::hint::black_box(subproduct_interpolate_unstable(
                        &sample,
                    ))),
                    1 => drop(std::hint::black_box(research(
                        &sample,
                        usize::MAX,
                        &mut rng,
                    ))),
                    _ => drop(std::hint::black_box(research(
                        &sample,
                        thresholds[arm - 2],
                        &mut rng,
                    ))),
                }
                best[arm] = best[arm].min(start.elapsed());
            }
        }
        let (fastest, fastest_time) = best[2..]
            .iter()
            .enumerate()
            .min_by_key(|(_, d)| **d)
            .map(|(i, d)| (thresholds[i], *d))
            .expect("at least one threshold");
        let mut row = format!(
            "| {n} | {:.7} | {:.7} |",
            best[0].as_secs_f64(),
            best[1].as_secs_f64()
        );
        for d in &best[2..] {
            row.push_str(&format!(" {:.7} |", d.as_secs_f64()));
        }
        row.push_str(&format!(
            " {fastest} | {:.3} |",
            best[1].as_secs_f64() / fastest_time.as_secs_f64()
        ));
        println!("{row}");
        best_by_size.push((n, sample, fastest));
    }

    println!(
        "\nstages, fastest of {reps} (kernel / build / M' down the tree / combine, seconds):\n"
    );
    println!("| n | arm | kernel | build | M' eval | combine |\n|---:|---|---:|---:|---:|---:|");
    for (n, sample, fastest) in &best_by_size {
        let mut best = [Duration::MAX; 3];
        for _ in 0..reps {
            for (b, s) in best.iter_mut().zip(shipped_stages(sample)) {
                *b = (*b).min(s);
            }
        }
        println!(
            "| {n} | shipped | - | {:.7} | {:.7} | {:.7} |",
            best[0].as_secs_f64(),
            best[1].as_secs_f64(),
            best[2].as_secs_f64()
        );
        for (label, t) in [
            ("control".to_string(), usize::MAX),
            (format!("t={fastest}"), *fastest),
        ] {
            let mut best = [Duration::MAX; 4];
            for _ in 0..reps {
                for (b, s) in best.iter_mut().zip(stages(sample, t, &mut rng)) {
                    *b = (*b).min(s);
                }
            }
            println!(
                "| {n} | {label} | {:.7} | {:.7} | {:.7} | {:.7} |",
                best[0].as_secs_f64(),
                best[1].as_secs_f64(),
                best[2].as_secs_f64(),
                best[3].as_secs_f64()
            );
        }
    }
}

/// Mean wall time of one `work()` over a sample of at least 200 µs, so that a call of a few
/// microseconds is not read off the timer's granularity (#2583).
fn per_call(mut work: impl FnMut()) -> Duration {
    let start = Instant::now();
    work();
    let once = start.elapsed();
    let calls = (200_000 / once.as_nanos().max(1)).clamp(1, 100_000) as u32;
    if calls == 1 {
        return once;
    }
    let start = Instant::now();
    for _ in 0..calls {
        work();
    }
    start.elapsed() / calls
}

fn median(mut values: Vec<f64>) -> f64 {
    values.sort_by(f64::total_cmp);
    values[values.len() / 2]
}

/// `dispatch`: the routes `lagrange_interpolate` and `multipoint_evaluate` take above their tree
/// crossovers (`tree_*_unstable`) against the flat Karatsuba tree forced (`subproduct_*_unstable`),
/// four arms interleaved in one process. Each round takes every arm's fastest of `reps` samples;
/// the table gives the median over `rounds`, and `flat/route` above 1 means the route is faster.
/// Where the route is the flat tree the ratio is a reading of the noise.
fn dispatch<F: KnownOrder>(name: &str, sizes: &[usize], reps: usize, rounds: usize) {
    println!("\n## {name}: dispatched route against the flat tree\n");
    println!("| n | flat interp/s | route interp/s | flat/route | flat eval/s | route eval/s | flat/route |");
    println!("|---:|---:|---:|---:|---:|---:|---:|");
    let mut rng = StdRng::seed_from_u64(0x2595);
    for &n in sizes {
        let sample = points::<F>(n, 0x2595 ^ n as u64);
        let xs: Vec<F> = sample.iter().map(|(x, _)| *x).collect();
        let f = UnivariatePolynomial::new(&(0..n).map(|_| F::random(&mut rng)).collect::<Vec<_>>());
        assert_eq!(
            tree_interpolate_unstable(&sample),
            subproduct_interpolate_unstable(&sample),
            "interpolation, n = {n}"
        );
        assert_eq!(
            tree_evaluate_unstable(&f, &xs),
            subproduct_evaluate_unstable(&f, &xs),
            "evaluation, n = {n}"
        );
        let mut per_round = vec![Vec::new(); 4];
        for round in 0..rounds {
            let mut best = [Duration::MAX; 4];
            for rep in 0..reps {
                for k in 0..4 {
                    let arm = (k + rep + round) % 4;
                    let time = match arm {
                        0 => per_call(|| {
                            drop(std::hint::black_box(subproduct_interpolate_unstable(
                                &sample,
                            )))
                        }),
                        1 => per_call(|| {
                            drop(std::hint::black_box(tree_interpolate_unstable(&sample)))
                        }),
                        2 => per_call(|| {
                            drop(std::hint::black_box(subproduct_evaluate_unstable(&f, &xs)))
                        }),
                        _ => {
                            per_call(|| drop(std::hint::black_box(tree_evaluate_unstable(&f, &xs))))
                        }
                    };
                    best[arm] = best[arm].min(time);
                }
            }
            for (column, b) in per_round.iter_mut().zip(best) {
                column.push(b.as_secs_f64());
            }
        }
        let [a, b, c, d]: [f64; 4] = std::array::from_fn(|i| median(per_round[i].clone()));
        println!(
            "| {n} | {a:.7} | {b:.7} | {:.3} | {c:.7} | {d:.7} | {:.3} |",
            a / b,
            c / d
        );
    }
}

fn parse_list(value: &str) -> Vec<usize> {
    value
        .split(',')
        .map(|s| s.parse().expect("a comma-separated list of integers"))
        .collect()
}

fn main() {
    let mut which = "all".to_string();
    let mut sizes = vec![4096, 8192, 13_123, 16_384];
    let mut thresholds = vec![64, 128, 256, 512, 1024, 2048, 4096];
    let mut reps = 5;
    let mut rounds = 5;
    let mut mode = "thresholds".to_string();
    for arg in std::env::args().skip(1) {
        if let Some(v) = arg.strip_prefix("sizes=") {
            sizes = parse_list(v);
        } else if let Some(v) = arg.strip_prefix("thresholds=") {
            thresholds = parse_list(v);
        } else if let Some(v) = arg.strip_prefix("reps=") {
            reps = v.parse().expect("reps=<integer>");
        } else if let Some(v) = arg.strip_prefix("rounds=") {
            rounds = v.parse().expect("rounds=<integer>");
        } else if let Some(v) = arg.strip_prefix("mode=") {
            mode = v.to_string();
        } else {
            which = arg;
        }
    }

    println!("# transform_tree_ab (#606)");
    println!("ISA: {}", zeebra::util::isa_floor());
    println!("sizes {sizes:?}, thresholds (transform at product degree >= t) {thresholds:?}, fastest of {reps}");

    let all = which == "all";
    if mode == "dispatch" {
        println!("dispatch mode, fastest of {reps} per round, median of {rounds} rounds");
        if all || which == "goldilocks" {
            dispatch::<Goldilocks>("Goldilocks", &sizes, reps, rounds);
        }
        if all || which == "p64" {
            dispatch::<P64>("2^64 - 59", &sizes, reps, rounds);
        }
        if all || which == "koalabear" {
            dispatch::<KoalaBear>("KoalaBear", &sizes, reps, rounds);
        }
        // The wide tier (#2598): every 32-byte field with a deep two-adic subgroup dispatches.
        if all || which == "bn254" {
            dispatch::<Bn254Fr>("BN254 Fr", &sizes, reps, rounds);
        }
        if all || which == "bls12-381" {
            dispatch::<Bls12_381Fr>("BLS12-381 Fr", &sizes, reps, rounds);
        }
        if all || which == "pallas" {
            dispatch::<PallasFr>("Pallas Fr", &sizes, reps, rounds);
        }
        return;
    }
    if all || which == "koalabear" {
        field::<KoalaBear>("KoalaBear", &sizes, &thresholds, reps);
    }
    if all || which == "goldilocks" {
        field::<Goldilocks>("Goldilocks", &sizes, &thresholds, reps);
    }
    if all || which == "bn254" {
        field::<Bn254Fr>("BN254 Fr", &sizes, &thresholds, reps);
    }
}
