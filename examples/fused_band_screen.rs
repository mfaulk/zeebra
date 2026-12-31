//! #2724: nanoseconds a product of the fused band step against the shipped one, on dense spans.
//!
//! ```text
//! cargo run --release --features research-fused-band --example fused_band_screen -- [--span N]
//!     [--rounds R]
//! ```
//!
//! Each arm applies four dense pivots of `--span` columns (default 4096) to an eight-row band:
//! the shipped step one pivot at a time on `u64` cells (the kernel the CPU selects), and the fused
//! step on `u32` cells with four pivots a column, or two pivots twice. Every arm makes the same
//! `4 * 8 * span` products and leaves the same residues, which the screen checks. A round times
//! each arm once over at least 50 ms, in an order rotated a place per round; the figure is the
//! median over rounds. It is a development figure: the pinned read belongs to the bench host.
//!
//! The last stdout line is one JSON object (`fused-band-screen-v1`); the table goes to stderr.
use std::{hint::black_box, time::Instant};

use zeebra::linalg::lane::fused::{apply_fused, FusedPrime, ShippedBand, FUSED_ROWS};

const PRIMES: [(&str, u32); 3] = [
    ("m31", (1 << 31) - 1),
    ("babybear", 2_013_265_921),
    ("koalabear", 2_130_706_433),
];

fn residues(p: u32, seed: u64, n: usize) -> Vec<u32> {
    let mut state = seed;
    (0..n)
        .map(|_| {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (state >> 33) as u32 % p
        })
        .collect()
}

fn arg(name: &str, default: usize) -> usize {
    let args: Vec<String> = std::env::args().collect();
    (args.iter().position(|a| a == name))
        .and_then(|i| args.get(i + 1))
        .map_or(default, |v| v.parse().expect("a number"))
}

/// Nanoseconds per call of `f`, over at least 50 ms.
fn time(mut f: impl FnMut()) -> f64 {
    let (mut calls, started) = (0u64, Instant::now());
    while started.elapsed().as_millis() < 50 {
        f();
        calls += 1;
    }
    started.elapsed().as_nanos() as f64 / calls as f64
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

fn main() {
    let (span, rounds) = (arg("--span", 4096), arg("--rounds", 15));
    let products = (4 * FUSED_ROWS * span) as f64;
    let mut json = Vec::new();
    eprintln!("prime      reduction   shipped  fused-4  fused-2x2  (ns/product, span {span})");
    for (name, p) in PRIMES {
        let prime = FusedPrime::new(p).expect("a 31-bit prime");
        let start = residues(p, 1, span * FUSED_ROWS);
        let pivots: Vec<Vec<u32>> = (0..4).map(|i| residues(p, 10 + i, span)).collect();
        let multipliers: [[u32; FUSED_ROWS]; 4] = std::array::from_fn(|i| {
            residues(p, 20 + i as u64, FUSED_ROWS)
                .try_into()
                .expect("eight")
        });

        let mut shipped = ShippedBand::new(p, FUSED_ROWS, span).expect("a band");
        let mut run_shipped = |shipped: &mut ShippedBand| {
            for (x, &s) in shipped.cells().iter_mut().zip(&start) {
                *x = u64::from(s);
            }
            for (pivot, &negated) in pivots.iter().zip(&multipliers) {
                shipped.apply_dense(0, black_box(pivot), negated);
            }
        };
        let mut cells = start.clone();
        let mut run_fused4 = |cells: &mut Vec<u32>| {
            cells.copy_from_slice(&start);
            apply_fused::<FUSED_ROWS, 4>(
                &prime,
                black_box(cells),
                [&pivots[0], &pivots[1], &pivots[2], &pivots[3]],
                &multipliers,
            );
        };
        let pairs: [[[u32; FUSED_ROWS]; 2]; 2] = [
            [multipliers[0], multipliers[1]],
            [multipliers[2], multipliers[3]],
        ];
        let mut run_fused2 = |cells: &mut Vec<u32>| {
            cells.copy_from_slice(&start);
            apply_fused::<FUSED_ROWS, 2>(
                &prime,
                black_box(cells),
                [&pivots[0], &pivots[1]],
                &pairs[0],
            );
            apply_fused::<FUSED_ROWS, 2>(
                &prime,
                black_box(cells),
                [&pivots[2], &pivots[3]],
                &pairs[1],
            );
        };

        // The arms agree before any is timed.
        run_shipped(&mut shipped);
        let want: Vec<u32> = (shipped.cells().iter())
            .map(|&x| (x % u64::from(p)) as u32)
            .collect();
        run_fused4(&mut cells);
        assert_eq!(cells, want, "{name}: fused 4");
        run_fused2(&mut cells);
        assert_eq!(cells, want, "{name}: fused 2x2");

        let mut figures = [Vec::new(), Vec::new(), Vec::new()];
        for round in 0..rounds {
            for k in 0..3 {
                let arm = (k + round) % 3;
                let ns = match arm {
                    0 => time(|| run_shipped(&mut shipped)),
                    1 => time(|| run_fused4(&mut cells)),
                    _ => time(|| run_fused2(&mut cells)),
                };
                figures[arm].push(ns / products);
            }
        }
        let [a, b, c] = figures.map(median);
        eprintln!(
            "{name:<10} {:<11} {a:>7.3}  {b:>7.3}  {c:>9.3}",
            format!("{:?}", prime.reduction())
        );
        json.push(format!(
            r#"{{"prime":"{name}","reduction":"{:?}","shipped_ns":{a:.4},"fused4_ns":{b:.4},"fused2x2_ns":{c:.4}}}"#,
            prime.reduction()
        ));
    }
    println!(
        r#"{{"schema":"fused-band-screen-v1","span":{span},"rounds":{rounds},"rows":{FUSED_ROWS},"arms":[{}]}}"#,
        json.join(",")
    );
}
