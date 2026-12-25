//! #2280: replays a band trace a `research-band-trace` run saved, the shipped sweep beside the
//! blocked one and the accumulator controls, on one set of threads in one process.
//!
//! ```text
//! band_replay census  FILE [SWEEPS]
//! band_replay run     FILE THREADS ROUNDS PASSES BLOCK[,BLOCK...] [SWEEPS]
//! band_replay control FILE THREADS ROUNDS PASSES WINDOW [SWEEPS]
//! ```
//!
//! `BLOCK` is the blocked sweep's columns to a block, 0 for the shipped sweep, and `dN`
//! defers only dense pivots. Arms rotate one place a pass, and every arm must return the rows the first did.

use std::path::Path;
use zeebra::{
    fields::BabyBear,
    linalg::lane::band_trace::{Control, Pass, Trace, DENSE_ONLY},
};

fn show(arm: &str, pass: usize, threads: usize, p: &Pass) {
    let per = |n: u64| {
        if n == 0 {
            0.0
        } else {
            p.thread_ns as f64 / n as f64
        }
    };
    println!(
        "arm={arm} pass={pass} threads={threads} wall_ns={} thread_ns={} products={} steps={} \
         ns_per_product={:.4} ns_per_step={:.4} digest={:016x}",
        p.wall_ns,
        p.thread_ns,
        p.products,
        p.steps,
        per(p.products),
        per(p.steps),
        p.digest
    );
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let number = |i: usize| -> usize { args[i].parse().expect("a number") };
    let limit = |i: usize| {
        args.get(i)
            .map_or(usize::MAX, |v| v.parse().expect("a sweep count"))
    };
    let path = Path::new(&args[1]);
    match args[0].as_str() {
        "census" => {
            let trace = Trace::load(path, limit(2)).expect("a readable trace");
            print!("modulus={}\n{}", trace.modulus(), trace.census());
        }
        "run" => {
            let (threads, rounds, passes) = (number(2), number(3), number(4));
            let blocks: Vec<usize> = args[5]
                .split(',')
                .map(|b| match b.strip_prefix('d') {
                    Some(columns) => columns.parse::<usize>().expect("a block") | DENSE_ONLY,
                    None => b.parse().expect("a block"),
                })
                .collect();
            let ready = Trace::load(path, limit(6))
                .expect("a readable trace")
                .prepare::<BabyBear>();
            let (live_ns, live_products) = ready.live();
            println!(
                "sweeps={} live_ns={live_ns} live_products={live_products} live_ns_per_product={:.4}",
                ready.sweeps(),
                live_ns as f64 / live_products.max(1) as f64
            );
            let warm = ready.replay(threads, 1, 1, 0).remove(0);
            show("warm", 0, threads, &warm);
            for pass in 0..passes {
                for i in 0..blocks.len() {
                    let block = blocks[(i + pass) % blocks.len()];
                    let p = ready.replay(threads, rounds, 1, block).remove(0);
                    assert_eq!(p.digest, warm.digest, "block {block} returned other rows");
                    assert_eq!(
                        p.products,
                        warm.products * rounds as u64,
                        "block {block} counted other products"
                    );
                    let name = if block & DENSE_ONLY != 0 {
                        format!("dense{}", block & !DENSE_ONLY)
                    } else {
                        format!("block{block}")
                    };
                    show(&name, pass, threads, &p);
                }
            }
        }
        "control" => {
            let (threads, rounds, passes, window) = (number(2), number(3), number(4), number(5));
            let ready = Trace::load(path, limit(6))
                .expect("a readable trace")
                .prepare::<BabyBear>();
            let arms = [
                ("scatter", Control::Scatter),
                ("folded", Control::Folded(window)),
                ("resident", Control::Resident(window)),
            ];
            for pass in 0..=passes {
                for i in 0..arms.len() {
                    let (name, control) = arms[(i + pass) % arms.len()];
                    let p = ready.control(threads, rounds, 1, control).remove(0);
                    if pass > 0 {
                        show(name, pass - 1, threads, &p);
                    }
                }
            }
        }
        other => panic!("unknown command {other}"),
    }
}
