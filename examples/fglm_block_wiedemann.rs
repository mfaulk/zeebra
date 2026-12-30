// Research instrument for #1964, step 3: the block Wiedemann route against the scalar route on a
// synthetic dense system, stage by stage. `dense_random::<4, Goldilocks>(degree, seed)` is put in
// grevlex by F4 once, then converted to lex by each arm at each worker count, with the
// conversion's default control (parked products, the moment certificate), or with the forward
// certificate on both routes under `--forward-certificate 1`. Every arm's lex basis is asserted
// equal to the first. One JSON line per run on stdout.
//
//   fglm_block_wiedemann [--degree 7] [--seed 1964] [--workers 1,4,8] [--widths 0,4]
//                        [--repeats 3] [--forward-certificate 0|1]
//
// Width 0 is the scalar route. `docs/research/1964-block-wiedemann.md` §10 holds the read.
use std::{env, time::Instant};

use zeebra::{
    fields::Zp18446744069414584321 as Goldilocks,
    grobner::{
        benchmark_systems::dense_random,
        f4,
        fglm::{fglm_to_lex_with_control, ConversionStrategy, FglmControl, FglmOptions},
    },
    MonomialOrder,
};

fn list(value: &str) -> Vec<usize> {
    value
        .split(',')
        .map(|v| v.parse().expect("a comma-separated list of integers"))
        .collect()
}

fn main() {
    let (mut degree, mut seed, mut workers, mut widths, mut repeats) =
        (7u32, 1964u64, vec![1, 4, 8], vec![0, 4], 3usize);
    let mut forward = false;
    let mut args = env::args().skip(1);
    while let Some(flag) = args.next() {
        let value = args.next().expect("every flag takes a value");
        match flag.as_str() {
            "--degree" => degree = value.parse().expect("degree"),
            "--seed" => seed = value.parse().expect("seed"),
            "--workers" => workers = list(&value),
            "--widths" => widths = list(&value),
            "--repeats" => repeats = value.parse().expect("repeats"),
            "--forward-certificate" => forward = value == "1",
            other => panic!("unknown flag {other}"),
        }
    }
    let order = MonomialOrder::GradedReverseLexicographic;
    let start = Instant::now();
    let source = f4(&dense_random::<4, Goldilocks>(degree, seed), order).expect("grevlex basis");
    eprintln!("grevlex basis in {:.3} s", start.elapsed().as_secs_f64());
    let mut reference = None;
    for repeat in 0..repeats {
        for &width in &widths {
            for &k in &workers {
                let options = FglmOptions {
                    conversion_strategy: ConversionStrategy::Wiedemann,
                    measure_stages: true,
                    ..FglmOptions::recommended()
                }
                .with_wiedemann_workers(k)
                .with_wiedemann_block_width(width);
                let start = Instant::now();
                let control = if forward {
                    FglmControl::default().without_moment_certificate()
                } else {
                    FglmControl::default()
                };
                let (lex, stats) = fglm_to_lex_with_control(&source, order, &options, &control);
                let lex = lex.expect("conversion");
                let seconds = start.elapsed().as_secs_f64();
                match &reference {
                    None => reference = Some(lex),
                    Some(expected) => assert_eq!(&lex, expected, "w = {width}, {k} workers"),
                }
                let t = stats.timings;
                let s = |d: std::time::Duration| d.as_secs_f64();
                println!(
                    "{{\"degree\":{degree},\"seed\":{seed},\"D\":{},\"width\":{width},\"workers\":{k},\"repeat\":{repeat},\"forward\":{forward},\"route\":\"{:?}\",\"block_fallback\":\"{:?}\",\"seconds\":{seconds:.4},\"operator\":{:.4},\"dependence\":{:.4},\"scalar_sequence\":{:.4},\"scalar_reconstruction\":{:.4},\"scalar_certificate\":{:.4},\"block_sequence\":{:.4},\"block_generator\":{:.4},\"block_recovery\":{:.4},\"block_certificate\":{:.4},\"operator_cells\":{},\"scalar_products\":{},\"block_products\":{}}}",
                    stats.quotient_dimension,
                    stats.conversion_route,
                    stats.block_wiedemann_fallback,
                    s(t.quotient_basis + t.operator_construction()),
                    s(t.dependence),
                    s(t.scalar_sequence),
                    s(t.scalar_reconstruction),
                    s(t.scalar_certificate),
                    s(t.block_sequence),
                    s(t.block_generator),
                    s(t.block_recovery),
                    s(t.block_certificate),
                    stats.memory.operator_cells,
                    stats.wiedemann_products,
                    stats.block_wiedemann_products,
                );
            }
        }
    }
}
