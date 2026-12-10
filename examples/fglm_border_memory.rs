//! What operator construction holds against what it returns, by border-worker count (#1778).
//!
//! One grevlex basis of Katsura-`n` over 2^64 - 353, then one `QuotientAlgebra` per worker count,
//! each in its own heap-peak window: the construction's peak heap above the basis, the operators'
//! bytes, the border batches' closure figures, the wall clock, and a digest of the operators,
//! which must not move with the worker count.
//!
//! ```text
//! cargo run --release --example fglm_border_memory -- 12 1 4 8 [--ceiling 32G] [--lift]
//! ```
//!
//! `--ceiling SIZE` derives the conversion's limits from a memory ceiling
//! (`FglmOptions::with_memory_ceiling`); without it the operator and span budgets are lifted to
//! the whole machine's worth. `--bounded` derives the border batch's from it too
//! (`FglmOptions::with_border_ceiling`), and `--compact` builds closures as
//! `ClosureRows::Multipliers`, which `--bounded` implies; neither is the library default. `--lift` replaces the border batch's per-closure counts with
//! `m34_matrix --conversion-mb`'s, an eighth of the ceiling at 16 bytes an entry, which is what
//! the #1452 ladder ran under.

#[path = "support/tracking_allocator.rs"]
mod tracking_allocator;

use std::{
    hash::{DefaultHasher, Hash, Hasher},
    time::Instant,
};

use zeebra::{
    fields::Zp18446744073709551263,
    grobner::{
        benchmark_systems::katsura,
        f4_with_options,
        fglm::{ClosureRows, FglmOptions, QuotientAlgebra},
        parse_memory_size, F4Options,
    },
    FiniteField, MonomialOrder, MultivariatePolynomial,
};

#[global_allocator]
static ALLOCATOR: tracking_allocator::TrackingAllocator =
    tracking_allocator::TrackingAllocator::heap();

type F = Zp18446744073709551263;
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const GIB: f64 = (1u64 << 30) as f64;

struct Args {
    workers: Vec<usize>,
    ceiling: Option<usize>,
    lift: bool,
    bounded: bool,
    compact: bool,
}

fn run<const N: usize>(args: &Args) {
    let clock = Instant::now();
    let system: Vec<MultivariatePolynomial<N, F>> = katsura::<N, F>();
    let (basis, _) = f4_with_options(&system, ORDER, &F4Options::default()).expect("basis");
    println!(
        "katsura-{N}: basis of {} elements in {:.1} s",
        basis.len(),
        clock.elapsed().as_secs_f64()
    );
    println!(
        "{:>3} {:>7} {:>9} {:>9} {:>8} {:>10} {:>10} {:>10} {:>11} {:>4} {:>8} {:>18}",
        "w",
        "D",
        "ops GiB",
        "peak GiB",
        "batches",
        "rows",
        "entries",
        "peak ent.",
        "closure GiB",
        "live",
        "time s",
        "digest"
    );
    for &workers in &args.workers {
        let mut options = match args.ceiling {
            Some(bytes) if args.bounded => FglmOptions::recommended().with_border_ceiling(bytes),
            Some(bytes) => FglmOptions::recommended().with_memory_ceiling(bytes),
            None => FglmOptions {
                max_quotient_dimension: usize::MAX,
                max_operator_entries: usize::MAX,
                max_operator_bytes: usize::MAX,
                max_span_entries: usize::MAX,
                max_span_bytes: usize::MAX,
                ..FglmOptions::recommended()
            },
        };
        if args.lift {
            let bytes = args.ceiling.unwrap_or(usize::MAX / 2) / 8;
            options.border_batch.max_nonzeros = bytes / 16;
            options.border_batch.max_reducer_rows = usize::MAX;
            options.border_batch.max_columns = usize::MAX;
        }
        options.border_batch.workers = workers;
        if args.compact {
            options.border_batch.closure = ClosureRows::Multipliers;
        }
        let baseline = ALLOCATOR.reset_peak();
        let clock = Instant::now();
        let built = QuotientAlgebra::new_with_statistics(&basis, ORDER, &options);
        let seconds = clock.elapsed().as_secs_f64();
        let peak = ALLOCATOR.peak_since(baseline) as f64 / GIB;
        match built {
            Ok((algebra, statistics)) => {
                // The operators' action on one fixed vector: equal operators give equal digests, and
                // no copy of the operators is made to compute it.
                let probe: Vec<F> = (0..algebra.dimension() as u64)
                    .map(|i| F::new(i * i + 7))
                    .collect();
                let mut hasher = DefaultHasher::new();
                for variable in 0..N {
                    for value in algebra.multiply_by_variable(variable, &probe) {
                        value.to_string().hash(&mut hasher);
                    }
                }
                let b = statistics.batches;
                println!(
                    "{workers:>3} {:>7} {:>9.3} {:>9.3} {:>8} {:>10} {:>10} {:>10} {:>11.3} {:>4} {:>8.1} {:>18x}",
                    algebra.dimension(),
                    algebra.operator_bytes() as f64 / GIB,
                    peak,
                    b.batches,
                    b.reducer_rows,
                    b.reducer_entries,
                    b.peak_reducer_entries,
                    b.peak_closure_bytes as f64 / GIB,
                    b.peak_live_closures,
                    seconds,
                    hasher.finish()
                );
            }
            Err(e) => {
                println!("{workers:>3} stopped after {seconds:.1} s, peak {peak:.3} GiB: {e:?}")
            }
        }
    }
}

fn main() {
    let mut args = Args {
        workers: Vec::new(),
        ceiling: None,
        lift: false,
        bounded: false,
        compact: false,
    };
    let mut raw = std::env::args().skip(1);
    let n: usize = raw
        .next()
        .expect("katsura size")
        .parse()
        .expect("katsura size");
    while let Some(arg) = raw.next() {
        match arg.as_str() {
            "--ceiling" => {
                args.ceiling = Some(parse_memory_size(&raw.next().expect("SIZE")).expect("SIZE"))
            }
            "--lift" => args.lift = true,
            "--bounded" => args.bounded = true,
            "--compact" => args.compact = true,
            w => args.workers.push(w.parse().expect("worker count")),
        }
    }
    if args.workers.is_empty() {
        args.workers = vec![1, 4];
    }
    match n {
        9 => run::<9>(&args),
        10 => run::<10>(&args),
        11 => run::<11>(&args),
        12 => run::<12>(&args),
        13 => run::<13>(&args),
        14 => run::<14>(&args),
        _ => panic!("katsura size 9 to 14"),
    }
}
