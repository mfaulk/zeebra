//! Checkpoint size and cost at quarter points of a conventional F4 run (#1228).
//!
//! ```text
//! cargo run --release --example f4_checkpoint_sizes -- katsura 10
//! cargo run --release --example f4_checkpoint_sizes -- eco 11
//! cargo run --release --example f4_checkpoint_sizes -- cyclic 7
//! ```
//!
//! Prints one TSV row per stop: the batch it stopped at, basis elements and terms, pending and
//! handled pairs, checkpoint bytes, serialize / parse / atomic-write times, and whether the resumed
//! run returned the uninterrupted basis. Peak RSS is measured outside, with `/usr/bin/time`, on the
//! `full` mode: `... -- katsura 10 full`.

use std::time::Instant;

use zeebra::{
    fields::Zp2147483647,
    grobner::{
        benchmark_systems::{cyclic, eco, katsura},
        f4_resumable, F4Checkpoint, F4Limits, F4Options, ResumableError,
    },
    MonomialOrder, MultivariatePolynomial,
};

type F = Zp2147483647;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let family = args.first().map(String::as_str).unwrap_or("katsura");
    let size: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(8);
    let full_only = args.get(2).is_some_and(|s| s == "full");
    macro_rules! run {
        ($($n:literal)*) => {
            match (family, size) {
                $(("katsura", $n) => measure(&katsura::<$n, F>(), family, size, full_only),)*
                $(("eco", $n) => measure(&eco::<$n, F>(), family, size, full_only),)*
                $(("cyclic", $n) => measure(&cyclic::<$n, F>(), family, size, full_only),)*
                _ => panic!("unsupported system {family}-{size}"),
            }
        };
    }
    run!(4 5 6 7 8 9 10 11 12 13);
}

fn measure<const N: usize>(
    system: &[MultivariatePolynomial<N, F>],
    family: &str,
    size: usize,
    full_only: bool,
) {
    let order = MonomialOrder::GradedReverseLexicographic;
    let options = F4Options::conventional();
    let started = Instant::now();
    let (result, full) = f4_resumable(system, order, &options, None);
    let wall = started.elapsed();
    let expected = result.expect("the uninterrupted run finishes");
    let terms: usize = expected.iter().map(|p| p.terms().len()).sum();
    println!("# build: {}", zeebra::util::build_profile());
    println!(
        "# {family}-{size}: {} batches, {} reduced elements ({terms} terms), {:.3} s, peak basis {} elements / {} terms",
        full.batches,
        expected.len(),
        wall.as_secs_f64(),
        full.peak_basis_elements,
        full.peak_basis_terms,
    );
    if full_only {
        return;
    }
    println!(
        "system\tstop_batch\tbasis_elements\tbasis_terms\tpending\thandled\tbytes\tbytes_per_term\tserialize_ms\tparse_ms\twrite_ms\tresume_s\texact"
    );
    let directory =
        std::env::temp_dir().join(format!("zb-checkpoint-sizes-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a scratch directory");
    for quarter in 1..=3 {
        let stop = full.batches * quarter / 4;
        let short = (options.clone()).configured(|options| {
            options.limits = F4Limits {
                max_batches: Some(stop),
                ..options.limits
            };
        });
        let Err(ResumableError::Stopped { checkpoint, .. }) =
            f4_resumable(system, order, &short, None).0
        else {
            panic!("a batch limit below the total stops the run");
        };
        let clock = Instant::now();
        let bytes = checkpoint.to_bytes();
        let serialize = clock.elapsed();
        let clock = Instant::now();
        let read = F4Checkpoint::<N, F>::from_bytes(&bytes).expect("reads back");
        let parse = clock.elapsed();
        let path = directory.join("run.zbck");
        let clock = Instant::now();
        checkpoint.write_atomic(&path).expect("writes");
        let write = clock.elapsed();
        let clock = Instant::now();
        let resumed = f4_resumable(system, order, &options, Some(&read))
            .0
            .expect("resumes");
        let resume = clock.elapsed();
        let (pending, handled) = (checkpoint.pending_pairs(), checkpoint.handled_pairs());
        let terms = checkpoint.basis_terms();
        println!(
            "{family}-{size}\t{stop}\t{}\t{terms}\t{pending}\t{handled}\t{}\t{:.1}\t{:.2}\t{:.2}\t{:.2}\t{:.3}\t{}",
            checkpoint.basis_len(),
            bytes.len(),
            bytes.len() as f64 / terms.max(1) as f64,
            serialize.as_secs_f64() * 1e3,
            parse.as_secs_f64() * 1e3,
            write.as_secs_f64() * 1e3,
            resume.as_secs_f64(),
            resumed == expected,
        );
    }
    let _ = std::fs::remove_dir_all(&directory);
}
