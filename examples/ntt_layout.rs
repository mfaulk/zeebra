//! The cache-blocked radix-2 transform against the reference kernel, both single-threaded (#1367).
//!
//! One row per field, size and arm: the reference kernel (`log n` passes over the whole buffer,
//! twiddles read from the domain at stride `n / m`) against the blocked kernel at a block size.
//! Both arms are checked equal before timing. Rounds interleave the arms, alternating which runs
//! first; the figure per arm is its minimum per round, and the ratio is `blocked / reference` per
//! round, median across rounds, so below 1 means the blocked layout is faster.
//!
//! ```text
//! cargo run --release --example ntt_layout -- min=10 max=22 blocks=0,4096,16384 rounds=7
//! ```
//!
//! `blocks` lists block sizes in elements, `0` meaning the default plan. Fields: `bn254_fr`,
//! `bls12_381_fr`, `goldilocks`, `babybear` (default: the two wide fields).

#[path = "support/timing.rs"]
mod timing;

use rand::{prelude::StdRng, SeedableRng};
use std::{hint::black_box, time::Instant};
use timing::median;
use zeebra::{
    fields::{BabyBear, Bls12_381Fr, Bn254Fr, Zp18446744069414584321},
    transform_blocked_unstable, transform_reference_unstable, FFTDomain, KnownOrder,
};

/// Seconds for one call, the minimum over enough repetitions to pass 20 ms.
fn time(mut f: impl FnMut()) -> f64 {
    let mut best = f64::INFINITY;
    let start = Instant::now();
    let mut calls = 0;
    while calls < 3 || start.elapsed().as_secs_f64() < 0.02 {
        let t = Instant::now();
        f();
        best = best.min(t.elapsed().as_secs_f64());
        calls += 1;
    }
    best
}

fn run<F: KnownOrder>(field: &str, min: u32, max: u32, blocks: &[usize], rounds: usize) {
    let mut rng = StdRng::seed_from_u64(1367);
    for log_n in min..=max.min(F::two_adicity()) {
        let n = 1usize << log_n;
        let domain = FFTDomain::from_generator(F::two_adic_root_of_unity(log_n, &mut rng), n);
        let input: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
        let mut expected = input.clone();
        transform_reference_unstable(&mut expected, domain.powers());
        let mut buffer = input.clone();
        for &block in blocks {
            buffer.copy_from_slice(&input);
            transform_blocked_unstable(&mut buffer, domain.powers(), block, 0, 1);
            assert!(buffer == expected, "{field} 2^{log_n} block {block}");

            let mut reference = Vec::with_capacity(rounds);
            let mut blocked = Vec::with_capacity(rounds);
            let arm_reference = |buffer: &mut Vec<F>| {
                time(|| {
                    buffer.copy_from_slice(&input);
                    transform_reference_unstable(black_box(buffer), domain.powers());
                })
            };
            let arm_blocked = |buffer: &mut Vec<F>| {
                time(|| {
                    buffer.copy_from_slice(&input);
                    transform_blocked_unstable(black_box(buffer), domain.powers(), block, 0, 1);
                })
            };
            for round in 0..rounds {
                if round % 2 == 0 {
                    reference.push(arm_reference(&mut buffer));
                    blocked.push(arm_blocked(&mut buffer));
                } else {
                    blocked.push(arm_blocked(&mut buffer));
                    reference.push(arm_reference(&mut buffer));
                }
            }
            let ratio = median(
                blocked
                    .iter()
                    .zip(&reference)
                    .map(|(b, r)| b / r)
                    .collect::<Vec<_>>(),
            );
            let min = |v: &[f64]| v.iter().copied().fold(f64::INFINITY, f64::min) * 1e6;
            println!(
                "{field}\t2^{log_n}\t{block}\t{:.1}\t{:.1}\t{ratio:.3}",
                min(&reference),
                min(&blocked)
            );
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let value = |name: &str| {
        args.iter()
            .find_map(|a| a.strip_prefix(name)?.strip_prefix('='))
            .map(str::to_string)
    };
    let number = |name: &str, default: u32| value(name).map_or(default, |v| v.parse().unwrap());
    let min = number("min", 10);
    let max = number("max", 20);
    let rounds = number("rounds", 7) as usize;
    let blocks: Vec<usize> = value("blocks").map_or(vec![0], |v| {
        v.split(',').map(|b| b.parse().unwrap()).collect()
    });
    let named: Vec<&str> = ["bn254_fr", "bls12_381_fr", "goldilocks", "babybear"]
        .into_iter()
        .filter(|f| args.iter().any(|a| a == f))
        .collect();
    let fields = if named.is_empty() {
        vec!["bn254_fr", "bls12_381_fr"]
    } else {
        named
    };
    eprintln!(
        "# build {}; ratio = blocked / reference",
        zeebra::util::build_profile()
    );
    println!("field\tsize\tblock\treference_us\tblocked_us\tmedian_round_ratio");
    for field in fields {
        match field {
            "bn254_fr" => run::<Bn254Fr>(field, min, max, &blocks, rounds),
            "bls12_381_fr" => run::<Bls12_381Fr>(field, min, max, &blocks, rounds),
            "goldilocks" => run::<Zp18446744069414584321>(field, min, max, &blocks, rounds),
            "babybear" => run::<BabyBear>(field, min, max, &blocks, rounds),
            _ => unreachable!(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The blocked arm equals the reference at small sizes over every field the example offers.
    #[test]
    fn arms_agree() {
        run::<Bn254Fr>("bn254_fr", 2, 6, &[0, 2, 8], 1);
        run::<Zp18446744069414584321>("goldilocks", 2, 6, &[0, 4], 1);
        run::<BabyBear>("babybear", 2, 6, &[0, 4], 1);
    }
}
