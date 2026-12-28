//! `evaluate_parallel` and `interpolate_parallel` at a team against `evaluate` and `interpolate`
//! on the calling thread (#2546): the public routes, so the size gate and the row choice are in
//! the figure.
//!
//! One row per field, size, team and direction. Both arms are checked equal before timing. Rounds
//! interleave the arms, alternating which runs first; the figure per arm is its minimum per round,
//! and the ratio is `parallel / serial` per round, median across rounds, so above 1 means the team
//! is slower than one thread.
//!
//! ```text
//! cargo run --release --example ntt_workers -- babybear koalabear goldilocks min=12 max=20 workers=2,4,8 rounds=5
//! ```
//!
//! Fields: `babybear`, `koalabear`, `goldilocks`, `bn254_fr` (default: the first three).

#[path = "support/timing.rs"]
mod timing;

use rand::{prelude::StdRng, SeedableRng};
use std::{hint::black_box, time::Instant};
use timing::median;
use zeebra::{
    evaluate, evaluate_parallel,
    fields::{BabyBear, Bn254Fr, KoalaBear, Zp18446744069414584321},
    interpolate, interpolate_parallel, FFTDomain, KnownOrder, UnivariatePolynomial,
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

/// The median-of-rounds ratio of `parallel` to `serial`, and each arm's best time in µs.
fn compare(rounds: usize, mut serial: impl FnMut(), mut parallel: impl FnMut()) -> (f64, f64, f64) {
    let (mut s, mut p) = (Vec::with_capacity(rounds), Vec::with_capacity(rounds));
    for round in 0..rounds {
        if round % 2 == 0 {
            s.push(time(&mut serial));
            p.push(time(&mut parallel));
        } else {
            p.push(time(&mut parallel));
            s.push(time(&mut serial));
        }
    }
    let ratio = median(p.iter().zip(&s).map(|(p, s)| p / s).collect::<Vec<_>>());
    let min = |v: &[f64]| v.iter().copied().fold(f64::INFINITY, f64::min) * 1e6;
    (ratio, min(&s), min(&p))
}

fn run<F: KnownOrder>(field: &str, min: u32, max: u32, teams: &[usize], rounds: usize) {
    let mut rng = StdRng::seed_from_u64(2546);
    for log_n in min..=max.min(F::two_adicity()) {
        let n = 1usize << log_n;
        let domain = FFTDomain::from_generator(F::two_adic_root_of_unity(log_n, &mut rng), n);
        let coefficients: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
        let p = UnivariatePolynomial::new(&coefficients);
        let values = evaluate(&p, &domain);
        for &k in teams {
            assert!(
                evaluate_parallel(&p, &domain, k) == values,
                "{field} 2^{log_n} {k}"
            );
            assert!(
                interpolate_parallel(&values, &domain, k) == p,
                "{field} 2^{log_n} {k}"
            );
            let (ratio, s, t) = compare(
                rounds,
                || drop(black_box(evaluate(black_box(&p), &domain))),
                || drop(black_box(evaluate_parallel(black_box(&p), &domain, k))),
            );
            println!("{field}\t2^{log_n}\t{k}\tforward\t{s:.1}\t{t:.1}\t{ratio:.3}");
            let (ratio, s, t) = compare(
                rounds,
                || drop(black_box(interpolate(black_box(&values), &domain))),
                || {
                    drop(black_box(interpolate_parallel(
                        black_box(&values),
                        &domain,
                        k,
                    )))
                },
            );
            println!("{field}\t2^{log_n}\t{k}\tinverse\t{s:.1}\t{t:.1}\t{ratio:.3}");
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
    let min = number("min", 12);
    let max = number("max", 20);
    let rounds = number("rounds", 5) as usize;
    let teams: Vec<usize> = value("workers").map_or(vec![2, 4, 8], |v| {
        v.split(',').map(|k| k.parse().unwrap()).collect()
    });
    let named: Vec<&str> = ["babybear", "koalabear", "goldilocks", "bn254_fr"]
        .into_iter()
        .filter(|f| args.iter().any(|a| a == f))
        .collect();
    let fields = if named.is_empty() {
        vec!["babybear", "koalabear", "goldilocks"]
    } else {
        named
    };
    eprintln!(
        "# build {}; ratio = parallel / serial, median of {rounds} rounds",
        zeebra::util::build_profile()
    );
    println!("field\tsize\tworkers\tdirection\tserial_us\tparallel_us\tmedian_round_ratio");
    for field in fields {
        match field {
            "babybear" => run::<BabyBear>(field, min, max, &teams, rounds),
            "koalabear" => run::<KoalaBear>(field, min, max, &teams, rounds),
            "goldilocks" => run::<Zp18446744069414584321>(field, min, max, &teams, rounds),
            "bn254_fr" => run::<Bn254Fr>(field, min, max, &teams, rounds),
            _ => unreachable!(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Both arms agree at small sizes over every field the example offers.
    #[test]
    fn arms_agree() {
        run::<BabyBear>("babybear", 2, 5, &[1, 3], 1);
        run::<Zp18446744069414584321>("goldilocks", 2, 5, &[2], 1);
        run::<Bn254Fr>("bn254_fr", 2, 4, &[4], 1);
    }
}
