//! TEMPORARY (#2614): product_of_factors at fixed sizes, after perturbing the allocator (#2596's probe).
use rand::{prelude::StdRng, SeedableRng};
use std::time::Instant;
use zeebra::{
    fields::{KoalaBear, Mersenne31},
    product_of_factors_unstable, FiniteField,
};

fn run<F: FiniteField>(name: &str, seconds: f64, sizes: &[usize], pads: &[usize]) {
    for &pad in pads {
        let held: Vec<u8> = vec![1; pad];
        let mut line = format!("{name} pad {pad:>4} B:");
        for &n in sizes {
            let mut rng = StdRng::seed_from_u64(0x1625 ^ 0x0560 ^ n as u64);
            let zeros: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
            let mut best = f64::MAX;
            for _ in 0..3 {
                let start = Instant::now();
                let mut calls = 0u64;
                while start.elapsed().as_secs_f64() < seconds {
                    for _ in 0..100 {
                        std::hint::black_box(product_of_factors_unstable(std::hint::black_box(
                            &zeros,
                        )));
                    }
                    calls += 100;
                }
                best = best.min(start.elapsed().as_nanos() as f64 / calls as f64);
            }
            line.push_str(&format!(" {n}:{best:.0}"));
        }
        println!("{line}");
        std::hint::black_box(held);
    }
}

fn one<F: FiniteField>(n: usize, seconds: f64) -> f64 {
    let mut rng = StdRng::seed_from_u64(0x1625 ^ 0x0560 ^ n as u64);
    let zeros: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
    let start = Instant::now();
    let mut calls = 0u64;
    while start.elapsed().as_secs_f64() < seconds {
        for _ in 0..100 {
            std::hint::black_box(product_of_factors_unstable(std::hint::black_box(&zeros)));
        }
        calls += 100;
    }
    start.elapsed().as_nanos() as f64 / calls as f64
}

fn main() {
    if let Ok(spec) = std::env::var("ONE") {
        // ONE=field,n,pad,seconds: loop one configuration, for a profiler, printing ns per call.
        let parts: Vec<&str> = spec.split(',').collect();
        let n: usize = parts[1].parse().unwrap();
        let pad: usize = parts[2].parse().unwrap();
        let seconds: f64 = parts[3].parse().unwrap();
        let held: Vec<u8> = vec![1; pad];
        let ns = match parts[0] {
            "kb" => one::<KoalaBear>(n, seconds),
            "m31" => one::<Mersenne31>(n, seconds),
            "bb" => one::<zeebra::fields::BabyBear>(n, seconds),
            "gl" => one::<zeebra::fields::Zp18446744069414584321>(n, seconds),
            "bn" => one::<zeebra::fields::Bn254Fr>(n, seconds),
            f => panic!("{f}"),
        };
        println!("{ns:.0} ns");
        std::hint::black_box(held);
        return;
    }
    let args: Vec<String> = std::env::args().skip(1).collect();
    let seconds: f64 = args.first().map_or(0.05, |a| a.parse().unwrap());
    let sizes: Vec<usize> = (40..=48).collect();
    let pads = [0usize, 48, 96, 160, 320, 640, 1200];
    run::<KoalaBear>("kb", seconds, &sizes, &pads);
    run::<Mersenne31>("m31", seconds, &sizes, &pads);
}
