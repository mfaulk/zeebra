//! TEMPORARY (#2596): product_of_factors at fixed sizes, after perturbing the allocator.
use rand::{prelude::StdRng, SeedableRng};
use std::time::Instant;
use zeebra::{fields::KoalaBear, product_of_factors_unstable, FiniteField};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let seconds: f64 = args[0].parse().unwrap();
    let sizes: Vec<usize> = args[1..].iter().map(|a| a.parse().unwrap()).collect();
    for pad in [0usize, 48, 96, 160, 320, 640, 1200] {
        // Held across the loop, so the tree's levels land at other addresses.
        let held: Vec<u8> = vec![1; pad];
        let mut line = format!("pad {pad:>4} B:");
        for &n in &sizes {
            let mut rng = StdRng::seed_from_u64(0x1625 ^ 0x0560 ^ n as u64);
            let zeros: Vec<KoalaBear> = (0..n).map(|_| KoalaBear::random(&mut rng)).collect();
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
            line.push_str(&format!(" n={n} {best:.0}ns"));
        }
        println!("{line}");
        std::hint::black_box(held);
    }
}
