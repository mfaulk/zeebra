//! TEMPORARY (#2648, from #2614): short products through the dispatcher (BASE unset) or pure
//! schoolbook (BASE=max), per shape and width.
use rand::{prelude::StdRng, SeedableRng};
use std::time::Instant;
use zeebra::{
    fields::{BabyBear, Bn254Fr, KoalaBear, Mersenne31, Zp18446744069414584321},
    karatsuba_base_case_unstable, karatsuba_unstable, FiniteField,
};

const SHAPES: &[(usize, usize)] = &[
    (1, 64),
    (2, 2),
    (2, 33),
    (2, 512),
    (3, 3),
    (4, 4),
    (4, 9),
    (5, 5),
    (8, 8),
    (9, 9),
    (12, 33),
    (13, 33),
    (16, 16),
    (17, 17),
    (24, 24),
    (31, 31),
    (32, 32),
    (33, 33),
    (47, 47),
    (4, 256),
    (16, 200),
    (47, 300),
    (64, 64),
    (100, 100),
    (129, 129),
    (256, 256),
    (512, 512),
];
const KERN: &[(usize, usize)] = &[
    (2, 3),
    (3, 5),
    (3, 9),
    (5, 9),
    (2, 9),
    (4, 5),
    (4, 17),
    (8, 9),
    (9, 17),
    (5, 17),
    (11, 11),
    (2, 2),
    (2, 33),
    (2, 512),
    (3, 3),
    (4, 4),
    (4, 9),
    (5, 5),
    (8, 8),
    (9, 9),
    (12, 33),
    (16, 16),
    (17, 17),
    (24, 24),
    (32, 32),
    (33, 33),
    (47, 47),
    (4, 256),
    (16, 200),
    (47, 300),
];

fn grid() -> Vec<(usize, usize)> {
    let mut v = Vec::new();
    for o in [2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24] {
        for i in [16, 17, 23, 32, 48, 64, 128, 512] {
            if i >= o {
                v.push((o, i));
            }
        }
    }
    v
}

fn run<F: FiniteField>(name: &str, seconds: f64, kern: bool) {
    let base = if kern {
        usize::MAX
    } else {
        karatsuba_base_case_unstable::<F>()
    };
    let g = grid();
    let shapes: &[(usize, usize)] = if std::env::var("GRID").is_ok() {
        &g
    } else if kern {
        KERN
    } else {
        SHAPES
    };
    let mut line = format!("{name}:");
    for &(la, lb) in shapes {
        let mut rng = StdRng::seed_from_u64((la * 1000 + lb) as u64);
        let a: Vec<F> = (0..la).map(|_| F::random(&mut rng)).collect();
        let b: Vec<F> = (0..lb).map(|_| F::random(&mut rng)).collect();
        let reps = (20_000 / (la * lb)).max(1);
        let mut best = f64::MAX;
        for _ in 0..3 {
            let start = Instant::now();
            let mut calls = 0u64;
            while start.elapsed().as_secs_f64() < seconds {
                for _ in 0..reps {
                    std::hint::black_box(karatsuba_unstable(
                        std::hint::black_box(&a),
                        std::hint::black_box(&b),
                        base,
                    ));
                }
                calls += reps as u64;
            }
            best = best.min(start.elapsed().as_nanos() as f64 / calls as f64);
        }
        line.push_str(&format!(" {la}x{lb}:{best:.1}"));
    }
    println!("{line}");
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let seconds: f64 = args.first().map_or(0.03, |a| a.parse().unwrap());
    let kern = std::env::var("KERN").is_ok();
    run::<KoalaBear>("kb", seconds, kern);
    run::<Mersenne31>("m31", seconds, kern);
    run::<BabyBear>("bb", seconds, kern);
    run::<Zp18446744069414584321>("gl", seconds, kern);
    run::<Bn254Fr>("bn", seconds, kern);
}
