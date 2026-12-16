//! The Frobenius power `x^q mod f` on two `PowModRoute`s from one build (#1205).
//!
//! `roots` and `RootStream` spend their time in one `pow_mod_limbs(x, q, f)`. Classically every
//! step reduces with `%`, which above the division crossover is Newton division and re-inverts
//! `rev(f)` each time; the `Auto` route inverts it once and reduces by two truncated products, and
//! `Shift`, `Transform` and `Wrapped` are candidates 2-4 on top of it. Two routes, `a=` and `b=`
//! (default `classical` and `auto`), run interleaved per repetition on the same `f`:
//!
//! - **frobenius** — `pow_mod_limbs_with_route_unstable(x, q, f, route)` alone, with its counters.
//! - **roots** — `roots_with_frobenius_route_unstable` on the `univariate_scaling` **roots**
//!   shape (four planted roots, a random cofactor), the row #1205's gate is stated on.
//!
//! Timings are the median of `reps` interleaved runs. Unpinned figures are indicative only; the
//! gate is read on the bench host inside a CPU reservation.
//!
//! ```text
//! cargo run --release --example frobenius_power
//! cargo run --release --example frobenius_power -- koalabear stage=roots
//! cargo run --release --example frobenius_power -- all min_log=8 max_log=14 reps=5
//! cargo run --release --example frobenius_power -- goldilocks stage=roots a=shift b=transform
//! ```
//!
//! The speedup column is `a / b`, so above 1 means `b` is faster.

use std::time::{Duration, Instant};

use rand::{prelude::StdRng, SeedableRng};
use zeebra::{
    fields::{Bn254Fr, KoalaBear, PrimeFieldElement64},
    pow_mod_limbs_with_route_unstable, roots_with_frobenius_route_unstable, KnownOrder, Polynomial,
    PowModRoute, PowModStats, UnivariatePolynomial,
};

/// Goldilocks, `2^64 - 2^32 + 1`.
type Goldilocks = PrimeFieldElement64<18_446_744_069_414_584_321>;

/// Roots planted in each `f`, as in `univariate_scaling`'s **roots** row.
const PLANTED: usize = 4;

struct Options {
    min_log: u32,
    max_log: u32,
    reps: usize,
    stage: String,
    routes: [PowModRoute; 2],
}

fn parse_route(name: &str) -> PowModRoute {
    match name {
        "classical" => PowModRoute::Classical,
        "prepared" => PowModRoute::Prepared,
        "auto" => PowModRoute::Auto,
        "shift" => PowModRoute::Shift,
        "transform" => PowModRoute::Transform,
        "wrapped" => PowModRoute::Wrapped,
        _ => panic!("route {name}: classical|prepared|auto|shift|transform|wrapped"),
    }
}

/// The **roots** row's polynomial at degree `d`.
fn planted<F: KnownOrder>(d: usize, seed: u64) -> (UnivariatePolynomial<F>, Vec<F>) {
    let mut rng = StdRng::seed_from_u64(seed);
    let planted: Vec<F> = (0..PLANTED).map(|_| F::random(&mut rng)).collect();
    let cofactor = UnivariatePolynomial::<F>::rand((d - PLANTED) as u64, &mut rng);
    (
        &UnivariatePolynomial::from_zeros(&planted) * &cofactor,
        planted,
    )
}

fn median(times: &mut [Duration]) -> f64 {
    times.sort();
    times[times.len() / 2].as_secs_f64()
}

fn measure_field<F: KnownOrder>(name: &str, options: &Options, seed: u64) {
    let [a, b] = options.routes;
    println!(
        "\n## {name}, stage {}, a = {a:?}, b = {b:?}\n",
        options.stage
    );
    println!(
        "| degree | a s | b s | a/b | products a | products b | transforms a | transforms b | points b |"
    );
    println!("|---:|---:|---:|---:|---:|---:|---:|---:|---:|");

    let x = UnivariatePolynomial::new(&[F::zero(), F::one()]);
    for log_d in options.min_log..=options.max_log {
        let d = 1usize << log_d;
        let (f, roots) = planted::<F>(d, seed ^ log_d as u64);

        // Counters and the agreement check, outside the timed runs.
        let (reference, a_stats) = pow_mod_limbs_with_route_unstable(&x, F::order_limbs(), &f, a);
        let (candidate, b_stats): (_, PowModStats) =
            pow_mod_limbs_with_route_unstable(&x, F::order_limbs(), &f, b);
        assert_eq!(candidate, reference, "the routes disagree at degree {d}");

        let mut times = [Vec::new(), Vec::new()];
        for rep in 0..options.reps {
            // Alternate which route goes first, so drift does not favour one.
            let order = if rep % 2 == 0 { [0, 1] } else { [1, 0] };
            for which in order {
                let route = options.routes[which];
                let start = Instant::now();
                if options.stage == "roots" {
                    let mut rng = StdRng::seed_from_u64(seed);
                    let found = roots_with_frobenius_route_unstable(&f, route, &mut rng);
                    times[which].push(start.elapsed());
                    for a in &roots {
                        assert!(found.contains(a), "planted root lost at degree {d}");
                    }
                } else {
                    let (power, _) =
                        pow_mod_limbs_with_route_unstable(&x, F::order_limbs(), &f, route);
                    times[which].push(start.elapsed());
                    std::hint::black_box(power);
                }
            }
        }
        let a_time = median(&mut times[0]);
        let b_time = median(&mut times[1]);
        let transforms = |s: &PowModStats| s.forward_transforms + s.inverse_transforms;
        println!(
            "| {} | {:.4} | {:.4} | {:.2}x | {} | {} | {} | {} | {} |",
            d,
            a_time,
            b_time,
            a_time / b_time,
            a_stats.products,
            b_stats.products,
            transforms(&a_stats),
            transforms(&b_stats),
            b_stats.transform_points,
        );
    }
}

fn main() {
    let mut selector = "all".to_string();
    let mut options = Options {
        min_log: 8,
        max_log: 13,
        reps: 3,
        stage: "frobenius".to_string(),
        routes: [PowModRoute::Classical, PowModRoute::Auto],
    };
    for argument in std::env::args().skip(1) {
        if let Some(v) = argument.strip_prefix("min_log=") {
            options.min_log = v.parse().expect("min_log=N");
        } else if let Some(v) = argument.strip_prefix("max_log=") {
            options.max_log = v.parse().expect("max_log=N");
        } else if let Some(v) = argument.strip_prefix("reps=") {
            options.reps = v.parse().expect("reps=N");
        } else if let Some(v) = argument.strip_prefix("a=") {
            options.routes[0] = parse_route(v);
        } else if let Some(v) = argument.strip_prefix("b=") {
            options.routes[1] = parse_route(v);
        } else if let Some(v) = argument.strip_prefix("stage=") {
            assert!(v == "frobenius" || v == "roots", "stage=frobenius|roots");
            options.stage = v.to_string();
        } else {
            selector = argument;
        }
    }
    assert!(options.reps > 0 && options.min_log >= 3);

    println!("# x^q mod f on two routes (#1205)");
    println!("\nISA: {}", zeebra::util::isa_floor());
    let all = selector == "all";
    if all || selector == "koalabear" {
        measure_field::<KoalaBear>("KoalaBear, 2^31 - 2^24 + 1, in a u32", &options, 0x4b0a);
    }
    if all || selector == "goldilocks" {
        measure_field::<Goldilocks>("Goldilocks, 2^64 - 2^32 + 1", &options, 0x601d);
    }
    if all || selector == "bn254" {
        measure_field::<Bn254Fr>("BN254 Fr, 254 bits", &options, 0xb254);
    }
}
