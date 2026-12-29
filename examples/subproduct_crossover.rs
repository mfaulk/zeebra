//! Where the subproduct tree starts beating the quadratic interpolation, per element width.
//!
//! Issue #162 stage 2. The quadratic form builds one numerator product and divides it down by a
//! linear factor per node, which is `n^2` multiplications in two flat arrays with no allocation
//! per point. The tree is `O(M(n) log n)` with `M` Karatsuba, but it allocates `O(n log n)`
//! polynomial objects and its divisions only reach #193's Newton route once a node's modulus
//! passes that crossover — 1024 coefficients at 4 bytes, 256 at 8, 128 above. So the asymptotically
//! better algorithm starts out slower and the crossing has to be measured, not derived.
//!
//! Two sweeps:
//!
//! - **Interpolation**, the two arms against each other at the same point count. This is what the
//!   shipped constant is read off.
//! - **Multipoint evaluation**, the tree against Horner at each point. There is no second
//!   algorithm here to compare against — `fft::evaluate` cannot take an arbitrary point set, which
//!   is the gap this stage exists to fill — so the comparand is the `n`-Horner loop it replaces.
//!   This arm calls the tree **directly** rather than through `multipoint_evaluate`, which
//!   dispatches: the first version of this sweep went through the dispatcher, so below the
//!   crossover both arms were the same Horner loop and reported a speedup of 1.00 that looked like
//!   a measurement of the tree. A sweep of a dispatcher cannot locate the dispatcher's own
//!   crossover.
//!
//! Both arms run through the same entry points the library uses, forced to one route each, and
//! every timed result goes through `std::hint::black_box`. That is not boilerplate: the first
//! version of this binary dropped the returned `Vec` instead, and LLVM deleted the allocation
//! whose contents nobody read — which made the `n`-Horner comparand measure at a fitted exponent
//! of **0.12** over Mersenne-31 against the 2.00 an `n`-by-`n` loop must have. BN254 escaped it,
//! because its wider arithmetic inlines less, so the defect showed up on three fields out of four
//! and would have been easy to read as a real result.
//!
//! ```text
//! cargo run --release --example subproduct_crossover
//! cargo run --release --example subproduct_crossover -- bn254
//! cargo run --release --example subproduct_crossover -- all max_log=14
//! cargo run --release --example subproduct_crossover -- koalabear min_log=5 max_log=9 steps=4
//! cargo run --release --example subproduct_crossover -- p64 every=20..300 sweeps=from_zeros
//! ```
//!
//! `steps=k` takes `k` sizes per octave, `2^(j + i/k)` rounded, for locating a crossover between
//! two powers of two (#2583). The tree arm is the route the dispatcher takes above the crossover:
//! the transform tree where the field's transform root serves the domain and the products pass
//! `transform_tree_threshold`, the Karatsuba tree otherwise.

use std::time::{Duration, Instant};

use rand::{prelude::StdRng, SeedableRng};
use zeebra::{
    carried_evaluate_unstable, carried_interpolate_unstable, carried_product_of_factors_unstable,
    evaluation_crossover_unstable,
    fields::{Bn254Fr, KoalaBear, Mersenne31, PrimeFieldElement64},
    from_zeros_crossover_unstable, interpolate_quadratic_unstable, product_of_factors_unstable,
    subproduct_evaluate_unstable, subproduct_interpolate_unstable, tree_crossover_unstable,
    tree_evaluate_unstable, tree_interpolate_unstable,
    util::peak_resident_bytes,
    FiniteField, Polynomial, UnivariatePolynomial,
};

/// Mersenne-31 backed by a `u64`, the width `examples/univariate_scaling.rs` reports over.
type Mersenne31In64 = PrimeFieldElement64<2_147_483_647>;

/// Goldilocks, `2^64 - 2^32 + 1`.
type Goldilocks = PrimeFieldElement64<18_446_744_069_414_584_321>;

/// `2^64 - 59`, the largest 64-bit prime, with no transform root past order four.
type P64 = PrimeFieldElement64<18_446_744_073_709_551_557>;

/// The sweep runs from `2^FIRST_LOG` points to `2^max_log` unless `min_log=` says otherwise.
const FIRST_LOG: u32 = 4;

/// `steps` sizes per octave from `2^min_log` to `2^max_log`, rounded and deduplicated.
fn sizes(min_log: u32, max_log: u32, steps: u32) -> Vec<usize> {
    let mut sizes: Vec<usize> = (min_log * steps..=max_log * steps)
        .map(|i| 2f64.powf(f64::from(i) / f64::from(steps)).round() as usize)
        .collect();
    sizes.dedup();
    sizes
}

/// Each arm's time is its fastest over at most this many interleaved repetitions, or fewer when
/// one pass already costs more than `PAIR_BUDGET`.
const MAX_REPETITIONS: usize = 7;

/// Target wall time for all repetitions at one size.
const PAIR_BUDGET: Duration = Duration::from_millis(600);

/// A timed sample repeats the call until it has run at least this long, then divides: below about
/// a hundred points one call is a few microseconds, and a single-call sample is mostly timer
/// granularity and noise at exactly the sizes where the crossovers sit (#2583).
const SAMPLE_FLOOR: Duration = Duration::from_micros(200);

/// Mean wall time of one `work()` over a sample of at least [`SAMPLE_FLOOR`].
fn per_call(mut work: impl FnMut()) -> Duration {
    let start = Instant::now();
    work();
    let once = start.elapsed();
    let calls = (SAMPLE_FLOOR.as_nanos() / once.as_nanos().max(1)).clamp(1, 100_000) as u32;
    if calls == 1 {
        return once;
    }
    let start = Instant::now();
    for _ in 0..calls {
        work();
    }
    start.elapsed() / calls
}

// === the allocator ===

#[path = "support/tracking_allocator.rs"]
mod tracking_allocator;

#[global_allocator]
static ALLOCATOR: tracking_allocator::TrackingAllocator =
    tracking_allocator::TrackingAllocator::heap();

/// Peak live heap bytes added by `work`, discarding its value.
fn peak_bytes<T>(work: impl FnOnce() -> T) -> usize {
    let baseline = ALLOCATOR.reset_peak();
    let value = work();
    let peak = ALLOCATOR.peak_since(baseline);
    drop(value);
    peak
}

// === timing ===

fn rule(widths: &[usize]) -> String {
    let mut line = String::from("|");
    for width in widths {
        line.push_str(&"-".repeat(*width));
        line.push('|');
    }
    line
}

/// `n` points with distinct abscissae, shuffled out of order so the tree's shape is not the
/// sorted one — the result must not depend on the order, and neither should the cost.
fn points<F: FiniteField>(n: usize, seed: u64) -> Vec<(F, F)> {
    use rand::seq::SliceRandom;
    let mut rng = StdRng::seed_from_u64(seed);
    let mut xs: Vec<F> = Vec::with_capacity(n);
    let mut seen = std::collections::HashSet::new();
    while xs.len() < n {
        let x = F::random(&mut rng);
        if seen.insert(x) {
            xs.push(x);
        }
    }
    xs.shuffle(&mut rng);
    xs.into_iter().map(|x| (x, F::random(&mut rng))).collect()
}

/// Least-squares slope of `log2(seconds)` against `log2(size)`, which is the scaling exponent: 2
/// is quadratic and `log2(3) = 1.585` is the asymptote of the product the tree is built from.
fn exponent(measurements: &[(usize, Duration)]) -> f64 {
    let n = measurements.len() as f64;
    if n < 2.0 {
        return f64::NAN;
    }
    let xs: Vec<f64> = measurements
        .iter()
        .map(|(size, _)| (*size as f64).log2())
        .collect();
    let ys: Vec<f64> = measurements
        .iter()
        .map(|(_, time)| time.as_secs_f64().log2())
        .collect();
    let mean_x = xs.iter().sum::<f64>() / n;
    let mean_y = ys.iter().sum::<f64>() / n;
    let covariance: f64 = xs
        .iter()
        .zip(ys.iter())
        .map(|(x, y)| (x - mean_x) * (y - mean_y))
        .sum();
    let variance: f64 = xs.iter().map(|x| (x - mean_x).powi(2)).sum();
    covariance / variance
}

/// Both interpolation arms at one size, interleaved, each reported as its fastest pass.
///
/// The arms are checked against each other once, outside the timing: a crossover measured against
/// a wrong answer is worthless, and the two routes must return the *same* polynomial since the
/// interpolant through n points of degree below n is unique.
fn interpolation_pair<F: FiniteField>(sample: &[(F, F)]) -> (Duration, Duration) {
    assert_eq!(
        tree_interpolate_unstable(sample),
        interpolate_quadratic_unstable(sample.to_vec()),
        "the two interpolation routes disagree at n = {}",
        sample.len()
    );

    let mut best = (Duration::MAX, Duration::MAX);
    let mut spent = Duration::ZERO;
    let mut taken = 0;
    while taken < MAX_REPETITIONS && spent < PAIR_BUDGET {
        let quadratic = per_call(|| {
            std::hint::black_box(interpolate_quadratic_unstable(sample.to_vec()));
        });

        let tree = per_call(|| {
            std::hint::black_box(tree_interpolate_unstable(sample));
        });

        best.0 = best.0.min(quadratic);
        best.1 = best.1.min(tree);
        spent += quadratic + tree;
        taken += 1;
    }
    best
}

/// The interpolation sweep over one field, and the crossover read off it.
fn interpolation<F: FiniteField>(seed: u64, sizes: &[usize]) {
    let largest = sizes.last().copied().unwrap_or(0);
    let compiled_in = tree_crossover_unstable::<F>();

    println!("\ninterpolation: n points at arbitrary abscissae");
    println!(
        "| {:>5} | {:>8} | {:>12} | {:>12} | {:>8} | {:>8} | {:>7} | {:>7} | {:>11} | {:>11} |",
        "log2",
        "n",
        "quadratic/s",
        "tree/s",
        "speedup",
        "rule",
        "quad e",
        "tree e",
        "quad n*B",
        "tree n*B"
    );
    println!("{}", rule(&[7, 10, 14, 14, 10, 10, 9, 9, 13, 13]));

    let mut quadratic_points: Vec<(usize, Duration)> = Vec::new();
    let mut tree_points: Vec<(usize, Duration)> = Vec::new();
    let mut crossover: Option<usize> = None;
    let mut clear_crossover: Option<usize> = None;
    let mut rule_crossover: Option<usize> = None;

    for &n in sizes {
        let log_n = (n as f64).log2();
        let sample = points::<F>(n, seed ^ n as u64);
        let (quadratic, tree) = interpolation_pair(&sample);
        let quadratic_bytes = peak_bytes(|| interpolate_quadratic_unstable(sample.clone()));
        let tree_bytes = peak_bytes(|| tree_interpolate_unstable(&sample));

        let local = |previous: &Vec<(usize, Duration)>, time: Duration| match previous.last() {
            Some((_, before)) if before.as_secs_f64() > 0.0 => {
                format!("{:.2}", (time.as_secs_f64() / before.as_secs_f64()).log2())
            }
            _ => "-".to_string(),
        };
        let quadratic_exponent = local(&quadratic_points, quadratic);
        let tree_exponent = local(&tree_points, tree);

        let speedup = quadratic.as_secs_f64() / tree.as_secs_f64();
        if crossover.is_none() && speedup > 1.0 {
            crossover = Some(n);
        }
        // A 1.01x speedup is a tie on this workstation, not a crossing. The constant is read off
        // the first clear win, because a tie is where either choice is defensible and the tiebreak
        // is then memory, where the quadratic form's two flat arrays win.
        if clear_crossover.is_none() && speedup > 1.1 {
            clear_crossover = Some(n);
        }
        let chose_tree = n > compiled_in;
        if rule_crossover.is_none() && chose_tree {
            rule_crossover = Some(n);
        }

        let per_point = (n * std::mem::size_of::<F>()) as f64;
        println!(
            "| {:>5.2} | {:>8} | {:>12.9} | {:>12.9} | {:>8.2} | {:>8} | {:>7} | {:>7} | \
             {:>11.2} | {:>11.2} |",
            log_n,
            n,
            quadratic.as_secs_f64(),
            tree.as_secs_f64(),
            speedup,
            if chose_tree { "tree" } else { "quad" },
            quadratic_exponent,
            tree_exponent,
            quadratic_bytes as f64 / per_point,
            tree_bytes as f64 / per_point,
        );
        quadratic_points.push((n, quadratic));
        tree_points.push((n, tree));
    }

    match clear_crossover {
        Some(n) => println!("- measured: the tree is first faster by more than 10% at n = {n}"),
        None => println!(
            "- measured: the tree is nowhere faster by more than 10% up to n = {largest} — a \
             null result, to report as one"
        ),
    }
    match crossover {
        Some(n) => println!("- measured: the tree is first faster at all at n = {n}"),
        None => println!("- measured: the tree is nowhere faster up to n = {largest}"),
    }
    match rule_crossover {
        Some(n) => println!(
            "- the compiled-in constant is {compiled_in}, so the shipped rule takes the tree from \
             n = {n}"
        ),
        None => println!(
            "- the compiled-in constant is {compiled_in}, which takes the tree nowhere in this \
             sweep"
        ),
    }

    // Fitted over the top half of the sweep only: the small sizes are where the constant factor
    // dominates, and they drag a single fit away from the asymptote in both arms alike.
    let tail = quadratic_points.len() / 2;
    println!(
        "- fitted exponent over the largest {} rows: quadratic {:.3}, tree {:.3} (quadratic is \
         2.000, the product underneath is log2(3) = 1.585)",
        quadratic_points.len() - tail,
        exponent(&quadratic_points[tail..]),
        exponent(&tree_points[tail..]),
    );
}

/// The multipoint evaluation sweep: the tree against the `n`-Horner loop it replaces.
fn evaluation<F: FiniteField>(seed: u64, sizes: &[usize]) {
    let largest = sizes.last().copied().unwrap_or(0);
    println!("\nmultipoint evaluation: one polynomial of degree n-1 at n arbitrary points");
    println!(
        "| {:>5} | {:>8} | {:>12} | {:>12} | {:>8} | {:>7} | {:>7} |",
        "log2", "n", "horner/s", "tree/s", "speedup", "horn e", "tree e"
    );
    println!("{}", rule(&[7, 10, 14, 14, 10, 9, 9]));

    let mut horner_points: Vec<(usize, Duration)> = Vec::new();
    let mut tree_points: Vec<(usize, Duration)> = Vec::new();
    let mut crossover: Option<usize> = None;

    for &n in sizes {
        let log_n = (n as f64).log2();
        let sample = points::<F>(n, seed ^ n as u64);
        let abscissae: Vec<F> = sample.iter().map(|(x, _y)| *x).collect();
        let mut rng = StdRng::seed_from_u64(seed ^ 0x5eed ^ n as u64);
        let f = UnivariatePolynomial::<F>::rand(n as u64 - 1, &mut rng);

        let horner_of = |f: &UnivariatePolynomial<F>, xs: &[F]| -> Vec<F> {
            xs.iter().map(|x| f.eval(x)).collect()
        };
        assert_eq!(
            tree_evaluate_unstable(&f, &abscissae),
            horner_of(&f, &abscissae),
            "multipoint evaluation disagrees with Horner at n = {n}"
        );

        let mut best = (Duration::MAX, Duration::MAX);
        let mut spent = Duration::ZERO;
        let mut taken = 0;
        while taken < MAX_REPETITIONS && spent < PAIR_BUDGET {
            let horner = per_call(|| {
                std::hint::black_box(horner_of(&f, &abscissae));
            });

            let tree = per_call(|| {
                std::hint::black_box(tree_evaluate_unstable(&f, &abscissae));
            });

            best.0 = best.0.min(horner);
            best.1 = best.1.min(tree);
            spent += horner + tree;
            taken += 1;
        }

        let local = |previous: &Vec<(usize, Duration)>, time: Duration| match previous.last() {
            Some((_, before)) if before.as_secs_f64() > 0.0 => {
                format!("{:.2}", (time.as_secs_f64() / before.as_secs_f64()).log2())
            }
            _ => "-".to_string(),
        };
        let horner_exponent = local(&horner_points, best.0);
        let tree_exponent = local(&tree_points, best.1);
        let speedup = best.0.as_secs_f64() / best.1.as_secs_f64();
        if crossover.is_none() && speedup > 1.1 {
            crossover = Some(n);
        }

        println!(
            "| {:>5.2} | {:>8} | {:>12.9} | {:>12.9} | {:>8.2} | {:>7} | {:>7} |",
            log_n,
            n,
            best.0.as_secs_f64(),
            best.1.as_secs_f64(),
            speedup,
            horner_exponent,
            tree_exponent,
        );
        horner_points.push((n, best.0));
        tree_points.push((n, best.1));
    }

    println!(
        "- the compiled-in constant is {}, so `multipoint_evaluate` takes the tree from n = {}",
        evaluation_crossover_unstable::<F>(),
        evaluation_crossover_unstable::<F>() + 1
    );
    match crossover {
        Some(n) => println!(
            "- measured: the tree is first faster than n-Horner by more than 10% at n = {n}"
        ),
        None => println!(
            "- measured: n-Horner wins at every size up to n = {largest} — a null result, to report \
             as one"
        ),
    }
    let tail = horner_points.len() / 2;
    println!(
        "- fitted exponent over the largest {} rows: Horner {:.3}, tree {:.3}",
        horner_points.len() - tail,
        exponent(&horner_points[tail..]),
        exponent(&tree_points[tail..]),
    );
}

/// `prod (x - z)` as the tree's root, against the naive fold `from_zeros` used to be.
///
/// A third sweep because the work is different from interpolation's and so is the crossover: this
/// builds the tree and stops, where interpolation also evaluates the derivative down it and
/// accumulates the transposed form back up. #560.
///
/// The fold is `O(n^2)` and cannot be rescued by a better multiplication — it multiplies a growing
/// product by a two-coefficient operand, below every Karatsuba base-case tier, so every step is the
/// schoolbook loop. That is why this is the one arm here whose comparand is a *fold* rather than a
/// second algorithm.
fn from_zeros<F: FiniteField>(seed: u64, sizes: &[usize]) {
    let largest = sizes.last().copied().unwrap_or(0);
    let compiled_in = from_zeros_crossover_unstable::<F>();

    println!("\nfrom_zeros: the product of n linear factors");
    println!(
        "| {:>5} | {:>8} | {:>12} | {:>12} | {:>8} | {:>8} | {:>7} | {:>7} |",
        "log2", "n", "fold/s", "tree/s", "speedup", "rule", "fold e", "tree e"
    );
    println!("{}", rule(&[7, 10, 14, 14, 10, 10, 9, 9]));

    let mut fold_points: Vec<(usize, Duration)> = Vec::new();
    let mut tree_points: Vec<(usize, Duration)> = Vec::new();
    let mut crossover: Option<usize> = None;

    // From `2^1`, not `2^FIRST_LOG`: over a 32-byte element the tree already wins at 16, the other
    // sweeps' floor, so starting there would bound this crossover from above without pinning it.
    for &n in sizes {
        let log_n = (n as f64).log2();
        let zeros: Vec<F> = points::<F>(n, seed ^ n as u64)
            .into_iter()
            .map(|(x, _y)| x)
            .collect();

        let fold = |z: &[F]| -> UnivariatePolynomial<F> {
            z.iter().fold(UnivariatePolynomial::<F>::one(), |p, x| {
                p * UnivariatePolynomial::new(&[x.neg(), F::one()])
            })
        };
        assert_eq!(
            product_of_factors_unstable(&zeros),
            fold(&zeros),
            "the tree's root disagrees with the fold at n = {n}"
        );

        let mut best = (Duration::MAX, Duration::MAX);
        let mut spent = Duration::ZERO;
        let mut taken = 0;
        while taken < MAX_REPETITIONS && spent < PAIR_BUDGET {
            let f = per_call(|| {
                std::hint::black_box(fold(&zeros));
            });

            let t = per_call(|| {
                std::hint::black_box(product_of_factors_unstable(&zeros));
            });

            best.0 = best.0.min(f);
            best.1 = best.1.min(t);
            spent += f + t;
            taken += 1;
        }

        let local = |previous: &Vec<(usize, Duration)>, time: Duration| match previous.last() {
            Some((_, before)) if before.as_secs_f64() > 0.0 => {
                format!("{:.2}", (time.as_secs_f64() / before.as_secs_f64()).log2())
            }
            _ => "-".to_string(),
        };
        let fold_exponent = local(&fold_points, best.0);
        let tree_exponent = local(&tree_points, best.1);
        let speedup = best.0.as_secs_f64() / best.1.as_secs_f64();
        if crossover.is_none() && speedup > 1.1 {
            crossover = Some(n);
        }

        println!(
            "| {:>5.2} | {:>8} | {:>12.9} | {:>12.9} | {:>8.2} | {:>8} | {:>7} | {:>7} |",
            log_n,
            n,
            best.0.as_secs_f64(),
            best.1.as_secs_f64(),
            speedup,
            if n > compiled_in { "tree" } else { "fold" },
            fold_exponent,
            tree_exponent,
        );
        fold_points.push((n, best.0));
        tree_points.push((n, best.1));
    }

    match crossover {
        Some(n) => println!("- measured: the tree is first faster by more than 10% at n = {n}"),
        None => println!(
            "- measured: the fold wins at every size up to n = {largest} - a null result, to report \
             as one"
        ),
    }
    println!(
        "- the compiled-in constant is {compiled_in}, so `from_zeros` takes the tree from n = {}",
        compiled_in + 1
    );
    let tail = fold_points.len() / 2;
    println!(
        "- fitted exponent over the largest {} rows: fold {:.3}, tree {:.3}",
        fold_points.len() - tail,
        exponent(&fold_points[tail..]),
        exponent(&tree_points[tail..]),
    );
}

/// TEMPORARY (#2596): the carried shape against the balanced one, every arm of the Karatsuba tree,
/// interleaved in one process and checked equal first. Ratios are carried / balanced, so above 1
/// the balanced shape is faster; `fold/bal` is the naive fold against the balanced root.
fn shape_ab<F: FiniteField>(seed: u64, sizes: &[usize]) {
    println!("\nshape A/B: carried / balanced, fastest of {MAX_REPETITIONS}");
    println!("| n | from_zeros | interpolation | evaluation | fold/bal | fold/carried |");
    println!("|---:|---:|---:|---:|---:|---:|");
    for &n in sizes {
        let sample = points::<F>(n, seed ^ n as u64);
        let xs: Vec<F> = sample.iter().map(|(x, _)| *x).collect();
        let mut rng = StdRng::seed_from_u64(seed ^ 0x5eed ^ n as u64);
        let f = UnivariatePolynomial::<F>::rand(n as u64 - 1, &mut rng);
        let fold = |z: &[F]| -> UnivariatePolynomial<F> {
            z.iter().fold(UnivariatePolynomial::<F>::one(), |p, x| {
                p * UnivariatePolynomial::new(&[x.neg(), F::one()])
            })
        };
        assert_eq!(
            carried_product_of_factors_unstable(&xs),
            product_of_factors_unstable(&xs)
        );
        assert_eq!(carried_product_of_factors_unstable(&xs), fold(&xs));
        assert_eq!(
            carried_interpolate_unstable(&sample),
            subproduct_interpolate_unstable(&sample)
        );
        assert_eq!(
            carried_evaluate_unstable(&f, &xs),
            subproduct_evaluate_unstable(&f, &xs)
        );
        let mut best = [Duration::MAX; 7];
        let mut spent = Duration::ZERO;
        let mut taken = 0;
        let with_fold = n <= 512;
        while taken < MAX_REPETITIONS && spent < 4 * PAIR_BUDGET {
            let times = [
                per_call(|| {
                    drop(std::hint::black_box(carried_product_of_factors_unstable(
                        &xs,
                    )))
                }),
                per_call(|| drop(std::hint::black_box(product_of_factors_unstable(&xs)))),
                per_call(|| drop(std::hint::black_box(carried_interpolate_unstable(&sample)))),
                per_call(|| {
                    drop(std::hint::black_box(subproduct_interpolate_unstable(
                        &sample,
                    )))
                }),
                per_call(|| drop(std::hint::black_box(carried_evaluate_unstable(&f, &xs)))),
                per_call(|| drop(std::hint::black_box(subproduct_evaluate_unstable(&f, &xs)))),
                if with_fold {
                    per_call(|| drop(std::hint::black_box(fold(&xs))))
                } else {
                    Duration::ZERO
                },
            ];
            for (slot, time) in best.iter_mut().zip(times) {
                *slot = (*slot).min(time);
                spent += time;
            }
            taken += 1;
        }
        let ratio = |a: Duration, b: Duration| a.as_secs_f64() / b.as_secs_f64();
        println!(
            "| {n} | {:.3} | {:.3} | {:.3} | {:.3} | {:.3} |",
            ratio(best[0], best[1]),
            ratio(best[2], best[3]),
            ratio(best[4], best[5]),
            ratio(best[6], best[1]),
            ratio(best[6], best[0]),
        );
    }
}

/// One field's sweeps, with its element width stated.
fn measure_field<F: FiniteField>(name: &str, seed: u64, sweep: &Sweep) {
    println!("\n\n## {name}");
    println!("\n- an element is {} bytes", std::mem::size_of::<F>());
    let (tree_sizes, from_zeros_sizes) = match sweep.every {
        Some((low, high)) => ((low..=high).collect(), (low..=high).collect()),
        None => (
            sizes(
                sweep.min_log.unwrap_or(FIRST_LOG),
                sweep.max_log,
                sweep.steps,
            ),
            sizes(sweep.min_log.unwrap_or(1), sweep.max_log, sweep.steps),
        ),
    };
    if sweep.sweeps.contains("interpolation") {
        interpolation::<F>(seed, &tree_sizes);
    }
    if sweep.sweeps.contains("evaluation") {
        evaluation::<F>(seed ^ 0x1620, &tree_sizes);
    }
    if sweep.sweeps.contains("from_zeros") {
        from_zeros::<F>(seed ^ 0x0560, &from_zeros_sizes);
    }
    if sweep.sweeps.contains("shape") {
        shape_ab::<F>(seed ^ 0x2596, &tree_sizes);
    }
}

/// The command line: which sizes, and which of the three sweeps.
struct Sweep {
    min_log: Option<u32>,
    max_log: u32,
    steps: u32,
    /// `every=low..high`: every size in the range, for the odd shapes a per-octave grid skips.
    every: Option<(usize, usize)>,
    sweeps: String,
}

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let mut sweep = Sweep {
        min_log: None,
        max_log: 13,
        steps: 1,
        every: None,
        sweeps: "interpolation,evaluation,from_zeros".to_string(),
    };
    let mut which = "all".to_string();
    for argument in &arguments {
        let parse = |value: &str| -> u32 { value.parse().expect("an integer") };
        if let Some(value) = argument.strip_prefix("max_log=") {
            sweep.max_log = parse(value);
        } else if let Some(value) = argument.strip_prefix("min_log=") {
            sweep.min_log = Some(parse(value));
        } else if let Some(value) = argument.strip_prefix("steps=") {
            sweep.steps = parse(value).max(1);
        } else if let Some(value) = argument.strip_prefix("every=") {
            let (low, high) = value.split_once("..").expect("every=low..high");
            sweep.every = Some((
                low.parse().expect("an integer"),
                high.parse().expect("an integer"),
            ));
        } else if let Some(value) = argument.strip_prefix("sweeps=") {
            sweep.sweeps = value.to_string();
        } else {
            which = argument.clone();
        }
    }

    println!("# The subproduct tree against the quadratic forms, per field element width");
    println!("\nISA: {}", zeebra::util::isa_floor());
    println!("\nIssue #162 stage 2. Both arms are the library's own entry points, forced to one");
    println!("route each, and checked against each other before the clock starts.");
    println!(
        "\n- each timed figure is the fastest of up to {MAX_REPETITIONS} interleaved repetitions"
    );
    println!(
        "- sizes from 2^{} to 2^{}, {} per octave; sweeps: {}",
        sweep.min_log.unwrap_or(FIRST_LOG),
        sweep.max_log,
        sweep.steps,
        sweep.sweeps
    );

    let wants = |name: &str| which == "all" || which.split(',').any(|w| w == name);
    if wants("koalabear") {
        measure_field::<KoalaBear>("KoalaBear, 32-bit backing", 0x1625, &sweep);
    }
    if wants("mersenne31") {
        measure_field::<Mersenne31>("Mersenne-31, 32-bit backing", 0x1621, &sweep);
    }
    if wants("mersenne31-64") {
        measure_field::<Mersenne31In64>("Mersenne-31, 64-bit backing", 0x1622, &sweep);
    }
    if wants("goldilocks") {
        measure_field::<Goldilocks>("Goldilocks", 0x1623, &sweep);
    }
    if wants("p64") {
        measure_field::<P64>("2^64 - 59", 0x1626, &sweep);
    }
    if wants("bn254") {
        measure_field::<Bn254Fr>("BN254 Fr", 0x1624, &sweep);
    }

    match peak_resident_bytes() {
        Some(bytes) => println!(
            "\n\nprocess peak resident set: {} bytes ({:.1} MiB)",
            bytes,
            bytes as f64 / (1024.0 * 1024.0)
        ),
        None => println!("\n\nprocess peak resident set: unavailable on this platform"),
    }
}
