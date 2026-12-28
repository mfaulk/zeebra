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
//! `bls12_381_fr`, `goldilocks`, `babybear`, `koalabear` (default: the two wide fields), and the
//! other 64-bit representations (#2545): `aux34` and `aux40`, the multi-modular product's
//! Montgomery primes `2^64 - 2^34 + 1` and `2^64 - 2^40 + 1`, and `koalabear64`, KoalaBear's
//! modulus in a `u64`, which is the canonical representation below 2^32.
//!
//! `kernel=packed` gives the blocked arm the field's own butterfly row, which is four-lane NEON
//! over BabyBear and KoalaBear on aarch64 (#1208), and `against=blocked` makes the other arm the
//! blocked transform with the scalar row, so the ratio isolates the kernel (`against=packed`: with
//! the field's own row). `workers=N` runs the
//! blocked arms on a team, and `against-workers=N` gives a blocked other arm its own team (default:
//! `workers`), so `workers=4 against=packed against-workers=1` reads a team against one thread
//! (#2546).
//!
//! `reversal=Q` gives the blocked arm a bit reversal by tiles of side `2^Q` (`0`: the pairwise
//! loop; absent: the default plan's), and `against-reversal=Q` does the same for a blocked other
//! arm, so `against=blocked against-reversal=0` isolates the tiled permutation (#2268).

#[path = "support/timing.rs"]
mod timing;

use rand::{prelude::StdRng, SeedableRng};
use std::{hint::black_box, time::Instant};
use timing::median;
use zeebra::{
    fields::{
        BabyBear, Bls12_381Fr, Bn254Fr, KoalaBear, PrimeFieldElement64, Zp18446744069414584321,
    },
    transform_blocked_unstable, transform_packed_unstable, transform_reference_unstable, FFTDomain,
    KnownOrder,
};

/// `2^64 - 2^34 + 1` and `2^64 - 2^40 + 1`, the multi-modular product's second and third primes.
type Aux34 = PrimeFieldElement64<18_446_744_056_529_682_433>;
type Aux40 = PrimeFieldElement64<18_446_742_974_197_923_841>;
/// KoalaBear's modulus in a `u64`.
type KoalaBear64 = PrimeFieldElement64<2_130_706_433>;

/// Which kernels the two arms run.
#[derive(Clone, Copy)]
struct Arms {
    /// The blocked arm uses the field's own butterfly row.
    packed: bool,
    /// The other arm is the blocked transform with the scalar row, not the reference kernel.
    against_blocked: bool,
    /// The blocked other arm uses the field's own butterfly row too (`against=packed`).
    against_packed: bool,
    workers: usize,
    /// The blocked other arm's team.
    against_workers: usize,
    /// The blocked arm's bit reversal, `None` for the default plan's.
    reversal: Option<u32>,
    /// The other arm's, when it is blocked.
    against_reversal: Option<u32>,
}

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

fn run<F: KnownOrder>(
    field: &str,
    min: u32,
    max: u32,
    blocks: &[usize],
    rounds: usize,
    arms: Arms,
) {
    let blocked_kernel = |values: &mut [F], domain: &[F], block: usize| {
        if arms.packed {
            transform_packed_unstable(values, domain, block, 0, arms.workers, arms.reversal);
        } else {
            transform_blocked_unstable(values, domain, block, 0, arms.workers, arms.reversal);
        }
    };
    let other_kernel = |values: &mut [F], domain: &[F], block: usize| {
        if arms.against_blocked && arms.against_packed {
            let reversal = arms.against_reversal;
            transform_packed_unstable(values, domain, block, 0, arms.against_workers, reversal);
        } else if arms.against_blocked {
            let reversal = arms.against_reversal;
            transform_blocked_unstable(values, domain, block, 0, arms.against_workers, reversal);
        } else {
            transform_reference_unstable(values, domain);
        }
    };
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
            blocked_kernel(&mut buffer, domain.powers(), block);
            assert!(buffer == expected, "{field} 2^{log_n} block {block}");
            buffer.copy_from_slice(&input);
            other_kernel(&mut buffer, domain.powers(), block);
            assert!(
                buffer == expected,
                "{field} 2^{log_n} block {block}, other arm"
            );

            let mut reference = Vec::with_capacity(rounds);
            let mut blocked = Vec::with_capacity(rounds);
            let arm_reference = |buffer: &mut Vec<F>| {
                time(|| {
                    buffer.copy_from_slice(&input);
                    other_kernel(black_box(buffer), domain.powers(), block);
                })
            };
            let arm_blocked = |buffer: &mut Vec<F>| {
                time(|| {
                    buffer.copy_from_slice(&input);
                    blocked_kernel(black_box(buffer), domain.powers(), block);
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
    let arms = Arms {
        packed: match value("kernel").as_deref() {
            None | Some("scalar") => false,
            Some("packed") => true,
            Some(other) => panic!("kernel={other}: expected scalar or packed"),
        },
        against_blocked: match value("against").as_deref() {
            None | Some("reference") => false,
            Some("blocked") | Some("packed") => true,
            Some(other) => panic!("against={other}: expected reference, blocked or packed"),
        },
        against_packed: value("against").as_deref() == Some("packed"),
        workers: number("workers", 1) as usize,
        against_workers: number("against-workers", number("workers", 1)) as usize,
        reversal: value("reversal").map(|v| v.parse().unwrap()),
        against_reversal: value("against-reversal").map(|v| v.parse().unwrap()),
    };
    let named: Vec<&str> = [
        "bn254_fr",
        "bls12_381_fr",
        "goldilocks",
        "babybear",
        "koalabear",
        "aux34",
        "aux40",
        "koalabear64",
    ]
    .into_iter()
    .filter(|f| args.iter().any(|a| a == f))
    .collect();
    let fields = if named.is_empty() {
        vec!["bn254_fr", "bls12_381_fr"]
    } else {
        named
    };
    eprintln!(
        "# build {}; ratio = blocked / reference; blocked arm: {} row, {} worker(s); reference arm: {} ({} worker(s) if blocked)",
        zeebra::util::build_profile(),
        if arms.packed { "the field's own" } else { "scalar" },
        arms.workers,
        if arms.against_packed {
            "blocked with the field's own row"
        } else if arms.against_blocked {
            "blocked with the scalar row"
        } else {
            "the reference kernel"
        },
        arms.against_workers,
    );
    println!("field\tsize\tblock\treference_us\tblocked_us\tmedian_round_ratio");
    for field in fields {
        match field {
            "bn254_fr" => run::<Bn254Fr>(field, min, max, &blocks, rounds, arms),
            "bls12_381_fr" => run::<Bls12_381Fr>(field, min, max, &blocks, rounds, arms),
            "goldilocks" => run::<Zp18446744069414584321>(field, min, max, &blocks, rounds, arms),
            "babybear" => run::<BabyBear>(field, min, max, &blocks, rounds, arms),
            "koalabear" => run::<KoalaBear>(field, min, max, &blocks, rounds, arms),
            "aux34" => run::<Aux34>(field, min, max, &blocks, rounds, arms),
            "aux40" => run::<Aux40>(field, min, max, &blocks, rounds, arms),
            "koalabear64" => run::<KoalaBear64>(field, min, max, &blocks, rounds, arms),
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
        let scalar = Arms {
            packed: false,
            against_blocked: false,
            against_packed: false,
            workers: 1,
            against_workers: 1,
            reversal: None,
            against_reversal: None,
        };
        run::<Bn254Fr>("bn254_fr", 2, 6, &[0, 2, 8], 1, scalar);
        run::<Zp18446744069414584321>("goldilocks", 2, 6, &[0, 4], 1, scalar);
        run::<BabyBear>("babybear", 2, 6, &[0, 4], 1, scalar);
        run::<Aux34>("aux34", 2, 6, &[0, 4], 1, scalar);
        run::<Aux40>("aux40", 2, 6, &[0, 4], 1, scalar);
        run::<KoalaBear64>("koalabear64", 2, 6, &[0, 4], 1, scalar);
    }

    /// A tiled bit reversal on either arm leaves both equal to the reference.
    #[test]
    fn the_tiled_reversal_agrees() {
        for (reversal, against_reversal, workers) in [(2, 0, 1), (3, 1, 3), (0, 2, 2)] {
            let arms = Arms {
                packed: true,
                against_blocked: true,
                against_packed: true,
                workers,
                against_workers: 1,
                reversal: Some(reversal),
                against_reversal: Some(against_reversal),
            };
            run::<KoalaBear>("koalabear", 2, 9, &[0, 4], 1, arms);
            run::<Bn254Fr>("bn254_fr", 2, 9, &[0, 4], 1, arms);
        }
    }

    /// The packed arm equals both other arms over the 31-bit fields, alone and on a team.
    #[test]
    fn the_packed_arm_agrees() {
        for (against_blocked, workers) in [(false, 1), (true, 1), (true, 3)] {
            let packed = Arms {
                packed: true,
                against_blocked,
                against_packed: false,
                workers,
                against_workers: workers,
                reversal: None,
                against_reversal: None,
            };
            run::<BabyBear>("babybear", 2, 8, &[0, 4], 1, packed);
            run::<KoalaBear>("koalabear", 2, 8, &[0, 4], 1, packed);
        }
    }
}
