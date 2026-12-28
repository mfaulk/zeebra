//! #2565's A/B instrument: the classical `gcd`, `xgcd` and `partial_bezout` routes on seeded
//! inputs, one TSV line per job with nanoseconds per call and a hash of the output, so that two
//! builds can be compared for time and for identical results.

use std::{
    collections::hash_map::DefaultHasher,
    hash::{Hash, Hasher},
    hint::black_box,
    time::{Duration, Instant},
};

use rand::{rngs::StdRng, SeedableRng};
use zeebra::{
    fields::{Bn254Fr, KoalaBear, Zp18446744069414584321},
    gcd_classical_unstable, partial_bezout_classical_unstable, xgcd_classical_unstable,
    FiniteField, Polynomial, UnivariatePolynomial,
};

const DEGREES: [u64; 12] = [32, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 1536, 2048];
const SAMPLES: usize = 9;
const SAMPLE_TIME: Duration = Duration::from_millis(4);

fn digest<T: std::fmt::Debug>(value: &T) -> u64 {
    let mut hasher = DefaultHasher::new();
    format!("{value:?}").hash(&mut hasher);
    hasher.finish()
}

/// Median over `SAMPLES` of the mean time per call in a batch of at least `SAMPLE_TIME`.
fn time<T>(mut call: impl FnMut() -> T) -> f64 {
    let start = Instant::now();
    black_box(call());
    let once = start.elapsed().max(Duration::from_nanos(100));
    let batch = (SAMPLE_TIME.as_nanos() / once.as_nanos()).clamp(1, 100_000) as usize;
    let mut samples: Vec<f64> = (0..SAMPLES)
        .map(|_| {
            let start = Instant::now();
            for _ in 0..batch {
                black_box(call());
            }
            start.elapsed().as_nanos() as f64 / batch as f64
        })
        .collect();
    samples.sort_by(|a, b| a.partial_cmp(b).unwrap());
    samples[SAMPLES / 2]
}

fn measure<F: FiniteField>(name: &str, seed: u64) {
    let mut rng = StdRng::seed_from_u64(seed);
    for n in DEGREES {
        let a = UnivariatePolynomial::<F>::rand(n, &mut rng);
        let b = UnivariatePolynomial::<F>::rand(n - 1, &mut rng);
        let sequence: Vec<F> = (0..2 * n).map(|_| F::random(&mut rng)).collect();
        let mut power = vec![F::zero(); 2 * n as usize + 1];
        power[2 * n as usize] = F::one();
        let power = UnivariatePolynomial::new(&power);
        let s = UnivariatePolynomial::new(&sequence);
        let bound = n as u32;

        let gcd = || gcd_classical_unstable(black_box(&a), black_box(&b));
        let xgcd = || xgcd_classical_unstable(black_box(&a), black_box(&b));
        let bezout = || partial_bezout_classical_unstable(black_box(&power), black_box(&s), bound);
        println!(
            "{name}\tgcd\t{n}\t{:.1}\t{:016x}",
            time(gcd),
            digest(&gcd())
        );
        println!(
            "{name}\txgcd\t{n}\t{:.1}\t{:016x}",
            time(xgcd),
            digest(&xgcd())
        );
        println!(
            "{name}\tpartial_bezout\t{n}\t{:.1}\t{:016x}",
            time(bezout),
            digest(&bezout())
        );
    }
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("bn254") {
        measure::<Bn254Fr>("bn254", 0x2565_0003);
        return;
    }
    measure::<KoalaBear>("koalabear", 0x2565_0001);
    measure::<Zp18446744069414584321>("goldilocks", 0x2565_0002);
}
