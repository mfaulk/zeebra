//! `runtime_ring`'s dispatch (#2392): every (field, width) pair it lists and no other, and the
//! lock that lets jobs over different runtime primes share a process.
//!
//! These are an integration test on purpose. A job is compiled once per pair in the binary that
//! writes it, and the library's own test harness is the binary that cannot afford them (#2167).
//! The jobs here are small for the same reason; the solver through the dispatch is read by
//! `tests/cli.rs` and `tests/python_agreement.rs`.

use std::{
    sync::{mpsc, Arc, Barrier},
    thread,
    time::Duration,
};

use zeebra::{
    fields::{
        ModulusError, RuntimePrimeField, BLS12_381_FR_MODULUS_DECIMAL, BN254_FR_MODULUS_DECIMAL,
        MAX_RUNTIME_MODULUS,
    },
    runtime_ring::{
        at_wide_width, at_width, with_field, with_ring, Field, FieldJob, RingError, RingJob,
        ServedField, GOLDILOCKS_MODULUS_DECIMAL, MAX_WIDE_WIDTH, MAX_WIDTH,
    },
    KnownOrder, Monomial, MultivariatePolynomial,
};

/// Where a job ran: both widths and the field's characteristic.
struct Whereabouts;

impl RingJob for Whereabouts {
    type Output = (usize, usize, Vec<u64>);

    fn run<const N: usize, const M: usize, F: ServedField>(self) -> Self::Output {
        (N, M, F::characteristic_limbs().to_vec())
    }
}

/// The number of terms of `(x_1 + ... + x_N)^2`, and of `(x_1 + ... + x_M)^2`.
struct SquareOfTheSum;

impl RingJob for SquareOfTheSum {
    type Output = (usize, usize);

    fn run<const N: usize, const M: usize, F: ServedField>(self) -> Self::Output {
        fn terms<const K: usize, F: KnownOrder>() -> usize {
            let linear: Vec<(Monomial<K>, F)> = (0..K)
                .map(|i| {
                    let mut exponents = [0u32; K];
                    exponents[i] = 1;
                    (Monomial::new(&exponents), F::one())
                })
                .collect();
            let sum = MultivariatePolynomial::new(&linear);
            (&sum * &sum).terms().len()
        }
        (terms::<N, F>(), terms::<M, F>())
    }
}

fn limbs(decimal: &str) -> Vec<u64> {
    let mut limbs = vec![0u64];
    for digit in decimal.bytes().map(|b| u64::from(b - b'0')) {
        let mut carry = u128::from(digit);
        for limb in limbs.iter_mut() {
            let wide = u128::from(*limb) * 10 + carry;
            *limb = wide as u64;
            carry = wide >> 64;
        }
        if carry != 0 {
            limbs.push(carry as u64);
        }
    }
    limbs
}

const FIELDS: [Field; 6] = [
    Field::Prime(2),
    Field::Prime(65521),
    Field::Prime(MAX_RUNTIME_MODULUS),
    Field::Goldilocks,
    Field::Bn254Fr,
    Field::Bls12_381Fr,
];

#[test]
fn test_every_listed_pair_runs_at_its_own_width_and_field() {
    assert_eq!((MAX_WIDTH, MAX_WIDE_WIDTH), (14, 10));
    for field in FIELDS {
        let limit = field.max_width();
        assert_eq!(
            limit,
            if matches!(field, Field::Prime(_)) {
                14
            } else {
                10
            }
        );
        for width in 1..=limit {
            let (n, m, characteristic) = with_ring(field, width, Whereabouts).unwrap();
            assert_eq!((n, m), (width, width + 1), "{field:?}");
            let mut expected = limbs(&field.decimal());
            expected.resize(characteristic.len().max(expected.len()), 0);
            let mut found = characteristic;
            found.resize(expected.len(), 0);
            assert_eq!(found, expected, "{field:?}");

            // Real arithmetic at both widths: k(k + 1)/2 terms, and k in characteristic 2.
            let count = |k: usize| {
                if field == Field::Prime(2) {
                    k
                } else {
                    k * (k + 1) / 2
                }
            };
            assert_eq!(
                with_ring(field, width, SquareOfTheSum),
                Ok((count(width), count(width + 1))),
                "{field:?} at {width}"
            );
        }
        for width in [0, limit + 1, limit + 5, usize::MAX] {
            assert_eq!(
                with_ring(field, width, Whereabouts),
                Err(RingError::Width { width, limit }),
                "{field:?}"
            );
        }
    }
    let error = with_ring(Field::Bn254Fr, 11, Whereabouts).unwrap_err();
    assert_eq!(error.to_string(), "11 variables is outside 1..=10");
}

#[test]
fn test_each_list_of_widths_is_its_own_function() {
    // The lists are the functions: a wide field has no arm past 10, and neither has an arm at 0.
    assert!(at_wide_width::<zeebra::fields::Bn254Fr, _>(10, Whereabouts).is_some());
    assert!(at_wide_width::<zeebra::fields::Bn254Fr, _>(11, Whereabouts).is_none());
    assert!(at_wide_width::<zeebra::fields::Bn254Fr, _>(0, Whereabouts).is_none());
    // `at_width` takes no lock and sets no modulus, so over `RuntimePrimeField` it is for a job
    // that asks the field nothing, or a process that set its modulus itself. This test may be
    // the only one in its process, with no modulus in force.
    struct Widths;
    impl RingJob for Widths {
        type Output = (usize, usize);

        fn run<const N: usize, const M: usize, F: ServedField>(self) -> (usize, usize) {
            (N, M)
        }
    }
    assert_eq!(at_width::<RuntimePrimeField, _>(14, Widths), Some((14, 15)));
    assert_eq!(at_width::<RuntimePrimeField, _>(1, Widths), Some((1, 2)));
    assert!(at_width::<RuntimePrimeField, _>(15, Widths).is_none());
    assert!(at_width::<RuntimePrimeField, _>(0, Widths).is_none());
}

#[test]
fn test_a_field_is_named_by_its_characteristic_in_decimal() {
    for field in FIELDS {
        assert_eq!(Field::from_decimal(&field.decimal()), Some(field));
    }
    assert_eq!(
        Field::from_decimal(GOLDILOCKS_MODULUS_DECIMAL),
        Some(Field::Goldilocks)
    );
    assert_eq!(
        Field::from_decimal(BN254_FR_MODULUS_DECIMAL),
        Some(Field::Bn254Fr)
    );
    assert_eq!(
        Field::from_decimal(BLS12_381_FR_MODULUS_DECIMAL),
        Some(Field::Bls12_381Fr)
    );
    assert_eq!(
        Field::from_decimal("2147483647"),
        Some(Field::Prime(MAX_RUNTIME_MODULUS))
    );
    // Primality is `with_ring`'s to report, so a composite in range is still a name.
    assert_eq!(Field::from_decimal("15"), Some(Field::Prime(15)));
    // 2^31, a 64-bit prime that is not Goldilocks, and things that are not a number.
    for text in [
        "2147483648",
        "18446744073709551557",
        "",
        "-7",
        " 7",
        "7 ",
        "0x7",
        "p",
    ] {
        assert_eq!(Field::from_decimal(text), None, "{text:?}");
    }
    assert_eq!(
        Field::WIDE.map(|f| f.name()),
        ["Goldilocks", "BN254 scalar field", "BLS12-381 scalar field"]
    );
    assert_eq!(Field::Prime(7).name(), "GF(7)");
}

/// `(p - 1)^2`, which is 1 exactly when the arithmetic ran under `p`, read `rounds` times with
/// the modulus the job saw each time.
struct MinusOneSquared {
    p: u32,
    rounds: usize,
}

impl RingJob for MinusOneSquared {
    type Output = bool;

    fn run<const N: usize, const M: usize, F: ServedField>(self) -> bool {
        (0..self.rounds).all(|round| {
            if round % 64 == 0 {
                thread::yield_now();
            }
            let minus_one = F::new(u64::from(self.p) - 1);
            F::characteristic_limbs() == [u64::from(self.p)]
                && minus_one * minus_one == F::one()
                && minus_one + F::one() == F::new(0)
        })
    }
}

#[test]
fn test_a_refused_prime_runs_nothing_and_leaves_the_modulus() {
    assert_eq!(
        with_ring(Field::Prime(101), 2, MinusOneSquared { p: 101, rounds: 1 }),
        Ok(true)
    );
    for (p, error) in [
        (15, ModulusError::NotPrime(15)),
        (1, ModulusError::OutOfRange(1)),
        (0, ModulusError::OutOfRange(0)),
        (u32::MAX, ModulusError::OutOfRange(u64::from(u32::MAX))),
    ] {
        assert_eq!(
            with_ring(Field::Prime(p), 2, Whereabouts),
            Err(RingError::Modulus(error.clone())),
        );
        assert_eq!(
            RingError::Modulus(error.clone()).to_string(),
            error.to_string()
        );
    }
    // A width refused over a prime never reached the modulus either.
    assert_eq!(
        with_ring(Field::Prime(15), 15, Whereabouts),
        Err(RingError::Width {
            width: 15,
            limit: 14
        })
    );
}

#[test]
fn test_jobs_over_different_primes_take_turns() {
    // Eight threads over four primes, each running many short jobs: a job that saw another
    // prime's modulus, at its start or part-way, would compute (p - 1)^2 != 1.
    let primes = [7u32, 65521, 32003, MAX_RUNTIME_MODULUS];
    let start = Arc::new(Barrier::new(8));
    let workers: Vec<_> = (0..8)
        .map(|worker| {
            let start = Arc::clone(&start);
            thread::spawn(move || {
                start.wait();
                (0..200).all(|round| {
                    let p = primes[(worker + round) % primes.len()];
                    let job = MinusOneSquared { p, rounds: 300 };
                    with_ring(Field::Prime(p), 1 + (worker + round) % 14, job) == Ok(true)
                })
            })
        })
        .collect();
    for worker in workers {
        assert!(worker.join().unwrap());
    }
}

/// Waits inside the job until the other job over the same prime is inside too.
struct Meet(Arc<Barrier>, mpsc::Sender<()>);

impl RingJob for Meet {
    type Output = ();

    fn run<const N: usize, const M: usize, F: ServedField>(self) {
        self.0.wait();
        self.1.send(()).unwrap();
    }
}

/// Calls `with_ring` again over its own prime.
struct Nested(u32);

impl RingJob for Nested {
    type Output = bool;

    fn run<const N: usize, const M: usize, F: ServedField>(self) -> bool {
        with_ring(
            Field::Prime(self.0),
            M.min(14),
            MinusOneSquared {
                p: self.0,
                rounds: 3,
            },
        ) == Ok(true)
    }
}

/// Unwinds out of the job.
struct Panics;

impl RingJob for Panics {
    type Output = ();

    fn run<const N: usize, const M: usize, F: ServedField>(self) {
        panic!("a job that fails");
    }
}

#[test]
fn test_jobs_over_one_prime_run_side_by_side() {
    // Each job waits for the other inside `run`, so two exclusive jobs would never finish.
    let meeting = Arc::new(Barrier::new(2));
    let (done, finished) = mpsc::channel();
    for _ in 0..2 {
        let (meeting, done) = (Arc::clone(&meeting), done.clone());
        thread::spawn(move || with_ring(Field::Prime(8191), 3, Meet(meeting, done)).unwrap());
    }
    for _ in 0..2 {
        finished
            .recv_timeout(Duration::from_secs(60))
            .expect("two jobs over one prime were not inside at once");
    }

    // A job may re-enter over its own prime.
    assert_eq!(with_ring(Field::Prime(8191), 4, Nested(8191)), Ok(true));

    // A job that unwinds gives its share back: a job over another prime still gets in.
    let unwound = thread::spawn(|| with_ring(Field::Prime(8191), 2, Panics)).join();
    assert!(unwound.is_err());
    let (done, finished) = mpsc::channel();
    thread::spawn(move || {
        let job = MinusOneSquared {
            p: 131071,
            rounds: 10,
        };
        done.send(with_ring(Field::Prime(131071), 2, job)).unwrap();
    });
    assert_eq!(
        finished
            .recv_timeout(Duration::from_secs(60))
            .expect("the modulus was never released"),
        Ok(true)
    );
}

/// The characteristic, and `(p - 1)^2` over the field the dispatch picked.
struct Characteristic;

impl FieldJob for Characteristic {
    type Output = (Vec<u64>, bool);

    fn run<F: KnownOrder>(self) -> Self::Output {
        let minus_one = -F::one();
        (
            F::characteristic_limbs().to_vec(),
            minus_one * minus_one == F::one(),
        )
    }
}

/// A ring job from inside a field job over the same prime.
struct RingInside(u32);

impl FieldJob for RingInside {
    type Output = bool;

    fn run<F: KnownOrder>(self) -> bool {
        let job = MinusOneSquared {
            p: self.0,
            rounds: 3,
        };
        with_ring(Field::Prime(self.0), 2, job) == Ok(true)
    }
}

#[test]
fn test_a_field_job_runs_over_every_field_under_the_same_lock() {
    for field in FIELDS {
        let (mut characteristic, squares) = with_field(field, Characteristic).unwrap();
        let mut expected = limbs(&field.decimal());
        expected.resize(characteristic.len().max(expected.len()), 0);
        characteristic.resize(expected.len(), 0);
        assert_eq!(characteristic, expected, "{field:?}");
        assert!(squares, "{field:?}");
    }
    assert_eq!(
        with_field(Field::Prime(21), Characteristic),
        Err(RingError::Modulus(ModulusError::NotPrime(21)))
    );
    // One lock for both kinds of job: a ring job inside a field job over the same prime gets in.
    assert_eq!(with_field(Field::Prime(521), RingInside(521)), Ok(true));
}
