//! The polynomial constructions of #2350 against SageMath: the least irreducible polynomial,
//! primitivity, the count of irreducible polynomials, and the cyclotomic polynomials with their
//! factorization patterns.
//!
//! The values in `tests/fixtures/poly/2350-irreducible.txt` come from
//! `tools/reference/2350-irreducible.sage`, which also documents the format. CI has no Sage, so
//! the file is committed and this test only reads it. Every field type the checks need is
//! instantiated here and not in the library's own test binary.

use rand::{prelude::StdRng, SeedableRng};
use zeebra::{
    conway_polynomial, conway_polynomial_coefficients, count_irreducibles,
    cyclotomic_factor_pattern, cyclotomic_polynomial, factorize,
    fields::{
        Bn254Fr, Gf13Pow4, Gf256, MultiplicativeOrderError, Zp13, Zp18446744069414584321, Zp2,
    },
    first_irreducible,
    integers::{big_uint::BigUInt, EcmBudget},
    is_irreducible, is_primitive_polynomial, random_irreducible, random_primitive, CyclotomicError,
    CyclotomicFactorPattern, FiniteField, KnownOrder, Polynomial, PolynomialSearchError,
    UnivariatePolynomial,
};

type Goldilocks = Zp18446744069414584321;

const REFERENCE: &str = include_str!("fixtures/poly/2350-irreducible.txt");

/// The records of one `field` section of the reference file that start with `keyword`, each
/// split at its ` | ` separators and with the keyword removed.
fn records(field: &str, keyword: &'static str) -> Vec<Vec<&'static str>> {
    let header = format!("field {field}");
    REFERENCE
        .lines()
        .skip_while(|line| *line != header)
        .skip(1)
        .take_while(|line| !line.starts_with("field "))
        .filter_map(move |line| line.strip_prefix(keyword)?.strip_prefix(' '))
        .map(|line| line.split(" | ").collect())
        .collect()
}

fn parse<F: FiniteField>(text: &str) -> UnivariatePolynomial<F> {
    let coefficients: Vec<F> = text
        .split(';')
        .map(|c| F::from_str(c).unwrap_or_else(|_| panic!("bad element {c}")))
        .collect();
    UnivariatePolynomial::new(&coefficients)
}

fn parse_pattern(text: &str) -> CyclotomicFactorPattern {
    let numbers: Vec<u32> = text.split(' ').map(|n| n.parse().unwrap()).collect();
    assert_eq!(numbers.len(), 3, "malformed pattern: {text}");
    CyclotomicFactorPattern {
        factors: numbers[0],
        degree: numbers[1],
        multiplicity: numbers[2],
    }
}

/// How many records of each kind one field's section was checked on.
#[derive(Debug, Default, PartialEq, Eq)]
struct Tally {
    first: usize,
    primitive: usize,
    not_primitive: usize,
    cyclotomic: usize,
}

/// Every record of `field` agrees with Zeebra over `F`. The primitivity records are checked when
/// there is a `budget` for factoring `q^n - 1`.
fn assert_agrees_with_sage<F: KnownOrder>(field: &str, budget: Option<&EcmBudget>) -> Tally {
    let mut rng = StdRng::seed_from_u64(2350);
    let mut tally = Tally::default();

    for record in records(field, "first") {
        let degree: u32 = record[0].parse().unwrap();
        let least = first_irreducible::<F>(degree).unwrap();
        assert_eq!(least, parse(record[1]), "{field}: first of degree {degree}");
        assert!(is_irreducible(&least), "{field}: first of degree {degree}");
        tally.first += 1;
    }

    for record in records(field, "primitive") {
        let Some(budget) = budget else { break };
        let expected = record[0] == "1";
        let f = parse::<F>(record[1]);
        assert_eq!(
            is_primitive_polynomial(&f, budget, &mut rng),
            Ok(expected),
            "{field}: primitivity of {}",
            record[1]
        );
        if expected {
            tally.primitive += 1;
        } else {
            tally.not_primitive += 1;
        }
    }

    for record in records(field, "cyclotomic") {
        let n: u32 = record[0].parse().unwrap();
        let phi = cyclotomic_polynomial::<F>(n).unwrap();
        assert_eq!(phi, parse(record[1]), "{field}: Phi_{n}");
        let pattern = cyclotomic_factor_pattern::<F>(n).unwrap();
        assert_eq!(pattern, parse_pattern(record[2]), "{field}: Phi_{n}");
        assert_eq!(
            pattern.factors * pattern.degree * pattern.multiplicity,
            phi.degree(),
            "{field}: Phi_{n}"
        );
        tally.cyclotomic += 1;
    }
    tally
}

#[test]
fn test_gf2_agrees_with_sage() {
    assert_eq!(
        assert_agrees_with_sage::<Zp2>("zp2", Some(&EcmBudget::for_digits(10))),
        Tally {
            first: 24,
            primitive: 46,
            not_primitive: 231,
            cyclotomic: 23
        }
    );
}

#[test]
fn test_a_small_prime_field_agrees_with_sage() {
    assert_eq!(
        assert_agrees_with_sage::<Zp13>("zp13", Some(&EcmBudget::for_digits(10))),
        Tally {
            first: 12,
            primitive: 39,
            not_primitive: 204,
            cyclotomic: 22
        }
    );
}

/// Degrees one, two and four: `p - 1`, `p + 1` and `p^2 + 1` are within a small budget.
#[test]
fn test_a_64_bit_prime_field_agrees_with_sage() {
    assert_eq!(
        assert_agrees_with_sage::<Goldilocks>("goldilocks", Some(&EcmBudget::for_digits(15))),
        Tally {
            first: 10,
            primitive: 8,
            not_primitive: 38,
            cyclotomic: 21
        }
    );
}

#[test]
fn test_gf_256_agrees_with_sage() {
    assert_eq!(
        assert_agrees_with_sage::<Gf256>("gf256", Some(&EcmBudget::for_digits(10))),
        Tally {
            first: 6,
            primitive: 148,
            not_primitive: 176,
            cyclotomic: 23
        }
    );
}

#[test]
fn test_gf_13_to_the_fourth_agrees_with_sage() {
    assert_eq!(
        assert_agrees_with_sage::<Gf13Pow4>("gf13pow4", Some(&EcmBudget::for_digits(10))),
        Tally {
            first: 5,
            primitive: 12,
            not_primitive: 60,
            cyclotomic: 22
        }
    );
}

/// Over BN254's scalar field the least irreducible polynomials and the cyclotomic polynomials are
/// checked like any other field's. Primitivity is checked under a budget of no curves at all:
/// `r - 1` then keeps an unsplit cofactor, so a primitive polynomial cannot be confirmed and must
/// come back as the typed error, while a non-primitive one is still refuted whenever a prime
/// that trial division finds shows it.
#[test]
fn test_a_four_limb_prime_field_agrees_with_sage_as_far_as_trial_division_goes() {
    let trial_division_only = EcmBudget {
        b1: 100,
        b2: 0,
        curves: 0,
    };
    let field = "bn254fr";
    let mut rng = StdRng::seed_from_u64(2350);
    let (mut confirmed_not, mut undecided) = (0, 0);
    for record in records(field, "primitive") {
        let f = parse::<Bn254Fr>(record[1]);
        match is_primitive_polynomial(&f, &trial_division_only, &mut rng) {
            Ok(false) => {
                assert_eq!(record[0], "0", "{}", record[1]);
                confirmed_not += 1;
            }
            Err(MultiplicativeOrderError::IncompleteFactorization { unfactored }) => {
                assert!(!unfactored.is_empty());
                undecided += 1;
            }
            other => panic!("{}: {other:?}", record[1]),
        }
    }
    // Sage finds 6 of the 18 primitive; every one of the other 12 is refuted by a small prime.
    assert_eq!((confirmed_not, undecided), (12, 6));

    assert!(matches!(
        random_primitive::<Bn254Fr, _>(1, &trial_division_only, &mut rng),
        Err(PolynomialSearchError::IncompleteFactorization { .. })
    ));

    let tally = assert_agrees_with_sage::<Bn254Fr>(field, None);
    assert_eq!((tally.first, tally.cyclotomic), (7, 21));
}

/// With a budget that reaches the 16-digit prime factor of `r - 1`, primitivity over BN254's
/// scalar field is decided outright.
#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "ECM to a 16-digit factor of r - 1 takes minutes in a debug build"
)]
fn test_primitivity_over_a_four_limb_prime_field_under_a_real_budget() {
    let mut rng = StdRng::seed_from_u64(2350);
    let budget = EcmBudget::for_digits(20);
    for record in records("bn254fr", "primitive").iter().take(3) {
        let f = parse::<Bn254Fr>(record[1]);
        assert_eq!(
            is_primitive_polynomial(&f, &budget, &mut rng),
            Ok(record[0] == "1"),
            "{}",
            record[1]
        );
    }
}

#[test]
fn test_the_count_agrees_with_pari() {
    let mut checked = 0;
    for line in REFERENCE.lines() {
        let Some(record) = line.strip_prefix("count ") else {
            continue;
        };
        let parts: Vec<&str> = record.split(' ').collect();
        let q = BigUInt::from_dec_str(parts[0]).unwrap();
        let degree: u32 = parts[1].parse().unwrap();
        assert_eq!(
            count_irreducibles(&q, degree),
            BigUInt::from_dec_str(parts[2]).unwrap(),
            "q = {}, degree {degree}",
            parts[0]
        );
        checked += 1;
    }
    assert_eq!(checked, 13 * 14);
}

/// The patterns for indices too large to build the polynomial, each over the field of that order.
#[test]
fn test_the_factor_pattern_of_a_large_index_agrees_with_sage() {
    let mut checked = 0;
    for line in REFERENCE.lines() {
        let Some(record) = line.strip_prefix("pattern ") else {
            continue;
        };
        let (q, rest) = record.split_once(' ').unwrap();
        let (n, pattern) = rest.split_once(' ').unwrap();
        let n: u32 = n.parse().unwrap();
        let ours = match q {
            "2" => cyclotomic_factor_pattern::<Zp2>(n),
            "13" => cyclotomic_factor_pattern::<Zp13>(n),
            "256" => cyclotomic_factor_pattern::<Gf256>(n),
            "28561" => cyclotomic_factor_pattern::<Gf13Pow4>(n),
            "18446744069414584321" => cyclotomic_factor_pattern::<Goldilocks>(n),
            _ => cyclotomic_factor_pattern::<Bn254Fr>(n),
        };
        assert_eq!(ours, Ok(parse_pattern(pattern)), "q = {q}, n = {n}");
        checked += 1;
    }
    assert_eq!(checked, 6 * 8);
}

/// The pattern is what factoring the polynomial finds.
#[test]
fn test_the_factor_pattern_is_what_factorize_finds() {
    fn check<F: KnownOrder>(indices: std::ops::RangeInclusive<u32>) {
        let mut rng = StdRng::seed_from_u64(2350);
        for n in indices {
            let phi = cyclotomic_polynomial::<F>(n).unwrap();
            let pattern = cyclotomic_factor_pattern::<F>(n).unwrap();
            let factors = factorize(&phi, &mut rng);
            assert_eq!(factors.len(), pattern.factors as usize, "Phi_{n}");
            for (factor, multiplicity) in &factors {
                assert_eq!(factor.degree(), pattern.degree, "Phi_{n}");
                assert_eq!(
                    *multiplicity as u64,
                    u64::from(pattern.multiplicity),
                    "Phi_{n}"
                );
            }
        }
    }
    check::<Zp2>(1..=40);
    check::<Zp13>(1..=40);
    check::<Gf256>(1..=30);
}

/// `x^n - 1` is the product of `Phi_d` over the divisors `d` of `n`.
#[test]
fn test_the_cyclotomic_polynomials_multiply_to_x_to_the_n_minus_one() {
    fn check<F: KnownOrder>(indices: std::ops::RangeInclusive<u32>) {
        for n in indices {
            let product = (1..=n)
                .filter(|d| n.is_multiple_of(*d))
                .map(|d| cyclotomic_polynomial::<F>(d).unwrap())
                .fold(UnivariatePolynomial::<F>::one(), |product, phi| {
                    &product * &phi
                });
            let mut coefficients = vec![F::zero(); n as usize + 1];
            coefficients[0] = F::zero() - F::one();
            coefficients[n as usize] = F::one();
            assert_eq!(product, UnivariatePolynomial::new(&coefficients), "n = {n}");
        }
    }
    check::<Zp2>(1..=64);
    check::<Zp13>(1..=64);
    check::<Bn254Fr>(1..=48);
    check::<Gf13Pow4>(1..=30);
}

#[test]
fn test_random_irreducibles_are_irreducible() {
    fn check<F: KnownOrder>(degrees: &[u32]) {
        let mut rng = StdRng::seed_from_u64(2350);
        for &degree in degrees {
            for _ in 0..4 {
                let f = random_irreducible::<F, _>(degree, &mut rng).unwrap();
                assert_eq!(f.degree(), degree);
                assert!(f.coefficients()[degree as usize].is_one(), "monic");
                assert!(is_irreducible(&f), "{f}");
            }
        }
    }
    check::<Zp2>(&[1, 2, 7, 16, 33]);
    check::<Zp13>(&[1, 2, 5, 12]);
    check::<Goldilocks>(&[1, 2, 6]);
    check::<Bn254Fr>(&[1, 3, 5]);
    check::<Gf256>(&[1, 3, 8]);
    check::<Gf13Pow4>(&[1, 2, 5]);
}

/// Over GF(2) every monic irreducible polynomial of degree four is drawn: the sampler does not
/// favour a shape.
#[test]
fn test_random_irreducible_reaches_every_irreducible_polynomial() {
    let mut rng = StdRng::seed_from_u64(2350);
    let mut seen = std::collections::BTreeSet::new();
    for _ in 0..200 {
        seen.insert(
            random_irreducible::<Zp2, _>(4, &mut rng)
                .unwrap()
                .to_string(),
        );
    }
    assert_eq!(
        BigUInt::new_from_u64(seen.len() as u64),
        count_irreducibles(&BigUInt::new_from_u64(2), 4)
    );
}

#[test]
fn test_random_primitives_are_primitive() {
    fn check<F: KnownOrder>(degrees: &[u32], budget: &EcmBudget) {
        let mut rng = StdRng::seed_from_u64(2350);
        for &degree in degrees {
            for _ in 0..3 {
                let f = random_primitive::<F, _>(degree, budget, &mut rng).unwrap();
                assert_eq!(f.degree(), degree);
                assert!(f.coefficients()[degree as usize].is_one(), "monic");
                assert_eq!(
                    is_primitive_polynomial(&f, budget, &mut rng),
                    Ok(true),
                    "{f}"
                );
            }
        }
    }
    check::<Zp2>(&[1, 2, 8, 15], &EcmBudget::for_digits(10));
    check::<Zp13>(&[1, 2, 4], &EcmBudget::for_digits(10));
    check::<Goldilocks>(&[1, 2], &EcmBudget::for_digits(10));
    check::<Gf256>(&[1, 2, 3], &EcmBudget::for_digits(10));
    check::<Gf13Pow4>(&[1, 2], &EcmBudget::for_digits(10));
}

#[test]
fn test_degenerate_requests_are_typed_errors() {
    let mut rng = StdRng::seed_from_u64(2350);
    let budget = EcmBudget::for_digits(10);
    let zero_degree = Err(PolynomialSearchError::ZeroDegree);
    assert_eq!(first_irreducible::<Zp13>(0), zero_degree);
    assert_eq!(random_irreducible::<Zp13, _>(0, &mut rng), zero_degree);
    assert_eq!(
        random_primitive::<Zp13, _>(0, &budget, &mut rng),
        zero_degree
    );
    assert_eq!(
        cyclotomic_polynomial::<Zp13>(0),
        Err(CyclotomicError::ZeroIndex)
    );
    assert_eq!(
        cyclotomic_factor_pattern::<Zp13>(0),
        Err(CyclotomicError::ZeroIndex)
    );

    let constant = UnivariatePolynomial::<Zp13>::new(&[Zp13::new(2)]);
    assert_eq!(
        is_primitive_polynomial(&constant, &budget, &mut rng),
        Ok(false)
    );
    let zero = UnivariatePolynomial::<Zp13>::new(&[Zp13::new(0)]);
    assert_eq!(is_primitive_polynomial(&zero, &budget, &mut rng), Ok(false));
}

/// The typed accessor agrees with the table, and its polynomials are primitive.
#[test]
fn test_conway_polynomials_over_a_field_type() {
    let mut rng = StdRng::seed_from_u64(2350);
    let budget = EcmBudget::for_digits(10);

    // x^8 + x^4 + x^3 + x^2 + 1 and x^2 + 2x + 2, as every system's tables have them.
    assert_eq!(
        conway_polynomial_coefficients(2, 8),
        Some(vec![1, 0, 1, 1, 1, 0, 0, 0, 1])
    );
    assert_eq!(conway_polynomial_coefficients(3, 2), Some(vec![2, 2, 1]));
    assert_eq!(
        conway_polynomial::<Zp2>(8),
        UnivariatePolynomial::<Zp2>::try_from("x^8 + x^4 + x^3 + x^2 + 1").ok()
    );

    for degree in 1..=8 {
        let f = conway_polynomial::<Zp13>(degree).unwrap();
        let coefficients: Vec<Zp13> = conway_polynomial_coefficients(13, degree)
            .unwrap()
            .into_iter()
            .map(Zp13::new)
            .collect();
        assert_eq!(f, UnivariatePolynomial::new(&coefficients));
        assert_eq!(
            is_primitive_polynomial(&f, &budget, &mut rng),
            Ok(true),
            "C(13,{degree})"
        );
    }
    for degree in 1..=12 {
        let f = conway_polynomial::<Zp2>(degree).unwrap();
        assert_eq!(
            is_primitive_polynomial(&f, &budget, &mut rng),
            Ok(true),
            "C(2,{degree})"
        );
    }

    assert_eq!(conway_polynomial::<Zp13>(9), None);
    assert_eq!(conway_polynomial::<Zp13>(0), None);
    assert_eq!(conway_polynomial::<Goldilocks>(1), None);
    assert_eq!(conway_polynomial::<Bn254Fr>(1), None);

    // Over an extension the coefficients are embedded: C(2,3) stays irreducible over GF(2^8)
    // because 3 is prime to 8, and C(2,4) does not.
    assert!(is_irreducible(&conway_polynomial::<Gf256>(3).unwrap()));
    assert!(!is_irreducible(&conway_polynomial::<Gf256>(4).unwrap()));
}

/// Over the binary tower `GF(2^128)` the least `x^2 + x + c` has `c` outside the subfield
/// `GF(2^64)`, about `2^64` candidates on (#2551). The search refuses within its budget instead
/// of running for ever, and a caller falls back to [`random_irreducible`].
#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "the 2^17 candidates take 11 s in a release build and minutes in a debug one"
)]
fn test_first_irreducible_refuses_past_its_budget_over_the_binary_tower() {
    use std::{sync::mpsc, time::Duration};
    use zeebra::fields::BinaryTower128;

    let (sender, receiver) = mpsc::channel();
    // A detached thread: if the search does not return, the test fails at the timeout and the
    // thread dies with the test binary.
    std::thread::spawn(move || {
        let _ = sender.send(first_irreducible::<BinaryTower128>(2));
    });
    let answer = receiver
        .recv_timeout(Duration::from_secs(120))
        .expect("first_irreducible over GF(2^128) did not return");
    assert!(
        matches!(
            answer,
            Err(PolynomialSearchError::CandidateBudgetExhausted { .. })
        ),
        "{answer:?}"
    );
    let mut rng = StdRng::seed_from_u64(2551);
    assert!(is_irreducible(
        &random_irreducible::<BinaryTower128, _>(2, &mut rng).unwrap()
    ));
}
