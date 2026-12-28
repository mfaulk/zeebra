//! The modular operations of #2351 against SageMath: the inverse modulo a polynomial, the Chinese
//! remainder, the discriminant, the squarefree test and rational function reconstruction.
//!
//! The values in `tests/fixtures/poly/2351-modular.txt` come from
//! `tools/reference/2351-modular.sage`, which also documents the format. CI has no Sage, so the
//! file is committed and this test only reads it. Every field type the checks need is
//! instantiated here and not in the library's own test binary.

use rand::{prelude::StdRng, Rng, SeedableRng};
use zeebra::{
    crt, discriminant,
    fields::{Bn254Fr, Gf13Pow4, Gf256, Zp13, Zp18446744069414584321, Zp2},
    gcd, inverse_mod, is_squarefree, lagrange_interpolate, lcm, partial_bezout,
    rational_reconstruct, resultant, FiniteField, Polynomial, PolynomialModularError,
    UnivariatePolynomial,
};

type Goldilocks = Zp18446744069414584321;

const REFERENCE: &str = include_str!("fixtures/poly/2351-modular.txt");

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

fn element<F: FiniteField>(text: &str) -> F {
    F::from_str(text).unwrap_or_else(|_| panic!("bad element {text}"))
}

fn parse<F: FiniteField>(text: &str) -> UnivariatePolynomial<F> {
    let coefficients: Vec<F> = text.split(';').map(element).collect();
    UnivariatePolynomial::new(&coefficients)
}

/// For each kind of record, how many of one field's had an answer and how many had none. For
/// the discriminant the two counts are the squarefree polynomials and the others.
#[derive(Debug, Default, PartialEq, Eq)]
struct Tally {
    inverse: (usize, usize),
    crt: (usize, usize),
    discriminant: (usize, usize),
    reconstruct: (usize, usize),
}

fn count(tally: &mut (usize, usize), answered: bool) {
    if answered {
        tally.0 += 1;
    } else {
        tally.1 += 1;
    }
}

fn assert_agrees_with_sage<F: FiniteField>(field: &str) -> Tally {
    let mut tally = Tally::default();

    for record in records(field, "inverse") {
        let (a, m) = (parse::<F>(record[0]), parse::<F>(record[1]));
        let expected = match record[2] {
            "none" => Err(PolynomialModularError::NotInvertible),
            inverse => Ok(parse(inverse)),
        };
        count(&mut tally.inverse, expected.is_ok());
        assert_eq!(inverse_mod(&a, &m), expected, "{field}: {a} modulo {m}");
    }

    for record in records(field, "crt") {
        let (answer, system) = record.split_last().unwrap();
        let congruences: Vec<_> = system
            .chunks(2)
            .map(|pair| (parse::<F>(pair[0]), parse::<F>(pair[1])))
            .collect();
        let expected = match *answer {
            "none" => Err(PolynomialModularError::NoSolution),
            solution => Ok(parse(solution)),
        };
        count(&mut tally.crt, expected.is_ok());
        assert_eq!(crt(&congruences), expected, "{field}: {system:?}");
    }

    for record in records(field, "discriminant") {
        let f = parse::<F>(record[0]);
        let squarefree = record[2] == "1";
        count(&mut tally.discriminant, squarefree);
        assert_eq!(discriminant(&f), element(record[1]), "{field}: {f}");
        assert_eq!(is_squarefree(&f), squarefree, "{field}: {f}");
    }

    for record in records(field, "reconstruct") {
        let k: u32 = record[0].parse().unwrap();
        let (g, m) = (parse::<F>(record[1]), parse::<F>(record[2]));
        let expected = match record[3] {
            "none" => Err(PolynomialModularError::NoReconstruction),
            numerator => Ok((parse(numerator), parse(record[4]))),
        };
        count(&mut tally.reconstruct, expected.is_ok());
        assert_eq!(
            rational_reconstruct(&g, &m, k),
            expected,
            "{field}: {g} modulo {m}, numerator degree {k}"
        );
    }
    tally
}

#[test]
fn test_gf2_agrees_with_sage() {
    assert_eq!(
        assert_agrees_with_sage::<Zp2>("zp2"),
        Tally {
            inverse: (38, 58),
            crt: (51, 21),
            discriminant: (47, 46),
            reconstruct: (92, 40),
        }
    );
}

#[test]
fn test_a_small_prime_field_agrees_with_sage() {
    assert_eq!(
        assert_agrees_with_sage::<Zp13>("zp13"),
        Tally {
            inverse: (42, 22),
            crt: (36, 12),
            discriminant: (55, 14),
            reconstruct: (64, 18),
        }
    );
}

#[test]
fn test_a_64_bit_prime_field_agrees_with_sage() {
    assert_eq!(
        assert_agrees_with_sage::<Goldilocks>("goldilocks"),
        Tally {
            inverse: (36, 12),
            crt: (32, 4),
            discriminant: (36, 6),
            reconstruct: (56, 10),
        }
    );
}

#[test]
fn test_a_four_limb_prime_field_agrees_with_sage() {
    assert_eq!(
        assert_agrees_with_sage::<Bn254Fr>("bn254fr"),
        Tally {
            inverse: (36, 12),
            crt: (32, 4),
            discriminant: (36, 6),
            reconstruct: (53, 6),
        }
    );
}

#[test]
fn test_gf_256_agrees_with_sage() {
    assert_eq!(
        assert_agrees_with_sage::<Gf256>("gf256"),
        Tally {
            inverse: (36, 12),
            crt: (31, 5),
            discriminant: (48, 9),
            reconstruct: (50, 14),
        }
    );
}

#[test]
fn test_gf_13_to_the_fourth_agrees_with_sage() {
    assert_eq!(
        assert_agrees_with_sage::<Gf13Pow4>("gf13pow4"),
        Tally {
            inverse: (36, 12),
            crt: (32, 4),
            discriminant: (48, 9),
            reconstruct: (48, 10),
        }
    );
}

type P<F> = UnivariatePolynomial<F>;

fn random<F: FiniteField>(max_degree: u64, rng: &mut StdRng) -> P<F> {
    P::rand(rng.gen_range(0..=max_degree), rng)
}

/// `a * inverse_mod(a, m)` is 1 modulo `m`, and there is an inverse exactly when the gcd is 1.
fn check_inverse_round_trip<F: FiniteField>() {
    let mut rng = StdRng::seed_from_u64(2351);
    for _ in 0..60 {
        let m = P::<F>::rand(rng.gen_range(1..=10), &mut rng);
        let a = random::<F>(14, &mut rng);
        match inverse_mod(&a, &m) {
            Ok(inverse) => {
                assert!(inverse.is_zero() || inverse.degree() < m.degree());
                assert!((&(&a * &inverse) % &m).is_one(), "{a} modulo {m}");
                assert_eq!(inverse_mod(&inverse, &m), Ok(&a % &m));
            }
            Err(error) => {
                assert_eq!(error, PolynomialModularError::NotInvertible);
                assert!(gcd(&a, &m).degree() >= 1, "{a} modulo {m}");
            }
        }
    }
}

/// The solution has every residue, is reduced modulo the least common multiple, and over
/// residues of one polynomial `h` it is `h` modulo that multiple.
fn check_crt_round_trip<F: FiniteField>() {
    let mut rng = StdRng::seed_from_u64(2351);
    for round in 0..40 {
        let count = rng.gen_range(1..=9);
        let moduli: Vec<P<F>> = (0..count)
            .map(|_| P::rand(rng.gen_range(1..=4), &mut rng))
            .collect();
        let modulus = moduli.iter().fold(P::<F>::one(), |all, m| lcm(&all, m));
        let h = random::<F>(40, &mut rng);
        let congruences: Vec<_> = moduli.iter().map(|m| (&h % m, m.clone())).collect();
        let solution = crt(&congruences).unwrap();
        assert_eq!(solution, &h % &modulus, "round {round}");
        for (residue, m) in &congruences {
            assert_eq!(&(&solution % m), residue, "round {round}");
        }

        // Unrelated residues: solvable exactly when every pair agrees modulo its gcd.
        let residues: Vec<P<F>> = moduli.iter().map(|_| random(3, &mut rng)).collect();
        let compatible = (0..count).all(|i| {
            (0..i)
                .all(|j| (&(&residues[i] - &residues[j]) % &gcd(&moduli[i], &moduli[j])).is_zero())
        });
        let congruences: Vec<_> = residues.into_iter().zip(moduli).collect();
        match crt(&congruences) {
            Ok(solution) => {
                assert!(compatible, "round {round}");
                assert!(solution.is_zero() || solution.degree() < modulus.degree());
                for (residue, m) in &congruences {
                    assert!((&(&solution - residue) % m).is_zero(), "round {round}");
                }
            }
            Err(error) => {
                assert_eq!(error, PolynomialModularError::NoSolution);
                assert!(!compatible, "round {round}");
            }
        }
    }
}

/// Over the moduli `x - a_i` the Chinese remainder is the interpolant. The abscissae are the
/// integers below `points`, so the field needs that many elements in its prime subfield.
fn check_crt_over_linear_moduli_is_interpolation<F: FiniteField>(points: u64) {
    let mut rng = StdRng::seed_from_u64(2351);
    let values: Vec<(F, F)> = (0..points)
        .map(|i| (F::new(i), F::random(&mut rng)))
        .collect();
    let congruences: Vec<_> = values
        .iter()
        .map(|(a, y)| (P::new(&[*y]), P::new(&[-*a, F::one()])))
        .collect();
    assert_eq!(crt(&congruences), Ok(lagrange_interpolate(values)));
}

/// The discriminant of `c * prod (x - r_i)` is `c^(2n - 2) * prod_{i < j} (r_i - r_j)^2`, and
/// `disc(f g) = disc(f) disc(g) Res(f, g)^2`.
fn check_discriminant_identities<F: FiniteField>(max_roots: usize) {
    let mut rng = StdRng::seed_from_u64(2351);
    for n in 1..=max_roots {
        let zeros: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
        let c = F::new(3);
        let f = P::from_zeros(&zeros).scale(&c);
        let mut expected = c.pow(2 * n as u128 - 2);
        for i in 0..n {
            for j in 0..i {
                let difference = zeros[i] - zeros[j];
                expected *= difference * difference;
            }
        }
        assert_eq!(discriminant(&f), expected, "{f}");
        assert_eq!(is_squarefree(&f), !expected.is_zero(), "{f}");
    }
    for _ in 0..30 {
        let f = P::<F>::rand(rng.gen_range(1..=7), &mut rng);
        let g = P::<F>::rand(rng.gen_range(1..=7), &mut rng);
        let cross = resultant(&f, &g);
        assert_eq!(
            discriminant(&(&f * &g)),
            discriminant(&f) * discriminant(&g) * cross * cross,
            "({f}) * ({g})"
        );
        assert_eq!(is_squarefree(&f), !discriminant(&f).is_zero(), "{f}");
        assert!(!is_squarefree(&(&(&f * &f) * &g)), "({f})^2 * ({g})");
        assert!(discriminant(&(&(&f * &f) * &g)).is_zero());
    }
}

/// `n/d` in lowest terms, with `d` prime to `m`, comes back from its residue `n * d^-1` at
/// every numerator degree that leaves room for both, and whatever comes back at another degree
/// is a reduced fraction with that residue.
fn check_reconstruction_round_trip<F: FiniteField>() {
    let mut rng = StdRng::seed_from_u64(2351);
    let mut reconstructed = 0;
    for round in 0..60 {
        let degree: u32 = rng.gen_range(2..=14);
        let m = if round % 2 == 0 {
            // Padé: a power of x.
            let mut coefficients = vec![F::zero(); degree as usize];
            coefficients.push(F::one());
            P::new(&coefficients)
        } else {
            P::<F>::rand(u64::from(degree), &mut rng)
        };
        let split = rng.gen_range(0..degree);
        let n = P::<F>::rand(u64::from(split), &mut rng);
        let d = P::<F>::rand(u64::from(degree - 1 - split), &mut rng);
        let Ok(d_inverse) = inverse_mod(&d, &m) else {
            continue;
        };
        if !gcd(&n, &d).is_one() {
            continue;
        }
        let g = &(&n * &d_inverse) % &m;
        let lead = d.coefficients()[d.degree() as usize].inverse();
        let expected = (n.scale(&lead), d.scale(&lead));
        assert_eq!(
            rational_reconstruct(&g, &m, split),
            Ok(expected),
            "round {round}"
        );
        reconstructed += 1;

        for k in 0..degree {
            let Ok((numerator, denominator)) = rational_reconstruct(&g, &m, k) else {
                continue;
            };
            assert!(numerator.is_zero() || numerator.degree() <= k);
            assert!(denominator.degree() <= degree - 1 - k);
            assert!(denominator.coefficients()[denominator.degree() as usize].is_one());
            assert!(gcd(&numerator, &denominator).is_one());
            assert!(gcd(&denominator, &m).is_one());
            assert!((&(&numerator - &(&denominator * &g)) % &m).is_zero());
            // The halted Euclidean row under it, up to the scaling.
            let (cofactor, remainder) = partial_bezout(&m, &g, k + 1);
            let scale = cofactor.coefficients()[cofactor.degree() as usize].inverse();
            assert_eq!(
                (remainder.scale(&scale), cofactor.scale(&scale)),
                (numerator, denominator)
            );
        }
    }
    assert!(reconstructed >= 20, "only {reconstructed} round trips");
}

#[test]
fn test_inverse_round_trips() {
    check_inverse_round_trip::<Zp2>();
    check_inverse_round_trip::<Zp13>();
    check_inverse_round_trip::<Goldilocks>();
    check_inverse_round_trip::<Bn254Fr>();
    check_inverse_round_trip::<Gf256>();
    check_inverse_round_trip::<Gf13Pow4>();
}

#[test]
fn test_crt_round_trips() {
    check_crt_round_trip::<Zp2>();
    check_crt_round_trip::<Zp13>();
    check_crt_round_trip::<Goldilocks>();
    check_crt_round_trip::<Bn254Fr>();
    check_crt_round_trip::<Gf256>();
    check_crt_round_trip::<Gf13Pow4>();
}

#[test]
fn test_crt_over_linear_moduli_is_interpolation() {
    check_crt_over_linear_moduli_is_interpolation::<Zp2>(2);
    check_crt_over_linear_moduli_is_interpolation::<Zp13>(13);
    check_crt_over_linear_moduli_is_interpolation::<Goldilocks>(200);
    check_crt_over_linear_moduli_is_interpolation::<Bn254Fr>(70);
}

#[test]
fn test_discriminant_identities() {
    check_discriminant_identities::<Zp2>(4);
    check_discriminant_identities::<Zp13>(14);
    check_discriminant_identities::<Goldilocks>(12);
    check_discriminant_identities::<Bn254Fr>(8);
    check_discriminant_identities::<Gf256>(10);
    check_discriminant_identities::<Gf13Pow4>(14);
}

#[test]
fn test_reconstruction_round_trips() {
    check_reconstruction_round_trip::<Zp2>();
    check_reconstruction_round_trip::<Zp13>();
    check_reconstruction_round_trip::<Goldilocks>();
    check_reconstruction_round_trip::<Bn254Fr>();
    check_reconstruction_round_trip::<Gf256>();
    check_reconstruction_round_trip::<Gf13Pow4>();
}

/// A reconstruction through the half-GCD route of `partial_bezout`, whose crossover is a span
/// of at most 768 degrees at this width.
#[test]
fn test_reconstruction_at_a_degree_past_the_half_gcd_crossover() {
    let mut rng = StdRng::seed_from_u64(2351);
    let degree = 2000u32;
    let mut coefficients = vec![Goldilocks::new(0); degree as usize];
    coefficients.push(Goldilocks::new(1));
    let m = P::new(&coefficients);
    let n = P::<Goldilocks>::rand(900, &mut rng);
    let mut d = P::<Goldilocks>::rand(1099, &mut rng);
    // A nonzero constant term makes d a unit modulo x^2000.
    if d.coefficients()[0] == Goldilocks::new(0) {
        d = &d + &P::one();
    }
    let g = &(&n * &inverse_mod(&d, &m).unwrap()) % &m;
    let (numerator, denominator) = rational_reconstruct(&g, &m, 900).unwrap();
    assert_eq!(&numerator * &d, &denominator * &n);
    assert!(denominator.coefficients()[denominator.degree() as usize] == Goldilocks::new(1));
}

#[test]
fn test_degenerate_inputs_are_typed_errors_or_defined_values() {
    type F = Zp13;
    let poly = |c: &[u64]| P::<F>::new(&c.iter().map(|&v| F::new(v)).collect::<Vec<_>>());
    let (zero, one, x) = (poly(&[0]), poly(&[1]), poly(&[0, 1]));

    assert_eq!(
        inverse_mod(&x, &zero),
        Err(PolynomialModularError::ZeroModulus)
    );
    assert_eq!(
        inverse_mod(&zero, &x),
        Err(PolynomialModularError::NotInvertible)
    );
    // Modulo a unit the quotient is the zero ring, where 0 is the inverse of everything.
    assert_eq!(inverse_mod(&x, &poly(&[5])), Ok(zero.clone()));
    assert_eq!(inverse_mod(&zero, &one), Ok(zero.clone()));
    assert_eq!(inverse_mod(&poly(&[2]), &x), Ok(poly(&[7])));

    assert_eq!(crt::<F>(&[]), Ok(zero.clone()));
    assert_eq!(
        crt(&[(x.clone(), zero.clone())]),
        Err(PolynomialModularError::ZeroModulus)
    );
    // One congruence: the residue, reduced.
    assert_eq!(
        crt(&[(poly(&[0, 0, 0, 1]), poly(&[1, 0, 1]))]),
        Ok(poly(&[0, 12]))
    );
    assert_eq!(crt(&[(x.clone(), poly(&[5]))]), Ok(zero.clone()));
    assert_eq!(
        crt(&[
            (one.clone(), poly(&[0, 0, 1])),
            (x.clone(), poly(&[0, 0, 0, 1]))
        ]),
        Err(PolynomialModularError::NoSolution)
    );

    // Constants have discriminant 0, as in Sage and PARI; a linear polynomial has 1.
    assert_eq!(discriminant(&zero), F::new(0));
    assert_eq!(discriminant(&poly(&[5])), F::new(0));
    assert_eq!(discriminant(&poly(&[2, 3])), F::new(1));
    // b^2 - 4ac for 5x^2 + 3x + 2.
    assert_eq!(discriminant(&poly(&[2, 3, 5])), F::new(9 + 13 * 4 - 40));

    assert!(!is_squarefree(&zero));
    assert!(is_squarefree(&poly(&[5])));
    assert!(is_squarefree(&x));
    // x^13 + 1 = (x + 1)^13: its derivative vanishes.
    let mut frobenius = vec![0; 14];
    (frobenius[0], frobenius[13]) = (1, 1);
    assert!(!is_squarefree(&poly(&frobenius)));
    assert_eq!(discriminant(&poly(&frobenius)), F::new(0));

    assert_eq!(
        rational_reconstruct(&x, &zero, 0),
        Err(PolynomialModularError::ZeroModulus)
    );
    let x4 = poly(&[0, 0, 0, 0, 1]);
    assert_eq!(
        rational_reconstruct(&x, &x4, 4),
        Err(PolynomialModularError::NumeratorDegreeTooLarge)
    );
    assert_eq!(
        rational_reconstruct(&x, &poly(&[5]), 0),
        Err(PolynomialModularError::NumeratorDegreeTooLarge)
    );
    assert_eq!(rational_reconstruct(&zero, &x4, 1), Ok((zero, one.clone())));
    assert_eq!(rational_reconstruct(&x, &x4, 3), Ok((x.clone(), one)));
    // x^2 + x^3 modulo x^4 is x^2 / (1 - x), and no fraction with a numerator of degree 1.
    let g = poly(&[0, 0, 1, 1]);
    assert_eq!(
        rational_reconstruct(&g, &x4, 2),
        Ok((poly(&[0, 0, 12]), poly(&[12, 1])))
    );
    assert_eq!(
        rational_reconstruct(&g, &x4, 1),
        Err(PolynomialModularError::NoReconstruction)
    );
}
