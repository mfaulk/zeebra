//! Factoring multivariate polynomials over small fields, where the coefficient field has no
//! usable evaluation point and the factorization goes through an extension of it, and
//! `is_absolutely_irreducible`, against SageMath (#2370).
//!
//! The values in `tests/fixtures/poly/2370-small-fields.txt` come from
//! `tools/reference/2370-small-fields.py`, which also documents the format. CI has no Sage, so
//! the file is committed and this test only reads it. Every field type the checks need is
//! instantiated here and not in the library's own test binary.

use rand::{prelude::StdRng, SeedableRng};
use zeebra::{
    fields::{
        BinaryFieldElement, Bn254Fr, ExtensionFieldElement, Gf13Pow4, Gf256, IrreduciblePolynomial,
        PrimeFieldElement32, Zp18446744069414584321, Zp2, Zp32003, Zp7,
    },
    FactorizeBudget, FiniteField, KnownOrder, Monomial, MonomialOrder, MultivariateFactorizeError,
    MultivariatePolynomial,
};

type Zp3 = PrimeFieldElement32<3>;
type Zp5 = PrimeFieldElement32<5>;
type Goldilocks = Zp18446744069414584321;

/// GF(4) over the modulus x^2 + x + 1.
type Gf4 = BinaryFieldElement<0b111>;

/// x^2 + 1, irreducible over GF(3).
struct X2Plus1;

impl IrreduciblePolynomial<3, 2> for X2Plus1 {
    const COEFFICIENTS: [u64; 2] = [1, 0];
}

type Gf9 = ExtensionFieldElement<3, 2, X2Plus1>;

const REFERENCE: &str = include_str!("fixtures/poly/2370-small-fields.txt");

/// What one field's section of the reference was checked on.
#[derive(Debug, Default, PartialEq, Eq)]
struct Tally {
    /// The cases with a factorization in the reference, all of which must factor and agree.
    factored: usize,
    /// How many of those are refused when the factorization is kept inside the coefficient field.
    through_an_extension: usize,
    /// The cases the reference says are absolutely irreducible, and are not.
    absolute: usize,
    not_absolute: usize,
}

fn parse_terms<'a, const N: usize, F: FiniteField>(
    tokens: impl Iterator<Item = &'a str>,
) -> MultivariatePolynomial<N, F> {
    let terms: Vec<(Monomial<N>, F)> = tokens
        .map(|token| {
            let mut parts = token.split(':');
            let coefficient = parts.next().unwrap();
            let coefficient = F::from_str(coefficient)
                .unwrap_or_else(|_| panic!("bad coefficient {coefficient}"));
            let exponents: Vec<u32> = parts.map(|e| e.parse().unwrap()).collect();
            (Monomial::new(&exponents), coefficient)
        })
        .collect();
    MultivariatePolynomial::new(&terms)
}

fn monic<const N: usize, F: FiniteField>(
    p: &MultivariatePolynomial<N, F>,
) -> MultivariatePolynomial<N, F> {
    p.scale(
        &p.leading_coefficient(MonomialOrder::Lexicographic)
            .inverse(),
    )
}

/// Check the `N`-variable cases of the section `field <name>` against the reference.
fn check_reference<const N: usize, F: KnownOrder>(name: &str, tally: &mut Tally) {
    let mut rng = StdRng::seed_from_u64(0x2370);
    let inside = FactorizeBudget::default().with_extension_degree(1);
    let mut in_section = false;
    let mut in_case = false;
    let mut context = String::new();
    let mut f: Option<MultivariatePolynomial<N, F>> = None;
    let mut unit: Option<F> = None;
    let mut expected: Vec<(MultivariatePolynomial<N, F>, u32)> = Vec::new();
    let mut absolute: Option<bool> = None;

    for line in REFERENCE.lines().filter(|line| !line.starts_with('#')) {
        let mut tokens = line.split(' ');
        let record = tokens.next().unwrap();
        if record == "field" {
            in_section = tokens.next() == Some(name);
            continue;
        }
        if !in_section {
            continue;
        }
        match record {
            "case" => {
                let index = tokens.next().unwrap();
                let variables: usize = tokens.next().unwrap().parse().unwrap();
                in_case = variables == N;
                context = format!("{name} case {index} ({})", tokens.next().unwrap());
                (unit, absolute) = (None, None);
                expected.clear();
            }
            _ if !in_case => {}
            "f" => f = Some(parse_terms(tokens)),
            "unit" => unit = Some(F::from_str(tokens.next().unwrap()).ok().unwrap()),
            "factor" => {
                let multiplicity = tokens.next().unwrap().parse().unwrap();
                expected.push((monic(&parse_terms(tokens)), multiplicity));
            }
            "absolute" => absolute = Some(tokens.next() == Some("1")),
            "end" => {
                let f = f.take().unwrap();
                if unit.is_some() {
                    let factorization = f
                        .factorize(&mut rng)
                        .unwrap_or_else(|error| panic!("{context}: {error}"));
                    assert_eq!(factorization.expand(), f, "{context}");
                    let found = factorization.factors();
                    assert!(
                        found.len() == expected.len()
                            && expected.iter().all(|factor| found.contains(factor)),
                        "{context}: {f} factored into {found:?}, the reference has {expected:?}"
                    );
                    tally.factored += 1;
                    match f.factorize_with_budget(&inside, &mut rng) {
                        Ok(within) => assert!(
                            within.factors().len() == found.len()
                                && found.iter().all(|factor| within.factors().contains(factor)),
                            "{context}: the factors differ inside the field"
                        ),
                        Err(MultivariateFactorizeError::FieldTooSmall { .. }) => {
                            tally.through_an_extension += 1;
                        }
                        Err(error) => panic!("{context}: {error}"),
                    }
                }
                if let Some(absolute) = absolute {
                    assert_eq!(
                        f.is_absolutely_irreducible(&mut rng),
                        Ok(absolute),
                        "{context}: {f}"
                    );
                    if absolute {
                        tally.absolute += 1;
                    } else {
                        tally.not_absolute += 1;
                    }
                }
            }
            other => panic!("unknown record {other}"),
        }
    }
}

/// `(factored, through an extension, absolutely irreducible, not absolutely irreducible)`.
fn check_field<F: KnownOrder>(name: &str) -> (usize, usize, usize, usize) {
    let mut tally = Tally::default();
    check_reference::<2, F>(name, &mut tally);
    check_reference::<3, F>(name, &mut tally);
    (
        tally.factored,
        tally.through_an_extension,
        tally.absolute,
        tally.not_absolute,
    )
}

#[test]
fn test_reference_gf2() {
    assert_eq!(check_field::<Zp2>("gf2"), (140, 20, 9, 31));
}

#[test]
fn test_reference_zp3() {
    assert_eq!(check_field::<Zp3>("zp3"), (90, 11, 9, 23));
}

#[test]
fn test_reference_gf4() {
    assert_eq!(check_field::<Gf4>("gf4"), (68, 8, 10, 14));
}

#[test]
fn test_reference_zp5() {
    assert_eq!(check_field::<Zp5>("zp5"), (36, 6, 0, 0));
}

#[test]
fn test_reference_zp7() {
    assert_eq!(check_field::<Zp7>("zp7"), (32, 0, 14, 18));
}

#[test]
fn test_reference_gf9() {
    assert_eq!(check_field::<Gf9>("gf9"), (48, 0, 9, 15));
}

#[test]
fn test_reference_zp32003() {
    assert_eq!(check_field::<Zp32003>("zp32003"), (24, 0, 12, 12));
}

#[test]
fn test_reference_gf256() {
    assert_eq!(check_field::<Gf256>("gf256"), (24, 0, 12, 12));
}

#[test]
fn test_reference_gf13pow4() {
    assert_eq!(check_field::<Gf13Pow4>("gf13pow4"), (16, 0, 7, 9));
}

#[test]
fn test_reference_goldilocks() {
    assert_eq!(check_field::<Goldilocks>("goldilocks"), (0, 0, 8, 16));
}

#[test]
fn test_reference_bn254_fr() {
    assert_eq!(check_field::<Bn254Fr>("bn254_fr"), (0, 0, 6, 12));
}
