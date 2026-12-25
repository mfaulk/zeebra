//! `Matrix`'s Frobenius (rational canonical) form and invariant factors against SageMath.
//!
//! The vectors in `tests/fixtures/linalg/2380-frobenius-form.txt` come from
//! `tools/reference/2380-frobenius-form.py`, which also documents the format. CI has no Sage, so
//! the file is committed and this test only reads it.
//!
//! The invariant factors and the form are unique, with Sage's ordering (each factor divides the
//! next) and its `format='right'` companion blocks, so both are compared for equality. The
//! transform is not unique: it is checked to carry the matrix to the form.

use zeebra::{
    fields::{Bn254Fr, Gf13Pow4, Gf256, Zp18446744069414584321, Zp2, Zp7},
    linalg::Matrix,
    FiniteField, UnivariatePolynomial,
};

const REFERENCE: &str = include_str!("fixtures/linalg/2380-frobenius-form.txt");

/// What one field's section of the reference was checked on.
#[derive(Debug, Default, PartialEq, Eq)]
struct Tally {
    cases: usize,
    /// Invariant factors over all cases.
    factors: usize,
    /// Cases with more than one invariant factor.
    derogatory: usize,
}

fn parse_elements<'a, F: FiniteField>(tokens: impl Iterator<Item = &'a str>) -> Vec<F> {
    tokens
        .map(|token| F::from_str(token).unwrap_or_else(|_| panic!("bad element {token}")))
        .collect()
}

fn parse_matrix<'a, F: FiniteField>(mut tokens: impl Iterator<Item = &'a str>) -> Matrix<F> {
    let mut dimension = || -> usize { tokens.next().unwrap().parse().unwrap() };
    let (num_rows, num_columns) = (dimension(), dimension());
    Matrix::new(num_rows, num_columns, &parse_elements::<F>(tokens))
}

/// Check every case of the section `field <name>`.
fn check_field<F: FiniteField>(name: &str) -> Tally {
    let mut tally = Tally::default();
    let mut in_section = false;
    let mut case = String::new();
    let mut a: Option<Matrix<F>> = None;
    let mut factors: Vec<UnivariatePolynomial<F>> = Vec::new();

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
        let context = format!("{name} case {case}, {record}");
        match record {
            "case" => case = tokens.next().unwrap().to_string(),
            "A" => {
                tally.cases += 1;
                factors.clear();
                a = Some(parse_matrix::<F>(tokens));
            }
            "factor" => factors.push(UnivariatePolynomial::new(&parse_elements::<F>(tokens))),
            "form" => {
                let a = a.as_ref().expect("an A record precedes this one");
                let sage = parse_matrix::<F>(tokens);
                tally.factors += factors.len();
                if factors.len() > 1 {
                    tally.derogatory += 1;
                }

                let ours = a.frobenius_form().unwrap();
                assert_eq!(ours.invariant_factors(), factors, "{context}");
                assert_eq!(ours.form(), &sage, "{context}");
                assert_eq!(a.invariant_factors().as_ref(), Ok(&factors), "{context}");
                let transform = ours.transform();
                let inverse = transform
                    .inverse()
                    .unwrap_or_else(|_| panic!("{context}: singular transform"));
                assert_eq!(&(&inverse * a) * transform, sage, "{context}");
                assert_eq!(a.is_similar(&sage), Ok(true), "{context}");
            }
            "end" => {}
            other => panic!("unknown record {other}"),
        }
    }
    tally
}

#[test]
fn test_frobenius_form_agrees_with_sage() {
    let tally = |cases, factors, derogatory| Tally {
        cases,
        factors,
        derogatory,
    };
    let found = [
        ("gf2", check_field::<Zp2>("gf2")),
        ("zp7", check_field::<Zp7>("zp7")),
        (
            "goldilocks",
            check_field::<Zp18446744069414584321>("goldilocks"),
        ),
        ("bn254_fr", check_field::<Bn254Fr>("bn254_fr")),
        ("gf13pow4", check_field::<Gf13Pow4>("gf13pow4")),
        ("gf256", check_field::<Gf256>("gf256")),
    ];
    let expected = [
        ("gf2", tally(53, 154, 44)),
        ("zp7", tally(53, 119, 39)),
        ("goldilocks", tally(41, 93, 30)),
        ("bn254_fr", tally(29, 60, 21)),
        ("gf13pow4", tally(35, 81, 25)),
        ("gf256", tally(35, 82, 26)),
    ];
    assert_eq!(found, expected);
}
