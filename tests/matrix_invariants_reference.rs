//! `Matrix`'s characteristic and minimal polynomial, eigenvalues and diagonalizability against
//! SageMath, and against the quotient algebra's own spectral calls.
//!
//! The vectors in `tests/fixtures/linalg/2347-matrix-invariants.txt` come from
//! `tools/reference/2347-matrix-invariants.py`, which also documents the format. CI has no Sage,
//! so the file is committed and this test only reads it.
//!
//! Both polynomials are monic and unique, so they are compared for equality. Eigenvalues come in
//! no fixed order on either side and are compared as sets.

use rand::{rngs::StdRng, SeedableRng};
use zeebra::{
    fields::{Bn254Fr, Gf13Pow4, Gf256, Zp18446744069414584321, Zp2, Zp32003, Zp7},
    grobner::{FglmOptions, QuotientAlgebra, SpectralOptions},
    linalg::Matrix,
    FiniteField, KnownOrder, MonomialOrder, MultivariatePolynomial, Polynomial,
    UnivariatePolynomial,
};

const REFERENCE: &str = include_str!("fixtures/linalg/2347-matrix-invariants.txt");

/// What one field's section of the reference was checked on.
#[derive(Debug, Default, PartialEq, Eq)]
struct Tally {
    cases: usize,
    /// Cases whose minimal polynomial is a proper divisor of the characteristic one.
    derogatory: usize,
    diagonalizable: usize,
    eigenvalues: usize,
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
fn check_field<F: KnownOrder>(name: &str) -> Tally {
    let mut tally = Tally::default();
    let mut rng = StdRng::seed_from_u64(2347);
    let mut in_section = false;
    let mut case = String::new();
    let mut a: Option<Matrix<F>> = None;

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
        let matrix = || a.as_ref().expect("an A record precedes this one");
        match record {
            "case" => case = tokens.next().unwrap().to_string(),
            "A" => {
                tally.cases += 1;
                a = Some(parse_matrix::<F>(tokens));
            }
            "charpoly" => {
                let sage = UnivariatePolynomial::new(&parse_elements::<F>(tokens));
                assert_eq!(matrix().characteristic_polynomial(), Ok(sage), "{context}");
            }
            "minpoly" => {
                let sage = UnivariatePolynomial::new(&parse_elements::<F>(tokens));
                if sage.degree() as usize != matrix().num_rows() {
                    tally.derogatory += 1;
                }
                assert_eq!(matrix().minimal_polynomial(), Ok(sage), "{context}");
            }
            "eigenvalues" => {
                let sage = parse_elements::<F>(tokens);
                let ours = matrix().eigenvalues(&mut rng).unwrap();
                tally.eigenvalues += sage.len();
                assert_eq!(ours.len(), sage.len(), "{context}: {ours:?} and {sage:?}");
                for eigenvalue in &sage {
                    assert!(ours.contains(eigenvalue), "{context}: {eigenvalue} missing");
                }
            }
            "diagonalizable" => {
                let sage = tokens.next() == Some("1");
                if sage {
                    tally.diagonalizable += 1;
                }
                assert_eq!(
                    matrix().is_diagonalizable_over_base(&mut rng),
                    Ok(sage),
                    "{context}"
                );
            }
            "end" => a = None,
            other => panic!("unknown record {other}"),
        }
    }
    tally
}

/// The tallies are pinned so that a section that stops being read, or a generator change that
/// stops producing derogatory or diagonalizable inputs, fails here rather than passing empty.
#[test]
fn test_matrix_invariants_agree_with_sage() {
    let tally = |cases, derogatory, diagonalizable, eigenvalues| Tally {
        cases,
        derogatory,
        diagonalizable,
        eigenvalues,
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
        ("gf2", tally(45, 35, 18, 58)),
        ("zp7", tally(45, 31, 22, 63)),
        ("goldilocks", tally(35, 24, 20, 57)),
        ("bn254_fr", tally(25, 16, 15, 40)),
        ("gf13pow4", tally(30, 20, 16, 38)),
        ("gf256", tally(30, 19, 17, 56)),
    ];
    assert_eq!(found, expected);
}

/// The multiplication operators of a quotient algebra, exported as dense matrices, have the
/// minimal and characteristic polynomials the algebra reports for them (#686). The algebra finds
/// the first by a Krylov dependence from the class of 1 and the second by Berkowitz's algorithm,
/// so neither shares a step with `Matrix`.
#[test]
fn test_quotient_operators_agree_with_the_quotient_algebra() {
    fn check<F: FiniteField>(generators: &[&str], dimension: usize) {
        let basis: Vec<MultivariatePolynomial<3, F>> = generators
            .iter()
            .map(|s| MultivariatePolynomial::parse(s, ["x", "y", "z"]).unwrap())
            .collect();
        let algebra = QuotientAlgebra::new(
            &basis,
            MonomialOrder::GradedReverseLexicographic,
            &FglmOptions::default(),
        )
        .unwrap();
        let d = algebra.dimension();
        assert_eq!(d, dimension);
        let options = SpectralOptions::default();

        for variable in 0..3 {
            let operator = algebra.operator(variable);
            let mut dense = Matrix::<F>::zero(d, d);
            for j in 0..d {
                for (i, c) in operator.column(j).into_iter().enumerate() {
                    dense[[i, j]] = c;
                }
            }
            let (minimal, _) = algebra
                .variable_minimal_polynomial(variable, &options)
                .unwrap();
            let (characteristic, _) = algebra
                .variable_characteristic_polynomial(variable, &options)
                .unwrap();
            assert_eq!(dense.minimal_polynomial(), Ok(minimal), "x_{variable}");
            assert_eq!(
                dense.characteristic_polynomial(),
                Ok(characteristic),
                "x_{variable}"
            );
        }
    }

    // Monomial and binomial leading terms, so each list is its own Gröbner basis under grevlex:
    // the leading monomials are pairwise coprime powers of the variables. The first has
    // nilpotents and the last two are radical or not depending on the characteristic.
    let systems: [(&[&str], usize); 3] = [
        (&["x^2", "y^3", "z^2"], 12),
        (&["x^3 - x", "y^2 - 2", "z^2 - z"], 12),
        (&["x^2 - y", "y^2 - 1", "z^3 - z - 1"], 12),
    ];
    for (generators, dimension) in systems {
        check::<Zp2>(generators, dimension);
        check::<Zp32003>(generators, dimension);
        check::<Gf256>(generators, dimension);
        check::<Bn254Fr>(generators, dimension);
    }
}
