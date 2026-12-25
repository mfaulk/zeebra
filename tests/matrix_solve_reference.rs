//! `Matrix`'s rank profile, kernels, row and column space and `solve` against SageMath.
//!
//! The vectors in `tests/fixtures/linalg/2346-matrix-solve.txt` come from
//! `tools/reference/2346-matrix-solve.py`, which also documents the format. CI has no Sage, so
//! the file is committed and this test only reads it.
//!
//! A reduced echelon basis of a subspace is unique, so the subspaces are compared for equality.
//! A solution of an underdetermined system is not: Sage's is checked to solve the system in
//! Zeebra's arithmetic, as Zeebra's own is, and the two are required to be equal only where the
//! solution is unique.

use zeebra::{
    fields::{Bn254Fr, Gf13Pow4, Gf256, Zp18446744069414584321, Zp2, Zp7},
    linalg::{LinearSolution, Matrix, Vector},
    FiniteField,
};

const REFERENCE: &str = include_str!("fixtures/linalg/2346-matrix-solve.txt");

/// What one field's section of the reference was checked on.
#[derive(Debug, Default, PartialEq, Eq)]
struct Tally {
    cases: usize,
    rank_deficient: usize,
    solves: usize,
    inconsistent: usize,
    affine: usize,
}

fn parse_matrix<'a, F: FiniteField>(mut tokens: impl Iterator<Item = &'a str>) -> Matrix<F> {
    let mut dimension = || -> usize { tokens.next().unwrap().parse().unwrap() };
    let (num_rows, num_columns) = (dimension(), dimension());
    let elements: Vec<F> = tokens
        .map(|token| F::from_str(token).unwrap_or_else(|_| panic!("bad element {token}")))
        .collect();
    Matrix::new(num_rows, num_columns, &elements)
}

fn column<F: FiniteField>(m: &Matrix<F>, j: usize) -> Vector<F> {
    Vector::new(&m.column(j).copied().collect::<Vec<F>>())
}

/// Check one right-hand side against Sage's answer, `None` for a system Sage found inconsistent.
fn check_solve<F: FiniteField>(
    a: &Matrix<F>,
    b: &Matrix<F>,
    sage: Option<&Matrix<F>>,
    tally: &mut Tally,
    context: &str,
) {
    tally.solves += 1;
    let ours = a.solve(b).unwrap();
    match (&ours, sage) {
        (LinearSolution::Inconsistent, None) => tally.inconsistent += 1,
        (LinearSolution::Unique(x), Some(sage)) => {
            assert_eq!(x, sage, "{context}: unique solution");
            assert_eq!(&(a * x), b, "{context}");
        }
        (LinearSolution::Affine { particular, kernel }, Some(sage)) => {
            tally.affine += 1;
            assert_eq!(&(a * particular), b, "{context}: Zeebra's solution");
            assert_eq!(&(a * sage), b, "{context}: Sage's solution");
            assert_eq!(kernel, &a.right_kernel(), "{context}");
        }
        (ours, sage) => panic!("{context}: Zeebra found {ours:?}, Sage {sage:?}"),
    }

    // A single right-hand side is also solved as a `Vector`, and must say the same.
    if b.num_columns() == 1 {
        let as_vector = a.solve(&column(b, 0)).unwrap();
        match (&as_vector, &ours) {
            (LinearSolution::Inconsistent, LinearSolution::Inconsistent) => {}
            (LinearSolution::Unique(v), LinearSolution::Unique(x)) => {
                assert_eq!(v, &column(x, 0), "{context}");
            }
            (
                LinearSolution::Affine {
                    particular: v,
                    kernel: k,
                },
                LinearSolution::Affine {
                    particular: x,
                    kernel: l,
                },
            ) => {
                assert_eq!(v, &column(x, 0), "{context}");
                assert_eq!(k, l, "{context}");
            }
            (v, x) => panic!("{context}: vector solve {v:?}, matrix solve {x:?}"),
        }
    }
}

/// Check every case of the section `field <name>`.
fn check_field<F: FiniteField>(name: &str) -> Tally {
    let mut tally = Tally::default();
    let mut in_section = false;
    let mut case = String::new();
    let mut a: Option<Matrix<F>> = None;
    let mut rhs: Option<Matrix<F>> = None;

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
                let parsed = parse_matrix::<F>(tokens);
                tally.cases += 1;
                if parsed.rank() < parsed.num_rows().min(parsed.num_columns()) {
                    tally.rank_deficient += 1;
                }
                a = Some(parsed);
            }
            "pivots" => {
                let pivots: Vec<usize> = tokens.map(|t| t.parse().unwrap()).collect();
                assert_eq!(matrix().rank_profile(), pivots, "{context}");
                assert_eq!(matrix().rank(), pivots.len(), "{context}");
            }
            "right_kernel" => {
                assert_eq!(matrix().right_kernel(), parse_matrix(tokens), "{context}")
            }
            "left_kernel" => assert_eq!(matrix().left_kernel(), parse_matrix(tokens), "{context}"),
            "row_space" => assert_eq!(matrix().row_space(), parse_matrix(tokens), "{context}"),
            "column_space" => {
                assert_eq!(matrix().column_space(), parse_matrix(tokens), "{context}")
            }
            "rhs" => rhs = Some(parse_matrix(tokens)),
            "sol" => {
                let b = rhs.take().expect("an rhs record precedes each sol record");
                let mut rest = tokens.peekable();
                let sage = (rest.peek() != Some(&"inconsistent")).then(|| parse_matrix::<F>(rest));
                check_solve(matrix(), &b, sage.as_ref(), &mut tally, &context);
            }
            "end" => a = None,
            other => panic!("unknown record {other}"),
        }
    }
    tally
}

/// The tallies are pinned so that a section that stops being read, or a generator change that
/// stops producing rank-deficient or inconsistent inputs, fails here rather than passing empty.
#[test]
fn test_matrix_subspaces_and_solve_agree_with_sage() {
    let tally = |cases, rank_deficient, solves, inconsistent, affine| Tally {
        cases,
        rank_deficient,
        solves,
        inconsistent,
        affine,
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
        ("gf2", tally(20, 12, 80, 22, 44)),
        ("zp7", tally(20, 11, 80, 22, 38)),
        ("goldilocks", tally(16, 7, 64, 20, 22)),
        ("bn254_fr", tally(12, 5, 48, 12, 18)),
        ("gf13pow4", tally(16, 7, 64, 20, 26)),
        ("gf256", tally(16, 7, 64, 20, 26)),
    ];
    assert_eq!(found, expected);
}
