//! The Rust half of the Python bindings' agreement check (#1344).
//!
//! `bindings/python/tests/agreement/<case>.ms` is a system and `<case>.answer` its reduced grevlex
//! basis, one polynomial a line, then a blank line and its points. This test holds the recorded
//! answer to the Rust API, and `bindings/python/tests/test_zeebra.py` holds the Python package to
//! the same file. To write a new case, run with `ZEEBRA_WRITE_AGREEMENT=1` and review the diff.

use std::path::Path;

use zeebra::fields::{Bn254Fr, Zp13};
use zeebra::grobner::{differential::polynomial_to_string, f4, solve};
use zeebra::integers::big_uint::BigUInt;
use zeebra::{KnownOrder, MonomialOrder, MultivariatePolynomial};

fn check<const N: usize, F: KnownOrder>(case: &str) {
    let order = MonomialOrder::GradedReverseLexicographic;
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("bindings/python/tests/agreement");
    let text = std::fs::read_to_string(root.join(format!("{case}.ms"))).expect("the case's system");
    let mut lines = text.lines();
    let names: Vec<&str> = lines.next().unwrap().split(',').collect();
    let names: [&str; N] = names.try_into().unwrap();
    let modulus = BigUInt::new(F::order_limbs()).to_dec_str();
    assert_eq!(lines.next(), Some(modulus.as_str()), "the case's modulus");
    let system: Vec<MultivariatePolynomial<N, F>> = lines
        .collect::<String>()
        .split(',')
        .map(|g| MultivariatePolynomial::parse(g, names).unwrap())
        .collect();

    let mut basis: Vec<String> = f4(&system, order)
        .unwrap()
        .iter()
        .map(|p| polynomial_to_string(p, &names, order))
        .collect();
    basis.sort();
    let mut points: Vec<String> = solve(&system, &mut rand::rngs::OsRng)
        .iter()
        .map(|point| point.map(|v| v.to_string()).join(","))
        .collect();
    points.sort();
    let answer = format!("{}\n\n{}\n", basis.join("\n"), points.join("\n"));

    let path = root.join(format!("{case}.answer"));
    if std::env::var_os("ZEEBRA_WRITE_AGREEMENT").is_some() {
        std::fs::write(&path, &answer).unwrap();
    }
    let recorded = std::fs::read_to_string(&path).expect("the case's recorded answer");
    assert_eq!(recorded, answer, "{case}");
}

#[test]
fn test_the_recorded_answers_are_the_rust_apis() {
    check::<2, Zp13>("quickstart");
    check::<3, Bn254Fr>("bn254");
}
