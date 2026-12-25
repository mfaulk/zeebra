//! The Rust half of the Python bindings' agreement check (#1344).
//!
//! `bindings/python/tests/agreement/<case>.ms` is a system and `<case>.answer` its reduced grevlex
//! basis, one polynomial a line, then a blank line and its points. This test holds the recorded
//! answer to the Rust API, and `bindings/python/tests/test_zeebra.py` holds the Python package to
//! the same file. To write a new case, run with `ZEEBRA_WRITE_AGREEMENT=1` and review the diff.
//!
//! `<case>.ideal` is the input of the ideal operations (#2360): the variables, the modulus, then
//! `ideal`, `by`, `second` and `polynomial` lines. Its `.answer` is one `name: value` line for each
//! operation, everything under grevlex.

use std::path::Path;

use zeebra::fields::{Bn254Fr, Zp13, Zp18446744069414584321, Zp2, Zp32003};
use zeebra::grobner::{
    classify_ideal, differential::polynomial_to_string, f4, ideal_quotient, intersect,
    is_grobner_basis, krull_dimension, saturate, solve, F4Options, HilbertSeries, IdealClass,
};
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

    hold(&root, case, &answer);
}

/// Hold the recorded answer of `case` to `answer`, or record it.
fn hold(root: &Path, case: &str, answer: &str) {
    let path = root.join(format!("{case}.answer"));
    if std::env::var_os("ZEEBRA_WRITE_AGREEMENT").is_some() {
        std::fs::write(&path, answer).unwrap();
    }
    let recorded = std::fs::read_to_string(&path).expect("the case's recorded answer");
    assert_eq!(recorded, answer, "{case}");
}

/// The ideal operations on `<case>.ideal`. `M` is `N + 1`.
fn check_ideal<const N: usize, const M: usize, F: KnownOrder>(case: &str) {
    let order = MonomialOrder::GradedReverseLexicographic;
    let options = F4Options::default();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("bindings/python/tests/agreement");
    let text = std::fs::read_to_string(root.join(format!("{case}.ideal"))).expect("the case");
    let mut lines = text.lines();
    let names: Vec<&str> = lines.next().unwrap().split(',').collect();
    let names: [&str; N] = names.try_into().unwrap();
    let modulus = BigUInt::new(F::order_limbs()).to_dec_str();
    assert_eq!(lines.next(), Some(modulus.as_str()), "the case's modulus");
    let mut field = |name: &str| -> Vec<MultivariatePolynomial<N, F>> {
        let line = lines.next().unwrap().strip_prefix(name).unwrap();
        let line = line.strip_prefix(": ").unwrap();
        line.split(", ")
            .map(|g| MultivariatePolynomial::parse(g, names).unwrap())
            .collect()
    };
    let ideal = field("ideal");
    let by = field("by").remove(0);
    let second = field("second");
    let polynomial = field("polynomial").remove(0);

    let show = |p: &MultivariatePolynomial<N, F>| polynomial_to_string(p, &names, order);
    let shown = |basis: &[MultivariatePolynomial<N, F>]| {
        let mut basis: Vec<String> = basis.iter().map(show).collect();
        basis.sort();
        basis.join(", ")
    };
    let integers = |values: &[i128]| {
        let values: Vec<String> = values.iter().map(i128::to_string).collect();
        values.join(",")
    };
    let optional = |value: Option<usize>| value.map_or("none".to_string(), |d| d.to_string());

    let basis = f4(&ideal, order).unwrap();
    let series = HilbertSeries::of_basis(&basis, order).unwrap();
    let reduced = series.reduced().unwrap();
    let coefficients: Vec<String> = series
        .hilbert_polynomial()
        .unwrap()
        .coefficients()
        .iter()
        .map(|(numerator, denominator)| format!("{numerator}/{denominator}"))
        .collect();
    let class = match classify_ideal(&basis, order) {
        IdealClass::Unit => "unit",
        IdealClass::ZeroDimensional => "zero_dimensional",
        IdealClass::PositiveDimensional => "positive_dimensional",
    };
    let rows = [
        (
            "saturate",
            shown(&saturate::<N, M, F>(&ideal, &by, order, &options).unwrap()),
        ),
        (
            "ideal_quotient",
            shown(&ideal_quotient::<N, M, F>(&ideal, &by, order, &options).unwrap()),
        ),
        (
            "intersect",
            shown(&intersect::<N, M, F>(&ideal, &second, order, &options).unwrap()),
        ),
        ("krull_dimension", optional(krull_dimension(&basis, order))),
        ("classify_ideal", class.to_string()),
        ("hilbert_series", series.to_string()),
        ("hilbert_numerator", integers(series.numerator())),
        ("hilbert_values", integers(&series.values(8).unwrap())),
        (
            "hilbert_reduced",
            format!(
                "{} / {}",
                integers(reduced.numerator()),
                reduced.pole_order()
            ),
        ),
        ("hilbert_dimension", optional(series.dimension().unwrap())),
        ("hilbert_degree", series.degree().unwrap().to_string()),
        ("hilbert_polynomial", coefficients.join(",")),
        (
            "index_of_regularity",
            series.index_of_regularity().unwrap().to_string(),
        ),
        ("normal_form", show(&polynomial.normal_form(&ideal, order))),
        (
            "normal_form_by_basis",
            show(&polynomial.normal_form(&basis, order)),
        ),
        (
            "is_groebner_basis",
            is_grobner_basis(&ideal, order).to_string(),
        ),
    ];
    let answer: String = rows
        .iter()
        .map(|(name, value)| format!("{name}: {value}\n"))
        .collect();
    hold(&root, case, &answer);
}

#[test]
fn test_the_recorded_answers_are_the_rust_apis() {
    check::<2, Zp13>("quickstart");
    check::<3, Bn254Fr>("bn254");
}

#[test]
fn test_the_recorded_ideal_operations_are_the_rust_apis() {
    check_ideal::<2, 3, Zp13>("line-and-point");
    check_ideal::<2, 3, Zp13>("unit");
    check_ideal::<3, 4, Zp2>("gf2");
    check_ideal::<4, 5, Zp32003>("twisted-cubic");
    check_ideal::<3, 4, Zp18446744069414584321>("goldilocks");
    check_ideal::<3, 4, Bn254Fr>("bn254-points");
}
