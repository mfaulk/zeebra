//! The Rust half of the Python bindings' agreement check (#1344).
//!
//! `bindings/python/tests/agreement/<case>.ms` is a system and `<case>.answer` its reduced grevlex
//! basis, one polynomial a line, then a blank line and its points. This test holds the recorded
//! answer to the Rust API, and `bindings/python/tests/test_zeebra.py` holds the Python package to
//! the same file. To write a new case, run with `ZEEBRA_WRITE_AGREEMENT=1` and review the diff.
//!
//! `<case>.ideal` is the input of the ideal operations (#2360, #2384): the variables, the modulus,
//! then `ideal`, `by`, `second`, `polynomial`, `eliminate` and `exponent` lines. Its `.answer` is
//! one `name: value` line for each operation, everything under grevlex.

use std::path::Path;

use zeebra::fields::{Bn254Fr, Zp13, Zp18446744069414584321, Zp2, Zp32003};
use zeebra::grobner::{
    affine_hilbert_series, classify_ideal, differential::polynomial_to_string, eliminate, f4,
    ideal_contains, ideal_power, ideal_product, ideal_quotient, ideal_sum, ideals_equal, intersect,
    is_grobner_basis, is_proper, is_radical_zero_dimensional, is_subideal, krull_dimension,
    radical_contains, radical_zero_dimensional, saturate, solve, F4Options, HilbertSeries,
    IdealClass, RadicalError, RadicalOptions,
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

/// The ideal operations on `<case>.ideal`. `M` is `N + 1`, and `K` is the number of variables the
/// case's `eliminate` line leaves.
fn check_ideal<const N: usize, const M: usize, const K: usize, F: KnownOrder>(case: &str) {
    let order = MonomialOrder::GradedReverseLexicographic;
    let options = F4Options::default();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("bindings/python/tests/agreement");
    let text = std::fs::read_to_string(root.join(format!("{case}.ideal"))).expect("the case");
    let mut lines = text.lines();
    let names: Vec<&str> = lines.next().unwrap().split(',').collect();
    let names: [&str; N] = names.try_into().unwrap();
    let modulus = BigUInt::new(F::order_limbs()).to_dec_str();
    assert_eq!(lines.next(), Some(modulus.as_str()), "the case's modulus");
    let mut values = |name: &str| -> Vec<&str> {
        let line = lines.next().unwrap().strip_prefix(name).unwrap();
        line.strip_prefix(": ").unwrap().split(", ").collect()
    };
    let parsed = |texts: Vec<&str>| -> Vec<MultivariatePolynomial<N, F>> {
        texts
            .iter()
            .map(|g| MultivariatePolynomial::parse(g, names).unwrap())
            .collect()
    };
    let ideal = parsed(values("ideal"));
    let by = parsed(values("by")).remove(0);
    let second = parsed(values("second"));
    let polynomial = parsed(values("polynomial")).remove(0);
    let eliminated: Vec<usize> = values("eliminate")
        .iter()
        .map(|name| names.iter().position(|declared| declared == name).unwrap())
        .collect();
    let exponent: u32 = values("exponent")[0].parse().unwrap();

    let show = |p: &MultivariatePolynomial<N, F>| polynomial_to_string(p, &names, order);
    // The empty basis, of the zero ideal, is written as its generator.
    let listed = |mut basis: Vec<String>| match basis.len() {
        0 => "0".to_string(),
        _ => {
            basis.sort();
            basis.join(", ")
        }
    };
    let shown = |basis: &[MultivariatePolynomial<N, F>]| listed(basis.iter().map(show).collect());
    let integers = |values: &[i128]| {
        let values: Vec<String> = values.iter().map(i128::to_string).collect();
        values.join(",")
    };
    let optional = |value: Option<usize>| value.map_or("none".to_string(), |d| d.to_string());

    let basis = f4(&ideal, order).unwrap();
    let series = HilbertSeries::of_basis(&basis, order).unwrap();
    let reduced = series.reduced().unwrap();
    let fractions = |series: &HilbertSeries| {
        let coefficients: Vec<String> = series
            .hilbert_polynomial()
            .unwrap()
            .coefficients()
            .iter()
            .map(|(numerator, denominator)| format!("{numerator}/{denominator}"))
            .collect();
        coefficients.join(",")
    };
    let affine = affine_hilbert_series(&basis, order).unwrap();

    let remaining: Vec<&str> = (0..N)
        .filter(|variable| !eliminated.contains(variable))
        .map(|variable| names[variable])
        .collect();
    let kept = eliminate::<N, K, F>(&ideal, &eliminated, order, &options).unwrap();
    let kept = kept
        .iter()
        .map(|p| polynomial_to_string(p, &remaining, order))
        .collect();
    let limits = RadicalOptions::default();
    let positive = "positive_dimensional".to_string();
    let radical = match radical_zero_dimensional(&ideal, order, &limits) {
        Ok(radical) => shown(&radical),
        Err(RadicalError::PositiveDimensional) => positive.clone(),
        Err(error) => panic!("{case}: {error}"),
    };
    let is_radical = match is_radical_zero_dimensional(&ideal, &limits) {
        Ok(is_radical) => is_radical.to_string(),
        Err(RadicalError::PositiveDimensional) => positive,
        Err(error) => panic!("{case}: {error}"),
    };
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
        ("hilbert_polynomial", fractions(&series)),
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
        ("eliminate", listed(kept)),
        (
            "ideal_contains",
            ideal_contains(&ideal, &polynomial, &options)
                .unwrap()
                .to_string(),
        ),
        (
            "radical_contains",
            radical_contains::<N, M, F>(&ideal, &by, &options)
                .unwrap()
                .to_string(),
        ),
        (
            "is_subideal",
            is_subideal(&ideal, &second, &options).unwrap().to_string(),
        ),
        (
            "ideals_equal",
            ideals_equal(&ideal, &second, &options).unwrap().to_string(),
        ),
        (
            "is_proper",
            is_proper(&ideal, &options).unwrap().to_string(),
        ),
        (
            "ideal_sum",
            shown(&ideal_sum(&ideal, &second, order, &options).unwrap()),
        ),
        (
            "ideal_product",
            shown(&ideal_product(&ideal, &second, order, &options).unwrap()),
        ),
        (
            "ideal_power",
            shown(&ideal_power(&ideal, exponent, order, &options).unwrap()),
        ),
        ("radical", radical),
        ("is_radical", is_radical),
        ("affine_hilbert_series", affine.to_string()),
        ("affine_hilbert_numerator", integers(affine.numerator())),
        ("affine_hilbert_variables", affine.variables().to_string()),
        (
            "affine_hilbert_values",
            integers(&affine.values(8).unwrap()),
        ),
        (
            "affine_hilbert_dimension",
            optional(affine.dimension().unwrap()),
        ),
        (
            "affine_hilbert_degree",
            affine.degree().unwrap().to_string(),
        ),
        ("affine_hilbert_polynomial", fractions(&affine)),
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
    check_ideal::<2, 3, 1, Zp13>("line-and-point");
    check_ideal::<2, 3, 0, Zp13>("unit");
    check_ideal::<3, 4, 2, Zp2>("gf2");
    check_ideal::<2, 3, 1, Zp2>("fat-point");
    check_ideal::<4, 5, 3, Zp32003>("twisted-cubic");
    check_ideal::<3, 4, 2, Zp32003>("double-points");
    check_ideal::<3, 4, 2, Zp18446744069414584321>("goldilocks");
    check_ideal::<3, 4, 1, Bn254Fr>("bn254-points");
}
