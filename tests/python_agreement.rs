//! The Rust half of the Python bindings' agreement check (#1344).
//!
//! `bindings/python/tests/agreement/<case>.ms` is a system and `<case>.answer` its reduced grevlex
//! basis, one polynomial a line, then a blank line and its points. This test holds the recorded
//! answer to the Rust API, and `bindings/python/tests/test_zeebra.py` holds the Python package to
//! the same file. To write a new case, run with `ZEEBRA_WRITE_AGREEMENT=1` and review the diff.
//!
//! `<case>.ideal` is the input of the ideal operations (#2360, #2384, #2389): the variables, the modulus,
//! then `ideal`, `by`, `second`, `polynomial`, `eliminate` and `exponent` lines. Its `.answer` is
//! one `name: value` line for each operation, everything under grevlex. A primary component is
//! `primary | prime | multiplicity | residue degree`; components and primes are separated by `; `
//! and stand in the library's order.
//!
//! `<case>.algebra` is the input of the field, polynomial and matrix operations (#2361): the
//! modulus, then the elements `a` and `b`, an `exponent`, a `root` degree, the polynomials `f` and
//! `g` as coefficients lowest degree first, the `points`, and a `matrix` and a `rhs` as
//! `<rows>x<columns>: <entries by rows>`. Its `.algebra.answer` has one line for each operation.
//! A set of elements or of factors is written sorted as text.

use std::path::Path;

use zeebra::fields::{
    all_nth_roots, discrete_log, is_primitive, legendre_symbol, multiplicative_order, Bls12_381Fr,
    Bn254Fr, DiscreteLog, DiscreteLogBudget, MultiplicativeOrderError, NthRootError, Zp13,
    Zp18446744069414584321, Zp2, Zp2147483647, Zp32003,
};
use zeebra::grobner::{
    affine_hilbert_series, classify_ideal, differential::polynomial_to_string, eliminate, f4,
    ideal_contains, ideal_power, ideal_product, ideal_quotient, ideal_sum, ideals_equal, intersect,
    is_grobner_basis, is_proper, is_radical_zero_dimensional, is_subideal, krull_dimension,
    minimal_primes_zero_dimensional, primary_decomposition_zero_dimensional, radical_contains,
    radical_zero_dimensional, saturate, solve, F4Options, HilbertSeries, IdealClass, PrimaryError,
    PrimaryOptions, RadicalError, RadicalOptions,
};
use zeebra::integers::big_uint::BigUInt;
use zeebra::linalg::{Error as MatrixError, LinearSolution, Matrix};
use zeebra::{
    cyclotomic_polynomial, discriminant, factorize, first_irreducible, gcd, inverse_mod,
    is_irreducible, is_squarefree, lagrange_interpolate, lcm, multipoint_evaluate,
    pow_mod_limbs_unstable, resultant, roots, xgcd, KnownOrder, MonomialOrder,
    MultivariatePolynomial, Polynomial, UnivariatePolynomial,
};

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
    // The unit ideal has no component and no prime.
    let several = |parts: Vec<String>| match parts.len() {
        0 => "none".to_string(),
        _ => parts.join("; "),
    };
    let draws = PrimaryOptions::default();
    let mut rng = rand::rngs::OsRng;
    let primary = match primary_decomposition_zero_dimensional(&ideal, order, &mut rng, &draws) {
        Ok(found) => several(
            found
                .components
                .iter()
                .map(|c| {
                    format!(
                        "{} | {} | {} | {}",
                        shown(&c.primary),
                        shown(&c.prime),
                        c.multiplicity,
                        c.residue_degree
                    )
                })
                .collect(),
        ),
        Err(PrimaryError::PositiveDimensional) => positive.clone(),
        Err(error) => panic!("{case}: {error}"),
    };
    let primes = match minimal_primes_zero_dimensional(&ideal, order, &mut rng, &draws) {
        Ok(primes) => several(primes.iter().map(|prime| shown(prime)).collect()),
        Err(PrimaryError::PositiveDimensional) => positive.clone(),
        Err(error) => panic!("{case}: {error}"),
    };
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
        ("primary_decomposition", primary),
        ("minimal_primes", primes),
    ];
    let answer: String = rows
        .iter()
        .map(|(name, value)| format!("{name}: {value}\n"))
        .collect();
    hold(&root, case, &answer);
}

/// The field, polynomial and matrix operations on `<case>.algebra`.
fn check_algebra<F: KnownOrder>(case: &str) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("bindings/python/tests/agreement");
    let text = std::fs::read_to_string(root.join(format!("{case}.algebra"))).expect("the case");
    let mut lines = text.lines();
    let modulus = BigUInt::new(F::order_limbs()).to_dec_str();
    assert_eq!(lines.next(), Some(modulus.as_str()), "the case's modulus");
    let mut value = |name: &str| -> &str {
        let line = lines.next().unwrap().strip_prefix(name).unwrap();
        line.strip_prefix(": ").unwrap()
    };
    let elements = |text: &str| -> Vec<F> {
        let texts = text.split(',').filter(|entry| !entry.is_empty());
        texts.map(|entry| F::from_str(entry).unwrap()).collect()
    };
    let matrix = |text: &str| -> Matrix<F> {
        let (shape, entries) = text.split_once(": ").unwrap();
        let (rows, columns) = shape.split_once('x').unwrap();
        Matrix::new(
            rows.parse().unwrap(),
            columns.parse().unwrap(),
            &elements(entries),
        )
    };
    let a = elements(value("a"))[0];
    let b = elements(value("b"))[0];
    let exponent = BigUInt::from_dec_str(value("exponent")).unwrap();
    let degree: u64 = value("root").parse().unwrap();
    let f = UnivariatePolynomial::new(&elements(value("f")));
    let g = UnivariatePolynomial::new(&elements(value("g")));
    let points = elements(value("points"));
    let m = matrix(value("matrix"));
    let rhs = matrix(value("rhs"));

    let joined = |elements: &[F]| {
        let texts: Vec<String> = elements.iter().map(F::to_string).collect();
        texts.join(",")
    };
    // A set of elements: sorted as text, and `none` when empty.
    let set = |elements: &[F]| {
        let mut texts: Vec<String> = elements.iter().map(F::to_string).collect();
        texts.sort();
        texts.dedup();
        match texts.len() {
            0 => "none".to_string(),
            _ => texts.join(","),
        }
    };
    let poly = |p: &UnivariatePolynomial<F>| joined(p.coefficients());
    let flat = |m: &Matrix<F>| {
        format!(
            "{}x{}: {}",
            m.num_rows(),
            m.num_columns(),
            joined(m.elements())
        )
    };
    let budget = DiscreteLogBudget::default();
    let mut rng = rand::rngs::OsRng;

    let order = match multiplicative_order(&a, &budget.factoring, &mut rng) {
        Ok(order) => order.to_dec_str(),
        Err(MultiplicativeOrderError::IncompleteFactorization { .. }) => "budget".to_string(),
        Err(error) => panic!("{case}: {error}"),
    };
    let primitive = match is_primitive(&a, &budget.factoring, &mut rng) {
        Ok(primitive) => primitive.to_string(),
        Err(_) => "budget".to_string(),
    };
    let power = a.pow_limbs(exponent.as_le_words());
    let log = match discrete_log(&a, &power, &budget, &mut rng) {
        DiscreteLog::Log(x) => x.to_dec_str(),
        DiscreteLog::NotInSubgroup => panic!("{case}: a power of a is in its subgroup"),
        DiscreteLog::BudgetExceeded { .. } => "budget".to_string(),
    };
    let nth_roots = match all_nth_roots(&a.pow(u128::from(degree)), degree, 64, &budget, &mut rng) {
        Ok(roots) => set(&roots),
        Err(NthRootError::ZeroDegree) => panic!("{case}: the root degree is zero"),
        Err(_) => "budget".to_string(),
    };
    let sqrt = match a.sqrt(&mut rng) {
        Some(root) => set(&[root, -root]),
        None => "none".to_string(),
    };

    let product = &f * &g;
    let (quotient, remainder) = f.div_with_remainder(&g);
    let (d, u, v) = xgcd(&f, &g);
    let mut factors: Vec<String> = factorize(&product, &mut rng)
        .iter()
        .map(|(factor, multiplicity)| format!("{}^{multiplicity}", poly(factor)))
        .collect();
    factors.sort();
    let values = multipoint_evaluate(&f, &points);
    let through = lagrange_interpolate(points.iter().copied().zip(values.clone()).collect());
    let inverse = inverse_mod(&g, &f).map_or("none".to_string(), |inverse| poly(&inverse));

    let solution = match m.solve(&rhs).unwrap() {
        LinearSolution::Unique(x) | LinearSolution::Affine { particular: x, .. } => flat(&x),
        LinearSolution::Inconsistent => "inconsistent".to_string(),
    };
    let matrix_inverse = match m.inverse() {
        Ok(inverse) => flat(&inverse),
        Err(MatrixError::NotInvertible) => "singular".to_string(),
        Err(error) => panic!("{case}: {error}"),
    };
    let square = &m * &m;

    let rows = [
        ("add", (a + b).to_string()),
        ("sub", (a - b).to_string()),
        ("mul", (a * b).to_string()),
        ("div", (a / b).to_string()),
        ("neg", (-a).to_string()),
        ("inverse", a.inverse().to_string()),
        ("pow", power.to_string()),
        ("is_square", (legendre_symbol(&a) >= 0).to_string()),
        ("sqrt", sqrt),
        ("multiplicative_order", order),
        ("is_primitive", primitive),
        ("log", log),
        ("nth_roots", nth_roots),
        ("poly_add", poly(&(&f + &g))),
        ("poly_sub", poly(&(&f - &g))),
        ("poly_mul", poly(&product)),
        ("poly_quotient", poly(&quotient)),
        ("poly_remainder", poly(&remainder)),
        ("poly_gcd", poly(&gcd(&f, &g))),
        ("poly_lcm", poly(&lcm(&f, &g))),
        (
            "poly_xgcd",
            format!("{} | {} | {}", poly(&d), poly(&u), poly(&v)),
        ),
        ("poly_factor", factors.join("; ")),
        ("poly_roots", set(&roots(&product, &mut rng))),
        ("poly_evaluate", joined(&values)),
        ("poly_interpolate", poly(&through)),
        ("poly_is_irreducible", is_irreducible(&f).to_string()),
        ("poly_is_squarefree", is_squarefree(&product).to_string()),
        ("poly_resultant", resultant(&f, &g).to_string()),
        ("poly_discriminant", discriminant(&f).to_string()),
        ("poly_inverse_mod", inverse),
        (
            "poly_pow_mod",
            poly(&pow_mod_limbs_unstable(&g, exponent.as_le_words(), &f)),
        ),
        (
            "poly_irreducible",
            poly(&first_irreducible::<F>(f.degree()).unwrap()),
        ),
        (
            "poly_cyclotomic",
            poly(&cyclotomic_polynomial::<F>(12).unwrap()),
        ),
        ("matrix_rank", m.rank().to_string()),
        ("matrix_det", m.determinant().unwrap().to_string()),
        ("matrix_inverse", matrix_inverse),
        ("matrix_kernel", flat(&m.right_kernel())),
        ("matrix_left_kernel", flat(&m.left_kernel())),
        ("matrix_row_space", flat(&m.row_space())),
        ("matrix_column_space", flat(&m.column_space())),
        ("matrix_solve", solution),
        (
            "matrix_charpoly",
            poly(&m.characteristic_polynomial().unwrap()),
        ),
        ("matrix_minpoly", poly(&m.minimal_polynomial().unwrap())),
        ("matrix_eigenvalues", set(&m.eigenvalues(&mut rng).unwrap())),
        ("matrix_square", flat(&square)),
        ("matrix_pow", flat(&m.pow(5).unwrap())),
        ("matrix_sum", flat(&(&m + &square))),
    ];
    let answer: String = rows
        .iter()
        .map(|(name, value)| format!("{name}: {value}\n"))
        .collect();
    hold(&root, &format!("{case}.algebra"), &answer);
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
    check_ideal::<2, 3, 1, Zp13>("conjugate-points");
    check_ideal::<3, 4, 2, Zp18446744069414584321>("goldilocks-points");
}

#[test]
fn test_the_recorded_algebra_is_the_rust_apis() {
    check_algebra::<Zp2>("gf2");
    check_algebra::<Zp13>("gf13");
    check_algebra::<Zp2147483647>("m31");
    check_algebra::<Zp18446744069414584321>("goldilocks");
    check_algebra::<Bn254Fr>("bn254");
    check_algebra::<Bls12_381Fr>("bls12-381");
}
