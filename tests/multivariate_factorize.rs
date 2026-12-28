//! Factoring multivariate polynomials through the public interface: fixed cases, every
//! polynomial of a small degree over GF(2) and GF(3), random products over every field type,
//! `is_absolutely_irreducible`, and the SageMath reference of #2352.
//!
//! These were unit tests of `src/poly/multivariate/factorize.rs`. They are here so that the
//! field types they factor over are compiled into this binary and not into the library's own
//! test binary, whose size the hosted runner and the macOS linker both set a limit on (#2167).
//! The tests that reach inside the factorization stay beside it.

use rand::{prelude::StdRng, Rng, SeedableRng};
use zeebra::{
    fields::{
        Bn254Fr, Gf13Pow4, Gf256, PrimeFieldElement32, Zp13, Zp18446744069414584321, Zp2, Zp32003,
        Zp7,
    },
    FactorizeBudget, FactorizeRoute, FiniteField, KnownOrder, Monomial, MonomialOrder,
    MultivariateFactorization, MultivariateFactorizeError,
    MultivariatePolynomial as SparseMultiPoly, UnivariatePolynomial,
};

type Zp3 = PrimeFieldElement32<3>;

type Zp5 = PrimeFieldElement32<5>;

const REFERENCE: &str = include_str!("fixtures/poly/2352-multivariate-factor.txt");

fn rng() -> StdRng {
    StdRng::seed_from_u64(0x2352)
}

/// A polynomial from an expression in `x`, `y`, `z` and `w` with integers, `+`, `-`, `*`, `^`
/// and parentheses, which `SparseMultiPoly::parse` does not take.
fn parse<const N: usize, F: FiniteField>(s: &str) -> SparseMultiPoly<N, F> {
    let text: Vec<u8> = s.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    let mut at = 0;
    let p = sum(&text, &mut at);
    assert_eq!(at, text.len(), "trailing input in {s}");
    p
}

fn sum<const N: usize, F: FiniteField>(text: &[u8], at: &mut usize) -> SparseMultiPoly<N, F> {
    let mut total = product(text, at);
    while let Some(sign @ (b'+' | b'-')) = text.get(*at) {
        *at += 1;
        let term = product(text, at);
        total = if *sign == b'+' {
            total + term
        } else {
            total - term
        };
    }
    total
}

fn product<const N: usize, F: FiniteField>(text: &[u8], at: &mut usize) -> SparseMultiPoly<N, F> {
    let mut total = signed(text, at);
    while text.get(*at) == Some(&b'*') {
        *at += 1;
        total = &total * &signed(text, at);
    }
    total
}

fn signed<const N: usize, F: FiniteField>(text: &[u8], at: &mut usize) -> SparseMultiPoly<N, F> {
    if text.get(*at) == Some(&b'-') {
        *at += 1;
        return -signed(text, at);
    }
    let base = match text[*at] {
        b'(' => {
            *at += 1;
            let inner = sum(text, at);
            assert_eq!(text[*at], b')');
            *at += 1;
            inner
        }
        digit if digit.is_ascii_digit() => {
            let one = SparseMultiPoly::<N, F>::one();
            (0..integer(text, at)).fold(SparseMultiPoly::zero(), |total, _| total + &one)
        }
        name => {
            *at += 1;
            let index = b"xyzw".iter().position(|v| *v == name).unwrap();
            SparseMultiPoly::from(Monomial::univariate(index, 1))
        }
    };
    if text.get(*at) == Some(&b'^') {
        *at += 1;
        return power(&base, integer(text, at));
    }
    base
}

fn integer(text: &[u8], at: &mut usize) -> u32 {
    let mut value = 0;
    while let Some(digit) = text.get(*at).filter(|b| b.is_ascii_digit()) {
        value = 10 * value + u32::from(digit - b'0');
        *at += 1;
    }
    value
}

fn monic<const N: usize, F: FiniteField>(p: &SparseMultiPoly<N, F>) -> SparseMultiPoly<N, F> {
    p.scale(
        &p.leading_coefficient(MonomialOrder::Lexicographic)
            .inverse(),
    )
}

fn power<const N: usize, F: FiniteField>(
    p: &SparseMultiPoly<N, F>,
    exponent: u32,
) -> SparseMultiPoly<N, F> {
    (0..exponent).fold(SparseMultiPoly::one(), |product, _| &product * p)
}

/// What every factorization satisfies whatever the input: it multiplies back, and its factors
/// are non-constant, normalized and distinct.
fn assert_contract<const N: usize, F: KnownOrder>(
    f: &SparseMultiPoly<N, F>,
    factorization: &MultivariateFactorization<N, F>,
) {
    assert_eq!(
        &factorization.expand(),
        f,
        "the factors of {f} do not multiply back"
    );
    assert_eq!(
        factorization.unit(),
        f.leading_coefficient(MonomialOrder::Lexicographic)
    );
    for (i, (factor, multiplicity)) in factorization.factors().iter().enumerate() {
        assert!(*multiplicity > 0);
        assert!(
            !factor.is_constant(),
            "{f} has the constant factor {factor}"
        );
        assert_eq!(factor, &monic(factor), "{factor} is not normalized");
        for (other, _) in &factorization.factors()[..i] {
            assert_ne!(factor, other, "{f} lists {factor} twice");
        }
    }
}

/// Whether two factor lists are the same up to order, after normalizing the expected one.
fn same_factors<const N: usize, F: FiniteField>(
    found: &[(SparseMultiPoly<N, F>, u32)],
    expected: &[(SparseMultiPoly<N, F>, u32)],
) -> bool {
    found.len() == expected.len()
        && expected
            .iter()
            .all(|(factor, multiplicity)| found.contains(&(monic(factor), *multiplicity)))
}

/// The factorization of `f` by [`FactorizeRoute::UnivariateImage`], the reference, after
/// checking that [`FactorizeRoute::BivariateImage`] returns the same factors or refuses for
/// the same reason. Where only the reference refuses, for want of a point, the other route's
/// answer is returned.
fn factorize_by_both_routes<const N: usize, F: KnownOrder>(
    f: &SparseMultiPoly<N, F>,
    budget: &FactorizeBudget,
    rng: &mut StdRng,
) -> Result<MultivariateFactorization<N, F>, MultivariateFactorizeError> {
    // The reference divides by every candidate; the other two filter them first.
    let unfiltered = budget
        .with_route(FactorizeRoute::UnivariateImage)
        .with_trial_filter(false)
        .with_sparse_points(false);
    let reference = f.factorize_with_budget(&unfiltered, rng);
    // The default route with and without sparse lifting (#2409).
    for (route, sparse_lifting) in [
        (FactorizeRoute::UnivariateImage, false),
        (FactorizeRoute::BivariateImage, true),
        (FactorizeRoute::BivariateImage, false),
    ] {
        let other = f.factorize_with_budget(
            &budget.with_route(route).with_sparse_lifting(sparse_lifting),
            rng,
        );
        match (&reference, &other) {
            (Ok(reference), Ok(other)) => {
                assert_eq!(reference.unit(), other.unit(), "{f}");
                assert!(
                    same_factors(other.factors(), reference.factors()),
                    "{f} factored into {:?} by {route:?} (sparse lifting {sparse_lifting}), and into {:?}",
                    other.factors(),
                    reference.factors()
                );
            }
            (Err(reference), Err(other)) => assert_eq!(
                std::mem::discriminant(reference),
                std::mem::discriminant(other),
                "{f}"
            ),
            // Powers lifted as they are need no squarefree image, so the default route
            // answers inside a small field where the reference has no point (#2412). The
            // caller checks that answer.
            (Err(MultivariateFactorizeError::FieldTooSmall { .. }), Ok(_))
                if route == FactorizeRoute::BivariateImage =>
            {
                return other;
            }
            _ => panic!("{f}: {route:?} (sparse lifting {sparse_lifting}) disagrees, {reference:?} against {other:?}"),
        }
    }
    reference
}

fn assert_factors<const N: usize, F: KnownOrder>(f: &str, expected: &[(&str, u32)]) {
    let f: SparseMultiPoly<N, F> = parse(f);
    let factorization =
        factorize_by_both_routes(&f, &FactorizeBudget::default(), &mut rng()).unwrap();
    assert_contract(&f, &factorization);
    let expected: Vec<(SparseMultiPoly<N, F>, u32)> =
        expected.iter().map(|(g, m)| (parse(g), *m)).collect();
    assert!(
        same_factors(factorization.factors(), &expected),
        "{f} factored into {:?}, expected {expected:?}",
        factorization.factors()
    );
}

/// Every polynomial in `N` variables of total degree at most `degree`, the zero one included.
fn all_polynomials<const N: usize, F: KnownOrder>(degree: u32) -> Vec<SparseMultiPoly<N, F>> {
    let mut monomials = vec![[0u32; N]];
    for i in 0..N {
        monomials = monomials
            .iter()
            .flat_map(|exponents| {
                let used: u32 = exponents.iter().sum();
                (0..=degree - used).map(move |e| {
                    let mut exponents = *exponents;
                    exponents[i] = e;
                    exponents
                })
            })
            .collect();
    }
    let order = F::order_u128().unwrap();
    let count = order.pow(monomials.len() as u32);
    (0..count)
        .map(|mut index| {
            let terms: Vec<(Monomial<N>, F)> = monomials
                .iter()
                .map(|exponents| {
                    let coefficient = F::element_at(index % order).unwrap();
                    index /= order;
                    (Monomial::new(exponents), coefficient)
                })
                .collect();
            SparseMultiPoly::new(&terms)
        })
        .collect()
}

/// Irreducibility by trial division by every polynomial of at most half the total degree.
///
/// Independent of the factorization: total degree is additive, so a reducible polynomial has
/// a factor in `divisors`, which must hold every polynomial up to `divisor_degree`.
fn is_irreducible_by_trial_division<const N: usize, F: KnownOrder>(
    p: &SparseMultiPoly<N, F>,
    divisors: &[SparseMultiPoly<N, F>],
    divisor_degree: u64,
) -> bool {
    assert!(
        p.degree() / 2 <= divisor_degree,
        "{p} is too large to check"
    );
    !p.is_constant()
        && !divisors.iter().any(|divisor| {
            !divisor.is_constant()
                && divisor.degree() <= p.degree() / 2
                && p.exact_div(divisor).is_some()
        })
}

#[test]
fn test_a_product_of_two_bivariate_factors() {
    assert_factors::<2, Zp13>("x^2 - y^2", &[("x + y", 1), ("x - y", 1)]);
}

#[test]
fn test_multiplicities_and_the_unit() {
    let f: SparseMultiPoly<2, Zp13> = parse("3*(x^2 + y)*(x*y + 1)^2*(x + y + 3)^3");
    let factorization = f.factorize(&mut rng()).unwrap();
    assert_contract(&f, &factorization);
    assert_eq!(factorization.unit(), Zp13::new(3));
    assert!(same_factors(
        factorization.factors(),
        &[
            (parse("x^2 + y"), 1),
            (parse("x*y + 1"), 2),
            (parse("x + y + 3"), 3)
        ]
    ));
}

#[test]
fn test_a_constant_has_no_factors_and_zero_is_an_error() {
    let five: SparseMultiPoly<2, Zp13> = parse("5");
    let factorization = five.factorize(&mut rng()).unwrap();
    assert!(factorization.factors().is_empty());
    assert_eq!(factorization.unit(), Zp13::new(5));
    assert_eq!(
        SparseMultiPoly::<2, Zp13>::zero().factorize(&mut rng()),
        Err(MultivariateFactorizeError::Zero)
    );
}

#[test]
fn test_an_irreducible_polynomial_is_its_own_factor() {
    assert_factors::<2, Zp13>("x^2 + y^2 + 1", &[("x^2 + y^2 + 1", 1)]);
    assert_factors::<2, Zp13>("x^3 + x*y + y^2 + 2", &[("x^3 + x*y + y^2 + 2", 1)]);
}

/// A polynomial in one of the variables factors as the univariate `factorize` says.
#[test]
fn test_a_polynomial_in_one_variable_agrees_with_the_univariate_factorization() {
    let u = UnivariatePolynomial::<Zp13>::try_from("x^6 + 3*x^4 + x^3 + 5*x + 7").unwrap();
    let expected: Vec<(SparseMultiPoly<3, Zp13>, u32)> = zeebra::factorize(&u, &mut rng())
        .iter()
        .map(|(g, m)| (SparseMultiPoly::from_univariate(1, g), *m as u32))
        .collect();
    let f = SparseMultiPoly::<3, Zp13>::from_univariate(1, &u);
    let factorization = f.factorize(&mut rng()).unwrap();
    assert_contract(&f, &factorization);
    assert!(same_factors(factorization.factors(), &expected));
}

/// Nonconstant leading coefficients in every variable, in three variables.
#[test]
fn test_three_variables_with_nonconstant_leading_coefficients() {
    assert_factors::<3, Zp32003>(
        "((y + 1)*x^2 + z)*(y*x + z^2 + 1)*(z*x + y*z + x*y)",
        &[
            ("(y + 1)*x^2 + z", 1),
            ("y*x + z^2 + 1", 1),
            ("z*x + y*z + x*y", 1),
        ],
    );
    assert_factors::<3, Zp13>(
        "(x*y*z + 1)^2*(x^2 + y^2 + z^2)*(x + y + z)",
        &[("x*y*z + 1", 2), ("x^2 + y^2 + z^2", 1), ("x + y + z", 1)],
    );
}

#[test]
fn test_four_variables() {
    assert_factors::<4, Zp32003>(
        "(x*w + y*z + 1)*(x^2 + y + z + w)*(x + y*w)",
        &[("x*w + y*z + 1", 1), ("x^2 + y + z + w", 1), ("x + y*w", 1)],
    );
}

/// A factor free of the main variable and a factor that is a monomial.
#[test]
fn test_contents_and_monomial_factors() {
    assert_factors::<2, Zp13>(
        "x^2*y^3*(y + 1)*(x + y)",
        &[("x", 2), ("y", 3), ("y + 1", 1), ("x + y", 1)],
    );
}

/// `x^4 - 2*(2*y + 1)*x^2 + 1` is the minimal polynomial of `sqrt(y) + sqrt(y + 1)`, whose
/// Galois group has no element of order four: it is irreducible and every image splits, so
/// only the exhausted subset search can say it is irreducible.
#[test]
fn test_an_irreducible_polynomial_whose_every_image_splits() {
    assert_factors::<2, Zp13>(
        "x^4 - 2*(2*y + 1)*x^2 + 1",
        &[("x^4 - 2*(2*y + 1)*x^2 + 1", 1)],
    );
    assert_factors::<2, Zp32003>(
        "(x^4 - 2*(2*y + 1)*x^2 + 1)*(x^4 - 2*(2*y + 3)*x^2 + 1)",
        &[
            ("x^4 - 2*(2*y + 1)*x^2 + 1", 1),
            ("x^4 - 2*(2*y + 3)*x^2 + 1", 1),
        ],
    );
}

/// The characteristic divides a multiplicity, or every exponent of a variable.
#[test]
fn test_pth_powers_and_inseparable_factors() {
    assert_factors::<2, Zp2>("(x + y)^2", &[("x + y", 2)]);
    assert_factors::<2, Zp2>("(x*y + 1)^4*(x + y)", &[("x*y + 1", 4), ("x + y", 1)]);
    assert_factors::<2, Zp3>("(x^2 + y)^3*(x + 1)", &[("x^2 + y", 3), ("x + 1", 1)]);
    // Irreducible, with a zero derivative in x.
    assert_factors::<2, Zp3>("x^3 + y", &[("x^3 + y", 1)]);
    assert_factors::<2, Zp3>(
        "(x^3 + y)*(y^3 + x)*(x^3 + y^3 + 1)",
        &[("x^3 + y", 1), ("y^3 + x", 1), ("x + y + 1", 3)],
    );
    assert_factors::<3, Zp7>(
        "(x*y + z)^7*(x^7 + y*z)^2",
        &[("x*y + z", 7), ("x^7 + y*z", 2)],
    );
}

/// Singular 4.4.1's `factorize` on the cases of `tools/reference/2352-multivariate-factor.sing`,
/// in that file's order.
#[test]
fn test_the_fixed_cases_agree_with_singular() {
    assert_factors::<2, Zp7>(
        "(x^2 + y)*(x*y + 1)^2*(x + y + 3)",
        &[("x + y + 3", 1), ("x^2 + y", 1), ("x*y + 1", 2)],
    );
    assert_factors::<2, Zp2>(
        "x^6*y + x^5*y^2 + x^3*y^4 + x^2*y^5 + x^3 + y^3",
        &[
            ("x + y", 1),
            ("x^2 + x*y + y^2", 1),
            ("x^3*y + x^2*y^2 + 1", 1),
        ],
    );
    assert_factors::<2, Zp3>(
        "(x^3 + y)*(y^3 + x)*(x^3 + y^3 + 1)",
        &[("x^3 + y", 1), ("y^3 + x", 1), ("x + y + 1", 3)],
    );
    assert_factors::<3, Zp32003>(
        "((y + 1)*x^2 + z)*(y*x + z^2 + 1)*(z*x + y*z + x*y)",
        &[
            ("x^2*y + x^2 + z", 1),
            ("x*y + x*z + y*z", 1),
            ("x*y + z^2 + 1", 1),
        ],
    );
    assert_factors::<2, Zp13>(
        "x^4 - 2*(2*y + 1)*x^2 + 1",
        &[("3*x^4 + x^2*y - 6*x^2 + 3", 1)],
    );

    // Singular's `a` is the element `2` of `Gf256` and `a + 1` is `3`.
    let element = |token| Gf256::from_str(token).ok().unwrap();
    let repeated = &parse::<2, Gf256>("x^2 + x*y") + &parse("y").scale(&element("3"));
    let linear = &parse::<2, Gf256>("x") + &parse("y").scale(&element("2"));
    let f = &(&power(&repeated, 2) * &parse("x^2 + y")) * &linear;
    let factorization = f.factorize(&mut rng()).unwrap();
    assert_contract(&f, &factorization);
    assert!(same_factors(
        factorization.factors(),
        &[(linear, 1), (parse("x^2 + y"), 1), (repeated, 2)]
    ));
}

/// GF(2) has no good point for this polynomial in either variable, and GF(4) has.
#[test]
fn test_a_field_with_no_good_point_factors_through_an_extension() {
    assert_factors::<2, Zp2>(
        "(x + y)*(x + y + 1)*(x*y + 1)",
        &[("x + y", 1), ("x + y + 1", 1), ("x*y + 1", 1)],
    );
    // Two factors over GF(4) that are conjugate, beside one that is its own conjugate.
    assert_factors::<2, Zp2>(
        "(x^2 + x*y + y^2)*(x + y)*(x + y + 1)*(x*y + 1)",
        &[
            ("x^2 + x*y + y^2", 1),
            ("x + y", 1),
            ("x + y + 1", 1),
            ("x*y + 1", 1),
        ],
    );
}

#[test]
fn test_without_an_extension_a_field_with_no_good_point_is_a_typed_refusal() {
    let f: SparseMultiPoly<2, Zp2> = parse("(x + y)*(x + y + 1)*(x*y + 1)");
    for degree in [0, 1] {
        let inside = FactorizeBudget::default().with_extension_degree(degree);
        assert_eq!(
            f.factorize_with_budget(&inside, &mut rng()),
            Err(MultivariateFactorizeError::FieldTooSmall {
                order: Some(2),
                points_tried: 2,
                exhaustive: true,
            })
        );
    }
    assert_eq!(
        FactorizeBudget::default()
            .with_extension_degree(u32::MAX)
            .extension_degree(),
        FactorizeBudget::MAX_EXTENSION_DEGREE
    );
    // The same polynomial over an extension of GF(2) has points to spare.
    let f: SparseMultiPoly<2, Gf256> = parse("(x + y)*(x + y + 1)*(x*y + 1)");
    let factorization = f.factorize(&mut rng()).unwrap();
    assert_contract(&f, &factorization);
    assert!(same_factors(
        factorization.factors(),
        &[
            (parse("x + y"), 1),
            (parse("x + y + 1"), 1),
            (parse("x*y + 1"), 1)
        ]
    ));
}

#[test]
fn test_the_route_defaults_to_the_bivariate_image() {
    assert_eq!(
        FactorizeBudget::default().route(),
        FactorizeRoute::BivariateImage
    );
    let reference = FactorizeBudget::default().with_route(FactorizeRoute::UnivariateImage);
    assert_eq!(reference.route(), FactorizeRoute::UnivariateImage);
}

/// Irreducible factors whose univariate images split, in three and four variables: the
/// groups of the bivariate image are the factors.
#[test]
fn test_factors_whose_univariate_images_split_through_a_bivariate_image() {
    assert_factors::<3, Zp32003>(
        "(x^4 - 2*(2*(y + z) + 1)*x^2 + 1)*(x^4 - 2*(2*(y + z^2 + 3) + 1)*x^2 + 1)",
        &[
            ("x^4 - 2*(2*(y + z) + 1)*x^2 + 1", 1),
            ("x^4 - 2*(2*(y + z^2 + 3) + 1)*x^2 + 1", 1),
        ],
    );
    assert_factors::<4, Zp32003>(
        "(x^4 - 2*(2*(y + z*w) + 1)*x^2 + 1)*(w*x + y + z)^2",
        &[("x^4 - 2*(2*(y + z*w) + 1)*x^2 + 1", 1), ("w*x + y + z", 2)],
    );
}

/// Over GF(3), `z^3 - z` vanishes at every `z`, so the image in `x` and `y` of
/// `x^2 - y^4 - (z^3 - z)*y` is `(x - y^2)*(x + y^2)` wherever it is taken, while the
/// polynomial is irreducible: the subset search on the lifted groups is what finds that.
#[test]
fn test_a_bivariate_image_with_more_factors_than_the_polynomial() {
    assert_factors::<3, Zp3>("x^2 - y^4 - (z^3 - z)*y", &[("x^2 - y^4 - (z^3 - z)*y", 1)]);
    assert_factors::<3, Zp3>(
        "(x^2 - y^4 - (z^3 - z)*y)*(x^2 + y^4 + z + 1)",
        &[("x^2 - y^4 - (z^3 - z)*y", 1), ("x^2 + y^4 + z + 1", 1)],
    );
}

/// Repeated factors in the content of the variable whose image is squarefree, and under it.
#[test]
fn test_repeated_factors_beside_a_squarefree_image() {
    assert_factors::<3, Zp13>(
        "(x + y)^2*(z^2 + x)*y^3",
        &[("x + y", 2), ("z^2 + x", 1), ("y", 3)],
    );
    assert_factors::<3, Zp3>(
        "(x + y)^3*(z^2 + x*z + y)*(x^3 + y)",
        &[("x + y", 3), ("z^2 + x*z + y", 1), ("x^3 + y", 1)],
    );
}

#[test]
fn test_the_recombination_budget_is_a_typed_refusal() {
    let f: SparseMultiPoly<2, Zp13> = parse("x^4 - 2*(2*y + 1)*x^2 + 1");
    let none = FactorizeBudget::default().with_recombinations(0);
    // The subset search is refused its first candidate.
    assert!(matches!(
        f.factorize_with_budget(&none.with_linear_recombination(false), &mut rng()),
        Err(MultivariateFactorizeError::RecombinationBudgetExceeded { budget: 0, .. })
    ));
    // The linear recombination tests none, and answers (#2411).
    let found = f.factorize_with_budget(&none, &mut rng()).unwrap();
    assert_eq!(found.factors(), &[(f.clone(), 1)]);
    assert!(f
        .factorize_with_budget(&FactorizeBudget::default(), &mut rng())
        .is_ok());
}

#[test]
fn test_the_trial_filter_changes_neither_the_factors_nor_the_count() {
    assert!(FactorizeBudget::default().trial_filter());
    let f: SparseMultiPoly<2, Zp32003> =
        parse("(x^4 - 2*(2*y + 1)*x^2 + 1)*(x^4 - 2*(2*y + 3)*x^2 + 1)");
    let smallest = |filter: bool| {
        (0..200u64)
            .find(|&recombinations| {
                let budget = FactorizeBudget::default()
                    .with_route(FactorizeRoute::UnivariateImage)
                    .with_recombinations(recombinations)
                    .with_trial_filter(filter);
                // One seed, so both searches lift the same factors in the same order.
                f.factorize_with_budget(&budget, &mut rng()).is_ok()
            })
            .expect("the search ends inside 200 candidates")
    };
    let (with, without) = (smallest(true), smallest(false));
    assert!(with > 1, "the search tests more than one candidate: {with}");
    assert_eq!(with, without);
}

#[test]
fn test_an_evaluation_budget_of_zero_is_a_refusal_that_is_not_exhaustive() {
    let f: SparseMultiPoly<2, Zp13> = parse("(x^2 + y)*(x^2 + y + 1)");
    let none = FactorizeBudget::default().with_evaluation_points(0);
    assert_eq!(
        f.factorize_with_budget(&none, &mut rng()),
        Err(MultivariateFactorizeError::FieldTooSmall {
            order: Some(13),
            points_tried: 0,
            exhaustive: false,
        })
    );
}

/// Every polynomial up to a total degree: where a factorization is returned its factors are
/// irreducible by trial division, and the only refusal is the small field.
fn assert_exhaustive<const N: usize, F: KnownOrder>(degree: u32) -> (usize, usize) {
    assert_exhaustive_with_budget::<N, F>(degree, &FactorizeBudget::default())
}

fn assert_exhaustive_with_budget<const N: usize, F: KnownOrder>(
    degree: u32,
    budget: &FactorizeBudget,
) -> (usize, usize) {
    let divisors = all_polynomials::<N, F>(degree / 2);
    let mut rng = rng();
    let (mut factored, mut refused) = (0, 0);
    for f in all_polynomials::<N, F>(degree) {
        if f.is_zero() {
            continue;
        }
        match factorize_by_both_routes(&f, budget, &mut rng) {
            Ok(factorization) => {
                factored += 1;
                assert_contract(&f, &factorization);
                for (factor, _) in factorization.factors() {
                    assert!(
                        is_irreducible_by_trial_division(factor, &divisors, u64::from(degree / 2)),
                        "{f} has the reducible factor {factor}"
                    );
                }
            }
            Err(MultivariateFactorizeError::FieldTooSmall { exhaustive, .. }) => {
                assert!(exhaustive);
                refused += 1;
            }
            Err(error) => panic!("{f}: {error}"),
        }
    }
    (factored, refused)
}

/// The 58 that GF(2) has no point for factor through an extension, into factors that are
/// irreducible by trial division. Inside the field the default route answers three of them,
/// by a lift of prime powers, which needs no squarefree image (#2412).
#[test]
fn test_every_bivariate_polynomial_of_degree_three_over_gf2() {
    assert_eq!(assert_exhaustive::<2, Zp2>(3), (1023, 0));
    let inside = FactorizeBudget::default().with_extension_degree(1);
    assert_eq!(
        assert_exhaustive_with_budget::<2, Zp2>(3, &inside),
        (968, 55)
    );
}

/// Degree four over GF(2), where the divisors of degree two are still few. A minute in a
/// debug build, so it runs with the optimized tests.
#[test]
#[cfg_attr(debug_assertions, ignore = "slow without optimization")]
fn test_every_bivariate_polynomial_of_degree_four_over_gf2() {
    assert_eq!(assert_exhaustive::<2, Zp2>(4), (32767, 0));
}

#[test]
fn test_every_bivariate_polynomial_of_degree_two_over_gf3() {
    assert_eq!(assert_exhaustive::<2, Zp3>(2), (728, 0));
}

#[test]
fn test_every_trivariate_polynomial_of_degree_two_over_gf2() {
    assert_eq!(assert_exhaustive::<3, Zp2>(2), (1023, 0));
}

fn absolutely_irreducible<const N: usize, F: KnownOrder>(f: &str) -> bool {
    parse::<N, F>(f)
        .is_absolutely_irreducible(&mut rng())
        .unwrap()
}

#[test]
fn test_what_is_not_irreducible_is_not_absolutely_irreducible() {
    assert!(!absolutely_irreducible::<2, Zp13>("0"));
    assert!(!absolutely_irreducible::<2, Zp13>("5"));
    assert!(!absolutely_irreducible::<2, Zp13>("x^2 - y^2"));
    assert!(!absolutely_irreducible::<2, Zp13>("(x + y)^2"));
    assert!(!absolutely_irreducible::<2, Zp2>(
        "(x + y)*(x + y + 1)*(x*y + 1)"
    ));
}

/// Degrees with no common factor decide it without an extension.
#[test]
fn test_coprime_degrees_are_absolutely_irreducible() {
    assert!(absolutely_irreducible::<2, Zp13>("x + y"));
    assert!(absolutely_irreducible::<2, Zp13>("x^3 + x*y + y^2 + 2"));
    assert!(absolutely_irreducible::<3, Zp2>("x*y + z"));
    let inside = FactorizeBudget::default().with_extension_degree(1);
    assert_eq!(
        parse::<2, Zp13>("x^2*y + 1").is_absolutely_irreducible_with_budget(&inside, &mut rng()),
        Ok(true)
    );
}

/// Irreducible over the field and a product of conjugates over an extension of it.
#[test]
fn test_a_norm_is_not_absolutely_irreducible() {
    // Two is not a square modulo 13, nor a cube modulo 7.
    assert!(!absolutely_irreducible::<2, Zp13>("x^2 - 2*y^2"));
    assert!(!absolutely_irreducible::<2, Zp7>("x^3 - 2*y^3"));
    assert!(!absolutely_irreducible::<3, Zp13>(
        "(x + z)^2 - 2*(y + x*z)^2"
    ));
    assert!(!absolutely_irreducible::<2, Zp2>("x^2 + x*y + y^2"));
    // The norm from GF(8) of x + a*y + a^2, with a^3 = a + 1.
    assert!(!absolutely_irreducible::<2, Zp2>(
        "x^3 + x*y^2 + y^3 + x*y + x + y + 1"
    ));
    // The norm from GF(4) of x^2 + a*y + 1, whose degrees have the common factor 2 twice.
    assert!(!absolutely_irreducible::<2, Zp2>(
        "x^4 + x^2*y + y^2 + y + 1"
    ));
}

/// Irreducible over every extension, with degrees that share a prime.
#[test]
fn test_a_smooth_curve_is_absolutely_irreducible() {
    assert!(absolutely_irreducible::<2, Zp13>("x^2 + y^2 + 1"));
    assert!(absolutely_irreducible::<2, Zp7>("x^3 + y^3 + 1"));
    assert!(absolutely_irreducible::<2, Zp2>("x^2 + x*y + y^2 + x"));
    assert!(absolutely_irreducible::<2, Zp2>(
        "x^2*y^2 + x*y + x + y + 1"
    ));
    assert!(absolutely_irreducible::<3, Zp13>("x^2 + y^2 + z^2 + 1"));
    assert!(absolutely_irreducible::<2, Zp13>("x^6 + y^6 + x^3*y^2 + 1"));
}

#[test]
fn test_a_prime_above_the_extension_limit_is_a_typed_refusal() {
    // A norm from GF(7^3): every image is irreducible of degree 3, so nothing rules 3 out,
    // and with no extension of degree 3 allowed the question is not answered.
    let norm: SparseMultiPoly<2, Zp7> = parse("x^3 - 2*y^3");
    let below = FactorizeBudget::default().with_extension_degree(2);
    assert_eq!(
        norm.is_absolutely_irreducible_with_budget(&below, &mut rng()),
        Err(MultivariateFactorizeError::ExtensionDegreeExceeded {
            degree: 3,
            limit: 2,
        })
    );
    assert_eq!(FactorizeBudget::MAX_EXTENSION_DEGREE, 32);
}

/// The degrees of the factors of the images decide these with no extension at all, which
/// forbidding every extension shows.
#[test]
fn test_image_degrees_answer_without_an_extension() {
    let none = FactorizeBudget::default().with_extension_degree(1);
    let decided =
        |f: SparseMultiPoly<2, Zp13>| f.is_absolutely_irreducible_with_budget(&none, &mut rng());
    assert_eq!(decided(parse("x^2 + y^2 + 1")), Ok(true));
    // The Fermat curve of degree 17: x^17 + c has one root in GF(13), since 17 is prime to
    // 12, and 17 does not divide 1.
    assert_eq!(decided(parse("x^17 + y^17 + 1")), Ok(true));
    assert_eq!(decided(parse("x^6 + y^6 + x^3*y^2 + 1")), Ok(true));
    assert_eq!(
        parse::<3, Zp13>("x^2 + y^2 + z^2 + 1")
            .is_absolutely_irreducible_with_budget(&none, &mut rng()),
        Ok(true)
    );
}

/// An extension past the smaller element capacity: two is not an eleventh power modulo 23,
/// so `x^11 - 2*y^11` is irreducible over GF(23) and a product of eleven lines over
/// GF(23^11).
#[test]
fn test_a_norm_from_an_extension_of_degree_eleven() {
    type Zp23 = PrimeFieldElement32<23>;
    assert!(!absolutely_irreducible::<2, Zp23>("x^11 - 2*y^11"));
    let below = FactorizeBudget::default().with_extension_degree(10);
    assert_eq!(
        parse::<2, Zp23>("x^11 - 2*y^11").is_absolutely_irreducible_with_budget(&below, &mut rng()),
        Err(MultivariateFactorizeError::ExtensionDegreeExceeded {
            degree: 11,
            limit: 10,
        })
    );
}

/// A random polynomial with few terms and small exponents, never zero.
fn draw<const N: usize, F: KnownOrder>(rng: &mut StdRng, degree: u32) -> SparseMultiPoly<N, F> {
    loop {
        let terms: Vec<(Monomial<N>, F)> = (0..rng.gen_range(2..=4))
            .map(|_| {
                let mut exponents = [0u32; N];
                for e in exponents.iter_mut() {
                    *e = rng.gen_range(0..=degree);
                }
                (Monomial::new(&exponents), F::random(rng))
            })
            .collect();
        let p = SparseMultiPoly::new(&terms);
        if !p.is_constant() {
            return p;
        }
    }
}

/// Random products of two to `most_factors` factors with multiplicities: the factorization of the
/// product is the merged factorizations of the planted factors, which is unique factorization
/// and holds only if both are right. Irreducibility is checked by trial division where the
/// field and the factor are small enough for it.
fn assert_random_products<const N: usize, F: KnownOrder>(
    cases: usize,
    most_factors: usize,
    degree: u32,
) -> usize {
    let mut rng = rng();
    let mut factored = 0;
    for _ in 0..cases {
        let planted: Vec<(SparseMultiPoly<N, F>, u32)> = (0..rng.gen_range(2..=most_factors))
            .map(|_| (draw(&mut rng, degree), rng.gen_range(1..=2)))
            .collect();
        let f = planted
            .iter()
            .fold(SparseMultiPoly::one(), |product, (g, m)| {
                &product * &power(g, *m)
            });

        let mut merged: Vec<(SparseMultiPoly<N, F>, u32)> = Vec::new();
        let mut refused = false;
        for (g, m) in &planted {
            match g.factorize(&mut rng) {
                Ok(factorization) => {
                    assert_contract(g, &factorization);
                    for (factor, multiplicity) in factorization.into_factors() {
                        match merged.iter_mut().find(|(known, _)| known == &factor) {
                            Some((_, total)) => *total += multiplicity * m,
                            None => merged.push((factor, multiplicity * m)),
                        }
                    }
                }
                Err(MultivariateFactorizeError::FieldTooSmall { .. }) => refused = true,
                Err(error) => panic!("{g}: {error}"),
            }
        }
        match factorize_by_both_routes(&f, &FactorizeBudget::default(), &mut rng) {
            Ok(factorization) => {
                assert_contract(&f, &factorization);
                if !refused {
                    factored += 1;
                    assert!(
                        same_factors(factorization.factors(), &merged),
                        "{f}: {:?} against {merged:?}",
                        factorization.factors()
                    );
                }
            }
            Err(MultivariateFactorizeError::FieldTooSmall { .. }) => {}
            Err(error) => panic!("{f}: {error}"),
        }
    }
    factored
}

/// A random factor `x^degree + ...` in `N` variables with no term free of `x` and of the other
/// variables together, its other terms products of two or three of the other variables: a
/// product of such factors has no good point with few nonzero coordinates, so the dense lift
/// fills it in and sparse lifting applies (#2409).
fn draw_wide<const N: usize, F: KnownOrder>(
    rng: &mut StdRng,
    degree: u32,
) -> SparseMultiPoly<N, F> {
    let mut terms: Vec<(Monomial<N>, F)> = vec![(Monomial::univariate(0, degree), F::one())];
    for power in (0..degree).chain(0..degree) {
        let mut exponents = [0u32; N];
        exponents[0] = power;
        for _ in 0..rng.gen_range(2..=3) {
            exponents[rng.gen_range(1..N)] += rng.gen_range(1..=2);
        }
        terms.push((Monomial::new(&exponents), F::random(rng)));
    }
    SparseMultiPoly::new(&terms)
}

/// Products of three random wide factors: sparse lifting and the dense lift give the merged
/// factorizations of the planted factors.
fn assert_wide_products<const N: usize, F: KnownOrder>(cases: usize, degree: u32) {
    let mut rng = rng();
    let dense = FactorizeBudget::default().with_sparse_lifting(false);
    for _ in 0..cases {
        let planted: Vec<SparseMultiPoly<N, F>> =
            (0..3).map(|_| draw_wide(&mut rng, degree)).collect();
        let f = planted
            .iter()
            .fold(SparseMultiPoly::one(), |product, g| &product * g);
        let mut merged: Vec<(SparseMultiPoly<N, F>, u32)> = Vec::new();
        for g in &planted {
            for (factor, multiplicity) in g
                .factorize_with_budget(&dense, &mut rng)
                .unwrap()
                .into_factors()
            {
                match merged.iter_mut().find(|(known, _)| known == &factor) {
                    Some((_, total)) => *total += multiplicity,
                    None => merged.push((factor, multiplicity)),
                }
            }
        }
        for sparse_lifting in [true, false] {
            let budget = FactorizeBudget::default().with_sparse_lifting(sparse_lifting);
            let factorization = f.factorize_with_budget(&budget, &mut rng).unwrap();
            assert_contract(&f, &factorization);
            assert!(
                same_factors(factorization.factors(), &merged),
                "{f}, sparse lifting {sparse_lifting}: {:?} against {merged:?}",
                factorization.factors()
            );
        }
    }
}

#[test]
fn test_sparse_lifting_agrees_with_the_dense_lift_on_wide_products() {
    // In six variables and of degree three in x the products fill in past the point where the
    // sparse route is tried; the smaller ones check the default where it is not.
    assert_wide_products::<6, Zp32003>(2, 3);
    assert_wide_products::<6, Zp18446744069414584321>(1, 3);
    assert_wide_products::<5, Zp32003>(2, 2);
    assert_wide_products::<4, Bn254Fr>(2, 2);
}

/// One test per field of the registry, as `for_each_field!` gives the library's own tests. That
/// macro asks for `proptest`'s `Arbitrary`, which the fields implement in the library's test
/// build alone and which this body does not use.
mod random_products_factor_as_their_planted_factors_do {
    use super::assert_random_products;

    fn body<F: zeebra::KnownOrder>() {
        assert!(assert_random_products::<2, F>(4, 3, 2) >= 3);
        assert!(assert_random_products::<3, F>(3, 3, 1) >= 2);
    }

    zeebra::field_types!(zeebra::field_type_tests, body);
}

/// The same over the small fields, where a refusal is expected and is not a failure.
#[test]
fn test_random_products_over_small_fields() {
    assert!(assert_random_products::<2, Zp2>(20, 5, 2) >= 10);
    assert!(assert_random_products::<3, Zp2>(20, 5, 1) >= 10);
    assert!(assert_random_products::<2, Zp3>(20, 5, 2) >= 10);
    assert!(assert_random_products::<3, Zp3>(15, 5, 1) >= 8);
    assert!(assert_random_products::<2, Zp5>(15, 5, 2) >= 8);
    assert!(assert_random_products::<3, Zp5>(10, 5, 1) >= 5);
    assert!(assert_random_products::<2, Zp7>(15, 5, 2) >= 8);
    assert!(assert_random_products::<3, Zp7>(10, 5, 1) >= 5);
}

/// Over GF(5) the factors of random products are small enough to check by trial division.
#[test]
fn test_the_factors_of_random_products_over_gf5_are_irreducible_by_trial_division() {
    let divisors = all_polynomials::<2, Zp5>(2);
    let mut rng = rng();
    let mut checked = 0;
    for _ in 0..12 {
        let f = &(&draw::<2, Zp5>(&mut rng, 2) * &draw(&mut rng, 1)) * &draw(&mut rng, 1);
        let Ok(factorization) = f.factorize(&mut rng) else {
            continue;
        };
        assert_contract(&f, &factorization);
        for (factor, _) in factorization.factors() {
            if factor.degree() <= 5 {
                checked += 1;
                assert!(
                    is_irreducible_by_trial_division(factor, &divisors, 2),
                    "{f} has the reducible factor {factor}"
                );
            }
        }
    }
    assert!(checked >= 12, "only {checked} factors were checked");
}

/// What one field's section of the reference was checked on.
#[derive(Debug, Default, PartialEq, Eq)]
struct Tally {
    cases: usize,
    agreed: usize,
    refused: usize,
}

fn parse_terms<'a, const N: usize, F: FiniteField>(
    tokens: impl Iterator<Item = &'a str>,
) -> SparseMultiPoly<N, F> {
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
    SparseMultiPoly::new(&terms)
}

/// Check the `N`-variable cases of the section `field <name>` against the reference.
fn check_reference<const N: usize, F: KnownOrder>(name: &str, tally: &mut Tally) {
    let mut rng = rng();
    let mut in_section = false;
    let mut in_case = false;
    let mut context = String::new();
    let mut f: Option<SparseMultiPoly<N, F>> = None;
    let mut unit: Option<F> = None;
    let mut expected: Vec<(SparseMultiPoly<N, F>, u32)> = Vec::new();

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
                expected.clear();
            }
            _ if !in_case => {}
            "f" => f = Some(parse_terms(tokens)),
            "unit" => unit = Some(F::from_str(tokens.next().unwrap()).ok().unwrap()),
            "factor" => {
                let multiplicity = tokens.next().unwrap().parse().unwrap();
                expected.push((parse_terms(tokens), multiplicity));
            }
            "end" => {
                let f = f.take().unwrap();
                let reference_unit = expected.iter().fold(unit.take().unwrap(), |u, (g, m)| {
                    u * g
                        .leading_coefficient(MonomialOrder::Lexicographic)
                        .pow(u128::from(*m))
                });
                tally.cases += 1;
                match factorize_by_both_routes(&f, &FactorizeBudget::default(), &mut rng) {
                    Ok(factorization) => {
                        assert_contract(&f, &factorization);
                        assert_eq!(factorization.unit(), reference_unit, "{context}");
                        assert!(
                            same_factors(factorization.factors(), &expected),
                            "{context}: {f} factored into {:?}, the reference has {expected:?}",
                            factorization.factors()
                        );
                        tally.agreed += 1;
                    }
                    Err(MultivariateFactorizeError::FieldTooSmall { .. }) => tally.refused += 1,
                    Err(error) => panic!("{context}: {error}"),
                }
            }
            other => panic!("unknown record {other}"),
        }
    }
}

fn check_field<F: KnownOrder>(name: &str) -> Tally {
    let mut tally = Tally::default();
    check_reference::<2, F>(name, &mut tally);
    check_reference::<3, F>(name, &mut tally);
    tally
}

#[test]
fn test_reference_gf2() {
    let tally = check_field::<Zp2>("gf2");
    assert_eq!((tally.cases, tally.agreed, tally.refused), (55, 55, 0));
}

#[test]
fn test_reference_zp3() {
    let tally = check_field::<Zp3>("zp3");
    assert_eq!((tally.cases, tally.agreed, tally.refused), (55, 55, 0));
}

#[test]
fn test_reference_zp7() {
    let tally = check_field::<Zp7>("zp7");
    assert_eq!((tally.cases, tally.agreed, tally.refused), (47, 47, 0));
}

#[test]
fn test_reference_zp32003() {
    let tally = check_field::<Zp32003>("zp32003");
    assert_eq!((tally.cases, tally.agreed, tally.refused), (24, 24, 0));
}

#[test]
fn test_reference_goldilocks() {
    let tally = check_field::<Zp18446744069414584321>("goldilocks");
    assert_eq!((tally.cases, tally.agreed, tally.refused), (20, 20, 0));
}

#[test]
fn test_reference_bn254_fr() {
    let tally = check_field::<Bn254Fr>("bn254_fr");
    assert_eq!((tally.cases, tally.agreed, tally.refused), (16, 16, 0));
}

#[test]
fn test_reference_gf13pow4() {
    let tally = check_field::<Gf13Pow4>("gf13pow4");
    assert_eq!((tally.cases, tally.agreed, tally.refused), (24, 24, 0));
}

#[test]
fn test_reference_gf256() {
    let tally = check_field::<Gf256>("gf256");
    assert_eq!((tally.cases, tally.agreed, tally.refused), (28, 28, 0));
}
