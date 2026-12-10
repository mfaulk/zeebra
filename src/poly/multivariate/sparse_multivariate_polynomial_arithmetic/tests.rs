use crate::{
    fields::PrimeFieldElement64,
    grobner::{buchberger, leading_monomials_are_pairwise_coprime},
    poly::{
        multivariate::sparse_multivariate_polynomial::SparseMultiPoly, MonomialOrder,
        NormalFormError,
    },
    FiniteField, Monomial, MultivariatePolynomial, One, WeightedTieBreak, Zero,
};
use proptest::{collection::vec, prelude::*, test_runner::TestRunner};

/// A strategy for a polynomial of at most `num_terms` distinct monomials over any field.
///
/// Written out rather than reached through `any::<SparseMultiPoly<N, F>>()`, whose `Arbitrary`
/// impl boxes its strategy and so requires `F: 'static` — a bound the generic body
/// `for_each_field!` writes cannot state.
fn poly_strategy<const N: usize, F: FiniteField + Arbitrary>(
    num_terms: usize,
) -> impl Strategy<Value = SparseMultiPoly<N, F>> {
    (
        vec(any::<Monomial<N>>(), num_terms),
        vec(F::arbitrary(), num_terms),
    )
        .prop_map(|(monomials, coefficients)| {
            let terms: Vec<(Monomial<N>, F)> = monomials.into_iter().zip(coefficients).collect();
            SparseMultiPoly::new(&terms)
        })
}

/// The orders a random reduction at `N` variables is drawn under, chosen so its cost is bounded.
///
/// Under a graded order a reduction never raises the degree, so the work is bounded by the
/// monomials below the dividend's degree. Under lex it is bounded only at one or two variables:
/// at three or more a reducer can trade one unit of `x_1` for a power of `x_2` that is itself
/// reduced into a higher power of `x_3`, and so on. With `Monomial`'s 0..=16 exponents, the
/// divisors of one 4-variable draw take the single monomial `x_1^15 x_2^5 x_3 x_4` to a remainder
/// of 196,214 terms of total degree 8,558, a minute of release-build time on a laptop (#1749).
/// The reduction terminates; it is the order, not a bug. Capping the exponents does not help: it
/// makes leading monomials divide more often, which makes the swell more common.
fn random_reduction_orders(variables: usize) -> &'static [MonomialOrder] {
    const ALL: [MonomialOrder; 3] = [
        MonomialOrder::Lexicographic,
        MonomialOrder::GradedLexicographic,
        MonomialOrder::GradedReverseLexicographic,
    ];
    if variables <= 2 {
        &ALL
    } else {
        &ALL[1..]
    }
}

// TODO: Proptest that Zero is the additive identity.

// TODO: test Neg

#[test]
// Zero is the additive identity.
fn test_add_zero_is_additive_identity() {
    type F = PrimeFieldElement64<337>;

    // 3xy + 14x^3
    let terms: Vec<_> = vec![
        (Monomial::<2>::new(&[1, 1]), F::new(3)),
        (Monomial::<2>::new(&[3, 0]), F::new(14)),
    ];
    let p = SparseMultiPoly::new(&terms);
    let zero = SparseMultiPoly::zero();

    assert_eq!(&p + &zero, p);
    assert_eq!(&zero + &p, p);
}

#[test]
fn test_add() {
    type F = PrimeFieldElement64<337>;

    // 3xy + 14x^3 + 5x^11*y^2
    let a = SparseMultiPoly::new(&[
        (Monomial::<2>::new(&[1, 1]), F::new(3)),
        (Monomial::<2>::new(&[3, 0]), F::new(14)),
        (Monomial::<2>::new(&[11, 2]), F::new(5)),
    ]);

    // 4 + x + y + 22xy
    let b = SparseMultiPoly::new(&[
        (Monomial::<2>::new(&[0, 0]), F::new(4)),
        (Monomial::<2>::new(&[1, 0]), F::new(1)),
        (Monomial::<2>::new(&[0, 1]), F::new(1)),
        (Monomial::<2>::new(&[1, 1]), F::new(22)),
    ]);

    // 4 + x + y + 25xy + 14x^3 + 5x^11*y^2
    let expected = SparseMultiPoly::new(&[
        (Monomial::<2>::new(&[0, 0]), F::new(4)),
        (Monomial::<2>::new(&[1, 0]), F::new(1)),
        (Monomial::<2>::new(&[0, 1]), F::new(1)),
        (Monomial::<2>::new(&[1, 1]), F::new(25)),
        (Monomial::<2>::new(&[3, 0]), F::new(14)),
        (Monomial::<2>::new(&[11, 2]), F::new(5)),
    ]);

    assert_eq!(&a + &b, expected);
    assert_eq!(&b + &a, expected);
}

/// Subtraction removes exactly what addition contributed.
#[test]
fn test_sub() {
    type F = PrimeFieldElement64<541>;
    let vars = ["x", "y"];
    let p: SparseMultiPoly<2, F> = SparseMultiPoly::parse("5*x^2*y + 3*x + 7", vars).unwrap();
    let q: SparseMultiPoly<2, F> = SparseMultiPoly::parse("3*x + 7", vars).unwrap();
    let expected: SparseMultiPoly<2, F> = SparseMultiPoly::parse("5*x^2*y", vars).unwrap();

    assert_eq!(&p - &q, expected);
    // Subtracting in the other order negates the result.
    assert_eq!(&q - &p, -expected.clone());
    // Terms that cancel are dropped rather than kept with a zero coefficient.
    assert_eq!(&q - &q, SparseMultiPoly::zero());
}

proptest! {
    /// a + b = b + a
    #[test]
    fn test_add_is_commutative(
        a in any::<SparseMultiPoly<2, PrimeFieldElement64<541>>>(),
        b in any::<SparseMultiPoly<2, PrimeFieldElement64<541>>>()) {
        prop_assert_eq!(&a + &b, &b + &a);
    }

    /// a - a = 0
    #[test]
    fn test_sub_is_additive_inverse(
        a in any::<SparseMultiPoly<2, PrimeFieldElement64<541>>>()) {
        prop_assert_eq!(&a - &a, SparseMultiPoly::zero());
        prop_assert_eq!(&a + &(-a.clone()), SparseMultiPoly::zero());
    }
}

#[test]
// Test a few things against Sage.
fn test_mul_spot_check() {
    type F = PrimeFieldElement64<541>;

    // 3*x*y + 14*x^3 + 5*x^11*y^2
    let p = SparseMultiPoly::new(&[
        (Monomial::<2>::new(&[1, 1]), F::new(3)),
        (Monomial::<2>::new(&[3, 0]), F::new(14)),
        (Monomial::<2>::new(&[11, 2]), F::new(5)),
    ]);

    // 4 + x + y + 22*x*y
    let q = SparseMultiPoly::new(&[
        (Monomial::<2>::new(&[0, 0]), F::new(4)),
        (Monomial::<2>::new(&[1, 0]), F::new(1)),
        (Monomial::<2>::new(&[0, 1]), F::new(1)),
        (Monomial::<2>::new(&[1, 1]), F::new(22)),
    ]);

    // sage: sage.misc.banner.version()
    // 'SageMath version 9.5, Release Date: 2022-01-30'
    // sage: P.<x,y,z> = PolynomialRing(GF(541), 3, order='lex')
    // sage: p = 3*x*y + 14*x^3 + 5*x^11*y^2
    // sage: q = 4 + x + y + 22*x*y
    // sage: p * q
    // 110*x^12*y^3 + 5*x^12*y^2 + 5*x^11*y^3 + 20*x^11*y^2 - 233*x^4*y + 14*x^4 + 14*x^3*y + 56*x^3 + 66*x^2*y^2 + 3*x^2*y + 3*x*y^2 + 12*x*y

    let expected = SparseMultiPoly::new(&[
        (Monomial::<2>::new(&[12, 3]), F::new(110)),
        (Monomial::<2>::new(&[12, 2]), F::new(5)),
        (Monomial::<2>::new(&[11, 3]), F::new(5)),
        (Monomial::<2>::new(&[11, 2]), F::new(20)),
        (Monomial::<2>::new(&[4, 1]), F::new(233).neg()),
        (Monomial::<2>::new(&[4, 0]), F::new(14)),
        (Monomial::<2>::new(&[3, 1]), F::new(14)),
        (Monomial::<2>::new(&[3, 0]), F::new(56)),
        (Monomial::<2>::new(&[2, 2]), F::new(66)),
        (Monomial::<2>::new(&[2, 1]), F::new(3)),
        (Monomial::<2>::new(&[1, 2]), F::new(3)),
        (Monomial::<2>::new(&[1, 1]), F::new(12)),
    ]);

    assert_eq!(&p * &q, expected);
}

proptest! {
    /// a * 1 = a
    #[test]
    fn test_mul_one_is_identity(
        a in any::<SparseMultiPoly<2, PrimeFieldElement64<541>>>()) {
        prop_assert_eq!(&a * &SparseMultiPoly::one(), a.clone());
        prop_assert_eq!(&a * &SparseMultiPoly::zero(), SparseMultiPoly::zero());
    }

    /// a * b = b * a
    #[test]
    fn test_mul_is_commutative(
        a in any::<SparseMultiPoly<2, PrimeFieldElement64<541>>>(),
        b in any::<SparseMultiPoly<2, PrimeFieldElement64<541>>>()) {
        prop_assert_eq!(&a * &b, &b * &a);
    }

    /// (a * b) * c = a * (b * c)
    #[test]
    fn test_mul_is_associative(
        a in any::<SparseMultiPoly<2, PrimeFieldElement64<541>>>(),
        b in any::<SparseMultiPoly<2, PrimeFieldElement64<541>>>(),
        c in any::<SparseMultiPoly<2, PrimeFieldElement64<541>>>()) {
        prop_assert_eq!(&(&a * &b) * &c, &a * &(&b * &c));
    }

    /// a * (b + c) = a * b + a * c
    #[test]
    fn test_mul_distributes_over_add(
        a in any::<SparseMultiPoly<2, PrimeFieldElement64<541>>>(),
        b in any::<SparseMultiPoly<2, PrimeFieldElement64<541>>>(),
        c in any::<SparseMultiPoly<2, PrimeFieldElement64<541>>>()) {
        prop_assert_eq!(&a * &(&b + &c), &(&a * &b) + &(&a * &c));
    }
}

/// `(a * b) * c = a * (b * c)` over `F` in `N` variables.
///
/// A proptest driven through [`TestRunner`] rather than written with `proptest!`, because the
/// macro expands to a `#[test]` item and so cannot sit inside `for_each_field!`'s generic body.
fn assert_mul_associates<const N: usize, F: FiniteField + Arbitrary>() {
    let strategy = (
        poly_strategy::<N, F>(4),
        poly_strategy::<N, F>(4),
        poly_strategy::<N, F>(4),
    );
    TestRunner::deterministic()
        .run(&strategy, |(a, b, c)| {
            prop_assert_eq!(&(&a * &b) * &c, &a * &(&b * &c));
            Ok(())
        })
        .unwrap();
}

/// `a * (b + c) = a * b + a * c` over `F` in `N` variables.
fn assert_mul_distributes<const N: usize, F: FiniteField + Arbitrary>() {
    let strategy = (
        poly_strategy::<N, F>(4),
        poly_strategy::<N, F>(4),
        poly_strategy::<N, F>(4),
    );
    TestRunner::deterministic()
        .run(&strategy, |(a, b, c)| {
            prop_assert_eq!(&a * &(&b + &c), &(&a * &b) + &(&a * &c));
            Ok(())
        })
        .unwrap();
}

// Multiplication associates, over every field and at two arities.
for_each_field!(
    fn multiplication_associates<F>() {
        assert_mul_associates::<2, F>();
        assert_mul_associates::<3, F>();
    }
);

// Multiplication distributes over addition, over every field and at two arities.
for_each_field!(
    fn multiplication_distributes<F>() {
        assert_mul_distributes::<2, F>();
        assert_mul_distributes::<3, F>();
    }
);

#[test]
fn test_div_rem() {
    type F = PrimeFieldElement64<541>;
    let vars = ["x", "y"];

    let p: SparseMultiPoly<2, F> =
        SparseMultiPoly::parse("5*x^11*y^2  + 14*x^3 + 3*x*y", vars).unwrap();

    {
        // p / 1 = p
        let (q, r) = p.div_rem(&SparseMultiPoly::one(), MonomialOrder::Lexicographic);
        assert_eq!(q, p);
        assert_eq!(r, SparseMultiPoly::zero());
    }

    {
        // p / p = 1
        let (q, r) = p.div_rem(&p, MonomialOrder::Lexicographic);
        assert_eq!(q, SparseMultiPoly::one());
        assert_eq!(r, SparseMultiPoly::zero());
    }

    {
        // p / x = 5*x^10*y^2 + 14*x^2 + 3*y
        let (q, r) = p.div_rem(
            &SparseMultiPoly::parse("x", vars).unwrap(),
            MonomialOrder::Lexicographic,
        );
        assert_eq!(
            q,
            SparseMultiPoly::parse("3*y + 14*x^2 + 5*x^10*y^2", vars).unwrap()
        );
        assert_eq!(r, SparseMultiPoly::zero());
    }

    {
        // p / y = (5*x^11*y + 3*x) * y + 14*x^3
        //
        // Both 5*x^11*y^2 and 3*x*y are divisible by y, so both belong in the quotient. This
        // expectation previously stopped at the first irreducible term and left 3*x*y in the
        // remainder, where it was still divisible by the divisor.
        let (q, r) = p.div_rem(
            &SparseMultiPoly::parse("y", vars).unwrap(),
            MonomialOrder::Lexicographic,
        );
        assert_eq!(q, SparseMultiPoly::parse("5*x^11*y + 3*x", vars).unwrap());
        assert_eq!(r, SparseMultiPoly::parse("14*x^3", vars).unwrap());
    }
}

#[test]
fn test_multi_div_rem() {
    type F = PrimeFieldElement64<541>;
    let vars = ["x", "y"];
    let order = MonomialOrder::Lexicographic;

    let p: SparseMultiPoly<2, F> =
        SparseMultiPoly::parse("5*x^11*y^2  + 14*x^3 + 3*x*y", vars).unwrap();
    let divisors = [
        SparseMultiPoly::parse("x", vars).unwrap(),
        SparseMultiPoly::parse("x*y", vars).unwrap(),
        SparseMultiPoly::parse("y", vars).unwrap(),
    ];

    let (quotients, remainder) = p.multi_div_rem(&divisors, order);

    assert_eq!(quotients.len(), divisors.len());

    // no monomial in r is divisible by the leading term of any divisor.
    for divisor in &divisors {
        for monomial in remainder.terms.keys() {
            assert_eq!(
                None,
                monomial.checked_div(&divisor.leading_term(order).monomial)
            );
        }
    }

    // p = q_0 * f_0 + q_1 * f_1 + ... + q_{k-1} * f_{k-1} + r
    let mut p_recovered = remainder.clone();
    for (i, divisor) in divisors.iter().enumerate() {
        p_recovered += &quotients[i] * divisor;
    }
    assert_eq!(p, p_recovered);
}

/// Division leaves a remainder no monomial of which is divisible by the divisor's lead.
///
/// Regression test: `div_rem` used to return as soon as the *leading* term was not
/// divisible, leaving lower reducible terms behind. The identity f = q*g + r still held, so
/// only the normal-form property was violated.
#[test]
fn test_div_rem_reduces_every_divisible_term() {
    type F = PrimeFieldElement64<13>;
    let vars = ["x", "y", "z"];
    let parse = |s: &str| MultivariatePolynomial::<3, F>::parse(s, vars).unwrap();

    for order in ALL_ORDERS {
        // LT(x^2 + y) is x^2 under every order here, which y does not divide — but the
        // lower term y does.
        let f = parse("x^2 + y");
        let g = parse("y");
        let (q, r) = f.div_rem(&g, order);

        assert_eq!(q, parse("1"), "{}", order.name());
        assert_eq!(r, parse("x^2"), "{}", order.name());
        assert_eq!(&(&q * &g) + &r, f, "{}: f = q*g + r violated", order.name());
        assert!(
            !r.terms()
                .keys()
                .any(|m| m.checked_div(&g.leading_monomial(order)).is_some()),
            "{}: remainder still has a term divisible by LT(g)",
            order.name()
        );
    }
}

/// `div_rem` agrees with `multi_div_rem` given a single divisor.
///
/// `multi_div_rem` already satisfied the contract, so it serves as the oracle.
#[test]
fn test_div_rem_agrees_with_multi_div_rem() {
    type F = PrimeFieldElement64<13>;
    let vars = ["x", "y", "z"];
    let parse = |s: &str| MultivariatePolynomial::<3, F>::parse(s, vars).unwrap();

    let cases = [
        ("x^2 + y", "y"),
        ("x^2*y + x + y + 1", "y"),
        ("x^3 + x^2*y + z", "x^2"),
        ("x*y*z + x + y + z + 1", "z"),
        ("x^2 + 2*x*y + y^2", "x + y"),
        ("x^5 + 1", "x^2 + 1"),
        ("z^4 + y^2 + x", "x"),
    ];

    for order in ALL_ORDERS {
        for (dividend, divisor) in cases {
            let f = parse(dividend);
            let g = parse(divisor);
            let (q, r) = f.div_rem(&g, order);
            let (qs, r_multi) = f.multi_div_rem(std::slice::from_ref(&g), order);
            assert_eq!(
                (q, r),
                (qs[0].clone(), r_multi),
                "{} / {} under {}",
                dividend,
                divisor,
                order.name()
            );
        }
    }
}

proptest! {
    /// Over random input, division satisfies both halves of its contract.
    #[test]
    fn test_div_rem_contract(
        f in any::<MultivariatePolynomial<3, PrimeFieldElement64<13>>>(),
        g in any::<MultivariatePolynomial<3, PrimeFieldElement64<13>>>()) {
        prop_assume!(!g.is_zero());
        for order in ALL_ORDERS {
            let (q, r) = f.div_rem(&g, order);
            // f = q*g + r
            prop_assert_eq!(&(&q * &g) + &r, f.clone(), "{}", order.name());
            // and no monomial of r is divisible by LT(g)
            let lead = g.leading_monomial(order);
            for m in r.terms().keys() {
                prop_assert!(
                    m.checked_div(&lead).is_none(),
                    "{}: {:?} is divisible by LT(g) = {:?}",
                    order.name(), m.exponents(), lead.exponents()
                );
            }
        }
    }
}

/// `normal_form` agrees with `multi_div_rem` on **random** inputs, over several fields,
/// arities and all three orders.
///
/// The hand-written cases below cover the shapes someone thought of. This covers the one
/// nobody can enumerate: where the shifted divisor tail lands *inside* the working polynomial,
/// which is the boundary the windowed merge in `subtract_shifted` computes with
/// `partition_point`. An off-by-one there would drop or duplicate exactly one term, and
/// `multi_div_rem` — which reduces by rebuilding polynomials and never calls
/// `subtract_shifted` — is the independent oracle that would catch it.
///
/// The draws are deterministic, and lex is drawn only at one and two variables
/// (`random_reduction_orders`): with a fresh seed on every run and lex at every arity, one run
/// spent more than 14 minutes on a single draw and the draw could not be replayed (#1749).
#[test]
fn test_normal_form_agrees_with_multi_div_rem_on_random_input() {
    fn case<const N: usize, F: FiniteField + Arbitrary>() {
        let mut runner = TestRunner::deterministic();
        runner
            .run(
                &(
                    poly_strategy::<N, F>(12),
                    vec(poly_strategy::<N, F>(5), 1..5),
                ),
                |(dividend, divisors)| {
                    let divisors: Vec<_> = divisors.into_iter().filter(|d| !d.is_zero()).collect();
                    if divisors.is_empty() {
                        return Ok(());
                    }
                    for &order in random_reduction_orders(N) {
                        prop_assert_eq!(
                            dividend.normal_form(&divisors, order),
                            dividend.multi_div_rem(&divisors, order).1,
                            "{}",
                            order.name()
                        );
                    }
                    Ok(())
                },
            )
            .expect("normal_form agrees with its oracle on random input");
    }
    case::<1, PrimeFieldElement64<13>>();
    case::<2, PrimeFieldElement64<13>>();
    case::<3, PrimeFieldElement64<7>>();
    case::<4, PrimeFieldElement64<2147483647>>();
    case::<6, PrimeFieldElement64<13>>();
}

/// The windowed merge's prefix boundary, exercised directly rather than through a reduction.
///
/// `subtract_shifted` binary-searches for the smallest shifted tail term and copies everything
/// below it. These cases put the boundary at each of the three places it can be: below every
/// working term, above every working term, and strictly inside.
#[test]
fn test_the_merge_window_is_correct_at_each_boundary() {
    type F = PrimeFieldElement64<13>;
    let order = MonomialOrder::Lexicographic;
    let vars = ["x"];
    let parse = |s: &str| MultivariatePolynomial::<1, F>::parse(s, vars).unwrap();

    // Reducing by `x^k - 1` shifts a tail of `{1}` to `{x^{d-k}}`, so the boundary's position
    // inside the working polynomial is controlled by `k` against the dividend's spread.
    let cases: [(&str, &str); 5] = [
        // The tail lands below every surviving term.
        ("x^9 + x^8 + x^7", "x^9 - 1"),
        // The tail lands above every surviving term.
        ("x^9 + x + 1", "x^9 - x^8"),
        // Strictly inside.
        ("x^9 + x^6 + x^3 + 1", "x^9 - x^5"),
        ("x^12 + x^7 + x^2", "x^12 - x^4"),
        // And a case where the merge cancels, which only fires on `Ordering::Equal`.
        ("x^9 + x^4", "x^9 + x^4"),
    ];

    for (dividend, divisor) in cases {
        let f = parse(dividend);
        let d = parse(divisor);
        assert_eq!(
            f.normal_form(std::slice::from_ref(&d), order),
            f.multi_div_rem(std::slice::from_ref(&d), order).1,
            "{dividend} modulo {divisor}"
        );
    }
}

/// `normal_form` returns exactly the remainder `multi_div_rem` does.
///
/// `multi_div_rem` is the existing, independently tested implementation, so it is the oracle
/// for the optimized one. Divisor order matters to both, so the sets are passed in the same
/// order rather than sorted.
#[test]
fn test_normal_form_agrees_with_multi_div_rem() {
    type F = PrimeFieldElement64<13>;
    let vars = ["x", "y", "z"];
    let parse = |s: &str| MultivariatePolynomial::<3, F>::parse(s, vars).unwrap();

    let cases: Vec<(&str, Vec<&str>)> = vec![
        ("x^2 + y", vec!["y"]),
        ("x^2 + y", vec!["x"]),
        ("x^2*y + x + y + 1", vec!["y", "x"]),
        ("x^3 + x^2*y + z", vec!["x^2", "y"]),
        ("x*y*z + x + y + z + 1", vec!["z", "y", "x"]),
        ("x^2 + 2*x*y + y^2", vec!["x + y"]),
        ("x^5 + 1", vec!["x^2 + 1"]),
        ("z^4 + y^2 + x", vec!["x", "y", "z"]),
        // Divisor order changes the remainder, so both must agree on each arrangement.
        ("x^2*y^2 + x*y + 1", vec!["x*y - 1", "y^2 - 1"]),
        ("x^2*y^2 + x*y + 1", vec!["y^2 - 1", "x*y - 1"]),
        // A reducible lower term beneath an irreducible lead.
        ("z^5 + x*y", vec!["x"]),
        // A divisor that cannot reduce anything.
        ("x + y + z", vec!["x^9"]),
        // A zero divisor mixed in must be ignored by both.
        ("x^2 + y", vec!["y", "0"]),
        ("x^2 + y", vec!["0", "y"]),
    ];

    for order in ALL_ORDERS {
        for (dividend, divisors) in &cases {
            let f = parse(dividend);
            let ds: Vec<MultivariatePolynomial<3, F>> = divisors.iter().map(|s| parse(s)).collect();
            assert_eq!(
                f.normal_form(&ds, order),
                f.multi_div_rem(&ds, order).1,
                "{} modulo {:?} under {}",
                dividend,
                divisors,
                order.name()
            );
        }
    }
}

proptest! {
    /// Over random input, `normal_form` matches the oracle and satisfies the contract.
    #[test]
    fn test_normal_form_matches_the_oracle(
        f in any::<MultivariatePolynomial<3, PrimeFieldElement64<13>>>(),
        d1 in any::<MultivariatePolynomial<3, PrimeFieldElement64<13>>>(),
        d2 in any::<MultivariatePolynomial<3, PrimeFieldElement64<13>>>()) {
        prop_assume!(!d1.is_zero() || !d2.is_zero());
        let divisors = [d1, d2];
        for order in ALL_ORDERS {
            let normal = f.normal_form(&divisors, order);
            prop_assert_eq!(
                normal.clone(),
                f.multi_div_rem(&divisors, order).1,
                "{}", order.name()
            );
            // And the defining property: nothing left is reducible.
            for m in normal.terms().keys() {
                for d in divisors.iter().filter(|d| !d.is_zero()) {
                    prop_assert!(
                        m.checked_div(&d.leading_monomial(order)).is_none(),
                        "{}: {:?} is still divisible", order.name(), m.exponents()
                    );
                }
            }
        }
    }
}

/// Reduction by a set containing only zeros leaves the polynomial untouched.
#[test]
fn test_normal_form_with_no_usable_divisors() {
    type F = PrimeFieldElement64<13>;
    let vars = ["x", "y", "z"];
    let f = MultivariatePolynomial::<3, F>::parse("x^2 + y", vars).unwrap();
    let zero = MultivariatePolynomial::<3, F>::zero();
    for order in ALL_ORDERS {
        assert_eq!(f.normal_form(&[], order), f, "{}", order.name());
        assert_eq!(
            f.normal_form(std::slice::from_ref(&zero), order),
            f,
            "{}",
            order.name()
        );
    }
}

/// Reduction by a non-monic divisor scales by the leading coefficient's inverse.
///
/// Buchberger makes every reducer monic, so the non-monic path is only reachable through the
/// public API and would otherwise go untested by the Gröbner tests.
#[test]
fn test_normal_form_by_a_non_monic_divisor() {
    type F = PrimeFieldElement64<13>;
    let vars = ["x", "y"];
    // 3x - 1 has leading coefficient 3, whose inverse mod 13 is 9.
    let divisor = MultivariatePolynomial::<2, F>::parse("3*x - 1", vars).unwrap();
    let f = MultivariatePolynomial::<2, F>::parse("x^2 + y", vars).unwrap();

    for order in ALL_ORDERS {
        // The quotient is 9x + 3 and (9x + 3)(3x - 1) = 27x^2 - 3 = x^2 - 3 mod 13, so the
        // normal form is y + 3. Note 1/3 = 9 and 9/3 = 3 mod 13.
        let expected = MultivariatePolynomial::<2, F>::parse("y + 3", vars).unwrap();
        assert_eq!(
            f.normal_form(std::slice::from_ref(&divisor), order),
            expected,
            "{}",
            order.name()
        );
        // And it still agrees with the independent oracle.
        assert_eq!(
            f.normal_form(std::slice::from_ref(&divisor), order),
            f.multi_div_rem(std::slice::from_ref(&divisor), order).1,
            "{}",
            order.name()
        );
    }
}

const ALL_ORDERS: [MonomialOrder; 3] = [
    MonomialOrder::Lexicographic,
    MonomialOrder::GradedLexicographic,
    MonomialOrder::GradedReverseLexicographic,
];

// === in-place Add, Sub and scale (#361) ===
//
// The collecting forms mutate one operand's map instead of building a third, so the risk they
// carry is not a wrong sum but a wrong *representation*: a coefficient that cancelled and was
// left in the map, or a term merged into the operand that was supposed to be read-only. Every
// test below pins one of those.
//
// `a += &a` and `a -= &a` are not spellable in safe Rust — `&mut a` and `&a` cannot coexist —
// so self-assignment is exercised through a clone, which is the aliasing the borrow checker
// does permit and the one `div_rem`'s `working -= &q * divisor` actually reaches.

/// Three polynomials with overlapping support, so merging them exercises hit, miss and cancel.
fn overlapping_triple<const N: usize, F: FiniteField>() -> (
    SparseMultiPoly<N, F>,
    SparseMultiPoly<N, F>,
    SparseMultiPoly<N, F>,
) {
    let mut low = [0u32; N];
    low[0] = 1;
    let mut mid = [0u32; N];
    mid[N - 1] = 2;
    let mut high = [1u32; N];

    let a = SparseMultiPoly::new(&[
        (Monomial::new(&low), F::new(3)),
        (Monomial::new(&mid), F::new(5)),
    ]);
    let b = SparseMultiPoly::new(&[
        (Monomial::new(&mid), F::new(7)),
        (Monomial::new(&high), F::new(11)),
    ]);
    high[0] += 1;
    let c = SparseMultiPoly::new(&[(Monomial::new(&high), F::new(13))]);
    (a, b, c)
}

/// `a += &b` leaves `a` equal to `&a + &b`, and leaves `b` untouched.
#[test]
fn test_add_assign_agrees_with_add_and_does_not_disturb_the_right_operand() {
    type F = PrimeFieldElement64<541>;
    let (a, b, _) = overlapping_triple::<3, F>();
    let expected = &a + &b;
    let b_before = b.clone();

    let mut accumulator = a.clone();
    accumulator += &b;
    assert_eq!(accumulator, expected);
    assert_eq!(b, b_before, "the right operand was mutated");
}

/// `a -= &b` leaves `a` equal to `&a - &b`, and leaves `b` untouched.
#[test]
fn test_sub_assign_agrees_with_sub_and_does_not_disturb_the_right_operand() {
    type F = PrimeFieldElement64<541>;
    let (a, b, _) = overlapping_triple::<3, F>();
    let expected = &a - &b;
    let b_before = b.clone();

    let mut accumulator = a.clone();
    accumulator -= &b;
    assert_eq!(accumulator, expected);
    assert_eq!(b, b_before, "the right operand was mutated");
}

/// Every ownership spelling of `+` and `-` returns the same polynomial.
#[test]
fn test_add_and_sub_agree_across_every_ownership_spelling() {
    type F = PrimeFieldElement64<541>;
    let (a, b, _) = overlapping_triple::<2, F>();
    let sum = &a + &b;
    let difference = &a - &b;

    assert_eq!(a.clone() + &b, sum);
    assert_eq!(&a + b.clone(), sum);
    assert_eq!(a.clone() + b.clone(), sum);
    assert_eq!(&mut a.clone() + &mut b.clone(), sum);
    assert_eq!(
        {
            let mut t = a.clone();
            t += b.clone();
            t
        },
        sum
    );
    assert_eq!(
        {
            let mut t = a.clone();
            t += &b;
            t
        },
        sum
    );

    assert_eq!(a.clone() - &b, difference);
    assert_eq!(&a - b.clone(), difference);
    assert_eq!(a.clone() - b.clone(), difference);
    assert_eq!(&mut a.clone() - &mut b.clone(), difference);
    assert_eq!(
        {
            let mut t = a.clone();
            t -= b.clone();
            t
        },
        difference
    );
    assert_eq!(
        {
            let mut t = a.clone();
            t -= &b;
            t
        },
        difference
    );
}

/// Adding a clone of a polynomial to itself doubles it rather than aliasing the accumulator.
#[test]
fn test_add_assign_of_a_clone_of_self_doubles() {
    type F = PrimeFieldElement64<541>;
    let (a, _, _) = overlapping_triple::<3, F>();
    let doubled = a.scale(&F::new(2));

    let mut owned = a.clone();
    owned += a.clone();
    assert_eq!(owned, doubled);

    let mut borrowed = a.clone();
    borrowed += &a.clone();
    assert_eq!(borrowed, doubled);
    assert_eq!(borrowed.terms().len(), a.terms().len(), "support changed");
}

/// Subtracting a clone of a polynomial from itself is the zero polynomial, with no terms left.
#[test]
fn test_sub_assign_of_a_clone_of_self_is_the_empty_polynomial() {
    type F = PrimeFieldElement64<541>;
    let (a, _, _) = overlapping_triple::<3, F>();

    let mut owned = a.clone();
    owned -= a.clone();
    assert!(owned.is_zero());
    assert!(
        owned.terms().is_empty(),
        "a cancelled monomial was kept with a zero coefficient: {:?}",
        owned.terms()
    );

    let mut borrowed = a.clone();
    borrowed -= &a.clone();
    assert_eq!(borrowed, SparseMultiPoly::zero());
    assert!(borrowed.terms().is_empty());
}

/// `+=` and `-=` drop a monomial whose coefficient cancels rather than storing a zero.
#[test]
fn test_in_place_add_and_sub_drop_cancelled_monomials() {
    type F = PrimeFieldElement64<13>;
    let x = Monomial::<2>::new(&[1, 0]);
    let y = Monomial::<2>::new(&[0, 1]);

    // 5x + y plus 8x is y: 5 + 8 = 13 = 0 mod 13.
    let mut p: SparseMultiPoly<2, F> = SparseMultiPoly::new(&[(x, F::new(5)), (y, F::new(1))]);
    p += SparseMultiPoly::new(&[(x, F::new(8))]);
    assert_eq!(p, SparseMultiPoly::new(&[(y, F::new(1))]));
    assert!(!p.terms().contains_key(&x), "x survived its cancellation");
    assert!(p.terms().values().all(|c| !c.is_zero()));

    // And by subtraction, which cancels on equal coefficients.
    let mut q: SparseMultiPoly<2, F> = SparseMultiPoly::new(&[(x, F::new(5)), (y, F::new(1))]);
    q -= SparseMultiPoly::new(&[(x, F::new(5))]);
    assert_eq!(q, SparseMultiPoly::new(&[(y, F::new(1))]));
    assert!(!q.terms().contains_key(&x));
    assert!(q.terms().values().all(|c| !c.is_zero()));
}

/// Adding a monomial that cancels and then adding it back restores the term.
///
/// A map entry removed on cancellation must be re-insertable; an implementation that left a
/// zero behind would pass the first half of this and fail nothing else.
#[test]
fn test_a_cancelled_monomial_can_be_added_back() {
    type F = PrimeFieldElement64<13>;
    let x = Monomial::<2>::new(&[1, 0]);
    let p: SparseMultiPoly<2, F> = SparseMultiPoly::new(&[(x, F::new(4))]);

    let mut accumulator = p.clone();
    accumulator -= &p;
    assert!(accumulator.terms().is_empty());
    accumulator += &p;
    assert_eq!(accumulator, p);
}

/// `scale_assign` agrees with `scale`, including the zero and one factors.
#[test]
fn test_scale_assign_agrees_with_scale() {
    type F = PrimeFieldElement64<541>;
    let (a, _, _) = overlapping_triple::<3, F>();

    for factor in [F::zero(), F::one(), F::new(7), F::new(540)] {
        let mut scaled = a.clone();
        scaled.scale_assign(&factor);
        assert_eq!(scaled, a.scale(&factor), "factor {}", factor);
        assert!(scaled.terms().values().all(|c| !c.is_zero()));
    }

    // Scaling by zero is the zero polynomial held as no terms at all, not as zero coefficients.
    let mut zeroed = a.clone();
    zeroed.scale_assign(&F::zero());
    assert!(zeroed.terms().is_empty());

    // Scaling by one is the identity, on the support as well as on the value.
    let mut unchanged = a.clone();
    unchanged.scale_assign(&F::one());
    assert_eq!(unchanged, a);
}

/// Negation is the additive inverse and keeps no zero coefficient.
#[test]
fn test_neg_is_the_additive_inverse_in_place() {
    type F = PrimeFieldElement64<541>;
    let (a, _, _) = overlapping_triple::<3, F>();

    let negated = -a.clone();
    assert_eq!(negated.terms().len(), a.terms().len());
    assert!(negated.terms().values().all(|c| !c.is_zero()));
    assert_eq!(&a + &negated, SparseMultiPoly::zero());
    assert_eq!(-negated, a);
}

/// `+=` agrees with `+`, `-=` with `-`, and addition associates, over `F` in `N` variables.
fn assert_in_place_add_agrees<const N: usize, F: FiniteField + Arbitrary>() {
    let strategy = (
        poly_strategy::<N, F>(4),
        poly_strategy::<N, F>(4),
        poly_strategy::<N, F>(4),
    );
    TestRunner::deterministic()
        .run(&strategy, |(a, b, c)| {
            let mut accumulated = a.clone();
            accumulated += &b;
            prop_assert_eq!(&accumulated, &(&a + &b));

            let mut subtracted = a.clone();
            subtracted -= &b;
            prop_assert_eq!(&subtracted, &(&a - &b));

            // (a + b) + c = a + (b + c), folded in place on the left as the MDS layer does.
            let mut folded = a.clone();
            folded += &b;
            folded += &c;
            prop_assert_eq!(&folded, &(&a + &(&b + &c)));

            // No operation leaves a zero coefficient in the map.
            for p in [&accumulated, &subtracted, &folded] {
                prop_assert!(p.terms().values().all(|coefficient| !coefficient.is_zero()));
            }

            // Scaling in place agrees with scaling out of place, including by zero. The third
            // factor is drawn rather than written as `F::new(3)`, which is unimplemented for
            // the binary fields `for_each_field!` covers.
            let drawn = b.leading_coefficient(MonomialOrder::Lexicographic);
            for factor in [F::zero(), F::one(), drawn] {
                let mut scaled = a.clone();
                scaled.scale_assign(&factor);
                prop_assert_eq!(&scaled, &a.scale(&factor));
            }
            Ok(())
        })
        .unwrap();
}

// In-place addition, subtraction and scaling agree with the allocating forms, over every field
// and at three arities.
for_each_field!(
    fn in_place_arithmetic_agrees<F>() {
        assert_in_place_add_agrees::<1, F>();
        assert_in_place_add_agrees::<2, F>();
        assert_in_place_add_agrees::<3, F>();
    }
);

/// Counting cannot change the answer: the two entry points agree on random inputs over
/// several fields and arities, which is what makes the counted path usable as evidence about
/// the uncounted one.
#[test]
fn test_counting_does_not_change_the_normal_form() {
    fn case<const N: usize, F: FiniteField + Arbitrary>() {
        let mut runner = TestRunner::deterministic();
        runner
            .run(
                &(
                    poly_strategy::<N, F>(8),
                    vec(poly_strategy::<N, F>(4), 1..4),
                ),
                |(dividend, divisors)| {
                    let divisors: Vec<_> = divisors.into_iter().filter(|d| !d.is_zero()).collect();
                    if divisors.is_empty() {
                        return Ok(());
                    }
                    for &order in random_reduction_orders(N) {
                        let plain = dividend.normal_form(&divisors, order);
                        let (counted, _) = dividend.normal_form_counted(&divisors, order);
                        prop_assert_eq!(&plain, &counted);
                    }
                    Ok(())
                },
            )
            .expect("counted and uncounted normal forms agree");
    }
    case::<2, PrimeFieldElement64<13>>();
    case::<3, PrimeFieldElement64<7>>();
    case::<4, PrimeFieldElement64<2147483647>>();
}

/// The counters describe a reduction that does no work: an irreducible dividend pops its own
/// terms once, keeps all of them, and takes no reduction step.
#[test]
fn test_an_irreducible_dividend_shows_no_swell() {
    type F = PrimeFieldElement64<13>;
    let order = MonomialOrder::GradedReverseLexicographic;
    let dividend =
        MultivariatePolynomial::<2, F>::parse("x + y", ["x", "y"]).expect("a polynomial");
    let divisor =
        MultivariatePolynomial::<2, F>::parse("x^5*y^5", ["x", "y"]).expect("a polynomial");

    let (remainder, counts) = dividend.normal_form_counted(&[divisor], order);

    assert_eq!(remainder, dividend, "nothing divides, so nothing reduces");
    assert_eq!(counts.calls, 1);
    assert_eq!(counts.reduction_steps, 0);
    assert_eq!(counts.terms_popped, 2);
    assert_eq!(counts.remainder_terms, 2);
    assert_eq!(counts.terms_rewritten, 0);
    assert_eq!(counts.swell_factor(), 1.0, "every term looked at survived");
    // One divisor, so one test per term popped.
    assert_eq!(counts.divisor_tests, 2);
    assert_eq!(counts.divisor_tests_per_term(), 1.0);
}

/// And the counters separate the two costs they exist to separate. Reducing `x^n` by `x - 1`
/// pops one term per degree step and keeps exactly one, so the swell factor grows with `n`
/// while the scan length stays at one divisor.
#[test]
fn test_the_counters_separate_swell_from_scan_length() {
    type F = PrimeFieldElement64<13>;
    let order = MonomialOrder::Lexicographic;
    let divisor = MultivariatePolynomial::<1, F>::parse("x - 1", ["x"]).expect("a polynomial");

    let mut previous_swell = 0.0;
    for degree in [4u32, 8, 16] {
        let dividend = MultivariatePolynomial::<1, F>::parse(&format!("x^{degree}"), ["x"])
            .expect("a polynomial");
        let (remainder, counts) =
            dividend.normal_form_counted(std::slice::from_ref(&divisor), order);

        assert_eq!(remainder, MultivariatePolynomial::<1, F>::one());
        // `x^d -> x^{d-1} -> ... -> 1`: one reduction step per degree, one surviving term.
        assert_eq!(counts.reduction_steps, degree as usize);
        assert_eq!(counts.remainder_terms, 1);
        assert_eq!(counts.terms_popped, degree as usize + 1);
        // Swell grows with the degree; the scan never does, because there is one divisor.
        assert!(counts.swell_factor() > previous_swell);
        previous_swell = counts.swell_factor();
        assert_eq!(counts.divisor_tests_per_term(), 1.0);
    }
}

/// The three merge regions partition the rewritten terms exactly, on every reduction.
#[test]
fn test_the_merge_regions_partition_the_rewritten_terms() {
    fn case<const N: usize, F: FiniteField + Arbitrary>() {
        let mut runner = TestRunner::deterministic();
        runner
            .run(
                &(
                    poly_strategy::<N, F>(10),
                    vec(poly_strategy::<N, F>(5), 1..4),
                ),
                |(dividend, divisors)| {
                    let divisors: Vec<_> = divisors.into_iter().filter(|d| !d.is_zero()).collect();
                    if divisors.is_empty() {
                        return Ok(());
                    }
                    for &order in random_reduction_orders(N) {
                        let (_, c) = dividend.normal_form_counted(&divisors, order);
                        prop_assert_eq!(
                            c.terms_below_window + c.terms_in_merge_span + c.terms_above_window,
                            c.terms_rewritten,
                            "the regions must partition the rewrite, {}",
                            order.name()
                        );
                        // And each shifted tail term is multiplied out at most once a step,
                        // rather than once per working term the merge steps over it.
                        prop_assert!(
                            c.merge_monomial_multiplies
                                <= c.tail_terms_merged + 2 * c.reduction_steps,
                            "{} multiplies for {} tail terms over {} steps, {}",
                            c.merge_monomial_multiplies,
                            c.tail_terms_merged,
                            c.reduction_steps,
                            order.name()
                        );
                    }
                    Ok(())
                },
            )
            .expect("the merge regions partition the rewritten terms");
    }
    case::<2, PrimeFieldElement64<13>>();
    case::<3, PrimeFieldElement64<7>>();
    case::<4, PrimeFieldElement64<2147483647>>();
}

/// A merge that steps a long way over one shifted tail term multiplies it out once, not once
/// per working term stepped over.
#[test]
fn test_the_merge_multiplies_each_tail_term_once() {
    type F = PrimeFieldElement64<13>;
    let order = MonomialOrder::Lexicographic;
    let parse = |s: &str| MultivariatePolynomial::<1, F>::parse(s, ["x"]).unwrap();

    // `x^30 - x^29 - x` shifts its tail to `{x, x^29}` at quotient 1, so the window's prefix
    // is the single term `1` and the merge then walks `x^2 … x^15` against `x^29` — fourteen
    // working terms for which `x^29` is the same product every time.
    let dividend = parse(
        "x^30 + x^15 + x^14 + x^13 + x^12 + x^11 + x^10 + x^9 + x^8 + x^7 + x^6 + x^5 \
         + x^4 + x^3 + x^2 + x + 1",
    );
    let divisor = parse("x^30 - x^29 - x");
    let (remainder, counts) = dividend.normal_form_counted(std::slice::from_ref(&divisor), order);

    assert_eq!(
        remainder,
        dividend
            .multi_div_rem(std::slice::from_ref(&divisor), order)
            .1
    );
    assert!(
        counts.terms_in_merge_span >= 14,
        "the merge has to actually walk the span: {}",
        counts.terms_in_merge_span
    );
    assert!(
        counts.merge_monomial_multiplies <= counts.tail_terms_merged + 2 * counts.reduction_steps,
        "{} multiplies for {} tail terms over {} steps",
        counts.merge_monomial_multiplies,
        counts.tail_terms_merged,
        counts.reduction_steps
    );
}

/// The region counters put the whole rewrite below the window when the shifted tail lands above
/// every working term, and in the merge span when it straddles them.
#[test]
fn test_the_region_counters_locate_the_shifted_tail() {
    type F = PrimeFieldElement64<13>;
    let order = MonomialOrder::Lexicographic;
    let parse = |s: &str| MultivariatePolynomial::<1, F>::parse(s, ["x"]).unwrap();

    // `x^9 + x^5 + x^4 + x^3` reduced by `x^9 - x^8` shifts the tail to `{x^8}`, above every
    // surviving term — so the one reduction step's whole working polynomial is prefix.
    let (_, high) = parse("x^9 + x^5 + x^4 + x^3")
        .normal_form_counted(std::slice::from_ref(&parse("x^9 - x^8")), order);
    assert_eq!(high.reduction_steps, 1);
    assert_eq!(high.terms_below_window, 3, "all three terms are below x^8");
    assert_eq!(high.terms_in_merge_span, 0);
    assert_eq!(high.terms_above_window, 0);

    // The same dividend reduced by `x^9 - 1` shifts the tail to `{1}`, below every surviving
    // term — so nothing is prefix and the merge walks to the first tail term's position.
    let (_, low) = parse("x^9 + x^5 + x^4 + x^3")
        .normal_form_counted(std::slice::from_ref(&parse("x^9 - 1")), order);
    assert_eq!(low.terms_below_window, 0, "1 is below every working term");
    assert!(
        low.terms_in_merge_span + low.terms_above_window > 0,
        "the rewrite has to land in one of the other two regions"
    );
}

/// An irreducible dividend takes no reduction step, so every merge-region counter stays zero.
#[test]
fn test_no_reduction_step_means_no_merge_work() {
    type F = PrimeFieldElement64<13>;
    let order = MonomialOrder::GradedReverseLexicographic;
    let dividend =
        MultivariatePolynomial::<2, F>::parse("x + y", ["x", "y"]).expect("a polynomial");
    let divisor =
        MultivariatePolynomial::<2, F>::parse("x^5*y^5", ["x", "y"]).expect("a polynomial");

    let (_, counts) = dividend.normal_form_counted(&[divisor], order);

    assert_eq!(counts.reduction_steps, 0);
    assert_eq!(counts.terms_below_window, 0);
    assert_eq!(counts.terms_in_merge_span, 0);
    assert_eq!(counts.terms_above_window, 0);
    assert_eq!(counts.merge_monomial_multiplies, 0);
    assert_eq!(counts.merge_comparisons, 0);
    assert_eq!(counts.merge_span_share(), 0.0);
}

/// Accumulating counts across reductions adds the totals and takes the maximum of the peak,
/// which is what lets one value describe a whole interreduction.
#[test]
fn test_counts_accumulate_totals_and_peaks() {
    use crate::poly::NormalFormCounts;
    let mut total = NormalFormCounts::default();
    let a = NormalFormCounts {
        calls: 1,
        terms_popped: 10,
        max_working_terms: 7,
        remainder_terms: 2,
        ..Default::default()
    };
    let b = NormalFormCounts {
        calls: 1,
        terms_popped: 30,
        max_working_terms: 4,
        remainder_terms: 3,
        ..Default::default()
    };
    total.add(&a);
    total.add(&b);
    assert_eq!(total.calls, 2);
    assert_eq!(total.terms_popped, 40);
    assert_eq!(total.max_working_terms, 7, "a peak is a maximum, not a sum");
    assert_eq!(total.remainder_terms, 5);
    assert_eq!(total.swell_factor(), 8.0);
}

/// `normal_form_modulo` agrees with `normal_form` and `multi_div_rem` on a Gröbner basis.
///
/// The differential the issue asks for: the new entry point must not be a second reduction
/// algorithm, only a validated one.
#[test]
fn test_normal_form_modulo_agrees_with_the_existing_paths() {
    type F = PrimeFieldElement64<13>;
    let vars = ["x", "y", "z"];
    let parse = |s: &str| MultivariatePolynomial::<3, F>::parse(s, vars).unwrap();
    let system = [parse("x^2 + y*z - 1"), parse("y^2 - z"), parse("z^2 - x")];
    for order in ALL_ORDERS {
        let basis = buchberger(&system, order);
        for dividend in [
            parse("x^3*y + z^2"),
            parse("x*y*z + x + y + z + 1"),
            parse("y^4 - x^2*z^3"),
            parse("7"),
        ] {
            let got = dividend.normal_form_modulo(&basis, order).unwrap();
            assert_eq!(got, dividend.normal_form(&basis, order), "{}", order.name());
            assert_eq!(
                got,
                dividend.multi_div_rem(&basis, order).1,
                "{}",
                order.name()
            );
        }
    }
}

/// Against a Gröbner basis the normal form does not depend on the order the basis is given in.
///
/// This is the guarantee `normal_form_modulo` documents and `normal_form` does not: with an
/// arbitrary divisor set the first divisor whose leading term divides is the one applied, so
/// the remainder is a function of the permutation. It becomes canonical exactly when the
/// divisor set is a Gröbner basis, and that is what a caller supplying its own basis is
/// relying on.
#[test]
fn test_normal_form_modulo_is_independent_of_the_basis_permutation() {
    type F = PrimeFieldElement64<13>;
    let vars = ["x", "y", "z"];
    let parse = |s: &str| MultivariatePolynomial::<3, F>::parse(s, vars).unwrap();
    let system = [parse("x^2 - y"), parse("y^2 - z"), parse("z^2 - 1")];
    let dividend = parse("x^3*y^3*z^3 + x*y + 5");
    for order in ALL_ORDERS {
        let basis = buchberger(&system, order);
        let expected = dividend.normal_form_modulo(&basis, order).unwrap();
        let mut rotated = basis.clone();
        for _ in 0..basis.len() {
            rotated.rotate_left(1);
            assert_eq!(
                dividend.normal_form_modulo(&rotated, order).unwrap(),
                expected,
                "{}",
                order.name()
            );
        }
        let mut reversed = basis.clone();
        reversed.reverse();
        assert_eq!(
            dividend.normal_form_modulo(&reversed, order).unwrap(),
            expected,
            "{}",
            order.name()
        );
    }
}

/// The normal form modulo a Gröbner basis is zero exactly on members of the ideal.
#[test]
fn test_normal_form_modulo_is_zero_exactly_on_ideal_members() {
    type F = PrimeFieldElement64<13>;
    let vars = ["x", "y"];
    let parse = |s: &str| MultivariatePolynomial::<2, F>::parse(s, vars).unwrap();
    let system = [parse("x^2 - y"), parse("y^3 - 1")];
    let order = MonomialOrder::GradedReverseLexicographic;
    let basis = buchberger(&system, order);

    // A combination of generators is in the ideal, so it reduces to zero.
    let member = &parse("x*y + 3") * &system[0] + &parse("y^2 - x") * &system[1];
    assert!(member.normal_form_modulo(&basis, order).unwrap().is_zero());

    // 1 is not, since the ideal is proper.
    assert!(!MultivariatePolynomial::<2, F>::one()
        .normal_form_modulo(&basis, order)
        .unwrap()
        .is_zero());
}

/// A basis with no usable divisor is refused rather than silently acting as the identity.
#[test]
fn test_normal_form_modulo_refuses_a_basis_it_cannot_reduce_by() {
    type F = PrimeFieldElement64<13>;
    let f = MultivariatePolynomial::<3, F>::parse("x^2 + y", ["x", "y", "z"]).unwrap();
    let order = MonomialOrder::GradedReverseLexicographic;
    assert_eq!(
        f.normal_form_modulo(&[], order),
        Err(NormalFormError::NoDivisors)
    );
    let zeros = vec![MultivariatePolynomial::<3, F>::zero(); 2];
    assert_eq!(
        f.normal_form_modulo(&zeros, order),
        Err(NormalFormError::NoDivisors)
    );
}

/// A weighted order whose arity is not the polynomials' is refused before reduction starts.
///
/// `MonomialOrder::cmp` would panic on this. An error at the entry point is what lets a
/// caller that assembled the order and the system separately find out which one is wrong.
#[test]
fn test_normal_form_modulo_refuses_an_arity_mismatched_order() {
    type F = PrimeFieldElement64<13>;
    let f = MultivariatePolynomial::<3, F>::parse("x^2 + y", ["x", "y", "z"]).unwrap();
    let divisor = MultivariatePolynomial::<3, F>::parse("x", ["x", "y", "z"]).unwrap();
    let order = MonomialOrder::weighted(&[1, 7], WeightedTieBreak::LastVariableFirst).unwrap();
    assert_eq!(
        f.normal_form_modulo(std::slice::from_ref(&divisor), order),
        Err(NormalFormError::OrderArity {
            weights: 2,
            variables: 3
        })
    );
}

/// Reduction under a weighted order against a basis of coprime pure powers.
///
/// The shape FreeLunch's `matGen` reduces against, in miniature and with the same
/// Construction 1 relation between the weights and the system: `wt(x_i) = wt(LM(q_i))/α`
/// makes `x_i^α` **tie** with the tail it is reduced against on weighted degree, so which of
/// them leads is decided entirely by the tie-break. `LastVariableFirst` puts the pure power on
/// top; grevlex's tie-break would put the tail on top instead, giving a different leading
/// ideal and a different quotient dimension from the same polynomials. Reduction then has to
/// alternate — `x_0^12` reintroduces `x_1, x_2`, `x_1^3` reintroduces `x_0` — and terminates
/// because the weighted degree strictly decreases.
#[test]
fn test_normal_form_modulo_under_a_weighted_order() {
    type F = PrimeFieldElement64<13>;
    let vars = ["x0", "x1", "x2"];
    let parse = |s: &str| MultivariatePolynomial::<3, F>::parse(s, vars).unwrap();
    let order = MonomialOrder::weighted(&[1, 2, 4], WeightedTieBreak::LastVariableFirst).unwrap();
    let basis = [
        parse("x1^3 - x0^6"),
        parse("x2^3 - x0^12"),
        parse("x0^12 - x1*x2"),
    ];
    assert_eq!(
        basis[0].leading_monomial(order),
        Monomial::<3>::new(&[0, 3, 0])
    );
    assert_eq!(
        basis[1].leading_monomial(order),
        Monomial::<3>::new(&[0, 0, 3])
    );
    assert_eq!(
        basis[2].leading_monomial(order),
        Monomial::<3>::new(&[12, 0, 0])
    );
    assert!(leading_monomials_are_pairwise_coprime(&basis, order));

    // The first two leading monomials are chosen by the tie-break alone, so grevlex picks the
    // other side of each and this is not the same ideal presented twice.
    let grevlex = MonomialOrder::GradedReverseLexicographic;
    assert_eq!(
        basis[0].leading_monomial(grevlex),
        Monomial::<3>::new(&[6, 0, 0])
    );

    // Every reduction terminates and lands in the span of the standard monomials, i.e. no
    // monomial of the result is divisible by any leading monomial.
    let leading: Vec<_> = basis.iter().map(|f| f.leading_monomial(order)).collect();
    for dividend in [
        parse("x0^15"),
        parse("x1^5*x2^5"),
        parse("x0^12*x1^3*x2^3 + x0 + x1 + x2"),
    ] {
        let reduced = dividend.normal_form_modulo(&basis, order).unwrap();
        for monomial in reduced.terms().keys() {
            for lead in &leading {
                assert!(
                    monomial.checked_div(lead).is_none(),
                    "{:?} is divisible by the leading monomial {:?}",
                    monomial.exponents(),
                    lead.exponents()
                );
            }
        }
        // Canonical, so independent of the permutation of the basis.
        let mut rotated = basis.to_vec();
        rotated.rotate_left(1);
        assert_eq!(
            dividend.normal_form_modulo(&rotated, order).unwrap(),
            reduced
        );
    }
}

/// The coprimality certificate fires exactly on pairwise coprime leading monomials.
#[test]
fn test_coprime_leading_monomials_certificate() {
    type F = PrimeFieldElement64<13>;
    let vars = ["x", "y", "z"];
    let parse = |s: &str| MultivariatePolynomial::<3, F>::parse(s, vars).unwrap();
    let order = MonomialOrder::GradedReverseLexicographic;

    // Pure powers of distinct variables: coprime, so a Gröbner basis by the first criterion.
    let coprime = [parse("x^3 - y"), parse("y^2 - z"), parse("z^2 - 1")];
    assert!(leading_monomials_are_pairwise_coprime(&coprime, order));
    // And the certificate is sound: it really is a Gröbner basis, so Buchberger changes it
    // only by interreduction, and reducing by it already gives zero on every S-polynomial.
    for a in &coprime {
        for b in &coprime {
            if a == b {
                continue;
            }
            let s = crate::grobner::s_polynomial(a, b, order);
            assert!(s.normal_form_modulo(&coprime, order).unwrap().is_zero());
        }
    }

    // Sharing a variable in the leading monomials: not certified.
    let shared = [parse("x*y - 1"), parse("y*z - 1")];
    assert!(!leading_monomials_are_pairwise_coprime(&shared, order));
    // A single element is vacuously certified; an empty basis is not a basis of anything
    // useful but is vacuously coprime too.
    assert!(leading_monomials_are_pairwise_coprime(&coprime[..1], order));
    assert!(leading_monomials_are_pairwise_coprime(
        &[] as &[MultivariatePolynomial<3, F>],
        order
    ));
    // A zero element has no leading monomial and cannot be certified.
    let with_zero = [parse("x^3 - y"), MultivariatePolynomial::<3, F>::zero()];
    assert!(!leading_monomials_are_pairwise_coprime(&with_zero, order));
}
