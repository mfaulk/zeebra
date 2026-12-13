//! Checks that exercise core algebra through a Gröbner engine.

mod matrices;
mod support;
#[cfg(feature = "research-work")]
mod work;

use crate::{
    fields::PrimeFieldElement64,
    grobner::{buchberger, leading_monomials_are_pairwise_coprime},
    DivisionRoute, Monomial, MonomialOrder, MultivariatePolynomial, WeightedTieBreak,
};

const ALL_ORDERS: [MonomialOrder; 3] = [
    MonomialOrder::Lexicographic,
    MonomialOrder::GradedLexicographic,
    MonomialOrder::GradedReverseLexicographic,
];

#[test]
fn test_f4_agrees_with_the_const_generic_field() {
    use crate::{
        fields::{RuntimePrimeField, MAX_RUNTIME_MODULUS},
        grobner::f4,
        FiniteField,
    };
    const P: u64 = MAX_RUNTIME_MODULUS as u64;
    type Oracle = PrimeFieldElement64<P>;
    // SAFETY: the runtime field tests in this process all use this same modulus.
    unsafe { RuntimePrimeField::set_modulus(P) }.expect("the test modulus");
    let names = ["x", "y", "z"];
    let system = [
        format!("x^2+y*z+{}", P - 3),
        format!("y^2+{}*x*z+1", P - 1),
        format!("z^2+x*y+{}*x+5", P - 2),
    ];
    let ours: Vec<MultivariatePolynomial<3, RuntimePrimeField>> = system
        .iter()
        .map(|g| MultivariatePolynomial::parse(g, names).unwrap())
        .collect();
    let theirs: Vec<MultivariatePolynomial<3, Oracle>> = system
        .iter()
        .map(|g| MultivariatePolynomial::parse(g, names).unwrap())
        .collect();
    let order = MonomialOrder::GradedReverseLexicographic;
    // Compare coefficients and exponents directly across the two field representations.
    fn canonical<F: FiniteField>(
        basis: Vec<MultivariatePolynomial<3, F>>,
    ) -> Vec<Vec<(Vec<u32>, String)>> {
        let mut result = Vec::new();
        for polynomial in basis {
            let mut terms: Vec<_> = polynomial
                .terms()
                .iter()
                .map(|(m, c)| (m.exponents().to_vec(), c.to_string()))
                .collect();
            terms.sort_unstable();
            result.push(terms);
        }
        result.sort_unstable();
        result
    }
    let ours = canonical(f4(&ours, order).unwrap());
    let theirs = canonical(f4(&theirs, order).unwrap());
    assert!(ours.len() > 3, "a nontrivial basis: {:?}", ours);
    assert_eq!(ours, theirs);
}

// The interreduction loop returns the same basis whichever route reduces its elements, on
// inputs whose reductions take many steps against many divisors.
#[test]
fn test_interreduction_is_route_independent() {
    use crate::grobner::{
        benchmark_systems::{cyclic, katsura},
        interreduce_with_route_for_benchmark,
    };
    type F = crate::fields::Zp2147483647;
    fn check<const N: usize>(system: Vec<MultivariatePolynomial<N, F>>) {
        for order in ALL_ORDERS {
            assert_eq!(
                interreduce_with_route_for_benchmark(system.clone(), order, DivisionRoute::Heap),
                interreduce_with_route_for_benchmark(system.clone(), order, DivisionRoute::Merge),
                "{}",
                order.name()
            );
        }
    }
    check(katsura::<5, F>());
    check(cyclic::<5, F>());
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
