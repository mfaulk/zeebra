//! Factors with their multiplicities from one lift, with no squarefree decomposition (#2412).
//!
//! A polynomial with a repeated factor has no squarefree image, so the lift of the parent module
//! does not apply to it as it is. The squarefree decomposition that would make it apply costs
//! multivariate GCDs. This module takes the decomposition from a lift instead.
//!
//! At a point where the leading coefficient of `f` in `x` survives, the image factors as
//! `c * ∏ u_k^(e_k)` with the `u_k` distinct, monic and irreducible. For each exponent `e` that
//! occurs, let `R_e` be the product of the `u_k` that have it. The powers `R_e^e` are pairwise
//! coprime, which is all Hensel's lemma asks, so they lift as they are: one lifted factor per
//! distinct multiplicity, and no search over subsets. At a good point, where the distinct
//! irreducible factors of `f` keep distinct and squarefree images, the lift of `R_e^e` is
//! `F_e^e`, with `F_e` the product of the factors of multiplicity `e`: the squarefree
//! decomposition.
//!
//! No point is assumed good. Each lifted power is kept only if it divides `f` and is `c * H^e`
//! for a polynomial `H`. The image of such an `H` is `R_e`, squarefree and of full degree, so
//! `H` is squarefree and separable in `x`, and the parent module factors it. A factor of `H`
//! then has multiplicity exactly `e` in `f`, because the rest of `f` has an image coprime to
//! `R_e`. A lifted power that fails either test says the point was bad for it: two factors of
//! different multiplicities share a root there, or one has a repeated root, as a factor in `x^p`
//! has at every point. What fails is left to the next main variable, and what no variable
//! resolves is returned for the squarefree decomposition.
//!
//! The `e`-th root is taken as a series in the other variables, graded by total degree like the
//! lift. With the power scaled so its image is `R^e`, the root is `H = H_0 + H_1 + ...` with
//! `H_0 = R`, and grade `j` of `H^e` is `e * R^(e-1) * H_j` plus a part in `H_0, ..., H_(j-1)`.
//! That needs `e` to be invertible, so the powers of the characteristic in `e` are taken off
//! first, by `pth_root`.

use rand::{CryptoRng, RngCore};

use super::{
    characteristic_exceeds, factor_separable, grade, graded, image, lex_monic, main_variables,
    multiply_graded, translate, FactorizeBudget, Lift, Points, Poly, GOOD_POINTS,
};
use crate::{KnownOrder, Polynomial, UnivariatePolynomial};

/// The factors of `f` that one lift per main variable resolves, normalized and with their
/// multiplicities, appended to `out`. The return value is the rest of `f`: a constant when
/// every factor was resolved, and otherwise coprime to all that was appended.
///
/// # Errors
/// None of its own: a search that runs past the budget leaves its polynomial unresolved.
pub(super) fn factor_powers<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    f: &Poly<N, F>,
    budget: &FactorizeBudget,
    rng: &mut R,
    out: &mut Vec<(Poly<N, F>, u32)>,
) -> Poly<N, F> {
    let mut pending = f.clone();
    // A variable every derivative in which vanishes can still resolve a factor whose
    // multiplicity the characteristic divides.
    let mut variables = main_variables(f);
    variables.extend((0..N).filter(|i| !main_variables(f).contains(i)));
    for x in variables {
        if pending.degree_in(x) == 0 {
            continue;
        }
        let content = pending.content(x);
        let primitive = pending
            .exact_div(&content)
            .expect("the content divides the polynomial");
        let unresolved = split(&primitive, x, budget, rng, out);
        pending = &content * &unresolved;
    }
    pending
}

/// The factors of `g`, primitive in `x`, that a lift in `x` resolves, appended to `out`, and the
/// product of the pieces it does not.
fn split<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    g: &Poly<N, F>,
    x: usize,
    budget: &FactorizeBudget,
    rng: &mut R,
    out: &mut Vec<(Poly<N, F>, u32)>,
) -> Poly<N, F> {
    let degree = g.degree_in(x) as usize;
    let others: Vec<usize> = (0..N).filter(|&i| i != x && g.degree_in(i) > 0).collect();
    let mut origin = [F::zero(); N];
    origin[x] = F::one();

    if others.is_empty() {
        for (factor, multiplicity) in crate::factorize(&image(g, x, &origin), rng) {
            out.push((
                lex_monic(&Poly::from_univariate(x, &factor)),
                multiplicity as u32,
            ));
        }
        return Poly::one();
    }

    // The point whose image has the radical of the highest degree: where the fewest factors
    // collide. The first of those, since the origin comes first and keeps a sparse polynomial
    // sparse, which outweighs a few prime powers fewer to lift. Above the characteristic the
    // degree of the radical is read off a GCD with the derivative and only the chosen image is
    // factored.
    let by_derivative = characteristic_exceeds::<F>(degree as u32);
    let derivative = g.derivative(x);
    let mut points = Points::<N, F>::new(x, &others, budget).keeping(g);
    let mut best: Option<Candidate<N, F>> = None;
    let mut good = 0;
    while good < GOOD_POINTS {
        let Some(point) = points.next(rng) else {
            break;
        };
        let at_point = image(g, x, &point);
        if at_point.is_zero() || at_point.degree() as usize != degree {
            continue;
        }
        good += 1;
        let (radical, factors) = if by_derivative {
            let repeated = crate::gcd(&at_point, &image(&derivative, x, &point));
            (degree - repeated.degree() as usize, None)
        } else {
            let factors = crate::factorize(&at_point, rng);
            let radical = factors.iter().map(|(u, _)| u.degree() as usize).sum();
            (radical, Some(factors))
        };
        if best.as_ref().is_none_or(|(most, ..)| radical > *most) {
            best = Some((radical, point, at_point, factors));
        }
    }
    let Some((_, point, at_point, factors)) = best else {
        return g.clone();
    };
    let factors = factors.unwrap_or_else(|| crate::factorize(&at_point, rng));

    let shifted = translate(g, &others, &point, false);
    // One power per multiplicity: the product of the prime powers that share it, and its radical.
    let mut exponents: Vec<usize> = factors.iter().map(|(_, e)| *e).collect();
    exponents.sort_unstable();
    exponents.dedup();
    let radicals: Vec<UnivariatePolynomial<F>> = exponents
        .iter()
        .map(|exponent| {
            factors
                .iter()
                .filter(|(_, e)| e == exponent)
                .fold(UnivariatePolynomial::one(), |product, (u, _)| &product * u)
        })
        .collect();

    let mut remaining = shifted.clone();
    let mut powers: Vec<Option<Poly<N, F>>> = vec![None; exponents.len()];
    if exponents.len() == 1 {
        powers[0] = Some(std::mem::replace(&mut remaining, Poly::one()));
    } else {
        let images: Vec<UnivariatePolynomial<F>> = radicals
            .iter()
            .zip(&exponents)
            .map(|(radical, exponent)| univariate_power(radical, *exponent))
            .collect();
        let lift = Lift::new(&shifted, x, &images);
        for (i, power) in powers.iter_mut().enumerate() {
            let candidate = lift.primitive(lift.truncated_product(&[i]));
            if let Some(quotient) = remaining.exact_div(&candidate) {
                remaining = quotient;
                *power = Some(candidate);
            }
        }
    }

    let mut unresolved = translate(&remaining, &others, &point, true);
    for ((power, radical), exponent) in powers.iter().zip(&radicals).zip(&exponents) {
        let Some(power) = power else {
            continue;
        };
        let squarefree = power_root(power, x, &origin, radical, *exponent)
            .map(|root| translate(&root, &others, &point, true));
        // The search of the parent module can refuse, for want of a point or of budget.
        match squarefree.map(|root| factor_separable(&root, x, budget, rng)) {
            Some(Ok(irreducibles)) => out.extend(
                irreducibles
                    .iter()
                    .map(|factor| (lex_monic(factor), *exponent as u32)),
            ),
            _ => unresolved = &unresolved * &translate(power, &others, &point, true),
        }
    }
    unresolved
}

/// A point with the degree of its image's radical, the image, and its factors where they were
/// needed to find that degree.
type Candidate<const N: usize, F> = (usize, [F; N], UnivariatePolynomial<F>, Option<Images<F>>);

/// The monic irreducible factors of a univariate image, with their multiplicities.
type Images<F> = Vec<(UnivariatePolynomial<F>, usize)>;

/// `base` to the power `exponent`.
fn univariate_power<F: KnownOrder>(
    base: &UnivariatePolynomial<F>,
    exponent: usize,
) -> UnivariatePolynomial<F> {
    (0..exponent).fold(UnivariatePolynomial::one(), |power, _| &power * base)
}

/// `H` with `k = c * H^exponent` and the image of `H` at the origin the monic `radical`, if
/// there is one. The image of `k` must be a constant times `radical^exponent`.
fn power_root<const N: usize, F: KnownOrder>(
    k: &Poly<N, F>,
    x: usize,
    origin: &[F; N],
    radical: &UnivariatePolynomial<F>,
    exponent: usize,
) -> Option<Poly<N, F>> {
    let mut k = k.clone();
    let mut exponent = exponent;
    if let Some(characteristic) = F::characteristic_u128().and_then(|p| usize::try_from(p).ok()) {
        while exponent.is_multiple_of(characteristic) {
            k = k.pth_root()?;
            exponent /= characteristic;
        }
    }
    if exponent == 1 {
        return Some(k);
    }

    let top = k.terms().keys().map(|m| grade(m, x)).max().unwrap_or(0);
    if !top.is_multiple_of(exponent) {
        return None;
    }
    let len = top / exponent + 1;
    let leading = *image(&k, x, origin).coefficients().last()?;
    let k = k.scale(&leading.inverse());
    let target = graded(&k, x, len);
    let divisor = Poly::from_univariate(x, &univariate_power(radical, exponent - 1))
        .scale(&F::new(exponent as u64));

    let mut root = vec![Poly::zero(); len];
    root[0] = Poly::from_univariate(x, radical);
    for j in 1..len {
        // Grade j of the power with the unknown grade-j part at zero.
        let known = power_graded(&root[..=j], exponent);
        let error = &target[j] - &known[j];
        if !error.is_zero() {
            root[j] = error.exact_div(&divisor)?;
        }
    }
    let mut sum = Poly::zero();
    for part in root {
        sum += part;
    }
    let power = (1..exponent).fold(sum.clone(), |power, _| &power * &sum);
    (power == k).then_some(sum)
}

/// A graded series to the power `exponent`, at least one, cut off at the series' length.
fn power_graded<const N: usize, F: KnownOrder>(
    series: &[Poly<N, F>],
    exponent: usize,
) -> Vec<Poly<N, F>> {
    let mut result: Option<Vec<Poly<N, F>>> = None;
    let mut square = series.to_vec();
    let mut left = exponent;
    loop {
        if left & 1 == 1 {
            result = Some(match result {
                Some(product) => multiply_graded(&product, &square),
                None => square.clone(),
            });
        }
        left >>= 1;
        if left == 0 {
            break;
        }
        square = multiply_graded(&square, &square);
    }
    result.expect("the exponent is at least one")
}

#[cfg(test)]
mod tests {
    use rand::{prelude::StdRng, SeedableRng};

    use super::{factor_powers, power_root};
    use crate::{
        fields::{Bn254Fr, Gf256, PrimeFieldElement32, Zp13, Zp2, Zp32003},
        poly::multivariate::factorize::{
            image, lex_monic, tests::parse, FactorizeBudget, FactorizeRoute, Poly,
        },
        FiniteField, KnownOrder, UnivariatePolynomial,
    };

    type Zp3 = PrimeFieldElement32<3>;

    fn rng() -> StdRng {
        StdRng::seed_from_u64(0x2412)
    }

    /// The factors `factor_powers` resolves, as text and sorted, and what it leaves.
    fn resolved<const N: usize, F: KnownOrder>(
        f: &str,
        route: FactorizeRoute,
    ) -> (Vec<(String, u32)>, Poly<N, F>) {
        let f = parse::<N, F>(f);
        let budget = FactorizeBudget::default().with_route(route);
        let mut out = Vec::new();
        let rest = factor_powers(&f, &budget, &mut rng(), &mut out);
        let mut product = rest.clone();
        for (factor, multiplicity) in &out {
            for _ in 0..*multiplicity {
                product = &product * factor;
            }
        }
        assert_eq!(lex_monic(&product), lex_monic(&f), "{f}");
        let mut found: Vec<(String, u32)> = out.iter().map(|(g, m)| (format!("{g}"), *m)).collect();
        found.sort();
        (found, rest)
    }

    fn expected<const N: usize, F: KnownOrder>(factors: &[(&str, u32)]) -> Vec<(String, u32)> {
        let mut expected: Vec<(String, u32)> = factors
            .iter()
            .map(|(g, m)| (format!("{}", lex_monic(&parse::<N, F>(g))), *m))
            .collect();
        expected.sort();
        expected
    }

    /// Every factor and multiplicity comes from the lift, on either route, and nothing is left
    /// for a squarefree decomposition.
    fn assert_resolved<const N: usize, F: KnownOrder>(f: &str, factors: &[(&str, u32)]) {
        for route in [
            FactorizeRoute::UnivariateImage,
            FactorizeRoute::BivariateImage,
        ] {
            let (found, rest) = resolved::<N, F>(f, route);
            assert!(rest.is_constant(), "{f} left {rest}");
            assert_eq!(found, expected::<N, F>(factors), "{f}");
        }
    }

    #[test]
    fn test_repeated_factors_are_resolved_without_a_decomposition() {
        assert_resolved::<2, Zp32003>(
            "(x^2 + y)^2*(x + y^2 + 1)^3",
            &[("x^2 + y", 2), ("x + y^2 + 1", 3)],
        );
        assert_resolved::<3, Zp32003>(
            "(x^2*y + z^3 + 1)^2*(x*z + y^2 + 2)^3*(x^3 + y + z)",
            &[
                ("x^2*y + z^3 + 1", 2),
                ("x*z + y^2 + 2", 3),
                ("x^3 + y + z", 1),
            ],
        );
        assert_resolved::<3, Bn254Fr>(
            "(x^2*y + z^3 + 1)^2*(x*z + y^2 + 2)^3*(x^3 + y + z)",
            &[
                ("x^2*y + z^3 + 1", 2),
                ("x*z + y^2 + 2", 3),
                ("x^3 + y + z", 1),
            ],
        );
        assert_resolved::<4, Zp13>(
            "(x*w + y + z)^4*(x^2 + y*z + w)^2",
            &[("x*w + y + z", 4), ("x^2 + y*z + w", 2)],
        );
    }

    /// A factor free of the first main variable is in the content there and resolved in the
    /// next, and a polynomial in one variable is its univariate factorization.
    #[test]
    fn test_contents_and_one_variable() {
        assert_resolved::<3, Zp13>(
            "(x + y)^2*(y^2 + z)^3*z^2",
            &[("x + y", 2), ("y^2 + z", 3), ("z", 2)],
        );
        assert_resolved::<2, Zp13>("(y^2 + 2)^3*(y + 1)", &[("y^2 + 2", 3), ("y + 1", 1)]);
    }

    /// An irreducible polynomial whose every image splits, squared: the pieces are found by the
    /// subset search on prime powers, here squares of the four linear factors.
    #[test]
    fn test_a_power_of_a_polynomial_whose_images_split() {
        assert_resolved::<2, Zp32003>(
            "(x^4 - 2*(2*y + 1)*x^2 + 1)^2*(x + y)",
            &[("x^4 - 2*(2*y + 1)*x^2 + 1", 2), ("x + y", 1)],
        );
    }

    /// A multiplicity the characteristic divides: the root goes through `pth_root`, and what is
    /// left of the exponent through the series.
    #[test]
    fn test_multiplicities_divisible_by_the_characteristic() {
        assert_resolved::<2, Zp3>("(x^2 + y + 1)^3", &[("x^2 + y + 1", 3)]);
        assert_resolved::<2, Zp3>(
            "(x^2 + y + 1)^6*(x + y^2)^2",
            &[("x^2 + y + 1", 6), ("x + y^2", 2)],
        );
        assert_resolved::<2, Zp2>("(x^3 + x*y + 1)^4", &[("x^3 + x*y + 1", 4)]);
        assert_resolved::<3, Gf256>(
            "(x^2 + y*z + 1)^2*(x + y + z)^3",
            &[("x^2 + y*z + 1", 2), ("x + y + z", 3)],
        );
    }

    /// A factor in `x^p` has a `p`-th power for an image in `x` at every point. Its piece is no
    /// power there, and it is resolved in `y`.
    #[test]
    fn test_an_inseparable_factor_is_resolved_in_another_variable() {
        assert_resolved::<2, Zp3>(
            "(x^3 + y)^2*(x + y + 1)",
            &[("x^3 + y", 2), ("x + y + 1", 1)],
        );
    }

    /// A polynomial in `x^p` and `y^p` is a `p`-th power, whatever it looks like: no variable has
    /// a nonzero derivative and every one of them resolves it.
    #[test]
    fn test_a_power_no_variable_differentiates() {
        assert_resolved::<2, Zp3>("(x^3 + y^3 + x^3*y^3 + 2)^2", &[("x*y + x + y + 2", 6)]);
    }

    /// A budget of no evaluation points leaves the polynomial as it was, and so does a budget of
    /// no recombinations where the squarefree part needs a search.
    #[test]
    fn test_a_spent_budget_leaves_the_polynomial() {
        let none = FactorizeBudget::default().with_evaluation_points(0);
        let f = parse::<2, Zp13>("(x^2 + y)^2*(x + y^2 + 1)^3");
        let mut out = Vec::new();
        assert_eq!(factor_powers(&f, &none, &mut rng(), &mut out), f);
        assert!(out.is_empty());

        let none = FactorizeBudget::default().with_recombinations(0);
        let f = parse::<2, Zp32003>("((x^4 - 2*(2*y + 1)*x^2 + 1)*(x^4 - 2*(2*y + 3)*x^2 + 1))^2");
        let mut out = Vec::new();
        assert_eq!(factor_powers(&f, &none, &mut rng(), &mut out), f);
        assert!(out.is_empty());
    }

    /// Products of powers, multiplicities up to five, in characteristics that divide some of
    /// them: the default route returns what the reference does, or answers where the reference
    /// has no point.
    fn assert_random_powers_agree<F: KnownOrder>(cases: usize) {
        use rand::Rng;

        const PLANTED: [&str; 8] = [
            "x + y",
            "x*y + z + 1",
            "x^2 + y + z",
            "x^2 + x*z + y^2 + 1",
            "y^2 + z",
            "x^3 + y*z + 1",
            "x + z^2 + y",
            "z + 1",
        ];
        let mut rng = rng();
        let reference = FactorizeBudget::default()
            .with_route(FactorizeRoute::UnivariateImage)
            .with_trial_filter(false);
        for _ in 0..cases {
            let mut f = Poly::<3, F>::one();
            for _ in 0..rng.gen_range(1..=3) {
                let factor = parse::<3, F>(PLANTED[rng.gen_range(0..PLANTED.len())]);
                for _ in 0..rng.gen_range(1..=5) {
                    f = &f * &factor;
                }
            }
            let found = f.factorize(&mut rng).unwrap();
            assert_eq!(found.expand(), f);
            let Ok(expected) = f.factorize_with_budget(&reference, &mut rng) else {
                continue;
            };
            let sorted = |factors: &[(Poly<3, F>, u32)]| {
                let mut factors: Vec<(String, u32)> =
                    factors.iter().map(|(g, m)| (format!("{g}"), *m)).collect();
                factors.sort();
                factors
            };
            assert_eq!(sorted(found.factors()), sorted(expected.factors()), "{f}");
        }
    }

    #[test]
    fn test_random_products_of_powers_agree_with_the_reference() {
        assert_random_powers_agree::<Zp2>(12);
        assert_random_powers_agree::<Zp3>(12);
        assert_random_powers_agree::<PrimeFieldElement32<5>>(12);
        assert_random_powers_agree::<Zp13>(12);
        assert_random_powers_agree::<Gf256>(6);
    }

    #[test]
    fn test_the_root_of_a_power_and_of_what_is_none() {
        let mut origin = [Zp13::new(0); 3];
        origin[0] = Zp13::new(1);
        let root = |k: &str, radical: &str, exponent: usize| {
            let radical: UnivariatePolynomial<Zp13> = image(&parse::<3, Zp13>(radical), 0, &origin);
            power_root(&parse::<3, Zp13>(k), 0, &origin, &radical, exponent)
        };
        assert_eq!(
            root("5*(x^2 + x*y + z^2 + 1)^3", "x^2 + 1", 3),
            Some(parse("x^2 + x*y + z^2 + 1"))
        );
        // A leading coefficient that is no constant.
        assert_eq!(
            root("((y + 1)*x^2 + z + 2)^2", "x^2 + 2", 2),
            Some(parse("(y + 1)*x^2 + z + 2"))
        );
        // The image is a square and the polynomial is not.
        assert_eq!(root("(x + 1)^2 + y", "x + 1", 2), None);
        assert_eq!(root("(x + 1)^2 + y^2", "x + 1", 2), None);
    }
}
