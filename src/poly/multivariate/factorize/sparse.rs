//! Sparse lifting: the factors of a polynomial in many variables by Zippel's sparse
//! interpolation from bivariate images, where the dense lift would fill the polynomial in (#2409).
//!
//! The dense lift translates the polynomial to its evaluation point and carries every monomial
//! up to the total degree in the coordinates that are not zero there. Here the point is
//! `alpha`, with every coordinate nonzero, and the other variables `y_1, ..., y_m` are added one
//! at a time. With the factors `h_i(x, y_1, ..., y_k)` of `g(x, y_1, ..., y_k, alpha)` known,
//! each coefficient of `x^a * y_{k+1}^b` in a factor with `y_{k+1}` added is assumed to have its
//! monomials in `y_1, ..., y_k` among those of the coefficient of `x^a` without it: a monomial
//! is lost from that only if its coefficients cancel at `alpha_{k+1}`, which a random point makes
//! unlikely. The images at the powers `theta^1, ..., theta^T` of a random `theta`,
//! `g(x, theta^j, y_{k+1}, alpha)`, are factored in two variables by lifting the known factors'
//! images in `y_{k+1}`, and each coefficient is then the solution of a transposed Vandermonde
//! system in the values of its monomials at `theta`.
//!
//! A bivariate factor is fixed only up to a constant, and the leading coefficients of the
//! factors are not known. Neither is needed: the factor with `y_{k+1}` added is the one whose
//! value at `alpha_{k+1}` is the factor without it, so each image is scaled to agree with the
//! known factor there. Every factor is taken at the point to be monic, which fixes the first.
//!
//! The answer is verified by multiplying it back, at every stage. A guess that fails is tried
//! again at another `theta`, and then the route gives up and the dense lift runs. Factors that
//! multiply back to `g` are its irreducible factors: they are as many as the irreducible factors
//! of the bivariate image they started from, each has a positive degree in `x`, and a
//! factorization of one of them would factor that image further.
//!
//! # References
//! * R. Zippel, Probabilistic algorithms for sparse polynomials, EUROSAM 1979
//! * R. Zippel, Interpolating polynomials from their values, Journal of Symbolic Computation 9
//!   (1990), for the transposed Vandermonde solve
//! * M. Monagan and B. Tuncer, Using sparse interpolation in Hensel lifting, CASC 2016

use std::collections::{BTreeMap, HashSet};

use rand::{CryptoRng, RngCore};

use super::{bivariate, image, translate, FactorizeBudget, Lift, Poly};
use crate::{FiniteField, KnownOrder, Monomial, Polynomial, UnivariatePolynomial};

/// How many points with every coordinate random are tried for one whose image is good.
const POINT_TRIES: usize = 8;

/// How many random points `theta` a stage is tried at before the route gives up.
const STAGE_TRIES: usize = 3;

/// A field with fewer elements than this is left to the dense lift: a skeleton is lost, and
/// two monomials take the same value at a point, too often for the guess to be worth making.
const SMALLEST_ORDER: u128 = 1 << 12;

/// The fewest terms a translated polynomial has for the sparse route to be tried. Below it the
/// dense lift costs a few milliseconds at most, about what the sparse route's own point,
/// univariate factorization and bivariate image cost.
const FILLED_IN_TERMS: usize = 1024;

/// How many times its terms the translated polynomial has for the sparse route to be tried.
const FILL_IN: usize = 4;

/// Whether `shifted`, the polynomial `g` translated to the point the dense lift would use, is
/// filled in enough for the sparse route to be tried first.
pub(super) fn fills_in<const N: usize, F: FiniteField>(
    g: &Poly<N, F>,
    shifted: &Poly<N, F>,
) -> bool {
    let terms = shifted.terms().len();
    terms >= FILLED_IN_TERMS && terms >= FILL_IN * g.terms().len()
}

/// The irreducible factors of `g`, up to units, by sparse interpolation, or `None` where the
/// route does not apply or its guess fails.
///
/// `g` must be squarefree and primitive in `x`, with every factor separable in `x`, as
/// [`factor_separable`](super::factor_separable) takes it, and `others` the variables besides
/// `x` that occur in it.
pub(super) fn factor<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    g: &Poly<N, F>,
    x: usize,
    others: &[usize],
    budget: &FactorizeBudget,
    rng: &mut R,
) -> Option<Vec<Poly<N, F>>> {
    if others.len() < 2 || F::order_u128().is_some_and(|order| order < SMALLEST_ORDER) {
        return None;
    }
    let degree = g.degree_in(x) as usize;
    let derivative = g.derivative(x);
    let (point, at_point) = (0..POINT_TRIES).find_map(|_| {
        let mut point = [F::zero(); N];
        point[x] = F::one();
        for &i in others {
            point[i] = nonzero(rng);
        }
        let at_point = image(g, x, &point);
        (!at_point.is_zero()
            && at_point.degree() as usize == degree
            && crate::gcd(&at_point, &image(&derivative, x, &point)).is_one())
        .then_some((point, at_point))
    })?;
    let leading = *at_point.coefficients().last()?;
    let univariate: Vec<UnivariatePolynomial<F>> = crate::factorize(&at_point, rng)
        .into_iter()
        .map(|(factor, _)| factor)
        .collect();
    if univariate.len() == 1 {
        return Some(vec![g.clone()]);
    }

    // The variable of highest degree first: its bivariate image keeps the most of `g`.
    let mut order = others.to_vec();
    order.sort_by_key(|&i| std::cmp::Reverse(g.degree_in(i)));

    // The irreducible factors of the bivariate image in `x` and the first variable.
    let y = order[0];
    let target = evaluate(g, &order[1..], &point);
    let shifted = translate(&target, &[y], &point, false);
    let groups = bivariate::grouped_images(&shifted, x, &[y], &univariate, budget, None).ok()?;
    if groups.len() == 1 {
        return Some(vec![g.clone()]);
    }
    let lift = Lift::new(&shifted, x, &groups);
    let mut factors = groups
        .iter()
        .enumerate()
        .map(|(i, group)| {
            let factor = lift.primitive(lift.truncated_product(&[i]));
            matching(&factor, x, group).map(|factor| translate(&factor, &[y], &point, true))
        })
        .collect::<Option<Vec<_>>>()?;
    if !multiplies_to(&factors, leading, &target) {
        return None;
    }

    for stage in 1..order.len() {
        let target = evaluate(g, &order[stage + 1..], &point);
        factors = (0..STAGE_TRIES).find_map(|_| {
            add_variable(g, x, &order[..=stage], &point, &factors, rng)
                .filter(|lifted| multiplies_to(lifted, leading, &target))
        })?;
    }
    factors
        .iter()
        .all(|factor| factor.degree_in(x) > 0)
        .then_some(factors)
}

/// A random nonzero element.
fn nonzero<F: FiniteField, R: RngCore + CryptoRng>(rng: &mut R) -> F {
    loop {
        let value = F::random(rng);
        if !value.is_zero() {
            return value;
        }
    }
}

/// `p` with the variables in `fixed` at their entries of `point`.
fn evaluate<const N: usize, F: FiniteField>(
    p: &Poly<N, F>,
    fixed: &[usize],
    point: &[F; N],
) -> Poly<N, F> {
    let mut at = [F::one(); N];
    for &i in fixed {
        at[i] = point[i];
    }
    let terms: Vec<(Monomial<N>, F)> = p
        .terms()
        .iter()
        .map(|(monomial, coefficient)| {
            let mut exponents = [0u32; N];
            exponents.copy_from_slice(monomial.exponents());
            for &i in fixed {
                exponents[i] = 0;
            }
            (Monomial::new(&exponents), *coefficient * monomial.eval(&at))
        })
        .collect();
    Poly::new(&terms)
}

/// `factor` scaled so that its image at the origin is `known`, if some constant multiple of it
/// is.
fn matching<const N: usize, F: FiniteField>(
    factor: &Poly<N, F>,
    x: usize,
    known: &UnivariatePolynomial<F>,
) -> Option<Poly<N, F>> {
    let mut origin = [F::zero(); N];
    origin[x] = F::one();
    let at_origin = image(factor, x, &origin);
    let lead = *at_origin.coefficients().last()?;
    if lead.is_zero() {
        return None;
    }
    let scale = *known.coefficients().last()? * lead.inverse();
    (at_origin.scale(&scale) == *known).then(|| factor.scale(&scale))
}

/// Whether `factors` multiply to `target` divided by `leading`.
fn multiplies_to<const N: usize, F: FiniteField>(
    factors: &[Poly<N, F>],
    leading: F,
    target: &Poly<N, F>,
) -> bool {
    let product = factors
        .iter()
        .fold(Poly::from(leading), |product, factor| &product * factor);
    product == *target
}

/// One stage: `factors`, the factors of `g` in `x` and all of `variables` but the last, with
/// every later variable at its entry of `point`, with the last of `variables` added. `None`
/// where an image is bad or two monomials of a skeleton take one value at the random point.
fn add_variable<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    g: &Poly<N, F>,
    x: usize,
    variables: &[usize],
    point: &[F; N],
    factors: &[Poly<N, F>],
    rng: &mut R,
) -> Option<Vec<Poly<N, F>>> {
    let (&y, known) = variables.split_last()?;
    let degree = g.degree_in(x) as usize;
    // skeletons[i][a]: the monomials of the coefficient of x^a in factor i, without x.
    let skeletons: Vec<Vec<Vec<Monomial<N>>>> = factors
        .iter()
        .map(|factor| {
            let mut by_power = vec![Vec::new(); factor.degree_in(x) as usize + 1];
            for monomial in factor.terms().keys() {
                let mut exponents = [0u32; N];
                exponents.copy_from_slice(monomial.exponents());
                let power = exponents[x] as usize;
                exponents[x] = 0;
                by_power[power].push(Monomial::new(&exponents));
            }
            by_power
        })
        .collect();
    let count = skeletons.iter().flatten().map(Vec::len).max()?;

    let mut theta = *point;
    for &i in known {
        theta[i] = nonzero(rng);
    }
    // The values of the monomials at theta, which must be distinct for the systems to be
    // solvable.
    let nodes: Vec<Vec<Vec<F>>> = skeletons
        .iter()
        .map(|by_power| {
            by_power
                .iter()
                .map(|monomials| monomials.iter().map(|m| m.eval(&theta)).collect())
                .collect()
        })
        .collect();
    let distinct = nodes
        .iter()
        .flatten()
        .all(|values: &Vec<F>| values.iter().collect::<HashSet<_>>().len() == values.len());
    if !distinct {
        return None;
    }

    // values[i][(a, b)][j]: the coefficient of x^a * y^b in the image of factor i at theta^(j+1).
    let mut values: Vec<BTreeMap<(u32, u32), Vec<F>>> = vec![BTreeMap::new(); factors.len()];
    let fixed: Vec<usize> = (0..N).filter(|&i| i != x && i != y).collect();
    let mut at = *point;
    for &i in known {
        at[i] = F::one();
    }
    for j in 0..count {
        for &i in known {
            at[i] *= theta[i];
        }
        let bivariate = evaluate(g, &fixed, &at);
        let at_y = image(&bivariate, x, &at);
        if at_y.is_zero()
            || at_y.degree() as usize != degree
            || !crate::gcd(&at_y, &image(&bivariate.derivative(x), x, &at)).is_one()
        {
            return None;
        }
        let images: Vec<UnivariatePolynomial<F>> =
            factors.iter().map(|factor| image(factor, x, &at)).collect();
        let monic: Vec<UnivariatePolynomial<F>> = images
            .iter()
            .map(|known| {
                let lead = *known.coefficients().last()?;
                (!lead.is_zero()).then(|| known.scale(&lead.inverse()))
            })
            .collect::<Option<_>>()?;
        // The images multiply to the bivariate image's, or the factors were wrong: the lift
        // needs them to.
        let product = monic
            .iter()
            .fold(UnivariatePolynomial::one(), |product, f| &product * f);
        let lead = *at_y.coefficients().last()?;
        if product.scale(&lead) != at_y {
            return None;
        }
        let shifted = translate(&bivariate, &[y], &at, false);
        let lift = Lift::new(&shifted, x, &monic);
        for (i, known) in images.iter().enumerate() {
            let factor = lift.primitive(lift.truncated_product(&[i]));
            let factor = translate(&matching(&factor, x, known)?, &[y], &at, true);
            for (monomial, coefficient) in factor.terms().iter() {
                let exponents = monomial.exponents();
                values[i]
                    .entry((exponents[x], exponents[y]))
                    .or_insert_with(|| vec![F::zero(); count])[j] = *coefficient;
            }
        }
    }

    factors
        .iter()
        .enumerate()
        .map(|(i, _)| {
            let mut terms: Vec<(Monomial<N>, F)> = Vec::new();
            for (&(a, b), by_image) in &values[i] {
                let skeleton = skeletons[i].get(a as usize).filter(|s| !s.is_empty())?;
                let nodes = &nodes[i][a as usize];
                let coefficients = transposed_vandermonde(nodes, &by_image[..nodes.len()])?;
                for (monomial, coefficient) in skeleton.iter().zip(coefficients) {
                    let mut exponents = [0u32; N];
                    exponents.copy_from_slice(monomial.exponents());
                    exponents[x] = a;
                    exponents[y] = b;
                    terms.push((Monomial::new(&exponents), coefficient));
                }
            }
            Some(Poly::new(&terms))
        })
        .collect()
}

/// The `c` with `sum_t c[t] * nodes[t]^(j+1) = values[j]` for every `j`, for distinct nonzero
/// `nodes`, in quadratic time.
///
/// With `P(z)` the product of the `z - nodes[t]` and `Q_t = P / (z - nodes[t])`, the sum of
/// `Q_t`'s coefficients times the values is `c[t] * nodes[t] * Q_t(nodes[t])`.
fn transposed_vandermonde<F: FiniteField>(nodes: &[F], values: &[F]) -> Option<Vec<F>> {
    let count = nodes.len();
    // The coefficients of P, lowest first.
    let mut master = vec![F::zero(); count + 1];
    master[0] = F::one();
    for (k, &node) in nodes.iter().enumerate() {
        for l in (1..=k + 1).rev() {
            master[l] = master[l - 1] - node * master[l];
        }
        master[0] = -(node * master[0]);
    }
    nodes
        .iter()
        .map(|&node| {
            // Q_t by synthetic division, from the top.
            let mut quotient = vec![F::zero(); count];
            quotient[count - 1] = master[count];
            for l in (1..count).rev() {
                quotient[l - 1] = master[l] + node * quotient[l];
            }
            let mut numerator = F::zero();
            let mut at_node = F::zero();
            for l in (0..count).rev() {
                numerator += quotient[l] * values[l];
                at_node = at_node * node + quotient[l];
            }
            let denominator = node * at_node;
            (!denominator.is_zero()).then(|| numerator * denominator.inverse())
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use rand::{prelude::StdRng, Rng, SeedableRng};

    use super::{factor, transposed_vandermonde, Poly};
    use crate::{
        fields::Zp32003,
        identities::{One, Zero},
        poly::multivariate::factorize::{tests::parse, FactorizeBudget},
        FiniteField, Monomial,
    };

    fn rng() -> StdRng {
        StdRng::seed_from_u64(0x2409)
    }

    /// `no-constant-5` of `docs/research/2409-sparse-evaluation-points.md`, in `x`, `y`, `z`,
    /// `w` and `u`: every good point of `x` has all four other coordinates nonzero.
    const NO_CONSTANT_5: [&str; 3] = [
        "x^3 + y*z*w + 2*u^2",
        "x^2*y + z^3 + w*u",
        "x^3*w + y^2*z + u",
    ];

    #[test]
    fn test_the_sparse_route_finds_the_factors_of_a_product_with_no_sparse_point() {
        let factors: Vec<_> = NO_CONSTANT_5
            .iter()
            .map(|f| parse::<5, Zp32003>(f))
            .collect();
        assert_finds(&factors, &mut rng());
    }

    /// That the sparse route answers on the product of `factors`, irreducible and separable in
    /// `x`, and finds them.
    fn assert_finds<const N: usize>(factors: &[Poly<N, Zp32003>], rng: &mut StdRng) {
        let g = factors.iter().fold(Poly::one(), |product, f| &product * f);
        let others: Vec<usize> = (1..N).collect();
        let found = factor(&g, 0, &others, &FactorizeBudget::default(), rng)
            .unwrap_or_else(|| panic!("the sparse route gave up on {g}"));
        assert_eq!(found.len(), factors.len(), "{g}");
        for expected in factors {
            assert!(
                found
                    .iter()
                    .any(|f| f.exact_div(expected).is_some_and(|q| q.is_constant())),
                "{expected} is not among {found:?}"
            );
        }
    }

    /// A random `x^degree + ...` in `N` variables whose other terms are each a power of `x`
    /// times two or three of the other variables, and which has a leading coefficient in `x`
    /// that is a monomial in them every other time.
    fn wide<const N: usize>(rng: &mut StdRng, degree: u32, monic: bool) -> Poly<N, Zp32003> {
        let mut leading = [0u32; N];
        leading[0] = degree;
        if !monic {
            leading[rng.gen_range(1..N)] = 1;
        }
        let mut terms = vec![(Monomial::new(&leading), Zp32003::one())];
        for power in (0..degree).chain(0..degree) {
            let mut exponents = [0u32; N];
            exponents[0] = power;
            for _ in 0..rng.gen_range(2..=3) {
                exponents[rng.gen_range(1..N)] += rng.gen_range(1..=2);
            }
            terms.push((Monomial::new(&exponents), Zp32003::random(rng)));
        }
        Poly::new(&terms)
    }

    #[test]
    fn test_the_sparse_route_finds_the_factors_of_random_wide_products() {
        let mut rng = rng();
        for case in 0..6 {
            let factors: Vec<Poly<7, Zp32003>> = (0..3)
                .map(|i| wide(&mut rng, 3, (case + i) % 2 == 0))
                .collect();
            assert_finds(&factors, &mut rng);
        }
    }

    #[test]
    fn test_the_transposed_vandermonde_solve_recovers_the_coefficients() {
        let nodes: Vec<Zp32003> = [3u64, 7, 11, 31000].map(Zp32003::new).to_vec();
        let coefficients: Vec<Zp32003> = [5u64, 0, 9, 1].map(Zp32003::new).to_vec();
        let values: Vec<Zp32003> = (1..=4u128)
            .map(|j| {
                nodes
                    .iter()
                    .zip(&coefficients)
                    .fold(Zp32003::zero(), |sum, (m, c)| sum + *c * m.pow(j))
            })
            .collect();
        assert_eq!(transposed_vandermonde(&nodes, &values), Some(coefficients));
    }
}
