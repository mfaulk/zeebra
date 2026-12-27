//! Grouping the factors of a univariate image by the factors of a bivariate image.
//!
//! The polynomial `g`, in the main variable `x` and at least two others, has been translated so
//! that the origin is a good point: the leading coefficient in `x` survives there and `g(x, 0)`
//! is squarefree. One of the other variables, `y`, is kept, and the rest are set to zero. The
//! image `g(x, y, 0)` is then squarefree and separable in `x` apart from a factor in `y` alone,
//! and it is factored as a polynomial in two variables is: the factors of `g(x, 0)`, which are
//! known, are lifted in `y` and the subsets of them are searched, on bivariate candidates.
//!
//! The image of a true factor of `g` is a product of factors of the bivariate image, so its image
//! at the origin is a product of the images of those. Lifting one univariate factor per bivariate
//! factor therefore still reaches every true factor as the product of a subset, and the subsets
//! are of as many factors as the bivariate image has, not as many as the univariate image has.
//! The bivariate image of an irreducible polynomial is irreducible for most points (Hilbert's
//! irreducibility theorem over `F(y)`), but not for all: over `GF(q)` with `q` odd,
//! `x^2 - y^4 - (z^q - z)*y` is irreducible and its image is `(x - y^2)*(x + y^2)` at every `z`.
//! The subset search on the lifted groups is what keeps the answer exact there.
//!
//! # References
//! * E. Kaltofen, Effective Hilbert irreducibility, Information and Control 66 (1985)
//! * J. von zur Gathen, Irreducibility of multivariate polynomials, Journal of Computer and
//!   System Sciences 31 (1985)
//! * Algorithms for Computer Algebra by Geddes, Czapor and Labahn, 6.8

use super::{image, linear, FactorizeBudget, Lift, MultivariateFactorizeError, Poly};
use crate::{FiniteField, Monomial, Polynomial, UnivariatePolynomial};

/// The variable of `others` that `g` has the highest degree in once the rest of them are zero:
/// the one whose bivariate image keeps the most of `g`.
fn second_variable<const N: usize, F: FiniteField>(g: &Poly<N, F>, others: &[usize]) -> usize {
    let mut degrees = [0u32; N];
    for monomial in g.terms().keys() {
        let exponents = monomial.exponents();
        let mut occurring = others.iter().filter(|&&i| exponents[i] > 0);
        if let (Some(&only), None) = (occurring.next(), occurring.next()) {
            degrees[only] = degrees[only].max(exponents[only]);
        }
    }
    *others
        .iter()
        .max_by_key(|&&i| (degrees[i], g.degree_in(i), std::cmp::Reverse(i)))
        .expect("there are at least two other variables")
}

/// `g` with every variable of `others` but `y` at zero.
fn bivariate_image<const N: usize, F: FiniteField>(
    g: &Poly<N, F>,
    y: usize,
    others: &[usize],
) -> Poly<N, F> {
    let terms: Vec<(Monomial<N>, F)> = g
        .terms()
        .iter()
        .filter(|(monomial, _)| {
            others
                .iter()
                .all(|&i| i == y || monomial.exponents()[i] == 0)
        })
        .map(|(monomial, coefficient)| (*monomial, *coefficient))
        .collect();
    Poly::new(&terms)
}

/// The monic images at the origin of the factors of a bivariate image of `g`: pairwise coprime,
/// with the product `g(x, 0)` made monic, and every true factor of `g` has the product of a
/// subset of them as its image.
///
/// `g` must be squarefree and primitive in `x`, with a leading coefficient in `x` that does not
/// vanish at the origin and a squarefree image there, whose monic irreducible factors are
/// `univariate`. `others` must be the variables besides `x` that occur in `g`, at least two.
/// `filter_at` is the point the subset search tests its candidates at, if it filters them.
///
/// # Errors
/// [`MultivariateFactorizeError::RecombinationBudgetExceeded`] from the subset search on the
/// bivariate image.
pub(super) fn grouped_images<const N: usize, F: FiniteField>(
    g: &Poly<N, F>,
    x: usize,
    others: &[usize],
    univariate: &[UnivariatePolynomial<F>],
    budget: &FactorizeBudget,
    filter_at: Option<&[F; N]>,
) -> Result<Vec<UnivariatePolynomial<F>>, MultivariateFactorizeError> {
    let y = second_variable(g, others);
    // A factor in y alone is a unit at the origin, where the leading coefficient survives.
    let bivariate = bivariate_image(g, y, others).primitive_part(x);
    // The degrees seen at other points bound the factors of g, not those of its image.
    let possible = vec![true; bivariate.degree_in(x) as usize + 1];
    let lift = Lift::new(&bivariate, x, univariate);
    let factors = if budget.linear_recombination {
        // A short search first: where the lifted factors are the factors, or nearly, it ends
        // inside a few candidates each and nothing more is computed.
        let short = budget.with_recombinations(linear::short_search(budget, univariate.len()));
        match lift.recombine(&bivariate, &possible, &short, filter_at) {
            Ok(factors) => factors,
            Err(MultivariateFactorizeError::RecombinationBudgetExceeded { .. }) => {
                // By linear algebra where that settles it: the image of a factor at the origin
                // is then the product of its set.
                if let Some(sets) = linear::groups(&bivariate, x, y, univariate) {
                    return Ok(sets
                        .iter()
                        .map(|set| {
                            set.iter().fold(UnivariatePolynomial::one(), |product, &i| {
                                &product * &univariate[i]
                            })
                        })
                        .collect());
                }
                lift.recombine(&bivariate, &possible, budget, filter_at)?
            }
            Err(error) => return Err(error),
        }
    } else {
        lift.recombine(&bivariate, &possible, budget, filter_at)?
    };

    let mut origin = [F::zero(); N];
    origin[x] = F::one();
    Ok(factors
        .iter()
        .map(|factor| {
            let at_origin = image(factor, x, &origin);
            let leading = *at_origin
                .coefficients()
                .last()
                .expect("a factor of a polynomial that is nonzero at the origin");
            at_origin.scale(&leading.inverse())
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use rand::{prelude::StdRng, SeedableRng};

    use super::{bivariate_image, grouped_images, second_variable};
    use crate::{
        fields::{Bn254Fr, Zp32003},
        poly::multivariate::factorize::{image, tests::parse, FactorizeBudget},
        KnownOrder, Polynomial,
    };

    fn rng() -> StdRng {
        StdRng::seed_from_u64(0x2371)
    }

    /// The degrees of the grouped images of `f`, which must be good at the origin, in order.
    fn grouped_degrees<const N: usize, F: KnownOrder>(f: &str) -> Vec<u32> {
        let f = parse::<N, F>(f);
        let others: Vec<usize> = (1..N).filter(|&i| f.degree_in(i) > 0).collect();
        let mut origin = [F::zero(); N];
        origin[0] = F::one();
        let univariate: Vec<_> = crate::factorize(&image(&f, 0, &origin), &mut rng())
            .into_iter()
            .map(|(factor, _)| factor)
            .collect();
        let images = grouped_images(
            &f,
            0,
            &others,
            &univariate,
            &FactorizeBudget::default(),
            None,
        )
        .unwrap();
        let mut degrees: Vec<u32> = images.iter().map(|image| image.degree()).collect();
        degrees.sort_unstable();
        degrees
    }

    #[test]
    fn test_the_second_variable_is_the_one_the_image_keeps_the_highest_degree_in() {
        let f = parse::<4, Zp32003>("x^2 + y*z^5 + y^2 + z + w^3*z + w");
        assert_eq!(second_variable(&f, &[1, 2, 3]), 1);
        assert_eq!(second_variable(&f, &[2, 3]), 2);
        assert_eq!(
            bivariate_image(&f, 1, &[1, 2, 3]),
            parse::<4, Zp32003>("x^2 + y^2")
        );
        assert_eq!(
            bivariate_image(&f, 3, &[1, 2, 3]),
            parse::<4, Zp32003>("x^2 + w")
        );
    }

    /// `x^4 - 2*(2*t + 1)*x^2 + 1` is irreducible in `x` and `t` and every image of it splits,
    /// into two factors or four. With `t = y + z + 1` or `t = y + z^2 + 3` the image in `x` and `y`
    /// is of the same shape, so it is one factor, and the images of a product of two group in
    /// two.
    #[test]
    fn test_an_irreducible_polynomial_whose_univariate_images_split_is_one_group() {
        assert_eq!(
            grouped_degrees::<3, Zp32003>("x^4 - 2*(2*(y + z + 1) + 1)*x^2 + 1"),
            [4]
        );
        assert_eq!(
            grouped_degrees::<3, Bn254Fr>(
                "(x^4 - 2*(2*(y + z + 1) + 1)*x^2 + 1)*(x^4 - 2*(2*(y + z^2 + 3) + 1)*x^2 + 1)"
            ),
            [4, 4]
        );
    }

    /// A factor in `y` alone of the bivariate image, here `y + 1` at `z = 0`, is in no group.
    #[test]
    fn test_a_content_of_the_bivariate_image_is_in_no_group() {
        assert_eq!(
            grouped_degrees::<3, Zp32003>("((y + 1)*x^2 + z + y + 1)*(x + y + z + 2)"),
            [1, 2]
        );
    }
}
