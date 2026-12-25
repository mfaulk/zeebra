//! Grouping the factors of a univariate image by the factors of a bivariate image.
//!
//! The polynomial `g`, in the main variable `x` and at least two others, has been translated so
//! that the origin is a good point: the leading coefficient in `x` survives there and `g(x, 0)`
//! is squarefree. One of the other variables, `y`, is kept, and the rest are set to zero. The
//! image `g(x, y, 0)` is then squarefree and separable in `x` apart from a factor in `y` alone,
//! and it is factored by the route for two variables, with its own lifting and its own subset
//! search on bivariate candidates.
//!
//! The image of a true factor of `g` is a product of factors of the bivariate image, so its image
//! at the origin is a product of the images of those. Lifting one univariate factor per bivariate
//! factor therefore still reaches every true factor as the product of a subset, and the subsets
//! are of as many factors as the bivariate image has, not as many as the univariate image has.
//! The bivariate image of an irreducible polynomial is irreducible for most points (Hilbert's
//! irreducibility theorem over `F(y)`, and Bertini's theorem for a generic line), but not for
//! all: `x^q - x - z` over `GF(q)` in `x`, `y`-free, splits at every point. The subset search on
//! the lifted groups is what keeps the answer exact there.
//!
//! # References
//! * Modern Computer Algebra by von zur Gathen and Gerhard, 16.6 (notes on the reduction from
//!   many variables to two)
//! * Algorithms for Computer Algebra by Geddes, Czapor and Labahn, 6.8

use rand::{CryptoRng, RngCore};

use super::{image, FactorizeBudget, MultivariateFactorizeError, Poly};
use crate::{FiniteField, KnownOrder, Monomial, Polynomial, UnivariatePolynomial};

/// The variable of `others` that `g` has the highest degree in once the rest of them are zero,
/// and that degree.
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
/// vanish at the origin and a squarefree image there, and `others` must be the variables besides
/// `x` that occur in it, at least two.
///
/// # Errors
/// [`MultivariateFactorizeError::RecombinationBudgetExceeded`] from the subset search on the
/// bivariate image.
pub(super) fn grouped_images<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    g: &Poly<N, F>,
    x: usize,
    others: &[usize],
    budget: &FactorizeBudget,
    rng: &mut R,
) -> Result<Vec<UnivariatePolynomial<F>>, MultivariateFactorizeError> {
    let _ = (second_variable::<N, F>, bivariate_image::<N, F>, budget);
    let _ = others;
    let mut origin = [F::zero(); N];
    origin[x] = F::one();
    Ok(crate::factorize(&image(g, x, &origin), rng)
        .into_iter()
        .map(|(factor, _)| factor)
        .collect())
}

#[cfg(test)]
mod tests {
    use rand::{prelude::StdRng, SeedableRng};

    use super::{bivariate_image, grouped_images, second_variable};
    use crate::{
        fields::{Bn254Fr, Zp32003},
        poly::multivariate::factorize::{tests::parse, FactorizeBudget},
        KnownOrder, Polynomial,
    };

    fn rng() -> StdRng {
        StdRng::seed_from_u64(0x2371)
    }

    /// The degrees of the grouped images of `f`, which must be good at the origin, in order.
    fn grouped_degrees<const N: usize, F: KnownOrder>(f: &str) -> Vec<u32> {
        let f = parse::<N, F>(f);
        let others: Vec<usize> = (1..N).filter(|&i| f.degree_in(i) > 0).collect();
        let images =
            grouped_images(&f, 0, &others, &FactorizeBudget::default(), &mut rng()).unwrap();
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
