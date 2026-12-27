//! Grouping the lifted factors of a bivariate polynomial by linear algebra.
//!
//! `g` in `x` and `y` is squarefree at `y = 0` with a leading coefficient in `x` that survives
//! there, and `g = c(y) * F_1 * ... * F_r` with the `F_i` monic in `x` and power series in `y`,
//! the lifts of the factors of `g(x, 0)`. An irreducible factor `h` of `g` is, up to its leading
//! coefficient, the product of the `F_i` over a set `S` of them, and then
//!
//! ```text
//! sum over i in S of  g * (dF_i/dx) / F_i  =  (g / h) * dh/dx,
//! ```
//!
//! a polynomial of degree at most `deg_y g` in `y`. So the 0/1 vector of `S` is in the kernel of
//! the matrix whose column `i` holds the coefficients of `G_i = g * (dF_i/dx) / F_i` at the
//! powers of `y` above `deg_y g`. With the series known modulo `y^(2*deg_y g + 1)` and a
//! characteristic that is zero or large against the degrees, that kernel is spanned by the
//! vectors of the irreducible factors (Lecerf; Belabas, van Hoeij, Klüners and Steel), and its
//! reduced echelon basis is those vectors.
//!
//! Nothing here relies on that theorem. The vectors of the irreducible factors are in the kernel
//! whatever the field, so a kernel of dimension one says `g` is irreducible. A reduced basis of
//! `k` vectors that is a partition of the `F_i` into `k` sets, each of which multiplies to a
//! true divisor, is the irreducible factorization: the sets are unions of the true ones, which
//! number at most `k`. Anything else is reported as no answer, and the caller searches subsets.
//!
//! # References
//! * G. Lecerf, Sharp precision in Hensel lifting for bivariate polynomial factorization,
//!   Mathematics of Computation 75 (2006)
//! * G. Lecerf, New recombination algorithms for bivariate polynomial factorization based on
//!   Hensel lifting, Applicable Algebra in Engineering, Communication and Computing 21 (2010)
//! * K. Belabas, M. van Hoeij, J. Klüners and A. Steel, Factoring polynomials over global
//!   fields, Journal de Théorie des Nombres de Bordeaux 21 (2009)

use super::{multiply_graded, FactorizeBudget, Lift, Poly};
use crate::{linalg::Matrix, FiniteField, UnivariatePolynomial};

/// The candidates a subset search over `count` lifted factors is given before [`groups`] is
/// asked: as many as there are subsets of one and of two, and never more than the budget
/// allows. A product of many factors that mostly do not split ends inside that, and the series
/// [`groups`] needs, twice as long as the lift's, are then never computed.
pub(super) fn short_search(budget: &FactorizeBudget, count: usize) -> u64 {
    let count = count as u64;
    budget
        .recombinations()
        .min(count.saturating_mul(count + 1) / 2)
}

/// The sets of `univariate` factors that the irreducible factors of `g` are the lifts of, or
/// `None` where the kernel does not settle it.
///
/// `g` must be a polynomial in `x` and `y` alone, squarefree and primitive in `x`, with a leading
/// coefficient in `x` that does not vanish at the origin, and `univariate` the monic irreducible
/// factors of its squarefree image there.
pub(super) fn groups<const N: usize, F: FiniteField>(
    g: &Poly<N, F>,
    x: usize,
    y: usize,
    univariate: &[UnivariatePolynomial<F>],
) -> Option<Vec<Vec<usize>>> {
    let count = univariate.len();
    if count < 2 {
        return Some(vec![(0..count).collect()]);
    }
    let height = g.degree_in(y) as usize;
    let width = g.degree_in(x) as usize;
    if height == 0 {
        // A polynomial in x alone: its factors are the univariate ones.
        return Some((0..count).map(|i| vec![i]).collect());
    }
    // The series to y^(2*height), and the rows from the powers above height.
    let precision = 2 * height + 1;
    let deep = Lift::to_grade(g, x, univariate, precision);

    // prefix[i] is the leading coefficient times the factors before i, suffix[i] those after.
    let mut prefix = Vec::with_capacity(count);
    let mut running = deep.leading.clone();
    for factor in &deep.factors {
        prefix.push(running.clone());
        running = multiply_graded(&running, factor);
    }
    let mut suffix = vec![Vec::new(); count];
    let mut running: Option<Vec<Poly<N, F>>> = None;
    for i in (0..count).rev() {
        suffix[i] = running.clone().unwrap_or_default();
        running = Some(match running {
            Some(product) => multiply_graded(&product, &deep.factors[i]),
            None => deep.factors[i].clone(),
        });
    }

    let rows = height * width;
    let mut elements = vec![F::zero(); rows * count];
    for i in 0..count {
        let derivative: Vec<Poly<N, F>> = deep.factors[i]
            .iter()
            .map(|part| part.derivative(x))
            .collect();
        let mut column = multiply_graded(&prefix[i], &derivative);
        if i + 1 < count {
            column = multiply_graded(&column, &suffix[i]);
        }
        for (power, part) in column.iter().enumerate().skip(height + 1) {
            for (monomial, coefficient) in part.terms().iter() {
                let in_x = monomial.exponents()[x] as usize;
                debug_assert!(in_x < width, "a logarithmic derivative has a lower degree");
                elements[((power - height - 1) * width + in_x) * count + i] = *coefficient;
            }
        }
    }
    let kernel = Matrix::new(rows, count, &elements).right_kernel();

    // A reduced basis that is a partition: every entry zero or one, one one to a column.
    let mut sets = vec![Vec::new(); kernel.num_rows()];
    for i in 0..count {
        let mut owner = None;
        for (index, row) in kernel.rows().enumerate() {
            let entry = row
                .into_iter()
                .nth(i)
                .expect("the kernel has a column a factor");
            if entry.is_zero() {
                continue;
            }
            if !entry.is_one() || owner.is_some() {
                return None;
            }
            owner = Some(index);
        }
        sets[owner?].push(i);
    }
    if sets.len() == 1 {
        // The vectors of the irreducible factors are in the kernel: there is one of them.
        return Some(sets);
    }

    // Each set multiplies to a divisor: the products multiply back to g, up to a constant.
    let lift = deep.truncated(height + 1);
    let mut product = Poly::from(F::one());
    for set in &sets {
        product = &product * &lift.primitive(lift.truncated_product(set));
    }
    if product.is_zero() || product.terms().len() != g.terms().len() {
        return None;
    }
    let order = crate::poly::MonomialOrder::Lexicographic;
    let scale = g.leading_coefficient(order) * product.leading_coefficient(order).inverse();
    (product.scale(&scale) == *g).then_some(sets)
}

#[cfg(test)]
mod tests {
    use super::groups;
    use crate::{
        fields::Zp32003,
        poly::multivariate::factorize::{image, tests::parse, Poly},
        FiniteField, Polynomial, UnivariatePolynomial,
    };
    use rand::{prelude::StdRng, SeedableRng};

    /// The sets `groups` finds for `g` in `x` and `y`, as the products of their univariate
    /// factors, sorted.
    fn grouped(g: &str) -> Option<Vec<UnivariatePolynomial<Zp32003>>> {
        let g: Poly<2, Zp32003> = parse(g);
        let mut rng = StdRng::seed_from_u64(0x2411);
        let origin = [Zp32003::new(1), Zp32003::new(0)];
        let at_origin = image(&g, 0, &origin);
        let leading = *at_origin.coefficients().last().unwrap();
        let univariate: Vec<_> = crate::factorize(&at_origin.scale(&leading.inverse()), &mut rng)
            .into_iter()
            .map(|(factor, multiplicity)| {
                assert_eq!(multiplicity, 1, "the image is squarefree");
                factor
            })
            .collect();
        let sets = groups(&g, 0, 1, &univariate)?;
        let mut products: Vec<_> = sets
            .iter()
            .map(|set| {
                set.iter().fold(UnivariatePolynomial::one(), |product, &i| {
                    &product * &univariate[i]
                })
            })
            .collect();
        products.sort_by_key(|product| format!("{product:?}"));
        Some(products)
    }

    fn sorted(images: &[&str]) -> Vec<UnivariatePolynomial<Zp32003>> {
        let origin = [Zp32003::new(1), Zp32003::new(0)];
        let mut images: Vec<_> = images
            .iter()
            .map(|text| image(&parse::<2, Zp32003>(text), 0, &origin))
            .collect();
        images.sort_by_key(|product| format!("{product:?}"));
        images
    }

    /// Five lifted factors, three irreducible ones: two of them split at the origin.
    #[test]
    fn test_lifted_factors_are_grouped_into_the_irreducible_ones() {
        assert_eq!(
            grouped("(x^2 - y - 1)*(x^2 - y - 9)*(x + y + 5)"),
            Some(sorted(&["x^2 - 1", "x^2 - 9", "x + 5"]))
        );
        // With a leading coefficient in y.
        assert_eq!(
            grouped("((y + 1)*x^2 - 4)*(x^2 - y^3 - 9)*((y^2 + 2)*x + 7)"),
            Some(sorted(&["x^2 - 4", "x^2 - 9", "x + 16005"]))
        );
    }

    /// x = +-sqrt(y + 1) +- sqrt(y + 4): irreducible, with four roots at the origin. The kernel
    /// has dimension one, and that is the whole answer.
    #[test]
    fn test_an_irreducible_polynomial_that_splits_at_the_origin_is_one_group() {
        assert_eq!(
            grouped("x^4 - 2*(2*y + 5)*x^2 + 9"),
            Some(sorted(&["x^4 - 10*x^2 + 9"]))
        );
    }

    /// Without y there is nothing to lift: every factor is its own group.
    #[test]
    fn test_a_polynomial_in_x_alone_keeps_its_factors() {
        assert_eq!(
            grouped("(x - 1)*(x - 2)*(x^2 + 1)").map(|sets| sets.len()),
            Some(3)
        );
    }
}
