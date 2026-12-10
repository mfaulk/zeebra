//! Monomials and polynomials as text an external system accepts.
//!
//! `Monomial`'s own `Display` names its variables `x_0`, `x_1`, which no caller of this module
//! chose and Singular would reject. These render with the caller's names instead, so that one set
//! of names is declared to Singular, written into fixtures, and parsed back by Zeebra.

use std::fmt::Write;

use crate::{FiniteField, Monomial, MonomialOrder, MultivariatePolynomial};

/// `x1*x3^2`, with `1` for the constant monomial.
///
/// # Panics
/// If `variables` is shorter than the monomial's variable count.
pub fn monomial_to_string<const N: usize>(monomial: &Monomial<N>, variables: &[&str]) -> String {
    assert_names::<N>(variables);
    if monomial.is_one() {
        // Not the empty string: `1` is what both parsers read as the constant monomial, and an
        // empty generator in a Singular ideal is a syntax error.
        return "1".to_string();
    }
    let mut text = String::new();
    write_monomial(&mut text, monomial, variables);
    text
}

fn assert_names<const N: usize>(variables: &[&str]) {
    assert!(
        variables.len() >= N,
        "{} variable names for {} variables",
        variables.len(),
        N
    );
}

/// Append a monomial other than `1`, its factors joined by `*`.
fn write_monomial<const N: usize>(text: &mut String, monomial: &Monomial<N>, variables: &[&str]) {
    let mut first = true;
    for (name, &exponent) in variables.iter().zip(monomial.exponents()) {
        if exponent == 0 {
            continue;
        }
        if !first {
            text.push('*');
        }
        first = false;
        text.push_str(name);
        if exponent > 1 {
            text.push('^');
            push_decimal(text, u64::from(exponent));
        }
    }
}

/// Append `value` in decimal, without the formatting machinery (#1800).
fn push_decimal(text: &mut String, mut value: u64) {
    let mut digits = [0u8; 20];
    let mut at = digits.len();
    loop {
        at -= 1;
        digits[at] = b'0' + (value % 10) as u8;
        value /= 10;
        if value == 0 {
            break;
        }
    }
    text.push_str(std::str::from_utf8(&digits[at..]).expect("ASCII digits"));
}

/// A polynomial with terms descending under `order`, coefficients as their residues.
///
/// For reports and fixtures, not for round-tripping through a field: a coefficient prints as its
/// representative in `[0, p)` rather than as the symmetric representative Singular would choose,
/// so this is not byte-identical to Singular's own output for the same polynomial. It parses back
/// to the same value, which is what either use needs.
///
/// One buffer for the whole text, and terms sorted by packed integer keys: the `zeebra` command
/// line prints bases of millions of terms (#1800).
pub fn polynomial_to_string<const N: usize, F: FiniteField>(
    polynomial: &MultivariatePolynomial<N, F>,
    variables: &[&str],
    order: MonomialOrder,
) -> String {
    if polynomial.is_zero() {
        return "0".to_string();
    }

    let (monomials, coefficients): (Vec<Monomial<N>>, Vec<&F>) = polynomial
        .terms()
        .iter()
        .map(|(monomial, coefficient)| (*monomial, coefficient))
        .unzip();
    let positions = crate::sorting::positions_descending_packed(&monomials, order);

    let mut text = String::with_capacity(monomials.len() * (8 + 4 * N));
    for (at, &position) in positions.iter().enumerate() {
        let (monomial, coefficient) = (
            &monomials[position as usize],
            coefficients[position as usize],
        );
        if at > 0 {
            text.push('+');
        }
        if monomial.is_one() {
            write!(text, "{}", coefficient).expect("writing to a String");
            continue;
        }
        assert_names::<N>(variables);
        if !coefficient.is_one() {
            write!(text, "{}*", coefficient).expect("writing to a String");
        }
        write_monomial(&mut text, monomial, variables);
    }
    text
}

/// A polynomial as msolve's `-g 2` output writes it, terms descending under `order`: every
/// coefficient written, `1` included, and every factor with its exponent, as in
/// `1*x^1*y^2+3*y^1+5`.
///
/// The `zeebra` command line's layout, written straight from the polynomial so that the command
/// does not parse [`polynomial_to_string`]'s text back (#1824).
#[cfg(any(test, feature = "external-runners"))]
pub(crate) fn polynomial_to_msolve_string<const N: usize, F: FiniteField>(
    polynomial: &MultivariatePolynomial<N, F>,
    variables: &[&str],
    order: MonomialOrder,
) -> String {
    if polynomial.is_zero() {
        return "0".to_string();
    }
    assert_names::<N>(variables);
    let (monomials, coefficients): (Vec<Monomial<N>>, Vec<&F>) = polynomial
        .terms()
        .iter()
        .map(|(monomial, coefficient)| (*monomial, coefficient))
        .unzip();
    let positions = crate::sorting::positions_descending_packed(&monomials, order);

    let mut text = String::with_capacity(monomials.len() * (8 + 6 * N));
    for (at, &position) in positions.iter().enumerate() {
        let (monomial, coefficient) = (
            &monomials[position as usize],
            coefficients[position as usize],
        );
        if at > 0 {
            text.push('+');
        }
        if coefficient.is_one() {
            text.push('1');
        } else {
            write!(text, "{}", coefficient).expect("writing to a String");
        }
        for (name, &exponent) in variables.iter().zip(monomial.exponents()) {
            if exponent > 0 {
                text.push('*');
                text.push_str(name);
                text.push('^');
                push_decimal(&mut text, u64::from(exponent));
            }
        }
    }
    text
}

#[cfg(test)]
mod tests {
    use super::{monomial_to_string, polynomial_to_msolve_string, polynomial_to_string};
    use crate::{fields::Zp13, FiniteField, Monomial, MonomialOrder, MultivariatePolynomial, One};

    type F = Zp13;

    const VARIABLES: [&str; 3] = ["x1", "x2", "x3"];

    /// Exponents of zero are omitted, of one are bare, and above one carry a caret.
    #[test]
    fn test_a_monomial_renders_with_the_callers_names() {
        let monomial: Monomial<3> = Monomial::new(&[1, 0, 2]);
        assert_eq!(monomial_to_string(&monomial, &VARIABLES), "x1*x3^2");
    }

    /// The constant monomial renders as `1`, not as the empty string.
    #[test]
    fn test_the_constant_monomial_renders_as_one() {
        let monomial: Monomial<3> = Monomial::one();
        assert_eq!(monomial_to_string(&monomial, &VARIABLES), "1");
    }

    /// A rendered monomial parses back to itself.
    #[test]
    fn test_a_rendered_monomial_parses_back() {
        for exponents in [[0, 0, 0], [3, 0, 0], [1, 1, 1], [0, 2, 5]] {
            let monomial: Monomial<3> = Monomial::new(&exponents);
            let text = monomial_to_string(&monomial, &VARIABLES);
            let parsed: MultivariatePolynomial<3, F> =
                MultivariatePolynomial::parse(&text, VARIABLES).expect("parses");
            let expected = MultivariatePolynomial::new(&[(monomial, F::one())]);
            assert_eq!(parsed, expected, "{:?} rendered as {:?}", exponents, text);
        }
    }

    /// A rendered polynomial parses back to itself, over every term shape.
    #[test]
    fn test_a_rendered_polynomial_parses_back() {
        let order = MonomialOrder::GradedReverseLexicographic;
        let cases: [&[(Monomial<3>, F)]; 4] = [
            &[(Monomial::new(&[2, 0, 0]), F::new(1))],
            &[(Monomial::one(), F::new(7))],
            &[
                (Monomial::new(&[1, 1, 0]), F::new(5)),
                (Monomial::one(), F::new(12)),
            ],
            &[
                (Monomial::new(&[0, 0, 3]), F::new(1)),
                (Monomial::new(&[1, 0, 0]), F::new(2)),
                (Monomial::one(), F::new(1)),
            ],
        ];

        for terms in cases {
            let polynomial: MultivariatePolynomial<3, F> = MultivariatePolynomial::new(terms);
            let text = polynomial_to_string(&polynomial, &VARIABLES, order);
            let parsed: MultivariatePolynomial<3, F> =
                MultivariatePolynomial::parse(&text, VARIABLES).expect("parses");
            assert_eq!(parsed, polynomial, "rendered as {:?}", text);
        }
    }

    /// The rendering before #1800: a `String` per factor and per term, joined, with the order's
    /// comparison sorting the terms. The rewrite must print the same bytes.
    fn reference(
        polynomial: &MultivariatePolynomial<3, F>,
        variables: &[&str],
        order: MonomialOrder,
    ) -> String {
        if polynomial.is_zero() {
            return "0".to_string();
        }
        let monomial_text = |monomial: &Monomial<3>| {
            let factors: Vec<String> = monomial
                .exponents()
                .iter()
                .enumerate()
                .filter(|(_, &e)| e > 0)
                .map(|(i, &e)| match e {
                    1 => variables[i].to_string(),
                    _ => format!("{}^{}", variables[i], e),
                })
                .collect();
            if factors.is_empty() {
                "1".to_string()
            } else {
                factors.join("*")
            }
        };
        let mut terms: Vec<(&Monomial<3>, &F)> = polynomial.terms().iter().collect();
        terms.sort_by(|(a, _), (b, _)| order.cmp(b, a));
        terms
            .iter()
            .map(|(monomial, coefficient)| {
                if monomial.is_one() {
                    coefficient.to_string()
                } else if coefficient.is_one() {
                    monomial_text(monomial)
                } else {
                    format!("{}*{}", coefficient, monomial_text(monomial))
                }
            })
            .collect::<Vec<_>>()
            .join("+")
    }

    proptest::proptest! {
        /// #1800: the one-buffer rendering is byte-identical to the one it replaced, under every
        /// order the command line prints in, and with exponents past one digit.
        #[test]
        fn test_the_rendering_is_unchanged(
            terms in proptest::collection::vec(
                (proptest::array::uniform3(0u32..12), 0u64..13),
                0..40,
            ),
        ) {
            let terms: Vec<(Monomial<3>, F)> = terms
                .iter()
                .map(|(exponents, c)| (Monomial::new(exponents), F::new(*c)))
                .collect();
            let polynomial: MultivariatePolynomial<3, F> = MultivariatePolynomial::new(&terms);
            for order in [
                MonomialOrder::GradedReverseLexicographic,
                MonomialOrder::GradedLexicographic,
                MonomialOrder::Lexicographic,
            ] {
                proptest::prop_assert_eq!(
                    polynomial_to_string(&polynomial, &VARIABLES, order),
                    reference(&polynomial, &VARIABLES, order)
                );
            }
        }
    }

    /// msolve's layout of a term list given in descending order, as the `zeebra` command line
    /// rendered it from [`polynomial_to_string`]'s text before #1824.
    fn msolve_reference(
        polynomial: &MultivariatePolynomial<3, F>,
        variables: &[&str],
        order: MonomialOrder,
    ) -> String {
        if polynomial.is_zero() {
            return "0".to_string();
        }
        let mut terms: Vec<(&Monomial<3>, &F)> = polynomial.terms().iter().collect();
        terms.sort_by(|(a, _), (b, _)| order.cmp(b, a));
        terms
            .iter()
            .map(|(monomial, coefficient)| {
                let mut term = if coefficient.is_one() {
                    "1".to_string()
                } else {
                    coefficient.to_string()
                };
                for (name, e) in variables.iter().zip(monomial.exponents()) {
                    if *e > 0 {
                        term.push_str(&format!("*{}^{}", name, e));
                    }
                }
                term
            })
            .collect::<Vec<_>>()
            .join("+")
    }

    proptest::proptest! {
        /// #1824: msolve's layout written from the polynomial is the layout the command line
        /// rendered from the text, under every order it prints in.
        #[test]
        fn test_the_msolve_layout_is_the_commands(
            terms in proptest::collection::vec(
                (proptest::array::uniform3(0u32..12), 0u64..13),
                0..40,
            ),
        ) {
            let terms: Vec<(Monomial<3>, F)> = terms
                .iter()
                .map(|(exponents, c)| (Monomial::new(exponents), F::new(*c)))
                .collect();
            let polynomial: MultivariatePolynomial<3, F> = MultivariatePolynomial::new(&terms);
            for order in [
                MonomialOrder::GradedReverseLexicographic,
                MonomialOrder::Lexicographic,
            ] {
                proptest::prop_assert_eq!(
                    polynomial_to_msolve_string(&polynomial, &VARIABLES, order),
                    msolve_reference(&polynomial, &VARIABLES, order)
                );
            }
        }
    }

    /// msolve writes every coefficient and every exponent, a constant as itself.
    #[test]
    fn test_the_msolve_layout_writes_everything_out() {
        let polynomial: MultivariatePolynomial<3, F> = MultivariatePolynomial::new(&[
            (Monomial::new(&[0, 0, 1]), F::new(3)),
            (Monomial::new(&[1, 2, 0]), F::new(1)),
            (Monomial::one(), F::new(5)),
        ]);
        let order = MonomialOrder::GradedReverseLexicographic;
        assert_eq!(
            polynomial_to_msolve_string(&polynomial, &VARIABLES, order),
            "1*x1^1*x2^2+3*x3^1+5"
        );
        let zero: MultivariatePolynomial<3, F> = MultivariatePolynomial::zero();
        assert_eq!(polynomial_to_msolve_string(&zero, &VARIABLES, order), "0");
    }

    /// The zero polynomial renders as `0`.
    #[test]
    fn test_the_zero_polynomial_renders_as_zero() {
        let order = MonomialOrder::GradedReverseLexicographic;
        let zero: MultivariatePolynomial<3, F> = MultivariatePolynomial::zero();
        assert_eq!(polynomial_to_string(&zero, &VARIABLES, order), "0");
    }

    /// Terms descend under the order they were rendered with, so the text is canonical.
    #[test]
    fn test_terms_descend_under_the_order() {
        let polynomial: MultivariatePolynomial<3, F> = MultivariatePolynomial::new(&[
            (Monomial::new(&[0, 0, 1]), F::new(1)),
            (Monomial::new(&[2, 0, 0]), F::new(1)),
            (Monomial::new(&[1, 1, 0]), F::new(1)),
        ]);
        let text = polynomial_to_string(
            &polynomial,
            &VARIABLES,
            MonomialOrder::GradedReverseLexicographic,
        );
        assert_eq!(text, "x1^2+x1*x2+x3");
    }
}
