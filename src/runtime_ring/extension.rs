//! Text for a ring over an extension field (#2395): polynomials whose coefficients are
//! themselves polynomials in a named generator, as in `(a^2 + 2*a + 1)*x*y + a*x + 3`.
//!
//! [`MultivariatePolynomial::parse`] reads an integer through
//! [`FiniteField::from_str`](crate::FiniteField::from_str), which over an extension is the
//! element's index and not the integer's image, and it has no parentheses. So a ring over an
//! extension is read here: integers are integers, the generator is a name, and a coefficient
//! may be any expression.
//!
//! Everything is generic or works on plain words, so the library compiles none of it.

use std::fmt::{self, Write};

use super::ServedField;
use crate::{Monomial, MultivariatePolynomial};

/// Why text was not read as a polynomial.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExpressionError {
    /// The byte offset the reader stopped at.
    pub at: usize,
    /// What it found there.
    pub problem: ExpressionProblem,
}

/// What an expression reader could not read.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExpressionProblem {
    /// A name that is neither a variable nor the generator.
    UnknownName(String),
    /// An exponent that is not a decimal integer below `2^32`.
    Exponent,
    /// A character no expression has at this place, or the end of the text.
    Unexpected(Option<char>),
}

impl fmt::Display for ExpressionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.problem {
            ExpressionProblem::UnknownName(name) => write!(
                f,
                "{name} at offset {} is neither a variable nor the generator",
                self.at
            ),
            ExpressionProblem::Exponent => write!(
                f,
                "the exponent at offset {} is not an integer below 2^32",
                self.at
            ),
            ExpressionProblem::Unexpected(Some(found)) => {
                write!(f, "unexpected {found:?} at offset {}", self.at)
            }
            ExpressionProblem::Unexpected(None) => f.write_str("the expression ends early"),
        }
    }
}

impl std::error::Error for ExpressionError {}

struct Reader<'a, const N: usize, F: ServedField> {
    text: &'a str,
    at: usize,
    names: [&'a str; N],
    generator: Option<(&'a str, F)>,
}

type P<const N: usize, F> = MultivariatePolynomial<N, F>;

fn constant<const N: usize, F: ServedField>(value: F) -> P<N, F> {
    P::new(&[(Monomial::new(&[0; N]), value)])
}

fn power<const N: usize, F: ServedField>(base: &P<N, F>, exponent: u32) -> P<N, F> {
    let mut square = base.clone();
    let mut result = P::one();
    let mut left = exponent;
    while left > 0 {
        if left & 1 == 1 {
            result = &result * &square;
        }
        left >>= 1;
        if left > 0 {
            square = &square * &square;
        }
    }
    result
}

impl<'a, const N: usize, F: ServedField> Reader<'a, N, F> {
    fn fail<T>(&self, problem: ExpressionProblem) -> Result<T, ExpressionError> {
        Err(ExpressionError {
            at: self.at,
            problem,
        })
    }

    fn peek(&mut self) -> Option<char> {
        let rest = &self.text[self.at..];
        let trimmed = rest.trim_start();
        self.at += rest.len() - trimmed.len();
        trimmed.chars().next()
    }

    fn unexpected<T>(&mut self) -> Result<T, ExpressionError> {
        let found = self.peek();
        self.fail(ExpressionProblem::Unexpected(found))
    }

    /// The run of characters at the cursor that satisfy `keep`.
    fn run(&mut self, keep: impl Fn(char) -> bool) -> &'a str {
        let text: &'a str = self.text;
        let rest = &text[self.at..];
        let length = rest.find(|c| !keep(c)).unwrap_or(rest.len());
        self.at += length;
        &rest[..length]
    }

    /// `[+|-] term ((+|-) term)*`
    fn sum(&mut self) -> Result<P<N, F>, ExpressionError> {
        let mut total = P::zero();
        let mut negative = match self.peek() {
            Some('-') => {
                self.at += 1;
                true
            }
            Some('+') => {
                self.at += 1;
                false
            }
            _ => false,
        };
        loop {
            let term = self.product()?;
            total = if negative { total - term } else { total + term };
            negative = match self.peek() {
                Some('+') => false,
                Some('-') => true,
                _ => return Ok(total),
            };
            self.at += 1;
        }
    }

    /// `factor (* factor)*`
    fn product(&mut self) -> Result<P<N, F>, ExpressionError> {
        let mut product = self.factor()?;
        while self.peek() == Some('*') {
            self.at += 1;
            product = &product * &self.factor()?;
        }
        Ok(product)
    }

    /// `atom [^ integer]`
    fn factor(&mut self) -> Result<P<N, F>, ExpressionError> {
        let base = self.atom()?;
        if self.peek() != Some('^') {
            return Ok(base);
        }
        self.at += 1;
        self.peek();
        let start = self.at;
        let exponent = self.run(|c| c.is_ascii_digit()).parse::<u32>();
        match exponent {
            Ok(exponent) => Ok(power(&base, exponent)),
            Err(_) => {
                self.at = start;
                self.fail(ExpressionProblem::Exponent)
            }
        }
    }

    /// An integer, a variable, the generator, or a sum in parentheses.
    fn atom(&mut self) -> Result<P<N, F>, ExpressionError> {
        match self.peek() {
            Some('(') => {
                self.at += 1;
                let inner = self.sum()?;
                if self.peek() != Some(')') {
                    return self.unexpected();
                }
                self.at += 1;
                Ok(inner)
            }
            Some(c) if c.is_ascii_digit() => {
                // The integer's image, by Horner's rule: any number of digits.
                let ten = F::new(10);
                let value = self
                    .run(|c| c.is_ascii_digit())
                    .bytes()
                    .fold(F::ZERO, |value, digit| {
                        value * ten + F::new(u64::from(digit - b'0'))
                    });
                Ok(constant(value))
            }
            Some(c) if c.is_ascii_alphabetic() => {
                let start = self.at;
                let name = self.run(|c| c.is_ascii_alphanumeric() || c == '_');
                if let Some(variable) = self.names.iter().position(|n| *n == name) {
                    let mut exponents = [0; N];
                    exponents[variable] = 1;
                    return Ok(P::new(&[(Monomial::new(&exponents), F::ONE)]));
                }
                match &self.generator {
                    Some((generator, element)) if *generator == name => Ok(constant(*element)),
                    _ => {
                        let name = name.to_string();
                        self.at = start;
                        self.fail(ExpressionProblem::UnknownName(name))
                    }
                }
            }
            _ => self.unexpected(),
        }
    }
}

/// The polynomial `text` writes in the variables `names`, with integer coefficients read as
/// integers and, over an extension, `generator` read as the field's generator.
///
/// The grammar is sums, differences and products of integers, names, powers by a non-negative
/// integer and sums in parentheses, with any spacing: `(a^2 + 2*a + 1)*x*y - a*x + 3` and
/// `(x + a)^2*(y - 1)` both read. Over a prime field `generator` names nothing.
///
/// # Errors
/// [`ExpressionError`], with the offset the reader stopped at.
pub fn parse_expression<const N: usize, F: ServedField>(
    text: &str,
    names: [&str; N],
    generator: &str,
) -> Result<MultivariatePolynomial<N, F>, ExpressionError> {
    let mut reader = Reader {
        text,
        at: 0,
        names,
        generator: F::generator().map(|element| (generator, element)),
    };
    let polynomial = reader.sum()?;
    match reader.peek() {
        None => Ok(polynomial),
        Some(_) => reader.unexpected(),
    }
}

/// An element of an extension, given as its words, as a polynomial in `generator` with the
/// highest power first and no spaces: `a^2+2*a+1`. Zero is `0`.
pub fn write_in_generator(text: &mut impl Write, words: &[u64], generator: &str) -> fmt::Result {
    let mut first = true;
    for (power, coefficient) in words.iter().enumerate().rev() {
        if *coefficient == 0 {
            continue;
        }
        if !first {
            text.write_char('+')?;
        }
        first = false;
        if power == 0 {
            write!(text, "{coefficient}")?;
            continue;
        }
        if *coefficient != 1 {
            write!(text, "{coefficient}*")?;
        }
        text.write_str(generator)?;
        if power > 1 {
            write!(text, "^{power}")?;
        }
    }
    if first {
        text.write_char('0')?;
    }
    Ok(())
}

/// Whether [`write_in_generator`] writes `words` as a sum of more than one term, which a
/// coefficient of a monomial then needs parentheses around.
pub fn is_a_sum(words: &[u64]) -> bool {
    words.iter().filter(|c| **c != 0).count() > 1
}
