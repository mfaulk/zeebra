//! Field elements, univariate polynomials and matrices over a prime field (#2361): one generic
//! function over the field, and the dispatch that picks the field from a modulus.
//!
//! Every value crosses as canonical decimal residues: an element is one string, a polynomial its
//! coefficients lowest degree first, a matrix its entries by rows. No field element outlives a
//! call, which is what lets one process serve one runtime prime after another.

use std::collections::HashSet;
use std::panic::{catch_unwind, AssertUnwindSafe};

use rand::{rngs::StdRng, SeedableRng};
use zeebra::fields::{
    all_nth_roots, discrete_log, is_primitive, legendre_symbol, multiplicative_order, nth_root,
    try_primitive_element_with_budget, Bls12_381Fr, Bn254Fr, DiscreteLog, DiscreteLogBudget,
    GeneratorSearchError, MultiplicativeOrderError, NthRootError, RuntimePrimeField,
    Zp18446744069414584321, BLS12_381_FR_MODULUS_DECIMAL, BN254_FR_MODULUS_DECIMAL,
    MAX_RUNTIME_MODULUS,
};
use zeebra::integers::big_uint::BigUInt;
use zeebra::linalg::{Error as MatrixError, LinearSolution, Matrix};
use zeebra::{
    cyclotomic_polynomial, discriminant, factorize, first_irreducible, gcd, inverse_mod,
    is_irreducible, is_squarefree, lagrange_interpolate, lcm, multipoint_evaluate,
    pow_mod_limbs_unstable, resultant, roots, xgcd, KnownOrder, Polynomial, PolynomialModularError,
    UnivariatePolynomial,
};

/// What an operation came to, in decimal residues.
pub enum Answer {
    Nothing,
    Flag(bool),
    /// An element, or an integer such as a rank or an order.
    Integer(String),
    /// Elements, or the coefficients of one polynomial.
    List(Vec<String>),
    /// Several polynomials.
    Lists(Vec<Vec<String>>),
    /// Monic irreducible factors and their multiplicities.
    Factors(Vec<(Vec<String>, usize)>),
    /// Rows, columns, and the entries by rows.
    Matrix(usize, usize, Vec<String>),
}

/// Why there is no answer, as the exception the Python half raises.
pub enum Failure {
    Input(String),
    Unsupported(String),
    /// Division by zero, or the inverse of something that has none.
    ZeroDivision(String),
    Budget(String),
    Internal(String),
}

impl From<MatrixError> for Failure {
    fn from(error: MatrixError) -> Self {
        match error {
            MatrixError::NotInvertible => Self::ZeroDivision("the matrix is singular".into()),
            other => Self::Input(other.to_string()),
        }
    }
}

impl From<MultiplicativeOrderError> for Failure {
    fn from(error: MultiplicativeOrderError) -> Self {
        match error {
            MultiplicativeOrderError::Zero => Self::Input(error.to_string()),
            _ => Self::Budget(error.to_string()),
        }
    }
}

impl From<NthRootError> for Failure {
    fn from(error: NthRootError) -> Self {
        match error {
            NthRootError::ZeroDegree => Self::Input(error.to_string()),
            _ => Self::Budget(error.to_string()),
        }
    }
}

fn bad(what: impl Into<String>) -> Failure {
    Failure::Input(what.into())
}

fn show<F: KnownOrder>(element: &F) -> String {
    element.to_string()
}

fn shown<F: KnownOrder>(elements: &[F]) -> Vec<String> {
    elements.iter().map(show).collect()
}

/// The coefficients of `polynomial`, lowest degree first; the Python half trims the zero.
fn coefficients<F: KnownOrder>(polynomial: &UnivariatePolynomial<F>) -> Vec<String> {
    shown(polynomial.coefficients())
}

fn matrix_answer<F: KnownOrder>(matrix: &Matrix<F>) -> Answer {
    Answer::Matrix(
        matrix.num_rows(),
        matrix.num_columns(),
        shown(matrix.elements()),
    )
}

/// The arguments of one call.
struct Arguments<'a> {
    operands: &'a [Vec<String>],
    integers: &'a [String],
}

impl Arguments<'_> {
    fn operand(&self, index: usize) -> Result<&[String], Failure> {
        self.operands
            .get(index)
            .map(Vec::as_slice)
            .ok_or_else(|| Failure::Internal(format!("operand {index} is missing")))
    }

    fn elements<F: KnownOrder>(&self, index: usize) -> Result<Vec<F>, Failure> {
        self.operand(index)?
            .iter()
            .map(|text| F::from_str(text).map_err(|_| bad(format!("{text} is not a residue"))))
            .collect()
    }

    /// Element `position` of operand 0.
    fn element<F: KnownOrder>(&self, position: usize) -> Result<F, Failure> {
        self.elements::<F>(0)?
            .get(position)
            .copied()
            .ok_or_else(|| Failure::Internal(format!("element {position} is missing")))
    }

    fn polynomial<F: KnownOrder>(&self, index: usize) -> Result<UnivariatePolynomial<F>, Failure> {
        let coefficients = self.elements::<F>(index)?;
        Ok(if coefficients.is_empty() {
            UnivariatePolynomial::zero()
        } else {
            UnivariatePolynomial::new(&coefficients)
        })
    }

    fn nonzero<F: KnownOrder>(&self, index: usize) -> Result<UnivariatePolynomial<F>, Failure> {
        let polynomial = self.polynomial::<F>(index)?;
        if polynomial.is_zero() {
            return Err(bad("the zero polynomial has no factors and every root"));
        }
        Ok(polynomial)
    }

    fn big(&self, index: usize) -> Result<BigUInt, Failure> {
        let text = self
            .integers
            .get(index)
            .ok_or_else(|| Failure::Internal(format!("integer {index} is missing")))?;
        BigUInt::from_dec_str(text).map_err(|_| bad(format!("{text} is not a natural number")))
    }

    fn integer<T: std::str::FromStr>(&self, index: usize) -> Result<T, Failure> {
        let text = self
            .integers
            .get(index)
            .ok_or_else(|| Failure::Internal(format!("integer {index} is missing")))?;
        text.parse()
            .map_err(|_| bad(format!("{text} is out of range")))
    }

    /// The matrix whose entries are operand `index` and whose shape is integers `2 * index` and
    /// `2 * index + 1`.
    fn matrix<F: KnownOrder>(&self, index: usize) -> Result<Matrix<F>, Failure> {
        let rows: usize = self.integer(2 * index)?;
        let columns: usize = self.integer(2 * index + 1)?;
        let entries = self.elements::<F>(index)?;
        if rows.checked_mul(columns) != Some(entries.len()) {
            return Err(bad(format!(
                "{} entries do not fill a {rows} x {columns} matrix",
                entries.len()
            )));
        }
        Ok(Matrix::new(rows, columns, &entries))
    }
}

fn same_shape<F: KnownOrder>(a: &Matrix<F>, b: &Matrix<F>) -> Result<(), Failure> {
    if a.shape() != b.shape() {
        return Err(MatrixError::IncompatibleShapes {
            left: a.shape(),
            right: b.shape(),
        }
        .into());
    }
    Ok(())
}

fn run<F: KnownOrder>(operation: &str, arguments: &Arguments) -> Result<Answer, Failure> {
    // The answers do not depend on the draws, only which of several roots comes first.
    let mut rng = StdRng::seed_from_u64(0);
    let budget = DiscreteLogBudget::default();
    let element = |position: usize| arguments.element::<F>(position);
    let polynomial = |index: usize| arguments.polynomial::<F>(index);
    let matrix = |index: usize| arguments.matrix::<F>(index);
    let one = |value: F| Answer::Integer(show(&value));
    let poly = |value: &UnivariatePolynomial<F>| Answer::List(coefficients(value));
    let divisor = |index: usize| {
        let divisor = polynomial(index)?;
        if divisor.is_zero() {
            return Err(Failure::ZeroDivision(
                "division by the zero polynomial".into(),
            ));
        }
        Ok(divisor)
    };

    Ok(match operation {
        // The dispatch has already checked the modulus.
        "check" => Answer::Nothing,

        "add" => one(element(0)? + element(1)?),
        "sub" => one(element(0)? - element(1)?),
        "mul" => one(element(0)? * element(1)?),
        "neg" => one(-element(0)?),
        "div" | "inv" => {
            let (numerator, denominator) = match operation {
                "div" => (element(0)?, element(1)?),
                _ => (F::one(), element(0)?),
            };
            let quotient = numerator.checked_div(&denominator).ok_or_else(|| {
                Failure::ZeroDivision("zero has no inverse in a field".to_string())
            })?;
            one(quotient)
        }
        "pow" => one(element(0)?.pow_limbs(arguments.big(0)?.as_le_words())),
        "sqrt" => match element(0)?.sqrt(&mut rng) {
            Some(root) => one(root),
            None => Answer::Nothing,
        },
        "is_square" => Answer::Flag(legendre_symbol(&element(0)?) >= 0),
        "multiplicative_order" => Answer::Integer(
            multiplicative_order(&element(0)?, &budget.factoring, &mut rng)?.to_dec_str(),
        ),
        "is_primitive" => Answer::Flag(is_primitive(&element(0)?, &budget.factoring, &mut rng)?),
        "primitive_element" => {
            match try_primitive_element_with_budget::<F, _>(&budget.factoring, &mut rng) {
                Ok(generator) => one(generator),
                Err(error @ GeneratorSearchError::IncompleteFactorization { .. }) => {
                    return Err(Failure::Budget(error.to_string()))
                }
                Err(error) => return Err(Failure::Internal(error.to_string())),
            }
        }
        // The target, then the base.
        "log" => match discrete_log(&element(1)?, &element(0)?, &budget, &mut rng) {
            DiscreteLog::Log(exponent) => Answer::Integer(exponent.to_dec_str()),
            DiscreteLog::NotInSubgroup => Answer::Nothing,
            DiscreteLog::BudgetExceeded {
                largest_factor_bits,
            } => {
                return Err(Failure::Budget(format!(
                    "the discrete logarithm needs a factor of {largest_factor_bits} bits of the \
                     order of the base, past the budget"
                )))
            }
        },
        "nth_root" => match nth_root(&element(0)?, arguments.integer(0)?, &budget, &mut rng)? {
            Some(root) => one(root),
            None => Answer::Nothing,
        },
        "nth_roots" => Answer::List(shown(&all_nth_roots(
            &element(0)?,
            arguments.integer(0)?,
            arguments.integer(1)?,
            &budget,
            &mut rng,
        )?)),

        "poly_add" => poly(&(&polynomial(0)? + &polynomial(1)?)),
        "poly_sub" => poly(&(&polynomial(0)? - &polynomial(1)?)),
        "poly_mul" => poly(&(&polynomial(0)? * &polynomial(1)?)),
        "poly_pow" => poly(&polynomial(0)?.pow(arguments.integer(0)?)),
        "poly_divmod" => {
            let (quotient, remainder) = polynomial(0)?.div_with_remainder(&divisor(1)?);
            Answer::Lists(vec![coefficients(&quotient), coefficients(&remainder)])
        }
        "poly_evaluate" => {
            let points = arguments.elements::<F>(1)?;
            Answer::List(if points.is_empty() {
                Vec::new()
            } else {
                shown(&multipoint_evaluate(&polynomial(0)?, &points))
            })
        }
        "poly_gcd" => poly(&gcd(&polynomial(0)?, &polynomial(1)?)),
        "poly_lcm" => poly(&lcm(&polynomial(0)?, &polynomial(1)?)),
        "poly_xgcd" => {
            let (g, u, v) = xgcd(&polynomial(0)?, &polynomial(1)?);
            Answer::Lists(vec![coefficients(&g), coefficients(&u), coefficients(&v)])
        }
        "poly_factor" => Answer::Factors(
            factorize(&arguments.nonzero::<F>(0)?, &mut rng)
                .iter()
                .map(|(factor, multiplicity)| (coefficients(factor), *multiplicity))
                .collect(),
        ),
        "poly_roots" => Answer::List(shown(&roots(&arguments.nonzero::<F>(0)?, &mut rng))),
        "poly_interpolate" => {
            let abscissae = arguments.elements::<F>(0)?;
            let ordinates = arguments.elements::<F>(1)?;
            if abscissae.len() != ordinates.len() {
                return Err(bad("as many values as points are needed"));
            }
            let distinct: HashSet<&String> = arguments.operand(0)?.iter().collect();
            if distinct.len() != abscissae.len() {
                return Err(bad("two points share an abscissa"));
            }
            if abscissae.is_empty() {
                return Ok(Answer::List(Vec::new()));
            }
            let points = abscissae.into_iter().zip(ordinates).collect();
            poly(&lagrange_interpolate(points))
        }
        "poly_is_irreducible" => {
            let f = polynomial(0)?;
            Answer::Flag(!f.is_zero() && is_irreducible(&f))
        }
        "poly_is_squarefree" => Answer::Flag(is_squarefree(&polynomial(0)?)),
        "poly_resultant" => one(resultant(&polynomial(0)?, &polynomial(1)?)),
        "poly_discriminant" => one(discriminant(&polynomial(0)?)),
        "poly_inverse_mod" => match inverse_mod(&polynomial(0)?, &polynomial(1)?) {
            Ok(inverse) => poly(&inverse),
            Err(error @ PolynomialModularError::NotInvertible) => {
                return Err(Failure::ZeroDivision(error.to_string()))
            }
            Err(error) => return Err(bad(error.to_string())),
        },
        // The limb form, because the exponent of a Frobenius over a wide field passes 128 bits.
        "poly_pow_mod" => poly(&pow_mod_limbs_unstable(
            &polynomial(0)?,
            arguments.big(0)?.as_le_words(),
            &divisor(1)?,
        )),
        "poly_irreducible" => {
            poly(&first_irreducible::<F>(arguments.integer(0)?).map_err(|e| bad(e.to_string()))?)
        }
        "poly_cyclotomic" => poly(
            &cyclotomic_polynomial::<F>(arguments.integer(0)?).map_err(|e| bad(e.to_string()))?,
        ),

        "matrix_add" | "matrix_sub" => {
            let (a, b) = (matrix(0)?, matrix(1)?);
            same_shape(&a, &b)?;
            let b = match operation {
                "matrix_sub" => &b * (-F::one()),
                _ => b,
            };
            matrix_answer(&(&a + &b))
        }
        "matrix_mul" => {
            let (a, b) = (matrix(0)?, matrix(1)?);
            if a.num_columns() != b.num_rows() {
                return Err(MatrixError::IncompatibleShapes {
                    left: a.shape(),
                    right: b.shape(),
                }
                .into());
            }
            matrix_answer(&(&a * &b))
        }
        "matrix_scale" => {
            let scalar = arguments.elements::<F>(1)?;
            let scalar = scalar
                .first()
                .ok_or_else(|| Failure::Internal("the scalar is missing".into()))?;
            matrix_answer(&(&matrix(0)? * scalar))
        }
        "matrix_pow" => matrix_answer(&matrix(0)?.pow(arguments.integer(2)?)?),
        "matrix_rank" => Answer::Integer(matrix(0)?.rank().to_string()),
        "matrix_det" => one(matrix(0)?.determinant()?),
        "matrix_inverse" => matrix_answer(&matrix(0)?.inverse()?),
        "matrix_kernel" => matrix_answer(&matrix(0)?.right_kernel()),
        "matrix_left_kernel" => matrix_answer(&matrix(0)?.left_kernel()),
        "matrix_row_space" => matrix_answer(&matrix(0)?.row_space()),
        "matrix_column_space" => matrix_answer(&matrix(0)?.column_space()),
        "matrix_solve" => match matrix(0)?.solve(&matrix(1)?)? {
            LinearSolution::Unique(solution)
            | LinearSolution::Affine {
                particular: solution,
                ..
            } => matrix_answer(&solution),
            LinearSolution::Inconsistent => Answer::Nothing,
        },
        "matrix_charpoly" => poly(&matrix(0)?.characteristic_polynomial()?),
        "matrix_minpoly" => poly(&matrix(0)?.minimal_polynomial()?),
        "matrix_eigenvalues" => Answer::List(shown(&matrix(0)?.eigenvalues(&mut rng)?)),

        other => return Err(Failure::Internal(format!("unknown operation {other:?}"))),
    })
}

/// [`run`], with a panic of the engine as a failure and not as an abort of the caller's session.
fn guarded<F: KnownOrder>(operation: &str, arguments: &Arguments) -> Result<Answer, Failure> {
    catch_unwind(AssertUnwindSafe(|| run::<F>(operation, arguments))).unwrap_or_else(|panic| {
        let message = panic
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| panic.downcast_ref::<&str>().copied())
            .unwrap_or("the engine panicked");
        Err(Failure::Internal(message.to_string()))
    })
}

/// Run `operation` over `GF(modulus)`, the modulus in canonical decimal: a prime up to
/// [`MAX_RUNTIME_MODULUS`], or one of the named wide fields.
pub fn dispatch(
    modulus: &str,
    operation: &str,
    operands: &[Vec<String>],
    integers: &[String],
) -> Result<Answer, Failure> {
    let arguments = Arguments { operands, integers };
    let goldilocks = crate::wide::FIELDS[0].1;
    if modulus == goldilocks {
        guarded::<Zp18446744069414584321>(operation, &arguments)
    } else if modulus == BN254_FR_MODULUS_DECIMAL {
        guarded::<Bn254Fr>(operation, &arguments)
    } else if modulus == BLS12_381_FR_MODULUS_DECIMAL {
        guarded::<Bls12_381Fr>(operation, &arguments)
    } else {
        let p = modulus
            .parse::<u64>()
            .ok()
            .filter(|p| *p <= u64::from(MAX_RUNTIME_MODULUS))
            .ok_or_else(|| {
                Failure::Unsupported(format!(
                    "GF({modulus}) is not served: the field is a prime up to \
                     {MAX_RUNTIME_MODULUS} or a named field; see docs/guide/python.md"
                ))
            })?;
        crate::with_modulus(p, || guarded::<RuntimePrimeField>(operation, &arguments))
            .map_err(|error| Failure::Input(error.to_string()))?
    }
}
