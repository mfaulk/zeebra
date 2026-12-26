//! The algebra of one element of a finite field: its Frobenius conjugates, absolute trace and
//! norm, minimal polynomial over the prime subfield, the subfields it lies in, and its
//! multiplicative order (#2348).
//!
//! Everything here is a free function generic over [`KnownOrder`], so it serves every field in the
//! crate and adds nothing to the field traits. The generic route to the Frobenius map is
//! exponentiation by the characteristic; a type with a cheaper one (the binomial extensions keep a
//! table) has it as an inherent method.
//!
//! Write `q = p^n` for the field's order. The cost of the Galois-theoretic functions is at most
//! `n` exponentiations by `p`, which is fixed by the field's type and not by the element, so they
//! take no budget. The multiplicative order is different: it needs the prime factorization of
//! `q - 1`, whose cost depends on that integer's largest prime factors, so
//! [`multiplicative_order`] and [`is_primitive`] take the [`EcmBudget`] the generator search takes
//! and report a budget that did not finish as a typed error.

use rand::{CryptoRng, RngCore};
use std::fmt::{Display, Formatter};

use crate::{
    integers::{big_uint::BigUInt, factor_with_budget, EcmBudget, PartialFactorization},
    FiniteField, KnownOrder, Polynomial, UnivariatePolynomial,
};

/// The degree `n` of the field over its prime subfield: the order is `p^n` for characteristic `p`.
pub fn extension_degree<F: KnownOrder>() -> u32 {
    if is_prime_field::<F>() {
        return 1;
    }
    let order = BigUInt::new(F::order_limbs());
    let characteristic = BigUInt::new(F::characteristic_limbs());
    let mut power = characteristic.clone();
    let mut degree = 1;
    while power < order {
        power = &power * &characteristic;
        degree += 1;
    }
    degree
}

/// Whether `F`'s order is its characteristic.
fn is_prime_field<F: KnownOrder>() -> bool {
    F::order_limbs() == F::characteristic_limbs()
}

/// The Frobenius map `a -> a^p`, with `p` the characteristic.
///
/// The generator of the field's automorphism group over its prime subfield: it is additive and
/// multiplicative, fixes exactly the prime subfield, and has order [`extension_degree`]. Over a
/// prime field it is the identity and costs nothing; otherwise it is one exponentiation by `p`.
pub fn frobenius<F: KnownOrder>(a: &F) -> F {
    if is_prime_field::<F>() {
        *a
    } else {
        a.pow_limbs(F::characteristic_limbs())
    }
}

/// The distinct conjugates of `a` over the prime subfield: `a, a^p, a^(p^2), ...`, in that order.
///
/// These are the roots of [`minimal_polynomial`], so there are [`degree_over_prime_field`] of
/// them, which divides [`extension_degree`] and is less than it when `a` lies in a proper
/// subfield. The list is never empty: its first entry is `a`.
pub fn conjugates<F: KnownOrder>(a: &F) -> Vec<F> {
    let mut orbit = vec![*a];
    let mut image = frobenius(a);
    while image != *a {
        orbit.push(image);
        image = frobenius(&image);
    }
    orbit
}

/// The degree of `a` over the prime subfield: the degree of its minimal polynomial, and the degree
/// of the smallest subfield that contains it.
pub fn degree_over_prime_field<F: KnownOrder>(a: &F) -> u32 {
    let mut degree = 1;
    let mut image = frobenius(a);
    while image != *a {
        degree += 1;
        image = frobenius(&image);
    }
    degree
}

/// The absolute trace of `a`: `a + a^p + ... + a^(p^(n-1))` with `n` = [`extension_degree`].
///
/// It lies in the prime subfield and is returned as an element of `F`;
/// [`prime_subfield_element`] carries it into a prime field type. The trace is additive, and
/// linear over the prime subfield.
pub fn absolute_trace<F: KnownOrder>(a: &F) -> F {
    // The n-term sum runs n/d times round the orbit of d conjugates.
    let orbit = conjugates(a);
    let laps = extension_degree::<F>() / orbit.len() as u32;
    let sum = orbit.into_iter().fold(F::zero(), |sum, c| sum + c);
    sum * <F as FiniteField>::new(u64::from(laps))
}

/// The absolute norm of `a`: `a * a^p * ... * a^(p^(n-1))` with `n` = [`extension_degree`].
///
/// It lies in the prime subfield and is returned as an element of `F`;
/// [`prime_subfield_element`] carries it into a prime field type. The norm is multiplicative, and
/// zero only at zero.
pub fn absolute_norm<F: KnownOrder>(a: &F) -> F {
    let orbit = conjugates(a);
    let laps = extension_degree::<F>() / orbit.len() as u32;
    let product = orbit.into_iter().fold(F::one(), |product, c| product * c);
    product.pow(u128::from(laps))
}

/// Whether `a` lies in the subfield of degree `k` over the prime subfield, `GF(p^k)`.
///
/// That subfield exists exactly when `k` divides [`extension_degree`]; for any other `k`,
/// including zero, the answer is `false`. `k = 1` asks about the prime subfield and
/// `k = extension_degree` is true of every element.
pub fn in_subfield<F: KnownOrder>(a: &F, k: u32) -> bool {
    k != 0
        && extension_degree::<F>().is_multiple_of(k)
        && k.is_multiple_of(degree_over_prime_field(a))
}

/// The minimal polynomial of `a` over the prime subfield, with its coefficients left in `F`.
///
/// Monic, irreducible over the prime subfield, with exactly [`conjugates`] as its roots. Every
/// coefficient lies in the prime subfield. This form needs no second field type and cannot fail;
/// [`minimal_polynomial`] returns the same polynomial over a prime field.
pub fn minimal_polynomial_in<F: KnownOrder>(a: &F) -> UnivariatePolynomial<F> {
    // The product of (x - c) over the conjugates, constant term first.
    let mut coefficients = vec![F::one()];
    for c in conjugates(a) {
        coefficients.push(F::zero());
        for i in (0..coefficients.len()).rev() {
            let shifted = if i == 0 {
                F::zero()
            } else {
                coefficients[i - 1]
            };
            coefficients[i] = shifted - c * coefficients[i];
        }
    }
    UnivariatePolynomial::new(&coefficients)
}

/// Why an element of `F` could not be carried into the prime field `P`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PrimeSubfieldError {
    /// `P` is an extension field, so it is not a prime field at all.
    NotAPrimeField,
    /// `P` is a prime field of another characteristic than `F`'s.
    CharacteristicMismatch,
    /// The element is not fixed by the Frobenius map, so it is outside the prime subfield.
    NotInPrimeSubfield,
}

impl Display for PrimeSubfieldError {
    fn fmt(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotAPrimeField => {
                write!(formatter, "the target field is not a prime field")
            }
            Self::CharacteristicMismatch => write!(
                formatter,
                "the target prime field has a different characteristic"
            ),
            Self::NotInPrimeSubfield => {
                write!(formatter, "the element is not in the prime subfield")
            }
        }
    }
}

impl std::error::Error for PrimeSubfieldError {}

/// The image of a nonnegative integer, given as little-endian 64-bit limbs, under the ring
/// homomorphism from the integers into `F`: the integer copies of one.
///
/// [`FiniteField::new`](crate::FiniteField::new) for an integer wider than a word. Each limb
/// goes through `new`, and the limbs are combined by Horner's rule at `2^64`.
pub fn integer_image<F: FiniteField>(limbs: &[u64]) -> F {
    // 2^64 as the square of 2^32, since `new` takes one word.
    let radix = F::new(1 << 32).square();
    limbs
        .iter()
        .rev()
        .fold(F::ZERO, |image, limb| image * radix + F::new(*limb))
}

/// The element `c` of `F`'s prime subfield, as an element of the prime field `P`.
///
/// `F` does not name its prime field as a type, so the caller does: `P` must be a prime field of
/// `F`'s characteristic, for instance `BabyBear` for `BabyBear4` or `Zp2` for a binary field.
///
/// The integer is [`KnownOrder::prime_subfield_residue`], the coordinate each field reads from
/// its own stored form, and `P` receives it through [`integer_image`]. No text is read.
///
/// # Errors
/// [`PrimeSubfieldError`]: `P` is not a prime field of `F`'s characteristic, or `c` is outside the
/// prime subfield.
pub fn prime_subfield_element<F: KnownOrder, P: KnownOrder>(
    c: &F,
) -> Result<P, PrimeSubfieldError> {
    check_prime_field_of::<F, P>()?;
    let residue = c
        .prime_subfield_residue()
        .ok_or(PrimeSubfieldError::NotInPrimeSubfield)?;
    Ok(integer_image(&residue))
}

/// `P` is a prime field, of `F`'s characteristic.
fn check_prime_field_of<F: KnownOrder, P: KnownOrder>() -> Result<(), PrimeSubfieldError> {
    if !is_prime_field::<P>() {
        Err(PrimeSubfieldError::NotAPrimeField)
    } else if P::characteristic_limbs() != F::characteristic_limbs() {
        Err(PrimeSubfieldError::CharacteristicMismatch)
    } else {
        Ok(())
    }
}

/// The minimal polynomial of `a` over the prime subfield, as a polynomial over the prime field `P`.
///
/// `P` is the caller's name for `F`'s prime subfield: a prime field of the same characteristic.
/// The polynomial is monic and irreducible, `a` is a root of it, and its degree is
/// [`degree_over_prime_field`], which divides [`extension_degree`]. Its coefficient of
/// `x^(d-1)` is minus the trace of `a` over its own field `GF(p^d)`, and its constant term is
/// `(-1)^d` times the norm there.
///
/// # Errors
/// [`PrimeSubfieldError::NotAPrimeField`] or [`PrimeSubfieldError::CharacteristicMismatch`] if `P`
/// is not `F`'s prime field.
pub fn minimal_polynomial<F: KnownOrder, P: KnownOrder>(
    a: &F,
) -> Result<UnivariatePolynomial<P>, PrimeSubfieldError> {
    check_prime_field_of::<F, P>()?;
    let coefficients = minimal_polynomial_in(a)
        .coefficients()
        .iter()
        .map(prime_subfield_element::<F, P>)
        .collect::<Result<Vec<P>, _>>()?;
    Ok(UnivariatePolynomial::new(&coefficients))
}

/// Why the multiplicative order of an element was not determined.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MultiplicativeOrderError {
    /// Zero is not in the multiplicative group, so it has no order.
    Zero,
    /// The budget ran out before `q - 1` was fully factored, and the element's order involves the
    /// part that was not: these are the composite cofactors a larger budget would have to split.
    IncompleteFactorization {
        /// The unsplit cofactors of `q - 1` that the answer depends on, in increasing order.
        unfactored: Vec<BigUInt>,
    },
}

impl Display for MultiplicativeOrderError {
    fn fmt(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Zero => write!(formatter, "zero has no multiplicative order"),
            Self::IncompleteFactorization { unfactored } => {
                let cofactors: Vec<String> = unfactored.iter().map(BigUInt::to_dec_str).collect();
                write!(
                    formatter,
                    "the effort budget did not finish factoring q - 1; the order depends on the \
                     unsplit cofactors: {}",
                    cofactors.join(", ")
                )
            }
        }
    }
}

impl std::error::Error for MultiplicativeOrderError {}

/// The multiplicative order of `a`: the least `e >= 1` with `a^e = 1`.
///
/// `q - 1` is factored with [`factor_with_budget`], and the order is read off the factorization:
/// for each prime power `r^m` dividing `q - 1`, the order's power of `r` is found by raising
/// `a^((q-1)/r^m)` to the `r`-th power until it reaches one. That is about one exponentiation per
/// distinct prime divisor.
///
/// A factorization the budget left incomplete is not always a failure. If `a` raised to
/// `(q - 1) / c` is one for an unsplit cofactor `c`, the order has no prime factor in `c` and
/// `c` does not need splitting. So an element of smooth order, a root of unity of two-power order
/// say, gets its exact order over a field whose `q - 1` this crate cannot factor. Only when
/// the order really involves an unsplit cofactor is the result an error.
///
/// # Errors
/// [`MultiplicativeOrderError::Zero`] for zero, and
/// [`MultiplicativeOrderError::IncompleteFactorization`] when the order depends on a cofactor of
/// `q - 1` that `budget` could not split.
pub fn multiplicative_order<F: KnownOrder, R: RngCore + CryptoRng>(
    a: &F,
    budget: &EcmBudget,
    rng: &mut R,
) -> Result<BigUInt, MultiplicativeOrderError> {
    if a.is_zero() {
        return Err(MultiplicativeOrderError::Zero);
    }
    let group_order = group_order::<F>();
    let factorization = factor_with_budget(&group_order, budget, rng);
    order_from_factorization(a, &group_order, &factorization)
}

/// The order of the nonzero `a`, from a factorization of `group_order = q - 1`.
pub(crate) fn order_from_factorization<F: KnownOrder>(
    a: &F,
    group_order: &BigUInt,
    factorization: &PartialFactorization,
) -> Result<BigUInt, MultiplicativeOrderError> {
    // `order` stays a multiple of the true order throughout.
    let mut order = group_order.clone();
    let mut needed = Vec::new();
    for (cofactor, power) in &factorization.unfactored {
        let part = prime_power(cofactor, *power);
        if is_one_at(a, &(group_order / &part)) {
            order = &order / &part;
        } else {
            needed.push(cofactor.clone());
        }
    }
    if !needed.is_empty() {
        return Err(MultiplicativeOrderError::IncompleteFactorization { unfactored: needed });
    }

    for (prime, power) in factorization.primes.iter().zip(&factorization.powers) {
        // `a^(order / r^m)` has order `r^j` for the `j <= m` that is the order's power of `r`.
        let part = prime_power(prime, *power);
        order = &order / &part;
        let mut image = a.pow_limbs(order.as_le_words());
        while !image.is_one() {
            image = image.pow_limbs(prime.as_le_words());
            order = &order * prime;
        }
    }
    Ok(order)
}

/// `q - 1`, the order of `F`'s multiplicative group.
fn group_order<F: KnownOrder>() -> BigUInt {
    &BigUInt::new(F::order_limbs()) - &BigUInt::one()
}

/// `base^power`.
fn prime_power(base: &BigUInt, power: u128) -> BigUInt {
    base.pow(&BigUInt::new_from_u128(power))
}

/// Whether `a^exponent` is one.
fn is_one_at<F: KnownOrder>(a: &F, exponent: &BigUInt) -> bool {
    a.pow_limbs(exponent.as_le_words()).is_one()
}

/// The unsplit cofactors of a partial factorization, without their multiplicities.
fn unsplit_cofactors(factorization: &PartialFactorization) -> Vec<BigUInt> {
    factorization
        .unfactored
        .iter()
        .map(|(cofactor, _power)| cofactor.clone())
        .collect()
}

/// Whether `a` is primitive: a generator of the multiplicative group, of order `q - 1`.
///
/// The special case of [`multiplicative_order`] that needs one exponentiation per distinct prime
/// divisor of `q - 1` and no more. Zero is not primitive. Unlike
/// [`KnownOrder::try_is_generator`] it has no limit on the width of the order, and its factoring
/// is bounded by `budget`.
///
/// An incomplete factorization can still refute: an element whose order divides `(q - 1) / r` for
/// a known prime `r`, or `(q - 1) / c` for an unsplit cofactor `c`, is not primitive whatever
/// `c` factors into. It can never confirm.
///
/// # Errors
/// [`MultiplicativeOrderError::IncompleteFactorization`] when `budget` did not finish factoring
/// `q - 1` and `a` passed every test the partial factorization allows.
pub fn is_primitive<F: KnownOrder, R: RngCore + CryptoRng>(
    a: &F,
    budget: &EcmBudget,
    rng: &mut R,
) -> Result<bool, MultiplicativeOrderError> {
    if a.is_zero() {
        return Ok(false);
    }
    let group_order = group_order::<F>();
    let factorization = factor_with_budget(&group_order, budget, rng);
    primitivity_from_factorization(a, &group_order, &factorization)
}

/// Whether the nonzero `a` is primitive, from a factorization of `group_order = q - 1`.
fn primitivity_from_factorization<F: KnownOrder>(
    a: &F,
    group_order: &BigUInt,
    factorization: &PartialFactorization,
) -> Result<bool, MultiplicativeOrderError> {
    let unsplit = unsplit_cofactors(factorization);

    // A non-generator's order divides `(q - 1) / r` for a prime `r`, and then also
    // `(q - 1) / c` for any divisor `c` of `q - 1` that `r` divides.
    let refuted = factorization
        .primes
        .iter()
        .chain(&unsplit)
        .any(|divisor| is_one_at(a, &(group_order / divisor)));
    if refuted {
        Ok(false)
    } else if unsplit.is_empty() {
        Ok(true)
    } else {
        Err(MultiplicativeOrderError::IncompleteFactorization {
            unfactored: unsplit,
        })
    }
}

#[cfg(test)]
mod tests {
    use rand::{prelude::StdRng, SeedableRng};

    use super::*;
    use crate::{
        fields::{
            irreducible_polynomials::Modulus5Pow3, BabyBear, BabyBear4, BinaryTower16,
            BinaryTower32, BinaryTower8, Bls12_381Fq, Bn254Fr, ExtensionFieldElement, Gf13Pow4,
            Gf256, Goldilocks2, Mersenne31, Mersenne31Complex3, Zp13, Zp18446744069414584321, Zp2,
        },
        is_irreducible, FiniteField, One, Polynomial, Zero,
    };

    type Gf5Pow3 = ExtensionFieldElement<5, 3, Modulus5Pow3>;
    type Zp5 = crate::fields::PrimeFieldElement64<5>;
    type Goldilocks = Zp18446744069414584321;

    /// Sage's answers, generated by `tools/reference/2348-element-algebra.py`.
    const REFERENCE: &str = include_str!("../../tests/fixtures/fields/2348-element-algebra.txt");

    /// One reference record: an element and what Sage computed for it.
    struct Case<'a> {
        element: &'a str,
        order: Option<BigUInt>,
        trace: &'a str,
        norm: &'a str,
        degree: u32,
        minimal_polynomial: Vec<&'a str>,
    }

    /// The records of one `field` section of the reference file.
    fn reference_cases(field: &str) -> Vec<Case<'static>> {
        let header = format!("field {field}");
        REFERENCE
            .lines()
            .skip_while(|line| *line != header)
            .skip(1)
            .take_while(|line| !line.starts_with("field "))
            .map(|line| {
                let parts: Vec<&str> = line.split(" | ").collect();
                assert_eq!(parts.len(), 6, "malformed reference record: {line}");
                Case {
                    element: parts[0],
                    order: (parts[1] != "-").then(|| BigUInt::from_dec_str(parts[1]).unwrap()),
                    trace: parts[2],
                    norm: parts[3],
                    degree: parts[4].parse().unwrap(),
                    minimal_polynomial: parts[5].split(',').collect(),
                }
            })
            .collect()
    }

    /// Every operation agrees with Sage on every record of `field`, over `F` with prime field `P`.
    fn assert_agrees_with_sage<F: KnownOrder, P: KnownOrder>(
        field: &str,
        budget: &EcmBudget,
        expected_cases: usize,
    ) {
        let mut rng = StdRng::seed_from_u64(2348);
        let group_order = group_order::<F>();
        // One factorization serves every record; the public entry points factor per call.
        let factorization = factor_with_budget(&group_order, budget, &mut rng);
        let cases = reference_cases(field);
        assert_eq!(cases.len(), expected_cases, "{field}: record count");

        for case in &cases {
            let a = F::from_str(case.element).unwrap();
            let context = format!("{field} element {}", case.element);

            match &case.order {
                Some(order) => {
                    assert_eq!(
                        order_from_factorization(&a, &group_order, &factorization).as_ref(),
                        Ok(order),
                        "{context}: order"
                    );
                    assert_eq!(
                        primitivity_from_factorization(&a, &group_order, &factorization),
                        Ok(*order == group_order),
                        "{context}: primitivity"
                    );
                }
                None => {
                    assert_eq!(
                        multiplicative_order(&a, budget, &mut rng),
                        Err(MultiplicativeOrderError::Zero),
                        "{context}: order"
                    );
                    assert_eq!(is_primitive(&a, budget, &mut rng), Ok(false), "{context}");
                }
            }

            assert_eq!(
                prime_subfield_element::<F, P>(&absolute_trace(&a)),
                Ok(P::from_str(case.trace).unwrap()),
                "{context}: trace"
            );
            assert_eq!(
                prime_subfield_element::<F, P>(&absolute_norm(&a)),
                Ok(P::from_str(case.norm).unwrap()),
                "{context}: norm"
            );
            assert_eq!(
                degree_over_prime_field(&a),
                case.degree,
                "{context}: degree"
            );
            assert_eq!(conjugates(&a).len(), case.degree as usize, "{context}");

            let coefficients: Vec<P> = case
                .minimal_polynomial
                .iter()
                .map(|c| P::from_str(c).unwrap())
                .collect();
            assert_eq!(
                minimal_polynomial::<F, P>(&a),
                Ok(UnivariatePolynomial::new(&coefficients)),
                "{context}: minimal polynomial"
            );
        }
    }

    #[test]
    fn test_gf2_agrees_with_sage() {
        assert_agrees_with_sage::<Zp2, Zp2>("zp2", &EcmBudget::for_digits(10), 2);
    }

    #[test]
    fn test_a_small_prime_field_agrees_with_sage() {
        assert_agrees_with_sage::<Zp13, Zp13>("zp13", &EcmBudget::for_digits(10), 13);
    }

    #[test]
    fn test_a_64_bit_prime_field_agrees_with_sage() {
        assert_agrees_with_sage::<Goldilocks, Goldilocks>(
            "goldilocks",
            &EcmBudget::for_digits(10),
            32,
        );
    }

    /// The recorded BN254 elements have orders coprime to the four prime factors of `r - 1` that
    /// trial division does not reach, so a budget of no curves at all determines them exactly.
    #[test]
    fn test_a_four_limb_prime_field_agrees_with_sage_without_factoring_its_order() {
        let trial_division_only = EcmBudget {
            b1: 100,
            b2: 0,
            curves: 0,
        };
        assert_agrees_with_sage::<Bn254Fr, Bn254Fr>("bn254fr", &trial_division_only, 19);
    }

    #[test]
    fn test_gf_5_cubed_agrees_with_sage() {
        assert_agrees_with_sage::<Gf5Pow3, Zp5>("gf5pow3", &EcmBudget::for_digits(10), 125);
    }

    #[test]
    fn test_gf_13_to_the_fourth_agrees_with_sage() {
        assert_agrees_with_sage::<Gf13Pow4, Zp13>("gf13pow4", &EcmBudget::for_digits(10), 120);
    }

    #[test]
    fn test_gf_256_agrees_with_sage() {
        assert_agrees_with_sage::<Gf256, Zp2>("gf256", &EcmBudget::for_digits(10), 256);
    }

    #[test]
    fn test_the_binary_towers_agree_with_sage() {
        let budget = EcmBudget::for_digits(10);
        assert_agrees_with_sage::<BinaryTower8, Zp2>("binarytower8", &budget, 256);
        assert_agrees_with_sage::<BinaryTower16, Zp2>("binarytower16", &budget, 120);
        assert_agrees_with_sage::<BinaryTower32, Zp2>("binarytower32", &budget, 46);
    }

    /// `p^4 - 1 = 2^29 * 3 * 5 * 31 * 97 * 12241 * 32472031 * 1706804017873` for BabyBear.
    #[test]
    fn test_the_babybear_quartic_extension_agrees_with_sage() {
        assert_agrees_with_sage::<BabyBear4, BabyBear>("babybear4", &EcmBudget::for_digits(15), 42);
    }

    /// The public entry points, which factor `q - 1` themselves, on Sage's first records.
    #[test]
    fn test_the_budgeted_entry_points_agree_with_sage() {
        fn check<F: KnownOrder>(field: &str, budget: &EcmBudget, records: usize) {
            let mut rng = StdRng::seed_from_u64(2349);
            let group_order = group_order::<F>();
            for case in reference_cases(field).iter().take(records) {
                let a = F::from_str(case.element).unwrap();
                let Some(order) = &case.order else { continue };
                assert_eq!(
                    multiplicative_order(&a, budget, &mut rng).as_ref(),
                    Ok(order),
                    "{field} element {}",
                    case.element
                );
                assert_eq!(
                    is_primitive(&a, budget, &mut rng),
                    Ok(*order == group_order),
                    "{field} element {}",
                    case.element
                );
            }
        }
        check::<Zp13>("zp13", &EcmBudget::for_digits(10), 13);
        check::<Goldilocks>("goldilocks", &EcmBudget::for_digits(10), 32);
        check::<Gf5Pow3>("gf5pow3", &EcmBudget::for_digits(10), 125);
        check::<Gf13Pow4>("gf13pow4", &EcmBudget::for_digits(10), 40);
        check::<Gf256>("gf256", &EcmBudget::for_digits(10), 256);
        check::<BinaryTower16>("binarytower16", &EcmBudget::for_digits(10), 40);
        check::<BabyBear4>("babybear4", &EcmBudget::for_digits(15), 5);
    }

    /// Seeded random elements of `F`, with zero and one always among them.
    fn sample<F: KnownOrder>(count: usize, seed: u64) -> Vec<F> {
        let mut rng = StdRng::seed_from_u64(seed);
        let mut elements = vec![F::zero(), F::one()];
        elements.extend((0..count).map(|_| F::random(&mut rng)));
        elements
    }

    /// The identities that make the Frobenius map, the trace and the norm what they are.
    fn assert_galois_properties<F: KnownOrder>(seed: u64) {
        let n = extension_degree::<F>();
        let elements = sample::<F>(24, seed);
        for (a, b) in elements.iter().zip(elements.iter().rev()) {
            assert_eq!(frobenius(&(*a + b)), frobenius(a) + frobenius(b));
            assert_eq!(frobenius(&(*a * b)), frobenius(a) * frobenius(b));
            assert_eq!(
                absolute_trace(&(*a + b)),
                absolute_trace(a) + absolute_trace(b),
                "the trace is additive"
            );
            assert_eq!(
                absolute_norm(&(*a * b)),
                absolute_norm(a) * absolute_norm(b),
                "the norm is multiplicative"
            );

            let mut image = *a;
            for _ in 0..n {
                image = frobenius(&image);
            }
            assert_eq!(image, *a, "the Frobenius map has order n");

            for value in [absolute_trace(a), absolute_norm(a)] {
                assert!(in_subfield(&value, 1), "trace and norm are in GF(p)");
            }
            assert_eq!(absolute_norm(a).is_zero(), a.is_zero());
        }
    }

    #[test]
    fn test_trace_is_additive_and_norm_multiplicative() {
        assert_galois_properties::<Zp13>(1);
        assert_galois_properties::<Bn254Fr>(2);
        assert_galois_properties::<Gf5Pow3>(3);
        assert_galois_properties::<Gf13Pow4>(4);
        assert_galois_properties::<Gf256>(5);
        assert_galois_properties::<BinaryTower16>(6);
        assert_galois_properties::<BabyBear4>(7);
        assert_galois_properties::<Goldilocks2>(8);
        assert_galois_properties::<Mersenne31Complex3>(9);
    }

    /// The minimal polynomial is irreducible, has `a` as a root, and has degree dividing `n`.
    fn assert_minimal_polynomial_properties<F: KnownOrder, P: KnownOrder>(seed: u64) {
        let n = extension_degree::<F>();
        for a in sample::<F>(16, seed) {
            let over_prime_field = minimal_polynomial::<F, P>(&a).unwrap();
            assert!(is_irreducible(&over_prime_field), "{a}: irreducible");
            assert!(over_prime_field.coefficients().last().unwrap().is_one());
            assert_eq!(n % over_prime_field.degree(), 0, "{a}: degree divides n");
            assert_eq!(over_prime_field.degree(), degree_over_prime_field(&a));

            let in_field = minimal_polynomial_in(&a);
            assert!(in_field.eval(&a).is_zero(), "{a} is a root");
            let carried: Vec<P> = in_field
                .coefficients()
                .iter()
                .map(|c| prime_subfield_element::<F, P>(c).unwrap())
                .collect();
            assert_eq!(over_prime_field, UnivariatePolynomial::new(&carried));
        }
    }

    #[test]
    fn test_the_minimal_polynomial_is_irreducible_with_the_element_as_a_root() {
        assert_minimal_polynomial_properties::<Zp13, Zp13>(11);
        assert_minimal_polynomial_properties::<Bn254Fr, Bn254Fr>(12);
        assert_minimal_polynomial_properties::<Gf5Pow3, Zp5>(13);
        assert_minimal_polynomial_properties::<Gf13Pow4, Zp13>(14);
        assert_minimal_polynomial_properties::<Gf256, Zp2>(15);
        assert_minimal_polynomial_properties::<BinaryTower32, Zp2>(16);
        assert_minimal_polynomial_properties::<BabyBear4, BabyBear>(17);
        assert_minimal_polynomial_properties::<Mersenne31Complex3, Mersenne31>(18);
    }

    #[test]
    fn test_extension_degrees() {
        assert_eq!(extension_degree::<Zp2>(), 1);
        assert_eq!(extension_degree::<Bn254Fr>(), 1);
        assert_eq!(extension_degree::<Gf5Pow3>(), 3);
        assert_eq!(extension_degree::<Gf256>(), 8);
        assert_eq!(extension_degree::<BinaryTower32>(), 32);
        assert_eq!(extension_degree::<BabyBear4>(), 4);
        assert_eq!(extension_degree::<Mersenne31Complex3>(), 6);
    }

    /// The generic Frobenius map is the one the binomial extension reads off its table.
    #[test]
    fn test_the_generic_frobenius_agrees_with_the_binomial_table() {
        for a in sample::<BabyBear4>(8, 21) {
            assert_eq!(frobenius(&a), a.frobenius(1));
        }
    }

    #[test]
    fn test_subfield_membership_in_gf_13_to_the_fourth() {
        let mut rng = StdRng::seed_from_u64(31);
        // (13^4 - 1) / (13^2 - 1) = 170, so a 170th power lies in GF(13^2).
        let mut in_quadratic = Gf13Pow4::random(&mut rng).pow(170);
        while in_subfield(&in_quadratic, 1) {
            in_quadratic = Gf13Pow4::random(&mut rng).pow(170);
        }
        assert!(in_subfield(&in_quadratic, 2));
        assert!(in_subfield(&in_quadratic, 4));
        assert!(
            !in_subfield(&in_quadratic, 3),
            "GF(13^4) has no cubic subfield"
        );
        assert!(!in_subfield(&in_quadratic, 0));
        assert!(!in_subfield(&in_quadratic, 8));
        assert_eq!(degree_over_prime_field(&in_quadratic), 2);

        let embedded = <Gf13Pow4 as FiniteField>::new(7);
        assert!(in_subfield(&embedded, 1));
        assert!(in_subfield(&embedded, 2));
        assert_eq!(conjugates(&embedded), vec![embedded]);

        let generic = Gf13Pow4::new([0, 1, 0, 0]);
        assert!(!in_subfield(&generic, 2));
        assert!(in_subfield(&generic, 4));
        assert_eq!(conjugates(&generic).len(), 4);
    }

    /// A tower pattern below `2^k` is an element of the level of `k` bits.
    #[test]
    fn test_subfield_membership_in_a_binary_tower() {
        let a = BinaryTower16::new(0x00b7);
        assert!(in_subfield(&a, 8));
        assert!(in_subfield(&a, 16));
        assert!(!in_subfield(&a, 4));
        let b = BinaryTower16::new(0xb700);
        assert!(!in_subfield(&b, 8));
    }

    #[test]
    fn test_zero_has_no_order_and_one_has_order_one() {
        let mut rng = StdRng::seed_from_u64(41);
        let budget = EcmBudget::for_digits(10);
        assert_eq!(
            multiplicative_order(&Gf256::zero(), &budget, &mut rng),
            Err(MultiplicativeOrderError::Zero)
        );
        assert_eq!(
            multiplicative_order(&Gf256::one(), &budget, &mut rng),
            Ok(BigUInt::one())
        );
        assert_eq!(is_primitive(&Gf256::zero(), &budget, &mut rng), Ok(false));
    }

    /// `is_primitive` is the trait's generator test wherever that one is available.
    #[test]
    fn test_is_primitive_agrees_with_is_generator() {
        let mut rng = StdRng::seed_from_u64(43);
        let budget = EcmBudget::for_digits(10);
        let mut primitive = 0;
        for index in 0..256 {
            let a = Gf256::element_at(index).unwrap();
            let expected = a.is_generator(&mut rng);
            assert_eq!(is_primitive(&a, &budget, &mut rng), Ok(expected), "{a}");
            primitive += usize::from(expected);
        }
        // phi(255) = phi(3) phi(5) phi(17).
        assert_eq!(primitive, 2 * 4 * 16);
    }

    /// A generic BN254 element's order involves the 29-digit prime factor of `r - 1`, which no
    /// small budget splits off: the answer is the cofactor, not a guess and not a hang.
    #[test]
    fn test_an_exhausted_budget_is_a_typed_error() {
        let mut rng = StdRng::seed_from_u64(47);
        let trial_division_only = EcmBudget {
            b1: 100,
            b2: 0,
            curves: 0,
        };
        let a = Bn254Fr::new(5);
        // 237073 * 405928799 * 1670836401704629 * 13818364434197438864469338081: the part of
        // r - 1 above the trial-division table.
        let unsplit =
            BigUInt::from_dec_str("2221889875281936100788479530767019697611287210007140947323")
                .unwrap();
        let error = MultiplicativeOrderError::IncompleteFactorization {
            unfactored: vec![unsplit],
        };
        assert_eq!(
            multiplicative_order(&a, &trial_division_only, &mut rng),
            Err(error.clone())
        );
        assert_eq!(
            is_primitive(&a, &trial_division_only, &mut rng),
            Err(error.clone())
        );
        assert!(error.to_string().contains("2221889875281"));

        // The partial factorization still refutes: a square is never primitive.
        assert_eq!(
            is_primitive(&a.square(), &trial_division_only, &mut rng),
            Ok(false)
        );
    }

    #[test]
    fn test_carrying_into_a_prime_field_checks_the_field_and_the_element() {
        let seven = <Gf13Pow4 as FiniteField>::new(7);
        assert_eq!(prime_subfield_element::<_, Zp13>(&seven), Ok(Zp13::new(7)));
        assert_eq!(
            prime_subfield_element::<_, Zp5>(&seven),
            Err(PrimeSubfieldError::CharacteristicMismatch)
        );
        assert_eq!(
            prime_subfield_element::<_, Gf13Pow4>(&seven),
            Err(PrimeSubfieldError::NotAPrimeField)
        );
        let outside = Gf13Pow4::new([7, 1, 0, 0]);
        assert_eq!(
            prime_subfield_element::<_, Zp13>(&outside),
            Err(PrimeSubfieldError::NotInPrimeSubfield)
        );
        assert_eq!(
            minimal_polynomial::<_, Zp5>(&outside),
            Err(PrimeSubfieldError::CharacteristicMismatch)
        );

        // A tower of extensions: the coordinate is read through both levels.
        let nested = <Mersenne31Complex3 as FiniteField>::new(123_456);
        assert_eq!(
            prime_subfield_element::<_, Mersenne31>(&nested),
            Ok(Mersenne31::new(123_456))
        );

        // A wide prime field, whose characteristic no `u64` holds.
        let wide = Bn254Fr::zero() - Bn254Fr::one();
        assert_eq!(prime_subfield_element::<_, Bn254Fr>(&wide), Ok(wide));
    }

    /// The typed coordinate is there exactly on the elements the Frobenius map fixes, is
    /// canonical and below the characteristic, and is inverted by the integer embedding.
    fn assert_residue_properties<F: KnownOrder>(seed: u64) {
        let characteristic = BigUInt::new(F::characteristic_limbs());
        let mut elements = sample::<F>(48, seed);
        // Elements of the prime subfield, which a random draw from an extension never is.
        elements.extend((0..8).map(F::new));
        elements.push(F::zero() - F::one());
        let traces: Vec<F> = sample::<F>(16, seed + 1)
            .iter()
            .map(absolute_trace)
            .collect();
        elements.extend(traces);

        let mut inside = 0;
        for a in &elements {
            match a.prime_subfield_residue() {
                Some(limbs) => {
                    inside += 1;
                    assert_eq!(frobenius(a), *a, "{a} has a coordinate");
                    assert_ne!(limbs.last(), Some(&0), "{a}: a trailing zero limb");
                    assert!(BigUInt::new(&limbs) < characteristic, "{a}");
                    assert_eq!(integer_image::<F>(&limbs), *a);
                }
                None => assert_ne!(frobenius(a), *a, "{a} has no coordinate"),
            }
        }
        assert!(inside >= 27);
        assert_eq!(F::zero().prime_subfield_residue(), Some(vec![]));
        assert_eq!(F::one().prime_subfield_residue(), Some(vec![1]));
    }

    #[test]
    fn test_the_prime_subfield_coordinate_in_every_field_family() {
        assert_residue_properties::<Zp2>(1);
        assert_residue_properties::<Zp13>(2);
        assert_residue_properties::<BabyBear>(3);
        assert_residue_properties::<Goldilocks>(4);
        assert_residue_properties::<Bn254Fr>(5);
        assert_residue_properties::<Bls12_381Fq>(6);
        assert_residue_properties::<Gf5Pow3>(7);
        assert_residue_properties::<Gf13Pow4>(8);
        assert_residue_properties::<Gf256>(9);
        assert_residue_properties::<BinaryTower8>(10);
        assert_residue_properties::<BinaryTower32>(11);
        assert_residue_properties::<BabyBear4>(12);
        assert_residue_properties::<Goldilocks2>(13);
        assert_residue_properties::<Mersenne31Complex3>(14);
    }

    #[test]
    fn test_the_coordinate_is_the_stored_value_and_not_a_text() {
        // Four limbs, the top one set: p - 1 for BN254's scalar field.
        let wide = Bn254Fr::zero() - Bn254Fr::one();
        let residue = wide.prime_subfield_residue().unwrap();
        let mut order_minus_one = Bn254Fr::order_limbs().to_vec();
        order_minus_one[0] -= 1;
        assert_eq!(residue, order_minus_one);

        // A small residue in a wide field is one limb, and 2^64 is two.
        assert_eq!(Bn254Fr::new(7).prime_subfield_residue(), Some(vec![7]));
        let two_to_64 = Bn254Fr::new(1 << 32).square();
        assert_eq!(two_to_64.prime_subfield_residue(), Some(vec![0, 1]));

        // Outside the prime subfield at each level of a tower of extensions.
        let x = Mersenne31Complex3::element_at(1 << 62).unwrap();
        assert_eq!(x.prime_subfield_residue(), None);
        let i = Mersenne31Complex3::element_at((1 << 31) - 1).unwrap();
        assert_eq!(i.prime_subfield_residue(), None);
        assert_eq!(Gf256::new(2).prime_subfield_residue(), None);
    }

    #[test]
    fn test_the_integer_image_reduces_an_integer_of_any_width() {
        // 2^64 is 1 modulo 5, since 2^4 is, and 3 modulo 13, since 2^12 is 1 and 2^4 is 3.
        assert_eq!(integer_image::<Zp13>(&[]), Zp13::new(0));
        assert_eq!(integer_image::<Zp5>(&[0, 1]), Zp5::new(1));
        assert_eq!(integer_image::<Zp13>(&[5, 1]), Zp13::new(5 + 3));
        // In an extension the image stays in the prime subfield.
        assert_eq!(integer_image::<Gf256>(&[3]), Gf256::one());
        assert_eq!(
            integer_image::<Gf13Pow4>(&[20]),
            <Gf13Pow4 as FiniteField>::new(7)
        );
        // p itself maps to zero, and p - 1 to minus one.
        let p = Bn254Fr::order_limbs();
        assert_eq!(integer_image::<Bn254Fr>(p), Bn254Fr::zero());
        let mut minus_one = p.to_vec();
        minus_one[0] -= 1;
        assert_eq!(
            integer_image::<Bn254Fr>(&minus_one),
            Bn254Fr::zero() - Bn254Fr::one()
        );
        // The same integer in another field, against its decimal digits read by Horner's rule.
        let by_digits = BigUInt::new(p)
            .to_string()
            .bytes()
            .fold(Goldilocks::zero(), |sum, digit| {
                sum * Goldilocks::new(10) + Goldilocks::new(u64::from(digit - b'0'))
            });
        assert_eq!(integer_image::<Goldilocks>(p), by_digits);
    }
}
