//! The two binary extension fields the subprocess adapters admit, and how their elements are written.
//!
//! Singular's `(2^k,a)` and M4GB's `gf_2n_simple<k>` each reduce by a polynomial the script cannot
//! choose. #1791 verified both: t^4 + t + 1 at q = 16 and t^8 + t^4 + t^3 + t^2 + 1 (`0x11D`,
//! [`Gf256Mq`](crate::fields::Gf256Mq)) at q = 256 (`docs/research/1791-binary-extension-fields.md`
//! §3). Every other defining polynomial is refused by name, AES's `0x11B` included: a basis compared
//! across two moduli disagrees for no mathematical reason.
//!
//! An instance writes a coefficient as the decimal of its bit pattern, which is what
//! `BinaryFieldElement`'s `Display` writes and what M4GB reads.

use std::collections::BTreeMap;

use super::{FieldSpec, Unsupported};
use crate::grobner::differential::CaseField;

/// A binary extension field an adapter admits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum BinaryField {
    /// GF(16) modulo t^4 + t + 1 ([`Gf16`](crate::fields::Gf16)).
    Gf16,
    /// GF(256) modulo t^8 + t^4 + t^3 + t^2 + 1 ([`Gf256Mq`](crate::fields::Gf256Mq)).
    Gf256Mq,
}

/// AES's modulus, t^8 + t^4 + t^3 + t + 1, which is [`Gf256`](crate::fields::Gf256)'s.
const AES_MODULUS: u64 = 0x11B;

impl BinaryField {
    /// The defining polynomial as a bit pattern.
    pub(crate) const fn modulus(self) -> u64 {
        match self {
            Self::Gf16 => 0b1_0011,
            Self::Gf256Mq => 0x11D,
        }
    }

    /// The extension degree.
    pub(crate) const fn degree(self) -> u32 {
        63 - self.modulus().leading_zeros()
    }

    /// The number of elements.
    pub(crate) const fn order(self) -> u64 {
        1 << self.degree()
    }

    /// The same field in the differential harness's vocabulary, which owns the Singular rewrite.
    pub(crate) const fn case_field(self) -> CaseField {
        CaseField::binary(self.modulus())
    }

    /// Which admitted field `field` is: `Ok(None)` for a prime field, and a refusal for any
    /// extension other than the two this module names.
    pub(crate) fn admitted(field: &FieldSpec) -> Result<Option<Self>, Unsupported> {
        if field.is_prime_field() {
            return Ok(None);
        }
        let other = || Unsupported::ExtensionField {
            characteristic: field.characteristic,
            extension_degree: field.extension_degree,
        };
        if field.characteristic != 2 || !matches!(field.extension_degree, 4 | 8) {
            return Err(other());
        }
        let bits = stated_modulus(field)?;
        let text = field.defining_polynomial.as_deref().unwrap_or_default();
        match [Self::Gf16, Self::Gf256Mq]
            .into_iter()
            .find(|admitted| admitted.modulus() == bits)
        {
            Some(admitted) => Ok(Some(admitted)),
            None => Err(Unsupported::Representation {
                detail: format!(
                    "the defining polynomial {text} ({bits:#x}{}) is not the modulus this engine \
                     reduces by; GF(16) is admitted modulo t^4+t+1 and GF(256) modulo \
                     t^8+t^4+t^3+t^2+1 (0x11d, Gf256Mq)",
                    if bits == AES_MODULUS {
                        ", AES's, Gf256"
                    } else {
                        ""
                    }
                ),
            }),
        }
    }
}

/// The defining polynomial a characteristic-2 extension states, as a bit pattern.
///
/// For an engine that takes the modulus as input (OpenF4), and the first half of
/// [`BinaryField::admitted`] for the engines that do not. It checks that a polynomial is stated,
/// reads as one over GF(2) and has the field's degree. It does not check irreducibility.
pub(crate) fn stated_modulus(field: &FieldSpec) -> Result<u64, Unsupported> {
    if field.characteristic != 2 || field.extension_degree < 2 {
        return Err(Unsupported::ExtensionField {
            characteristic: field.characteristic,
            extension_degree: field.extension_degree,
        });
    }
    let Some(text) = field.defining_polynomial.as_deref() else {
        return Err(Unsupported::Representation {
            detail: format!(
                "{} names no defining polynomial, and two engines' default GF(2^{}) need \
                 not be the same ring",
                field.name, field.extension_degree
            ),
        });
    };
    let Some(bits) = defining_bits(text) else {
        return Err(Unsupported::Representation {
            detail: format!("cannot read the defining polynomial {text:?} over GF(2)"),
        });
    };
    if bits.checked_ilog2() != Some(field.extension_degree) {
        return Err(Unsupported::Representation {
            detail: format!(
                "the defining polynomial {text} does not have degree {}",
                field.extension_degree
            ),
        });
    }
    Ok(bits)
}

/// A defining polynomial over GF(2) in one indeterminate, as a bit pattern.
///
/// Reads `t^4+t+1` and the same in any single-letter-or-word name, in any term order, with
/// whitespace. `None` if the text is not a sum of powers of one name and the constant 1.
pub(crate) fn defining_bits(text: &str) -> Option<u64> {
    let mut bits = 0u64;
    let mut name: Option<&str> = None;
    let compact: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    for term in compact.split('+') {
        let exponent = if term == "1" {
            0
        } else {
            let (base, exponent) = match term.split_once('^') {
                Some((base, exponent)) => (base, exponent.parse::<u32>().ok()?),
                None => (term, 1),
            };
            if base.is_empty() || !base.chars().all(|c| c.is_ascii_alphabetic()) {
                return None;
            }
            if *name.get_or_insert(base) != base {
                return None;
            }
            exponent
        };
        if exponent >= 64 || bits & (1 << exponent) != 0 {
            return None;
        }
        bits |= 1 << exponent;
    }
    Some(bits)
}

/// `a * b` in GF(2)[t] / (`modulus`), for bit patterns below the modulus' degree.
pub(crate) fn multiply(mut a: u64, mut b: u64, modulus: u64) -> u64 {
    let degree = 63 - modulus.leading_zeros();
    let mut product = 0u64;
    while b != 0 {
        if b & 1 == 1 {
            product ^= a;
        }
        b >>= 1;
        a <<= 1;
        if a >> degree & 1 == 1 {
            a ^= modulus;
        }
    }
    product
}

/// A polynomial's text in a canonical form over GF(2)[t] / (`modulus`).
///
/// The binary counterpart of [`canonical_generator`](super::contract::canonical_generator):
/// numeric factors multiply in the field rather than modulo an integer, a sign is the identity
/// since `-1 = 1`, and terms on one monomial add by XOR. Variable names are matched whole.
pub(crate) fn canonical_generator(text: &str, modulus: u64) -> String {
    let compact: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    let mut terms: BTreeMap<String, u64> = BTreeMap::new();
    for chunk in compact.split(['+', '-']).filter(|chunk| !chunk.is_empty()) {
        let mut coefficient = 1u64;
        let mut factors: Vec<String> = Vec::new();
        for factor in chunk.split('*').filter(|factor| !factor.is_empty()) {
            let (base, exponent) = match factor.split_once('^') {
                Some((base, exponent)) => (base, exponent.parse::<u32>().unwrap_or(0)),
                None => (factor, 1),
            };
            match base.parse::<u64>() {
                Ok(value) => {
                    for _ in 0..exponent {
                        coefficient = multiply(coefficient, value, modulus);
                    }
                }
                Err(_) => factors.push(if exponent == 1 {
                    base.to_string()
                } else {
                    format!("{base}^{exponent}")
                }),
            }
        }
        factors.sort();
        let monomial = if factors.is_empty() {
            "1".to_string()
        } else {
            factors.join("*")
        };
        *terms.entry(monomial).or_insert(0) ^= coefficient;
    }
    terms
        .into_iter()
        .filter(|(_, coefficient)| *coefficient != 0)
        .map(|(monomial, coefficient)| format!("{coefficient}*{monomial}"))
        .collect::<Vec<_>>()
        .join("+")
}

/// Whether two generator lists are the same multiset of polynomials over GF(2)[t] / (`modulus`).
///
/// # Errors
/// The first canonical pair that differs, as [`generators_agree`](super::contract::generators_agree)
/// reports it.
pub(crate) fn generators_agree(
    sent: &[String],
    echoed: &[String],
    modulus: u64,
) -> Result<(), (String, String)> {
    let canonical = |list: &[String]| {
        let mut list: Vec<String> = list
            .iter()
            .map(|generator| canonical_generator(generator, modulus))
            .collect();
        list.sort();
        list
    };
    let (ours, theirs) = (canonical(sent), canonical(echoed));
    if ours == theirs {
        return Ok(());
    }
    Err(ours
        .iter()
        .zip(&theirs)
        .find(|(a, b)| a != b)
        .map(|(a, b)| (a.clone(), b.clone()))
        .unwrap_or_else(|| ("the generator multisets differ".to_string(), String::new())))
}

/// A planted dense quadratic system over `F`, in the contract's text, for the adapters' tests.
///
/// `2n` equations, every monomial of degree at most two carrying a seeded nonzero coefficient and
/// the constant set so the seeded point is a root, which is #1791's row shape.
#[cfg(test)]
pub(crate) fn planted_dense_mq<const N: usize, F: crate::KnownOrder>(
    seed: u64,
    field: FieldSpec,
) -> (super::Instance, [F; N]) {
    use crate::{grobner::differential::polynomial_to_string, Monomial, MultivariatePolynomial};
    use rand::{prelude::StdRng, Rng, SeedableRng};

    let mut rng = StdRng::seed_from_u64(seed);
    let order = F::order_u128().expect("a small field");
    let draw_nonzero = |rng: &mut StdRng| F::element_at(rng.gen_range(1..order)).unwrap();
    let point: [F; N] = std::array::from_fn(|_| draw_nonzero(&mut rng));
    let mut monomials: Vec<[u32; N]> = Vec::new();
    for i in 0..N {
        for j in i..N {
            let mut exponents = [0u32; N];
            exponents[i] += 1;
            exponents[j] += 1;
            monomials.push(exponents);
        }
    }
    for i in 0..N {
        let mut exponents = [0u32; N];
        exponents[i] = 1;
        monomials.push(exponents);
    }
    let names: Vec<String> = (1..=N).map(|i| format!("x{i}")).collect();
    let refs: Vec<&str> = names.iter().map(String::as_str).collect();
    let system: Vec<String> = (0..2 * N)
        .map(|_| {
            let mut terms: Vec<(Monomial<N>, F)> = Vec::new();
            let mut value = F::zero();
            for exponents in &monomials {
                let coefficient = draw_nonzero(&mut rng);
                let mut at = coefficient;
                for (x, &e) in point.iter().zip(exponents) {
                    for _ in 0..e {
                        at *= *x;
                    }
                }
                value += at;
                terms.push((Monomial::new(exponents), coefficient));
            }
            terms.push((Monomial::one(), F::zero() - value));
            polynomial_to_string(
                &MultivariatePolynomial::<N, F>::new(&terms),
                &refs,
                crate::MonomialOrder::GradedReverseLexicographic,
            )
        })
        .collect();
    let instance = super::Instance::new(
        format!("mq-planted-dense-{N}"),
        "mq-planted-dense",
        field,
        names,
        system,
        crate::MonomialOrder::GradedReverseLexicographic,
    );
    (instance, point)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::{BinaryFieldElement, Gf16, Gf256, Gf256Mq};

    // The two admitted moduli are recognised however they are spelled, and a prime field passes.
    #[test]
    fn test_the_two_verified_moduli_are_admitted() {
        for (field, expected) in [
            (FieldSpec::extension(2, 4, "t^4+t+1"), BinaryField::Gf16),
            (FieldSpec::extension(2, 4, "1 + x + x^4"), BinaryField::Gf16),
            (
                FieldSpec::extension(2, 8, "t^8+t^4+t^3+t^2+1"),
                BinaryField::Gf256Mq,
            ),
        ] {
            assert_eq!(BinaryField::admitted(&field), Ok(Some(expected)));
        }
        assert_eq!(BinaryField::admitted(&FieldSpec::prime(31)), Ok(None));
        assert_eq!(BinaryField::Gf16.order(), 16);
        assert_eq!(BinaryField::Gf256Mq.degree(), 8);
    }

    // AES's modulus is refused by name; so is every other spelling that is not one of the two.
    #[test]
    fn test_every_other_defining_polynomial_is_refused() {
        match BinaryField::admitted(&FieldSpec::extension(2, 8, "t^8+t^4+t^3+t+1")) {
            Err(Unsupported::Representation { detail }) => {
                assert!(detail.contains("t^8+t^4+t^3+t+1"), "{detail}");
                assert!(detail.contains("AES"), "{detail}");
            }
            other => panic!("expected a named refusal, got {other:?}"),
        }
        for field in [
            FieldSpec::extension(2, 4, "t^4+t^3+1"),
            FieldSpec::extension(2, 4, "t^4+t+1+t"),
            FieldSpec::extension(2, 4, "t^4+s+1"),
            FieldSpec::extension(2, 8, "t^4+t+1"),
            FieldSpec {
                defining_polynomial: None,
                ..FieldSpec::extension(2, 4, "")
            },
        ] {
            assert!(
                matches!(
                    BinaryField::admitted(&field),
                    Err(Unsupported::Representation { .. })
                ),
                "{field:?}"
            );
        }
        for field in [
            FieldSpec::extension(2, 5, "t^5+t^2+1"),
            FieldSpec::extension(13, 4, "t^4+t^3+1"),
        ] {
            assert!(matches!(
                BinaryField::admitted(&field),
                Err(Unsupported::ExtensionField { .. })
            ));
        }
    }

    // The module's multiply is the field types' multiply, at both moduli and at AES's.
    #[test]
    fn test_multiply_agrees_with_the_field_types() {
        fn check<const P: u64>() {
            for a in 0..(1u64 << (63 - P.leading_zeros())) {
                for b in [0, 1, 2, 3, 7, 11, 13] {
                    let b = b % (1u64 << (63 - P.leading_zeros()));
                    let expected =
                        BinaryFieldElement::<P>::new(a) * BinaryFieldElement::<P>::new(b);
                    assert_eq!(
                        multiply(a, b, P),
                        expected.coefficients(),
                        "{a} * {b} mod {P}"
                    );
                }
            }
        }
        check::<{ BinaryField::Gf16.modulus() }>();
        check::<{ BinaryField::Gf256Mq.modulus() }>();
        check::<0x11B>();
        assert_eq!(multiply(0x57, 0x83, 0x11B), 0xc1, "FIPS-197 §4.2");
    }

    // Each admitted field is the crate's type of that name, by arithmetic and not by label.
    #[test]
    fn test_each_admitted_field_is_the_crates_type() {
        assert!(BinaryField::Gf16.case_field().matches::<Gf16>());
        assert!(BinaryField::Gf256Mq.case_field().matches::<Gf256Mq>());
        assert!(!BinaryField::Gf256Mq.case_field().matches::<Gf256>());
    }

    // Field products, signs, spacing and term order all canonicalise away.
    #[test]
    fn test_canonical_generators_multiply_in_the_field() {
        let modulus = BinaryField::Gf16.modulus();
        // 2 * 9 = t * (t^3 + 1) = t^4 + t = 1 modulo t^4 + t + 1.
        assert_eq!(canonical_generator("2*9*x1 + 3", modulus), "3*1+1*x1");
        assert_eq!(
            canonical_generator("3 - x2*x1", modulus),
            canonical_generator("x1*x2+3", modulus)
        );
        assert_eq!(canonical_generator("5*x1 + 5*x1 + 1", modulus), "1*1");
        assert!(generators_agree(
            &["x1+20*x2".into(), "x2^2+3".into()],
            &["x2^2 + 3".into(), "x1 + 20*x2".into()],
            BinaryField::Gf256Mq.modulus()
        )
        .is_ok());
        assert!(generators_agree(
            &["x1+20*x2".into()],
            &["x1+21*x2".into()],
            BinaryField::Gf256Mq.modulus()
        )
        .is_err());
    }
}
