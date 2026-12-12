use std::{collections::HashSet, hint::black_box};

use ark_ff::{
    fields::{Fp256, MontBackend, MontConfig},
    AdditiveGroup, Field, PrimeField,
};
use proptest::{prelude::any, proptest};
use rand::{prelude::StdRng, SeedableRng};

use super::*;

// The oracle. `ark-ff` is a dev-dependency, declared from the same decimal moduli, so these
// two types are an independent implementation of the same two fields. The generators are the
// published ones; nothing here uses them, but `MontConfig` requires the attribute.

#[derive(MontConfig)]
#[modulus = "21888242871839275222246405745257275088548364400416034343698204186575808495617"]
#[generator = "5"]
struct ArkBn254FrConfig;
type ArkBn254Fr = Fp256<MontBackend<ArkBn254FrConfig, 4>>;

#[derive(MontConfig)]
#[modulus = "52435875175126190479447740508185965837690552500527637822603658699938581184513"]
#[generator = "7"]
struct ArkBls12_381FrConfig;
type ArkBls12_381Fr = Fp256<MontBackend<ArkBls12_381FrConfig, 4>>;

/// A zeebra element carrying the same residue as an oracle element.
fn from_oracle<M: PrimeModulus256, O: PrimeField<BigInt = ark_ff::BigInt<4>>>(
    a: O,
) -> PrimeFieldElement256<M> {
    PrimeFieldElement256::from_canonical_limbs(a.into_bigint().0)
        .expect("the oracle's canonical form is reduced")
}

/// Agreement with the oracle on add, sub, mul, square, negate and invert.
///
/// Generic over both the zeebra field and its oracle so that each target field is checked by
/// the same body, and the two cannot drift apart.
fn agrees_with_oracle<M, O>(seed: u64, cases: usize)
where
    M: PrimeModulus256,
    O: PrimeField<BigInt = ark_ff::BigInt<4>>,
{
    let mut rng = StdRng::seed_from_u64(seed);
    type Z<M> = PrimeFieldElement256<M>;

    // Random residues, then the edges: zero, one, and p - 1.
    let mut pairs: Vec<(O, O)> = (0..cases)
        .map(|_| {
            (
                O::from_le_bytes_mod_order(&random_bytes(&mut rng)),
                O::from_le_bytes_mod_order(&random_bytes(&mut rng)),
            )
        })
        .collect();
    let edges = [O::ZERO, O::ONE, -O::ONE];
    for a in edges {
        for b in edges {
            pairs.push((a, b));
        }
    }

    for (i, (a, b)) in pairs.into_iter().enumerate() {
        let (za, zb): (Z<M>, Z<M>) = (from_oracle(a), from_oracle(b));

        assert_eq!(
            (a + b).into_bigint().0,
            (za + zb).canonical_limbs(),
            "add, case {i}"
        );
        assert_eq!(
            (a - b).into_bigint().0,
            (za - zb).canonical_limbs(),
            "sub, case {i}"
        );
        assert_eq!(
            (a * b).into_bigint().0,
            (za * zb).canonical_limbs(),
            "mul, case {i}"
        );
        assert_eq!(
            a.square().into_bigint().0,
            za.square().canonical_limbs(),
            "square, case {i}"
        );
        assert_eq!(
            (-a).into_bigint().0,
            (-za).canonical_limbs(),
            "neg, case {i}"
        );

        if !a.is_zero() {
            assert_eq!(
                a.inverse().expect("nonzero").into_bigint().0,
                za.inverse().canonical_limbs(),
                "inverse, case {i}"
            );
            assert_eq!(
                (b / a).into_bigint().0,
                (zb / za).canonical_limbs(),
                "div, case {i}"
            );
        }
    }
}

/// 32 random bytes, for driving the oracle's own reduction.
fn random_bytes(rng: &mut StdRng) -> [u8; 32] {
    let mut bytes = [0u8; 32];
    for chunk in bytes.chunks_mut(8) {
        chunk.copy_from_slice(&rand::RngCore::next_u64(rng).to_le_bytes());
    }
    bytes
}

/// The BN254 modulus limbs are the published decimal value, checked without the oracle.
#[test]
fn test_bn254_modulus_limbs_match_the_published_decimal() {
    let decimal = BigUInt::from_dec_str(BN254_FR_MODULUS_DECIMAL).expect("valid decimal");
    assert_eq!(limbs_from_big_uint(&decimal), Bn254FrModulus::MODULUS);
    // 254 bits: the top bit of a 256-bit value is clear, and so is the one below it.
    assert_eq!(Bn254FrModulus::MODULUS[LIMBS - 1].leading_zeros(), 2);
}

/// The BLS12-381 modulus limbs are the published decimal value, checked without the oracle.
#[test]
fn test_bls12_381_modulus_limbs_match_the_published_decimal() {
    let decimal = BigUInt::from_dec_str(BLS12_381_FR_MODULUS_DECIMAL).expect("valid decimal");
    assert_eq!(limbs_from_big_uint(&decimal), Bls12_381FrModulus::MODULUS);
    // 255 bits.
    assert_eq!(Bls12_381FrModulus::MODULUS[LIMBS - 1].leading_zeros(), 1);
}

/// The oracle derived the same moduli from the same decimal strings.
///
/// Without this, agreement on arithmetic would only show the two agree with each other over
/// *some* field.
#[test]
fn test_the_oracle_is_over_the_same_fields() {
    assert_eq!(
        <ArkBn254Fr as PrimeField>::MODULUS.0,
        Bn254FrModulus::MODULUS
    );
    assert_eq!(
        <ArkBls12_381Fr as PrimeField>::MODULUS.0,
        Bls12_381FrModulus::MODULUS
    );
}

/// BN254 arithmetic agrees with the independent implementation.
#[test]
fn test_bn254_agrees_with_the_oracle() {
    agrees_with_oracle::<Bn254FrModulus, ArkBn254Fr>(7, 20_000);
}

/// BLS12-381 arithmetic agrees with the independent implementation.
#[test]
fn test_bls12_381_agrees_with_the_oracle() {
    agrees_with_oracle::<Bls12_381FrModulus, ArkBls12_381Fr>(8, 20_000);
}

/// The 68-bit Proth field in the oracle, at two limbs, for checking squaring off the 4-limb
/// paths. 10 is the least generator of the multiplicative group of order 3*2^66.
#[derive(MontConfig)]
#[modulus = "221360928884514619393"]
#[generator = "10"]
struct ArkProth68FrConfig;
type ArkProth68Fr = ark_ff::Fp128<MontBackend<ArkProth68FrConfig, 2>>;

/// `montgomery_256::square` is `mul(a, a)`, on random residues and on the raw Montgomery
/// representatives 0, 1 and p - 1, which are where a carry or the final subtraction would be
/// mishandled.
fn square_agrees_with_mul<M: PrimeModulus256>(seed: u64, cases: usize) {
    type Z<M> = PrimeFieldElement256<M>;
    let mut rng = StdRng::seed_from_u64(seed);

    let mut p_minus_one = M::MODULUS;
    p_minus_one[0] -= 1;
    let mut representatives: Vec<[u64; LIMBS]> =
        (0..cases).map(|_| Z::<M>::random(&mut rng).value).collect();
    representatives.extend([[0; LIMBS], [1, 0, 0, 0], p_minus_one]);

    for (i, a) in representatives.into_iter().enumerate() {
        assert_eq!(
            montgomery_256::square(&a, &M::MODULUS, Z::<M>::P_PRIME),
            montgomery_256::mul(&a, &a, &M::MODULUS, Z::<M>::P_PRIME),
            "square of representative {a:?}, case {i}"
        );
    }
}

/// Squaring is multiplication by self over BN254.
#[test]
fn test_bn254_square_agrees_with_mul() {
    square_agrees_with_mul::<Bn254FrModulus>(1365, 20_000);
}

/// Squaring is multiplication by self over BLS12-381.
#[test]
fn test_bls12_381_square_agrees_with_mul() {
    square_agrees_with_mul::<Bls12_381FrModulus>(1366, 20_000);
}

/// #1893: `double` is `x + x` on random elements, zero and p - 1 of the 4-limb fields.
#[test]
fn test_double_agrees_with_adding_an_element_to_itself() {
    fn check<M: PrimeModulus256>(seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        let mut elements: Vec<PrimeFieldElement256<M>> =
            (0..2_000).map(|_| FiniteField::random(&mut rng)).collect();
        elements.extend([
            PrimeFieldElement256::<M>::new(0),
            -PrimeFieldElement256::<M>::new(1),
        ]);
        for x in elements {
            assert_eq!(x.double(), x + x, "double of {x}");
        }
    }
    check::<Bn254FrModulus>(18931);
    check::<Bls12_381FrModulus>(18932);
    check::<Proth68FrModulus>(18933);
}

/// Squaring is multiplication by self over the 2-limb Proth prime, whose high limbs are zero.
#[test]
fn test_proth_68_square_agrees_with_mul() {
    square_agrees_with_mul::<Proth68FrModulus>(1367, 20_000);
}

/// Squaring over the 2-limb Proth prime agrees with the oracle at two limbs.
#[test]
fn test_proth_68_square_agrees_with_the_oracle() {
    assert_eq!(
        <ArkProth68Fr as PrimeField>::MODULUS.0,
        [Proth68FrModulus::MODULUS[0], Proth68FrModulus::MODULUS[1]]
    );

    let mut rng = StdRng::seed_from_u64(1368);
    let mut elements: Vec<ArkProth68Fr> = (0..20_000)
        .map(|_| ArkProth68Fr::from_le_bytes_mod_order(&random_bytes(&mut rng)))
        .collect();
    elements.extend([ArkProth68Fr::ZERO, ArkProth68Fr::ONE, -ArkProth68Fr::ONE]);

    for (i, a) in elements.into_iter().enumerate() {
        let [low, high] = a.into_bigint().0;
        let za = Proth68Fr::from_canonical_limbs([low, high, 0, 0]).expect("reduced");
        let [square_low, square_high] = a.square().into_bigint().0;
        assert_eq!(
            [square_low, square_high, 0, 0],
            za.square().canonical_limbs(),
            "square, case {i}"
        );
    }
}

/// A nonzero element times its inverse is one.
#[test]
fn test_element_times_inverse_is_one() {
    let mut rng = StdRng::seed_from_u64(9);
    for _ in 0..2_000 {
        let a = Bn254Fr::random(&mut rng);
        if a.is_zero() {
            continue;
        }
        assert_eq!(a * a.inverse(), Bn254Fr::one());
    }
    // p - 1 is its own inverse, being -1.
    let minus_one = -Bn254Fr::one();
    assert_eq!(minus_one * minus_one.inverse(), Bn254Fr::one());
    assert_eq!(Bn254Fr::one().inverse(), Bn254Fr::one());
}

/// Zero has no multiplicative inverse.
#[test]
#[should_panic(expected = "does not have a multiplicative inverse")]
fn test_inverse_of_zero_panics() {
    let _boom = Bn254Fr::zero().inverse();
}

/// `pow` agrees with repeated multiplication, which exercises the `u128` exponent path.
#[test]
fn test_pow_agrees_with_repeated_multiplication() {
    let mut rng = StdRng::seed_from_u64(10);
    let a = Bn254Fr::random(&mut rng);
    let mut expected = Bn254Fr::one();
    for exponent in 0..50u128 {
        assert_eq!(a.pow(exponent), expected, "a^{exponent}");
        expected *= a;
    }
}

/// Every sampled element is a reduced residue, and sampling does not repeat itself.
#[test]
fn test_random_is_reduced_and_varied() {
    let mut rng = StdRng::seed_from_u64(11);
    let mut seen = HashSet::new();
    for _ in 0..5_000 {
        let a = Bn254Fr::random(&mut rng);
        assert!(montgomery_256::less_than(
            &a.canonical_limbs(),
            &Bn254FrModulus::MODULUS
        ));
        seen.insert(a);
    }
    assert_eq!(seen.len(), 5_000, "a 254-bit field should not collide");
}

/// Sampling is unbiased in the low bits, where masked rejection would show a skew.
///
/// A full chi-squared test over a 254-bit field is impossible, but the residues are uniform
/// on [0,p) only if their low bits are uniform, and reducing a 256-bit draw instead of
/// rejecting it would bias exactly those.
#[test]
fn test_random_is_unbiased_in_the_low_bits() {
    const BUCKETS: usize = 16;
    const DRAWS: usize = 200_000;

    let mut rng = StdRng::seed_from_u64(12);
    let mut counts = [0usize; BUCKETS];
    for _ in 0..DRAWS {
        let low = Bn254Fr::random(&mut rng).canonical_limbs()[0];
        counts[(low % BUCKETS as u64) as usize] += 1;
    }

    let expected = DRAWS as f64 / BUCKETS as f64;
    let chi_squared: f64 = counts
        .iter()
        .map(|&count| {
            let deviation = count as f64 - expected;
            deviation * deviation / expected
        })
        .sum();

    // 37.7 is the 0.999 quantile of chi-squared with 15 degrees of freedom.
    assert!(
        chi_squared < 37.7,
        "chi-squared {chi_squared:.1}: {counts:?}"
    );
}

/// A canonical encoding round-trips through serde and through bytes.
#[test]
fn test_canonical_encoding_round_trips() {
    let mut rng = StdRng::seed_from_u64(13);
    for _ in 0..500 {
        let a = Bn254Fr::random(&mut rng);

        let encoded = bincode::serialize(&a).expect("serializable");
        let decoded: Bn254Fr = bincode::deserialize(&encoded).expect("round trip");
        assert_eq!(a, decoded);

        let bytes = a.to_bytes_le();
        assert_eq!(Bn254Fr::try_from_bytes_le(&bytes), Some(a));
    }
}

/// The wire format is the canonical residue, not the Montgomery representative.
///
/// Without this, the encoding would depend on an internal representation choice and would not
/// agree with any other implementation of the same field.
#[test]
fn test_serialization_is_the_canonical_residue() {
    let seven = Bn254Fr::new(7);
    assert_eq!(seven.to_bytes_le()[0], 7);
    assert_eq!(seven.to_bytes_le()[1..], [0u8; 31]);

    let encoded = bincode::serialize(&seven).expect("serializable");
    let as_limbs: [u64; LIMBS] = bincode::deserialize(&encoded).expect("four limbs");
    assert_eq!(as_limbs, [7, 0, 0, 0]);
}

/// Encodings at or above the modulus are rejected rather than reduced.
#[test]
fn test_non_canonical_encodings_are_rejected() {
    let modulus = Bn254FrModulus::MODULUS;
    let mut above = modulus;
    above[0] += 1;

    for limbs in [modulus, above, [u64::MAX; LIMBS]] {
        assert_eq!(
            Bn254Fr::from_canonical_limbs(limbs),
            None,
            "{limbs:?} should be rejected"
        );

        let encoded = bincode::serialize(&limbs).expect("serializable");
        let decoded: Result<Bn254Fr, _> = bincode::deserialize(&encoded);
        assert!(decoded.is_err(), "{limbs:?} should not deserialize");
    }
}

/// The explicitly named constructor reduces where the canonical one refuses.
#[test]
fn test_from_limbs_reduced_reduces() {
    let modulus = Bn254FrModulus::MODULUS;
    assert_eq!(Bn254Fr::from_limbs_reduced(modulus), Bn254Fr::zero());

    let mut above = modulus;
    above[0] += 1;
    assert_eq!(Bn254Fr::from_limbs_reduced(above), Bn254Fr::one());
}

/// Parsing and `Display` agree, and parsing reduces out-of-range decimals.
#[test]
fn test_parsing_and_display_round_trip() {
    for decimal in ["0", "1", "7", "123456789012345678901234567890"] {
        let parsed = <Bn254Fr as FiniteField>::from_str(decimal).expect("valid decimal");
        assert_eq!(parsed.to_string(), decimal);
    }

    // The modulus itself parses to zero, as a reduction.
    let p = <Bn254Fr as FiniteField>::from_str(BN254_FR_MODULUS_DECIMAL).expect("valid");
    assert_eq!(p, Bn254Fr::zero());

    // p - 1 is the largest representable residue and prints in full.
    let expected =
        BigUInt::from_dec_str(BN254_FR_MODULUS_DECIMAL).expect("valid") - &BigUInt::new_from_u64(1);
    assert_eq!((-Bn254Fr::one()).to_string(), expected.to_string());
}

/// A non-digit is reported rather than accepted.
#[test]
fn test_parsing_rejects_a_non_digit() {
    assert!(matches!(
        <Bn254Fr as FiniteField>::from_str("12x4"),
        Err(ParseFieldElementError::InvalidCharacter(_))
    ));
}

/// `KnownOrder` reports a four-limb order, and the characteristic equals it.
#[test]
fn test_known_order_reports_the_modulus() {
    assert_eq!(Bn254Fr::order_limbs(), Bn254FrModulus::MODULUS);
    assert_eq!(Bn254Fr::characteristic_limbs(), Bn254FrModulus::MODULUS);
    // The whole point of the `KnownOrder` split: this order does not fit in a u128.
    assert_eq!(Bn254Fr::order_u128(), None);
    assert_eq!(Bls12_381Fr::order_u128(), None);
}

/// The two-adicity of both fields agrees with `ark-ff`'s own constant.
///
/// The oracle check on the figure every NTT size over these fields is bounded by. zeebra
/// derives it from the compiled-in modulus; `ark-ff` carries it as a `FftField` constant
/// computed by its own derive from the same decimal. `two_adic::tests` separately checks the
/// derivation against `q - 1` without any oracle.
#[test]
fn test_two_adicity_agrees_with_the_oracle() {
    assert_eq!(
        Bn254Fr::two_adicity(),
        <ArkBn254Fr as ark_ff::FftField>::TWO_ADICITY
    );
    assert_eq!(
        Bls12_381Fr::two_adicity(),
        <ArkBls12_381Fr as ark_ff::FftField>::TWO_ADICITY
    );
    // The values themselves, so a change to either side is visible rather than merely equal.
    assert_eq!(Bn254Fr::two_adicity(), 28);
    assert_eq!(Bls12_381Fr::two_adicity(), 32);
}

/// `root_of_unity` now works over a wide field, for a power-of-two order.
///
/// It was `unimplemented!()`, which is what left the crate with no NTT over these fields at
/// all (`docs/MILESTONE-LARGE-PRIME-FIELDS.md` §7, open item 6).
#[test]
fn test_root_of_unity_over_a_wide_field() {
    let mut rng = StdRng::seed_from_u64(21);
    for log_n in 0..=12u32 {
        let n = 1u64 << log_n;
        let w = Bn254Fr::root_of_unity(n, &mut rng);
        assert!(w.pow(n as u128).is_one(), "w^{n} != 1");
        if n > 1 {
            assert!(!w.pow(n as u128 / 2).is_one(), "w is not primitive");
        }
    }
}

/// Every order from 1 to 64 is served exactly when it divides `q - 1`, power of two or not,
/// and what comes back has that order exactly (#1393).
///
/// The two-adicity-1 fields are the point: before this they had no root but `-1`.
#[test]
fn test_root_of_unity_of_every_dividing_order() {
    fn check<M: PrimeModulus256>(seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        let group_order = BigUInt::new(&M::MODULUS) - &BigUInt::new_from_u64(1);
        for n in 1..=64u64 {
            let divides = (&group_order % &BigUInt::new_from_u64(n)).is_zero();
            match PrimeFieldElement256::<M>::try_root_of_unity(n, &mut rng) {
                Ok(w) => {
                    assert!(divides, "a root of order {n}, which does not divide q - 1");
                    assert!(w.is_primitive_nth_root(n, &mut rng), "order is not {n}");
                }
                Err(e) => {
                    assert!(!divides, "order {n} divides q - 1 but failed: {e}");
                    if n.is_power_of_two() {
                        assert!(matches!(e, RootOfUnityError::TwoAdicityExceeded { .. }));
                    } else {
                        assert_eq!(e, RootOfUnityError::OrderDoesNotDivide { n });
                    }
                }
            }
        }
    }
    check::<Bn254FrModulus>(22);
    check::<Bn254FqModulus>(23);
    check::<Secp256k1FqModulus>(24);
    check::<Curve25519FqModulus>(25);
}

/// The orders a domain of 3 to 16 points needs exist over both two-adicity-1 fields, so the
/// Reed-Solomon bodies of `for_each_field!` have a domain there.
#[test]
fn test_two_adicity_one_fields_have_a_small_odd_root() {
    let mut rng = StdRng::seed_from_u64(26);
    let w = Bn254Fq::try_root_of_unity(3, &mut rng).expect("3 divides q - 1 for BN254 Fq");
    assert!(w.is_primitive_nth_root(3, &mut rng));
    let w = Secp256k1Fq::try_root_of_unity(3, &mut rng).expect("3 divides q - 1 for secp256k1");
    assert!(w.is_primitive_nth_root(3, &mut rng));
}

/// Order zero is refused rather than looped on.
#[test]
fn test_root_of_unity_of_order_zero_is_an_error() {
    let mut rng = StdRng::seed_from_u64(27);
    assert_eq!(
        Bn254Fq::try_root_of_unity(0, &mut rng),
        Err(RootOfUnityError::OrderDoesNotDivide { n: 0 })
    );
}

/// An order beyond `2^s` does not exist in the field, and is refused rather than approximated.
#[test]
fn test_root_of_unity_beyond_the_two_adicity_is_an_error() {
    let mut rng = StdRng::seed_from_u64(23);
    assert_eq!(
        Bn254Fr::try_root_of_unity(1 << 29, &mut rng),
        Err(RootOfUnityError::TwoAdicityExceeded {
            log_n: 29,
            two_adicity: 28,
        })
    );
}

/// The panicking form of the same request still aborts, for the call sites that take it.
#[test]
#[should_panic(expected = "the two-adicity of this field is 28")]
fn test_root_of_unity_beyond_the_two_adicity_panics() {
    let mut rng = StdRng::seed_from_u64(23);
    let _ = Bn254Fr::root_of_unity(1 << 29, &mut rng);
}

/// Finding a generator of the whole multiplicative group is still not attempted.
#[test]
fn test_primitive_element_is_still_not_searched_for() {
    let mut rng = StdRng::seed_from_u64(24);
    assert_eq!(
        Bn254Fr::try_primitive_element(&mut rng),
        Err(RootOfUnityError::NoKnownGenerator)
    );
}

/// Equal elements hash equally, which `Hash`'s contract with `Eq` requires.
#[test]
fn test_equal_elements_hash_equally() {
    let mut rng = StdRng::seed_from_u64(14);
    for _ in 0..200 {
        let a = Bn254Fr::random(&mut rng);
        let same = <Bn254Fr as FiniteField>::from_str(&a.to_string()).expect("its own decimal");
        assert_eq!(a, same);

        let mut set = HashSet::new();
        set.insert(a);
        assert!(set.contains(&same), "{a} and {same} must hash alike");
    }
}

proptest! {
    /// The field laws hold on arbitrary elements.
    #[test]
    fn test_the_field_laws_hold(
        a in any::<Bn254Fr>(),
        b in any::<Bn254Fr>(),
        c in any::<Bn254Fr>(),
    ) {
        assert_eq!(a + b, b + a);
        assert_eq!(a * b, b * a);
        assert_eq!((a + b) + c, a + (b + c));
        assert_eq!((a * b) * c, a * (b * c));
        assert_eq!(a * (b + c), a * b + a * c);
        assert_eq!(a + Bn254Fr::zero(), a);
        assert_eq!(a * Bn254Fr::one(), a);
        assert_eq!(a - a, Bn254Fr::zero());
        assert_eq!(a + (-a), Bn254Fr::zero());
        if !a.is_zero() {
            assert_eq!(a * a.inverse(), Bn254Fr::one());
            assert_eq!(b / a * a, b);
        }
    }
}

// === narrower moduli ===
//
// `PrimeModulus256` promises support for any odd prime of at most 256 bits, and the two
// provided fields both occupy all four limbs — so they cannot catch a width assumption. These
// three sit at one, two and three limbs.

/// GF(7), one limb. Small enough to check exhaustively against `PrimeFieldElement64`.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
struct Modulus7;
impl PrimeModulus256 for Modulus7 {
    const MODULUS: [u64; LIMBS] = [7, 0, 0, 0];
}
type F7 = PrimeFieldElement256<Modulus7>;

/// The Mersenne prime 2^127 - 1, two limbs with the top limb's high bit clear.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
struct Mersenne127;
impl PrimeModulus256 for Mersenne127 {
    const MODULUS: [u64; LIMBS] = [u64::MAX, u64::MAX >> 1, 0, 0];
}
type F127 = PrimeFieldElement256<Mersenne127>;

/// The NIST P-192 prime 2^192 - 2^64 - 1, three limbs with the top limb full.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
struct P192;
impl PrimeModulus256 for P192 {
    const MODULUS: [u64; LIMBS] = [u64::MAX, u64::MAX - 1, u64::MAX, 0];
}
type F192 = PrimeFieldElement256<P192>;

/// The three narrow moduli are the values they are meant to be.
#[test]
fn test_the_narrow_moduli_are_as_intended() {
    assert_eq!(F7::order_u128(), Some(7));
    assert_eq!(F127::order_u128(), Some((1u128 << 127) - 1));
    // 2^192 - 2^64 - 1 does not fit a u128, so check it through BigUInt instead.
    assert_eq!(
        BigUInt::new(&P192::MODULUS).to_string(),
        "6277101735386680763835789423207666416083908700390324961279"
    );

    // And the limb width each one occupies, which is what the sampler and `new` turn on.
    assert_eq!(F7::order_limbs().len(), 1);
    assert_eq!(F127::order_limbs().len(), 2);
    assert_eq!(F192::order_limbs().len(), 3);
    assert_eq!(Bn254Fr::order_limbs().len(), 4);
}

/// `new` reduces a `u64` that reaches past a narrow modulus instead of panicking.
///
/// Regression: `new` asserted that every `u64` is below the modulus, which holds only for a
/// modulus of more than one limb.
#[test]
fn test_new_reduces_past_a_narrow_modulus() {
    assert_eq!(F7::new(8), F7::new(1));
    assert_eq!(F7::new(7), F7::zero());
    assert_eq!(F7::new(u64::MAX).canonical_limbs()[0], u64::MAX % 7);

    // A modulus of two limbs or more is beyond any u64, so no reduction happens.
    assert_eq!(F127::new(u64::MAX).canonical_limbs(), [u64::MAX, 0, 0, 0]);
    assert_eq!(
        Bn254Fr::new(u64::MAX).canonical_limbs(),
        [u64::MAX, 0, 0, 0]
    );
}

/// Sampling terminates and stays reduced at every modulus width.
///
/// Regression: the mask was taken from `MODULUS[3]`, which is zero for any modulus below
/// 2^192 — an overflowing shift, and then a loop that rejects every draw.
#[test]
fn test_random_works_at_every_modulus_width() {
    fn check<M: PrimeModulus256>(draws: usize) {
        let mut rng = StdRng::seed_from_u64(31);
        for _ in 0..draws {
            let a = <PrimeFieldElement256<M> as FiniteField>::random(&mut rng);
            assert!(
                montgomery_256::less_than(&a.canonical_limbs(), &M::MODULUS),
                "{a} is not reduced modulo {}",
                BigUInt::new(&M::MODULUS)
            );
        }
    }

    check::<Modulus7>(2_000);
    check::<Mersenne127>(2_000);
    check::<P192>(2_000);
    check::<Bn254FrModulus>(2_000);
}

/// Sampling over GF(7) covers all seven residues and is roughly uniform.
#[test]
fn test_random_covers_a_tiny_field_uniformly() {
    const DRAWS: usize = 70_000;
    let mut rng = StdRng::seed_from_u64(32);
    let mut counts = [0usize; 7];
    for _ in 0..DRAWS {
        counts[F7::random(&mut rng).canonical_limbs()[0] as usize] += 1;
    }
    assert!(counts.iter().all(|&c| c > 0), "every residue should appear");

    let expected = DRAWS as f64 / 7.0;
    let chi_squared: f64 = counts
        .iter()
        .map(|&c| {
            let d = c as f64 - expected;
            d * d / expected
        })
        .sum();
    // 22.5 is the 0.999 quantile of chi-squared with 6 degrees of freedom.
    assert!(
        chi_squared < 22.5,
        "chi-squared {chi_squared:.1}: {counts:?}"
    );
}

/// Over GF(7) the 256-bit field agrees with the 64-bit one on every pair of residues.
///
/// Two unrelated implementations — Montgomery over four limbs against Montgomery over one —
/// checked exhaustively rather than sampled.
#[test]
fn test_a_tiny_field_agrees_with_the_64_bit_implementation() {
    type Narrow = crate::fields::PrimeFieldElement64<7>;

    for a in 0u64..7 {
        for b in 0u64..7 {
            let (wide_a, wide_b) = (F7::new(a), F7::new(b));
            let (narrow_a, narrow_b) = (Narrow::new(a), Narrow::new(b));

            assert_eq!(
                (wide_a + wide_b).canonical_limbs()[0],
                (narrow_a + narrow_b).value(),
                "{a} + {b}"
            );
            assert_eq!(
                (wide_a - wide_b).canonical_limbs()[0],
                (narrow_a - narrow_b).value(),
                "{a} - {b}"
            );
            assert_eq!(
                (wide_a * wide_b).canonical_limbs()[0],
                (narrow_a * narrow_b).value(),
                "{a} * {b}"
            );
            if b != 0 {
                assert_eq!(
                    wide_b.inverse().canonical_limbs()[0],
                    narrow_b.inverse().value(),
                    "1 / {b}"
                );
                assert_eq!(
                    (wide_a / wide_b).canonical_limbs()[0],
                    (narrow_a / narrow_b).value(),
                    "{a} / {b}"
                );
            }
        }
    }
}

/// Arithmetic at two and three limbs agrees with big-integer arithmetic modulo p.
///
/// `BigUInt` is plain long arithmetic with no Montgomery form, so this is independent of the
/// representation under test — and independent of `ark-ff`, which cannot be instantiated at
/// these moduli without another `MontConfig`.
#[test]
fn test_narrow_arithmetic_agrees_with_big_integer_arithmetic() {
    fn check<M: PrimeModulus256>(seed: u64, cases: usize) {
        type Z<M> = PrimeFieldElement256<M>;
        let modulus = BigUInt::new(&M::MODULUS);
        let mut rng = StdRng::seed_from_u64(seed);

        for i in 0..cases {
            let a = <Z<M> as FiniteField>::random(&mut rng);
            let b = <Z<M> as FiniteField>::random(&mut rng);
            let (big_a, big_b) = (a.to_big_uint(), b.to_big_uint());

            assert_eq!(
                (a + b).to_big_uint(),
                (&big_a + &big_b) % &modulus,
                "add, case {i}"
            );
            assert_eq!(
                (a * b).to_big_uint(),
                (&big_a * &big_b) % &modulus,
                "mul, case {i}"
            );
            // a - b, computed over the integers by adding p first to stay unsigned.
            assert_eq!(
                (a - b).to_big_uint(),
                (&(&big_a + &modulus) - &big_b) % &modulus,
                "sub, case {i}"
            );
            if !a.is_zero() {
                assert_eq!(a * a.inverse(), Z::<M>::one(), "inverse, case {i}");
            }
        }
    }

    check::<Mersenne127>(33, 2_000);
    check::<P192>(34, 2_000);
}

/// Canonical encoding round-trips and rejects out-of-range values at a narrow modulus too.
#[test]
fn test_narrow_canonical_encoding() {
    let mut rng = StdRng::seed_from_u64(35);
    for _ in 0..200 {
        let a = F127::random(&mut rng);
        let encoded = bincode::serialize(&a).expect("serializable");
        assert_eq!(bincode::deserialize::<F127>(&encoded).ok(), Some(a));
        assert_eq!(F127::try_from_bytes_le(&a.to_bytes_le()), Some(a));
    }

    // The modulus and everything above it are rejected, including values that occupy limbs
    // the modulus does not.
    for limbs in [
        Mersenne127::MODULUS,
        [u64::MAX, u64::MAX >> 1, 1, 0],
        [0, 0, 0, 1],
        [u64::MAX; LIMBS],
    ] {
        assert_eq!(F127::from_canonical_limbs(limbs), None, "{limbs:?}");
    }
}

/// `from_str` and `Display` round-trip at a narrow modulus, reducing where they should.
#[test]
fn test_narrow_parsing_and_display() {
    assert_eq!(
        <F7 as FiniteField>::from_str("13")
            .expect("valid")
            .to_string(),
        "6"
    );
    assert_eq!(
        <F7 as FiniteField>::from_str("7").expect("valid"),
        F7::zero()
    );

    let p127 = "170141183460469231731687303715884105727";
    assert_eq!(
        <F127 as FiniteField>::from_str(p127).expect("valid"),
        F127::zero()
    );
    assert_eq!(
        (-F127::one()).to_string(),
        "170141183460469231731687303715884105726"
    );
}

/// Root finding works over a narrow `PrimeFieldElement256`, whose order fits in a `u128`.
///
/// The wide fields exercise the multi-limb exponent; this exercises the same code path at a
/// width where the answer can be checked by trying every element.
#[test]
fn test_roots_over_a_tiny_prime_field_256() {
    use crate::{Polynomial, UnivariatePolynomial};

    // x^2 - 2 over GF(7): 3^2 = 2 and 4^2 = 2, so the roots are 3 and 4.
    let f = UnivariatePolynomial::<F7>::new(&[F7::zero() - F7::new(2), F7::zero(), F7::one()]);
    let mut rng = StdRng::seed_from_u64(36);
    let mut found: Vec<u64> = crate::roots(&f, &mut rng)
        .into_iter()
        .map(|r| r.canonical_limbs()[0])
        .collect();
    found.sort_unstable();
    assert_eq!(found, vec![3, 4]);

    // Cross-checked by evaluating at every element of the field.
    let by_evaluation: Vec<u64> = (0u64..7)
        .filter(|&c| f.eval(&F7::new(c)).is_zero())
        .collect();
    assert_eq!(found, by_evaluation);
}

// === the 68-bit Proth prime, which replaced the removed 128-bit field ===
//
// `PrimeFieldElement128` was deprecated in favour of this type (#163) and removed in #1719.
// These three tests pin that the replacement serves the one modulus the 128-bit field was
// declared for: the modulus, agreement with an independent implementation (`ark-ff`, where the
// removed type used to stand), and the two-adic structure that was the sole argument for
// keeping a 68-bit field at all.

/// The migration target is the same prime the removed 128-bit alias was declared over.
#[test]
fn test_the_proth_68_modulus_is_three_times_two_to_the_66_plus_one() {
    // 3*2^66 + 1 = 12*2^64 + 1, so the limbs are exactly [1, 12, 0, 0].
    assert_eq!(Proth68FrModulus::MODULUS, [1, 12, 0, 0]);
    assert_eq!(
        Proth68Fr::order_u128(),
        Some(221_360_928_884_514_619_393u128)
    );
    assert_eq!(3 * (1u128 << 66) + 1, 221_360_928_884_514_619_393u128);

    // Two limbs, so it exercises the narrow-modulus paths rather than the 4-limb ones.
    assert_eq!(Proth68Fr::order_limbs().len(), 2);
}

/// Arithmetic over the 2-limb Proth prime agrees with the oracle on every field operation.
#[test]
fn test_proth_68_arithmetic_agrees_with_the_oracle() {
    fn ours(a: ArkProth68Fr) -> Proth68Fr {
        let [low, high] = a.into_bigint().0;
        Proth68Fr::from_canonical_limbs([low, high, 0, 0]).expect("reduced")
    }

    let mut rng = StdRng::seed_from_u64(163);
    for case in 0..500 {
        let a = ArkProth68Fr::from_le_bytes_mod_order(&random_bytes(&mut rng));
        let b = ArkProth68Fr::from_le_bytes_mod_order(&random_bytes(&mut rng));
        let (za, zb) = (ours(a), ours(b));

        assert_eq!(ours(a + b), za + zb, "add, case {case}");
        assert_eq!(ours(a - b), za - zb, "sub, case {case}");
        assert_eq!(ours(a * b), za * zb, "mul, case {case}");
        if let Some(inverse) = a.inverse() {
            assert_eq!(ours(inverse), za.inverse(), "inverse, case {case}");
            assert_eq!(ours(b / a), zb / za, "div, case {case}");
        }
    }
}

/// The migration target serves the two-adic structure that justified a 68-bit field.
///
/// `two_adicity` is a property of the order, not of the backing width, so an NTT-friendly
/// prime in the 68-127 bit range was the only candidate caller #163 identified. A 256-bit
/// backing serves it: p - 1 = 3*2^66, and a root of unity of each order has that exact order.
#[test]
fn test_proth_68_serves_its_two_adic_orders() {
    assert_eq!(Proth68Fr::two_adicity(), 66);

    // 2^log_n as little-endian limbs, which is how orders above 2^64 have to be expressed.
    fn two_to_the(log_n: u32) -> Vec<u64> {
        if log_n < 64 {
            vec![1u64 << log_n]
        } else {
            vec![0, 1u64 << (log_n - 64)]
        }
    }

    let mut rng = StdRng::seed_from_u64(1663);
    for log_n in [1u32, 2, 8, 32, 63, 64, 65, 66] {
        let w: Proth68Fr = crate::fields::two_adic::two_adic_root_of_unity(log_n, &mut rng);

        // Order exactly 2^log_n: w^(2^log_n) = 1 and w^(2^(log_n-1)) != 1, which for a
        // power-of-two order is the whole condition — every proper divisor divides the half.
        assert!(
            w.pow_limbs(&two_to_the(log_n)).is_one(),
            "w^(2^{log_n}) should be 1"
        );
        assert!(
            !w.pow_limbs(&two_to_the(log_n - 1)).is_one(),
            "w^(2^{log_n} / 2) should not be 1"
        );
    }

    // `root_of_unity` takes `n: u64`, so it reaches the orders up to 2^63 only; the two-adic
    // constructor above is what serves 2^64 through 2^66.
    let mut rng = StdRng::seed_from_u64(1664);
    let w = Proth68Fr::root_of_unity(1u64 << 32, &mut rng);
    assert!(w.pow_limbs(&two_to_the(32)).is_one());
    assert!(!w.pow_limbs(&two_to_the(31)).is_one());
}

/// `root_of_unity`'s `n: u64` reaches order 2^63 exactly and no higher; 2^64 needs `log_n`.
#[test]
fn test_the_u64_order_ceiling_of_root_of_unity() {
    // 2^log_n as little-endian limbs. No `u64` holds 2^64, which is the ceiling itself.
    fn two_to_the(log_n: u32) -> Vec<u64> {
        if log_n < 64 {
            vec![1u64 << log_n]
        } else {
            vec![0, 1u64 << (log_n - 64)]
        }
    }

    // 2^63 is the largest power of two a u64 names, so it is the largest order `n: u64` can
    // ask for. Proth68Fr's two-adicity is 66, so the root exists and the call must succeed.
    let mut rng = StdRng::seed_from_u64(487);
    let w = Proth68Fr::root_of_unity(1u64 << 63, &mut rng);
    assert!(
        w.pow_limbs(&two_to_the(63)).is_one(),
        "w^(2^63) should be 1"
    );
    assert!(
        !w.pow_limbs(&two_to_the(62)).is_one(),
        "w^(2^62) should not be 1"
    );

    // One order higher exists over this field but is unnameable in a u64, so the two-adic
    // constructor is the only route to it. Exactness is checked limb-wise for the same reason.
    let w64 = Proth68Fr::two_adic_root_of_unity(64, &mut rng);
    assert!(
        w64.pow_limbs(&two_to_the(64)).is_one(),
        "w^(2^64) should be 1"
    );
    assert!(
        !w64.pow_limbs(&two_to_the(63)).is_one(),
        "w^(2^63) should not be 1"
    );

    // The ceiling is a property of the parameter type, not of the field: 2^63 is the top bit,
    // so no `u64` argument to `root_of_unity` can name the order one doubling above it.
    assert_eq!((1u64 << 63).leading_zeros(), 0);
    assert!((1u64 << 63).checked_mul(2).is_none());
}

/// Times inversion three ways on the same 4096 operands: `ark-ff`, the shipped route, and the
/// binary inverse it replaced over these fields (#1366). Reports the best of seven rounds, in
/// ns per inversion. Ignored because it is a measurement, not a test; run it with
/// `cargo test --release --lib time_inverse_against_the_oracle -- --ignored --nocapture`.
#[test]
#[ignore]
fn time_inverse_against_the_oracle() {
    fn time<F: Fn()>(rounds: usize, per_round: f64, body: F) -> f64 {
        (0..rounds)
            .map(|_| {
                let start = std::time::Instant::now();
                body();
                start.elapsed().as_nanos() as f64 / per_round
            })
            .fold(f64::MAX, f64::min)
    }

    fn compare<M, O>(name: &str)
    where
        M: PrimeModulus256,
        O: PrimeField<BigInt = ark_ff::BigInt<4>>,
    {
        type Z<M> = PrimeFieldElement256<M>;
        let mut rng = StdRng::seed_from_u64(5);
        let oracle: Vec<O> = (0..4096)
            .map(|_| O::from_le_bytes_mod_order(&random_bytes(&mut rng)))
            .filter(|a| !a.is_zero())
            .collect();
        let ours: Vec<Z<M>> = oracle.iter().map(|&a| from_oracle(a)).collect();
        const REPEATS: usize = 50;
        let per_round = (REPEATS * oracle.len()) as f64;

        let ark = time(7, per_round, || {
            for _ in 0..REPEATS {
                for a in &oracle {
                    black_box(black_box(a).inverse());
                }
            }
        });
        let shipped = time(7, per_round, || {
            for _ in 0..REPEATS {
                for a in &ours {
                    black_box(black_box(a).inverse());
                }
            }
        });
        let binary = time(7, per_round, || {
            for _ in 0..REPEATS {
                for a in &ours {
                    black_box(montgomery_256::inverse(
                        &black_box(a).value,
                        &M::MODULUS,
                        &Z::<M>::R_SQUARED,
                    ));
                }
            }
        });
        println!("{name}: ark-ff {ark:.0} ns, shipped {shipped:.0} ns, binary {binary:.0} ns");
    }

    compare::<Bn254FrModulus, ArkBn254Fr>("BN254 Fr");
    compare::<Bls12_381FrModulus, ArkBls12_381Fr>("BLS12-381 Fr");
}

// === the #1369 fields ===
//
// Oracles declared from the same decimal strings as the constants above. The generators are
// the ones the arkworks curve crates publish; `MontConfig` requires one and nothing here uses it.

#[derive(MontConfig)]
#[modulus = "21888242871839275222246405745257275088696311157297823662689037894645226208583"]
#[generator = "3"]
struct ArkBn254FqConfig;
type ArkBn254Fq = Fp256<MontBackend<ArkBn254FqConfig, 4>>;

#[derive(MontConfig)]
#[modulus = "8444461749428370424248824938781546531375899335154063827935233455917409239041"]
#[generator = "22"]
struct ArkBls12_377FrConfig;
type ArkBls12_377Fr = Fp256<MontBackend<ArkBls12_377FrConfig, 4>>;

#[derive(MontConfig)]
#[modulus = "28948022309329048855892746252171976963363056481941647379679742748393362948097"]
#[generator = "5"]
struct ArkPallasFrConfig;
type ArkPallasFr = Fp256<MontBackend<ArkPallasFrConfig, 4>>;

#[derive(MontConfig)]
#[modulus = "28948022309329048855892746252171976963363056481941560715954676764349967630337"]
#[generator = "5"]
struct ArkVestaFrConfig;
type ArkVestaFr = Fp256<MontBackend<ArkVestaFrConfig, 4>>;

#[derive(MontConfig)]
#[modulus = "115792089237316195423570985008687907853269984665640564039457584007908834671663"]
#[generator = "3"]
struct ArkSecp256k1FqConfig;
type ArkSecp256k1Fq = Fp256<MontBackend<ArkSecp256k1FqConfig, 4>>;

#[derive(MontConfig)]
#[modulus = "115792089237316195423570985008687907852837564279074904382605163141518161494337"]
#[generator = "7"]
struct ArkSecp256k1FrConfig;
type ArkSecp256k1Fr = Fp256<MontBackend<ArkSecp256k1FrConfig, 4>>;

#[derive(MontConfig)]
#[modulus = "57896044618658097711785492504343953926634992332820282019728792003956564819949"]
#[generator = "2"]
struct ArkCurve25519FqConfig;
type ArkCurve25519Fq = Fp256<MontBackend<ArkCurve25519FqConfig, 4>>;

#[derive(MontConfig)]
#[modulus = "7237005577332262213973186563042994240857116359379907606001950938285454250989"]
#[generator = "2"]
struct ArkCurve25519FrConfig;
type ArkCurve25519Fr = Fp256<MontBackend<ArkCurve25519FrConfig, 4>>;

/// One declared field against its published decimal, its bit width and its oracle, then its
/// arithmetic against that oracle and squaring against multiplication.
///
/// The limbs are checked against the decimal without the oracle, and the oracle's modulus
/// against the limbs, so agreement on arithmetic is agreement over the published field.
fn declared_field_is_the_published_one<M, O>(decimal: &str, bits: u32, seed: u64)
where
    M: PrimeModulus256,
    O: PrimeField<BigInt = ark_ff::BigInt<4>>,
{
    let parsed = BigUInt::from_dec_str(decimal).expect("valid decimal");
    assert_eq!(
        limbs_from_big_uint(&parsed),
        M::MODULUS,
        "limbs of {decimal}"
    );
    assert_eq!(
        256 - M::MODULUS[LIMBS - 1].leading_zeros(),
        bits,
        "bit width of {decimal}"
    );
    assert_eq!(O::MODULUS.0, M::MODULUS, "the oracle's modulus");

    agrees_with_oracle::<M, O>(seed, 5_000);
    square_agrees_with_mul::<M>(seed + 1, 5_000);
}

#[test]
fn test_bn254_fq_is_the_published_field() {
    declared_field_is_the_published_one::<Bn254FqModulus, ArkBn254Fq>(
        BN254_FQ_MODULUS_DECIMAL,
        254,
        13_690,
    );
}

#[test]
fn test_bls12_377_fr_is_the_published_field() {
    declared_field_is_the_published_one::<Bls12_377FrModulus, ArkBls12_377Fr>(
        BLS12_377_FR_MODULUS_DECIMAL,
        253,
        13_691,
    );
}

#[test]
fn test_pallas_fr_is_the_published_field() {
    declared_field_is_the_published_one::<PallasFrModulus, ArkPallasFr>(
        PALLAS_FR_MODULUS_DECIMAL,
        255,
        13_692,
    );
}

#[test]
fn test_vesta_fr_is_the_published_field() {
    declared_field_is_the_published_one::<VestaFrModulus, ArkVestaFr>(
        VESTA_FR_MODULUS_DECIMAL,
        255,
        13_693,
    );
}

#[test]
fn test_secp256k1_fq_is_the_published_field() {
    declared_field_is_the_published_one::<Secp256k1FqModulus, ArkSecp256k1Fq>(
        SECP256K1_FQ_MODULUS_DECIMAL,
        256,
        13_694,
    );
}

#[test]
fn test_secp256k1_fr_is_the_published_field() {
    declared_field_is_the_published_one::<Secp256k1FrModulus, ArkSecp256k1Fr>(
        SECP256K1_FR_MODULUS_DECIMAL,
        256,
        13_695,
    );
}

#[test]
fn test_curve25519_fq_is_the_published_field() {
    declared_field_is_the_published_one::<Curve25519FqModulus, ArkCurve25519Fq>(
        CURVE25519_FQ_MODULUS_DECIMAL,
        255,
        13_696,
    );
}

#[test]
fn test_curve25519_fr_is_the_published_field() {
    declared_field_is_the_published_one::<Curve25519FrModulus, ArkCurve25519Fr>(
        CURVE25519_FR_MODULUS_DECIMAL,
        253,
        13_697,
    );
}

/// Pallas and Vesta form a cycle: each curve's base field is the other's scalar field.
#[test]
fn test_pallas_and_vesta_base_fields_are_each_others_scalar_fields() {
    assert_eq!(PallasFq::order_limbs(), VestaFr::order_limbs());
    assert_eq!(VestaFq::order_limbs(), PallasFr::order_limbs());
    assert_ne!(PallasFr::order_limbs(), VestaFr::order_limbs());
}

/// The edge residues a full-width modulus reaches: an input whose top limb is all ones
/// reduces, `p - 1` doubles to `p - 2` through the carry out of the top limb, and `-1` squares
/// to one. A 254-bit modulus leaves two spare bits, so none of these carries happen there.
#[test]
fn test_a_full_width_modulus_carries_out_of_the_top_limb() {
    let minus_one = -Secp256k1Fq::one();
    let mut p_minus_two = Secp256k1FqModulus::MODULUS;
    p_minus_two[0] -= 2;
    assert_eq!((minus_one + minus_one).canonical_limbs(), p_minus_two);
    assert!((minus_one * minus_one).is_one());
    assert!(minus_one.square().is_one());

    let reduced = Secp256k1Fq::from_limbs_reduced([u64::MAX; LIMBS]);
    // 2^256 - 1 - p = 2^32 + 976.
    assert_eq!(reduced.canonical_limbs(), [(1 << 32) + 976, 0, 0, 0]);
    assert!(Secp256k1Fq::from_canonical_limbs([u64::MAX; LIMBS]).is_none());
}
