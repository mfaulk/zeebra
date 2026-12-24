//! Prime fields of 254- to 256-bit order, for the scalar fields of the pairing-friendly curves.
//!
//! Elements are held in Montgomery form; see [`montgomery_256`](super::montgomery_256) for the
//! representation and for why the crate's existing wide-integer operations are not used.
//!
//! The modulus arrives through the [`PrimeModulus256`] trait rather than as a const generic,
//! because a const generic parameter cannot be 256 bits wide. That is the same device
//! [`IrreduciblePolynomial`](super::extension_field::IrreduciblePolynomial) already uses to carry
//! an extension field's modulus.

use super::{montgomery_256, wide_prime_field::wide_prime_field};

wide_prime_field!(PrimeModulus256, PrimeFieldElement256, montgomery_256, 32);

impl<M: PrimeModulus256> PrimeFieldElement256<M> {
    /// Whether inversion takes [`montgomery_256::batched_inverse`]: true for a modulus of 226 to
    /// 255 bits. A narrower one, and a full 256-bit one such as secp256k1's, keeps the binary
    /// inverse.
    const BATCHED_INVERSE: bool = montgomery_256::batched_inverse_applies(&M::MODULUS);

    /// The batched inverse's correction factors, computed at compile time.
    const INVERSE_CORRECTIONS: [[u64; LIMBS]; montgomery_256::BATCHES + 1] =
        montgomery_256::batched_inverse_corrections(&M::MODULUS);

    #[inline]
    fn inverse_value(&self) -> [u64; LIMBS] {
        if Self::BATCHED_INVERSE {
            montgomery_256::batched_inverse(
                &self.value,
                &M::MODULUS,
                Self::P_PRIME,
                &Self::INVERSE_CORRECTIONS,
            )
        } else {
            montgomery_256::inverse(&self.value, &M::MODULUS, &Self::R_SQUARED)
        }
    }

    /// [`FiniteField::montgomery_representation`]: the stored limbs, whatever the modulus.
    #[inline]
    fn stored_limbs() -> Option<super::MontgomeryRepresentation<Self>> {
        Some(super::MontgomeryRepresentation {
            modulus: M::MODULUS,
            limbs: |x| x.value,
            element: |value| {
                debug_assert!(montgomery_256::less_than(&value, &M::MODULUS));
                Self {
                    value,
                    modulus: PhantomData,
                }
            },
        })
    }
}

// === the target fields ===

/// The scalar field modulus of the BN254 curve, 254 bits.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct Bn254FrModulus;

impl PrimeModulus256 for Bn254FrModulus {
    // 21888242871839275222246405745257275088548364400416034343698204186575808495617,
    // checked against the decimal form in this module's tests.
    const MODULUS: [u64; LIMBS] = [
        0x43e1f593f0000001,
        0x2833e84879b97091,
        0xb85045b68181585d,
        0x30644e72e131a029,
    ];
}

/// The scalar field modulus of the BLS12-381 curve, 255 bits.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct Bls12_381FrModulus;

impl PrimeModulus256 for Bls12_381FrModulus {
    // 52435875175126190479447740508185965837690552500527637822603658699938581184513
    const MODULUS: [u64; LIMBS] = [
        0xffffffff00000001,
        0x53bda402fffe5bfe,
        0x3339d80809a1d805,
        0x73eda753299d7d48,
    ];
}

/// The Proth prime 3*2^66 + 1 = 221360928884514619393, 68 bits.
///
/// Occupies the low two limbs, which is the whole point: a modulus between 2^64 and 2^128 is
/// served here, with no field type of its own.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct Proth68FrModulus;

impl PrimeModulus256 for Proth68FrModulus {
    // 3*2^66 + 1 = 12*2^64 + 1, checked against its decimal and its two-adicity in the tests.
    const MODULUS: [u64; LIMBS] = [1, 12, 0, 0];
}

/// The BN254 curve's scalar field, of 254-bit prime order.
pub type Bn254Fr = PrimeFieldElement256<Bn254FrModulus>;

/// The field of order 3*2^66 + 1, the NTT-friendly 68-bit prime of two-adicity 66.
///
/// The replacement for `Zp221360928884514619393`, the same field over a `u128` that reduced by
/// software long division and was removed in #1719. Same modulus, same arithmetic, and
/// multiplication and inversion are faster by the factors recorded in
/// `docs/guide/finite-fields.md`'s field table.
pub type Proth68Fr = PrimeFieldElement256<Proth68FrModulus>;

/// The BLS12-381 curve's scalar field, of 255-bit prime order.
pub type Bls12_381Fr = PrimeFieldElement256<Bls12_381FrModulus>;

/// BN254's scalar field modulus in decimal, as published.
///
/// Public so that a caller can check the limbs this crate compiled in against the value they
/// expect, which is what `test_bn254_modulus_limbs_match_the_published_decimal` does.
pub const BN254_FR_MODULUS_DECIMAL: &str =
    "21888242871839275222246405745257275088548364400416034343698204186575808495617";

/// BLS12-381's scalar field modulus in decimal, as published.
pub const BLS12_381_FR_MODULUS_DECIMAL: &str =
    "52435875175126190479447740508185965837690552500527637822603658699938581184513";

// === fields that hash functions and circuits are instantiated over (#1369) ===
//
// Each is one modulus declaration on the same four-limb backend. The limbs are checked against
// the decimal constant beside them, and the arithmetic against an `ark-ff` oracle declared from
// that decimal, in this module's tests.

/// The BN254 curve's base field modulus, 254 bits: the scalar field of Grumpkin.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct Bn254FqModulus;

impl PrimeModulus256 for Bn254FqModulus {
    const MODULUS: [u64; LIMBS] = [
        0x3c208c16d87cfd47,
        0x97816a916871ca8d,
        0xb85045b68181585d,
        0x30644e72e131a029,
    ];
}

/// The BLS12-377 curve's scalar field modulus, 253 bits, of two-adicity 47.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct Bls12_377FrModulus;

impl PrimeModulus256 for Bls12_377FrModulus {
    const MODULUS: [u64; LIMBS] = [
        0x0a11800000000001,
        0x59aa76fed0000001,
        0x60b44d1e5c37b001,
        0x12ab655e9a2ca556,
    ];
}

/// The Pallas curve's scalar field modulus, 255 bits, which is also Vesta's base field.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct PallasFrModulus;

impl PrimeModulus256 for PallasFrModulus {
    // 2^254 + 45560315531506369815346746415080538113. Its third limb is zero.
    const MODULUS: [u64; LIMBS] = [
        0x8c46eb2100000001,
        0x224698fc0994a8dd,
        0,
        0x4000000000000000,
    ];
}

/// The Vesta curve's scalar field modulus, 255 bits, which is also Pallas' base field.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct VestaFrModulus;

impl PrimeModulus256 for VestaFrModulus {
    // 2^254 + 45560315531419706090280762371685220353. Its third limb is zero.
    const MODULUS: [u64; LIMBS] = [
        0x992d30ed00000001,
        0x224698fc094cf91b,
        0,
        0x4000000000000000,
    ];
}

/// The secp256k1 curve's base field modulus, 2^256 - 2^32 - 977.
///
/// A full 256 bits, with no spare bit in the top limb, which is the one structural case the
/// pairing-curve fields did not exercise.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct Secp256k1FqModulus;

impl PrimeModulus256 for Secp256k1FqModulus {
    const MODULUS: [u64; LIMBS] = [
        0xfffffffefffffc2f,
        0xffffffffffffffff,
        0xffffffffffffffff,
        0xffffffffffffffff,
    ];
}

/// The secp256k1 curve's scalar field modulus (the group order), a full 256 bits.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct Secp256k1FrModulus;

impl PrimeModulus256 for Secp256k1FrModulus {
    const MODULUS: [u64; LIMBS] = [
        0xbfd25e8cd0364141,
        0xbaaedce6af48a03b,
        0xfffffffffffffffe,
        0xffffffffffffffff,
    ];
}

/// The base field modulus of Curve25519 and Ed25519, 2^255 - 19.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct Curve25519FqModulus;

impl PrimeModulus256 for Curve25519FqModulus {
    const MODULUS: [u64; LIMBS] = [
        0xffffffffffffffed,
        0xffffffffffffffff,
        0xffffffffffffffff,
        0x7fffffffffffffff,
    ];
}

/// The scalar field modulus of Curve25519 and Ed25519, 2^252 + 27742317777372353535851937790883648493.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct Curve25519FrModulus;

impl PrimeModulus256 for Curve25519FrModulus {
    const MODULUS: [u64; LIMBS] = [
        0x5812631a5cf5d3ed,
        0x14def9dea2f79cd6,
        0,
        0x1000000000000000,
    ];
}

/// The BN254 curve's base field, of 254-bit prime order. Grumpkin's scalar field.
pub type Bn254Fq = PrimeFieldElement256<Bn254FqModulus>;

/// The BLS12-377 curve's scalar field, of 253-bit prime order and two-adicity 47.
pub type Bls12_377Fr = PrimeFieldElement256<Bls12_377FrModulus>;

/// The Pallas curve's scalar field, of 255-bit prime order and two-adicity 32.
pub type PallasFr = PrimeFieldElement256<PallasFrModulus>;

/// The Vesta curve's scalar field, of 255-bit prime order and two-adicity 32.
pub type VestaFr = PrimeFieldElement256<VestaFrModulus>;

/// The Pallas curve's base field: the same type as [`VestaFr`], since the two curves form a cycle.
pub type PallasFq = VestaFr;

/// The Vesta curve's base field: the same type as [`PallasFr`], since the two curves form a cycle.
pub type VestaFq = PallasFr;

/// The secp256k1 curve's base field, of order 2^256 - 2^32 - 977.
pub type Secp256k1Fq = PrimeFieldElement256<Secp256k1FqModulus>;

/// The secp256k1 curve's scalar field, of 256-bit prime order.
pub type Secp256k1Fr = PrimeFieldElement256<Secp256k1FrModulus>;

/// The base field of Curve25519 and Ed25519, of order 2^255 - 19.
pub type Curve25519Fq = PrimeFieldElement256<Curve25519FqModulus>;

/// The scalar field of Curve25519 and Ed25519, of 253-bit prime order.
pub type Curve25519Fr = PrimeFieldElement256<Curve25519FrModulus>;

/// BN254's base field modulus in decimal, as published.
pub const BN254_FQ_MODULUS_DECIMAL: &str =
    "21888242871839275222246405745257275088696311157297823662689037894645226208583";

/// BLS12-377's scalar field modulus in decimal, as published.
pub const BLS12_377_FR_MODULUS_DECIMAL: &str =
    "8444461749428370424248824938781546531375899335154063827935233455917409239041";

/// Pallas' scalar field modulus (Vesta's base field) in decimal, as published.
pub const PALLAS_FR_MODULUS_DECIMAL: &str =
    "28948022309329048855892746252171976963363056481941647379679742748393362948097";

/// Vesta's scalar field modulus (Pallas' base field) in decimal, as published.
pub const VESTA_FR_MODULUS_DECIMAL: &str =
    "28948022309329048855892746252171976963363056481941560715954676764349967630337";

/// secp256k1's base field modulus in decimal, as published.
pub const SECP256K1_FQ_MODULUS_DECIMAL: &str =
    "115792089237316195423570985008687907853269984665640564039457584007908834671663";

/// secp256k1's scalar field modulus in decimal, as published.
pub const SECP256K1_FR_MODULUS_DECIMAL: &str =
    "115792089237316195423570985008687907852837564279074904382605163141518161494337";

/// Curve25519's base field modulus in decimal, as published.
pub const CURVE25519_FQ_MODULUS_DECIMAL: &str =
    "57896044618658097711785492504343953926634992332820282019728792003956564819949";

/// Curve25519's scalar field modulus in decimal, as published.
pub const CURVE25519_FR_MODULUS_DECIMAL: &str =
    "7237005577332262213973186563042994240857116359379907606001950938285454250989";

#[cfg(test)]
// `ark_ff::MontConfig` expands to a check of ark-ff's own `asm` feature, which is not a feature
// of this crate. The derive is only used by the test oracle.
#[allow(unexpected_cfgs)]
mod tests;
