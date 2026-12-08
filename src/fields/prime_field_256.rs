//! Prime fields of 254- to 256-bit order, for the scalar fields of the pairing-friendly curves.
//!
//! Elements are held in Montgomery form; see [`montgomery_256`](super::montgomery_256) for the
//! representation and for why the crate's existing wide-integer operations are not used.
//!
//! The modulus arrives through the [`PrimeModulus256`] trait rather than as a const generic,
//! because a const generic parameter cannot be 256 bits wide. That is the same device
//! [`IrreduciblePolynomial`](super::extension_field::IrreduciblePolynomial) already uses to carry
//! an extension field's modulus.

use std::{
    fmt::{Debug, Display, Formatter},
    hash::{Hash, Hasher},
    marker::PhantomData,
    ops,
};

#[cfg(any(test, feature = "proptest"))]
use proptest::{
    prelude::{any, Arbitrary},
    strategy::{BoxedStrategy, Strategy},
};
use rand::{CryptoRng, RngCore};
use serde::{
    de::{self, SeqAccess, Visitor},
    ser::{SerializeTuple, Serializer},
    Deserialize, Deserializer, Serialize,
};

use crate::{
    fields::{
        montgomery_256::{self, LIMBS},
        trim_limbs, KnownOrder, RootOfUnityError,
    },
    identities::{One, Zero},
    impl_add_variants, impl_div_variants, impl_mul_variants, impl_sub_variants,
    integers::big_uint::BigUInt,
    FiniteField, ParseFieldElementError, Ring,
};

/// A prime modulus of at most 256 bits.
///
/// # Correctness
/// `MODULUS` must be an odd prime. Oddness is what makes `R = 2^256` invertible modulo p, and the
/// whole representation rests on it; a composite modulus yields a ring with zero divisors in which
/// [`FiniteField::inverse`] returns a silently wrong value for the non-units.
pub trait PrimeModulus256:
    Copy + Clone + Debug + Eq + PartialEq + Hash + Send + Sync + 'static
{
    /// p, as little-endian 64-bit limbs.
    const MODULUS: [u64; LIMBS];
}

/// Element of the prime field of order `M::MODULUS`.
pub struct PrimeFieldElement256<M: PrimeModulus256> {
    /// `a * R mod p`, with `R = 2^256`.
    ///
    /// Private so that neither the reduced-residue invariant nor the choice of representation can
    /// be broken from outside: every operation here assumes the stored value is below p. Equality
    /// and hashing key on it, which is sound because the Montgomery map is a bijection on `[0,p)`,
    /// so two elements agree in one representation exactly when they agree in the other.
    value: [u64; LIMBS],
    modulus: PhantomData<M>,
}

// The impls below are written out rather than derived: a derive would bound the modulus marker
// type M by each trait, even though M appears only in a `PhantomData`.

impl<M: PrimeModulus256> Clone for PrimeFieldElement256<M> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<M: PrimeModulus256> Copy for PrimeFieldElement256<M> {}

impl<M: PrimeModulus256> PartialEq for PrimeFieldElement256<M> {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}

impl<M: PrimeModulus256> Eq for PrimeFieldElement256<M> {}

impl<M: PrimeModulus256> Hash for PrimeFieldElement256<M> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.value.hash(state);
    }
}

impl<M: PrimeModulus256> Debug for PrimeFieldElement256<M> {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        // The canonical residue, not the stored limbs: a Montgomery representative is not a
        // number anyone wants to read in a test failure.
        write!(f, "{}", self.to_big_uint())
    }
}

impl<M: PrimeModulus256> Display for PrimeFieldElement256<M> {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.to_big_uint())
    }
}

impl<M: PrimeModulus256> Default for PrimeFieldElement256<M> {
    fn default() -> Self {
        Self::ZERO
    }
}

impl<M: PrimeModulus256> PrimeFieldElement256<M> {
    /// `-p^{-1} mod 2^64`.
    const P_PRIME: u64 = montgomery_256::n_prime(M::MODULUS[0]);

    /// `R mod p`, which is the Montgomery representative of one.
    const R: [u64; LIMBS] = montgomery_256::power_of_two_mod_p(256, &M::MODULUS);

    /// `R^2 mod p`, which converts a canonical residue into Montgomery form by one multiplication.
    const R_SQUARED: [u64; LIMBS] = montgomery_256::power_of_two_mod_p(512, &M::MODULUS);

    /// The order q = p, as limbs. See [`KnownOrder::order_limbs`].
    const ORDER_LIMBS: [u64; LIMBS] = M::MODULUS;

    /// The index of the modulus' highest nonzero limb.
    ///
    /// Four for the two provided fields, lower for a narrower modulus. Anything that derives a
    /// bit width from the modulus must go through this rather than assume `LIMBS - 1`.
    const TOP_LIMB: usize = montgomery_256::highest_occupied_limb(&M::MODULUS);

    /// Whether inversion takes [`montgomery_256::batched_inverse`]: true for a modulus of 226 to
    /// 255 bits. A narrower one, and a full 256-bit one such as secp256k1's, keeps the binary
    /// inverse.
    const BATCHED_INVERSE: bool = montgomery_256::batched_inverse_applies(&M::MODULUS);

    /// The batched inverse's correction factors, computed at compile time.
    const INVERSE_CORRECTIONS: [[u64; LIMBS]; montgomery_256::BATCHES + 1] =
        montgomery_256::batched_inverse_corrections(&M::MODULUS);

    /// The element whose canonical residue is `limbs`, or `None` if `limbs` is not reduced.
    ///
    /// Rejecting rather than reducing: a value outside `[0,p)` did not come from this field, so it
    /// signals corruption or a mismatched modulus, and reinterpreting it silently would hide that.
    /// Use [`Self::from_limbs_reduced`] where reduction is what is wanted.
    pub fn from_canonical_limbs(limbs: [u64; LIMBS]) -> Option<Self> {
        if !montgomery_256::less_than(&limbs, &M::MODULUS) {
            return None;
        }
        Some(Self {
            value: montgomery_256::mul(&limbs, &Self::R_SQUARED, &M::MODULUS, Self::P_PRIME),
            modulus: PhantomData,
        })
    }

    /// The element congruent to `limbs` modulo p, reducing if necessary.
    ///
    /// Named for what it does, so that a caller cannot reach reduction by accident where
    /// [`Self::from_canonical_limbs`] was meant.
    pub fn from_limbs_reduced(limbs: [u64; LIMBS]) -> Self {
        let reduced = &BigUInt::new(&limbs) % &BigUInt::new(&M::MODULUS);
        Self::from_canonical_limbs(limbs_from_big_uint(&reduced))
            .expect("a remainder modulo p is reduced")
    }

    /// The element's canonical residue in `[0,p)`, as little-endian limbs.
    ///
    /// This is a Montgomery reduction rather than a field read, so a hot loop should hold field
    /// elements and convert at the boundary rather than call this per iteration.
    pub fn canonical_limbs(&self) -> [u64; LIMBS] {
        let one = [1u64, 0, 0, 0];
        montgomery_256::mul(&self.value, &one, &M::MODULUS, Self::P_PRIME)
    }

    /// The element's canonical residue in `[0,p)`.
    pub fn to_big_uint(&self) -> BigUInt {
        BigUInt::new(&self.canonical_limbs())
    }

    /// The canonical residue as 32 little-endian bytes.
    pub fn to_bytes_le(&self) -> [u8; 32] {
        let mut bytes = [0u8; 32];
        for (i, limb) in self.canonical_limbs().iter().enumerate() {
            bytes[i * 8..(i + 1) * 8].copy_from_slice(&limb.to_le_bytes());
        }
        bytes
    }

    /// The element encoded by 32 little-endian bytes, or `None` if they are not reduced.
    pub fn try_from_bytes_le(bytes: &[u8; 32]) -> Option<Self> {
        let mut limbs = [0u64; LIMBS];
        for (i, limb) in limbs.iter_mut().enumerate() {
            *limb = u64::from_le_bytes(bytes[i * 8..(i + 1) * 8].try_into().expect("eight bytes"));
        }
        Self::from_canonical_limbs(limbs)
    }
}

/// `value`'s limbs, zero-extended to the field's width.
///
/// `BigUInt` drops higher-order zero words, so a small residue has fewer than `LIMBS` of them.
fn limbs_from_big_uint(value: &BigUInt) -> [u64; LIMBS] {
    let words = value.as_le_words();
    assert!(words.len() <= LIMBS, "{value} is wider than {LIMBS} limbs");
    let mut limbs = [0u64; LIMBS];
    limbs[..words.len()].copy_from_slice(words);
    limbs
}

impl<M: PrimeModulus256> Zero for PrimeFieldElement256<M> {
    const ZERO: Self = Self {
        value: [0u64; LIMBS],
        modulus: PhantomData,
    };
}

impl<M: PrimeModulus256> One for PrimeFieldElement256<M> {
    // One is `R mod p` in this representation, not the limbs of the integer one.
    const ONE: Self = Self {
        value: Self::R,
        modulus: PhantomData,
    };
}

impl<M: PrimeModulus256> Ring for PrimeFieldElement256<M> {}

impl<M: PrimeModulus256> FiniteField for PrimeFieldElement256<M> {
    #[inline]
    fn square(&self) -> Self {
        Self {
            value: montgomery_256::square(&self.value, &M::MODULUS, Self::P_PRIME),
            modulus: PhantomData,
        }
    }

    fn concurrent_elimination() -> Option<crate::linalg::concurrent::Dispatch<Self>> {
        Some(crate::linalg::concurrent::Dispatch::new())
    }

    fn run_concurrent<J: crate::fields::ConcurrentJob<Self>>(job: J) -> Result<J::Output, J> {
        Ok(job.run())
    }

    fn new(val: u64) -> Self {
        let limbs = [val, 0, 0, 0];
        match Self::from_canonical_limbs(limbs) {
            // The usual case: a u64 cannot reach a modulus of more than one limb.
            Some(element) => element,
            // A modulus small enough for a u64 to pass it needs real reduction. `new` is a
            // constructor from a small integer and not on any hot path, so the `BigUInt`
            // remainder is acceptable here.
            None => Self::from_limbs_reduced(limbs),
        }
    }

    fn from_str(value: &str) -> Result<Self, ParseFieldElementError> {
        let parsed = BigUInt::from_dec_str(value)?;
        let residue = &parsed % &BigUInt::new(&M::MODULUS);
        Ok(Self::from_canonical_limbs(limbs_from_big_uint(&residue))
            .expect("a remainder modulo p is reduced"))
    }

    fn random<R: RngCore + CryptoRng>(rng: &mut R) -> Self {
        // Rejection sampling, masked down to the bit width of p so that fewer than half of all
        // draws are rejected. Reducing a uniform 256-bit integer modulo a 254-bit prime would
        // favour the low residues instead.
        //
        // The mask comes from the highest *occupied* limb, and the limbs above it are left zero.
        // Taking it from `MODULUS[LIMBS - 1]` unconditionally would shift by 64 for any modulus
        // below 2^192 — an overflowing shift — and would draw into limbs the modulus cannot
        // reach, so every draw would be rejected and the loop would not terminate.
        let top = Self::TOP_LIMB;
        let mask = u64::MAX >> M::MODULUS[top].leading_zeros();

        loop {
            let mut limbs = [0u64; LIMBS];
            for limb in limbs.iter_mut().take(top + 1) {
                *limb = rng.next_u64();
            }
            limbs[top] &= mask;

            if let Some(element) = Self::from_canonical_limbs(limbs) {
                return element;
            }
        }
    }

    fn transform_root_of_unity(log_n: u32) -> Option<Self> {
        crate::fields::two_adic::deterministic_two_adic_root(log_n)
    }

    fn inverse(&self) -> Self {
        let value = if Self::BATCHED_INVERSE {
            montgomery_256::batched_inverse(
                &self.value,
                &M::MODULUS,
                Self::P_PRIME,
                &Self::INVERSE_CORRECTIONS,
            )
        } else {
            montgomery_256::inverse(&self.value, &M::MODULUS, &Self::R_SQUARED)
        };
        Self {
            value,
            modulus: PhantomData,
        }
    }
}

impl<M: PrimeModulus256> KnownOrder for PrimeFieldElement256<M> {
    fn order_limbs() -> &'static [u64] {
        trim_limbs(&Self::ORDER_LIMBS)
    }

    fn characteristic_limbs() -> &'static [u64] {
        // Prime order, so q = p and k = 1.
        trim_limbs(&Self::ORDER_LIMBS)
    }

    /// No generator: [`RootOfUnityError::NoKnownGenerator`], rather than a search.
    ///
    /// The default searches by testing candidate orders against the prime factors of q - 1, which
    /// means factoring a 254-bit integer. That is not a computation this crate should start by
    /// accident, and no algorithm in it needs a generator of a field this large.
    fn try_primitive_element<R: RngCore + CryptoRng>(
        _rng: &mut R,
    ) -> Result<Self, RootOfUnityError> {
        Err(RootOfUnityError::NoKnownGenerator)
    }

    /// A primitive nth root of unity, for any n dividing `q - 1`.
    ///
    /// The default would factor `q - 1` to find a generator. Neither route here needs one: a
    /// power-of-two n takes the two-adic construction (see [`two_adic`](super::two_adic)), and
    /// any other n raises a random element to `(q-1)/n` and checks the order by factoring n
    /// alone (#1393). The second is what gives the two-adicity-1 fields roots beyond `-1`.
    ///
    /// `n: u64` still caps the nameable order at `2^63`, which bites over a modulus of
    /// two-adicity above 63 such as `Proth68Fr`'s `3*2^66 + 1`. Call
    /// [`try_two_adic_root_of_unity`](KnownOrder::try_two_adic_root_of_unity) with `log_n` for
    /// those orders; it is where this routes anyway.
    fn try_root_of_unity<R: RngCore + CryptoRng>(
        n: u64,
        rng: &mut R,
    ) -> Result<Self, RootOfUnityError> {
        if n == 0 {
            return Err(RootOfUnityError::OrderDoesNotDivide { n });
        }
        if !n.is_power_of_two() {
            return crate::fields::finite_field::root_of_unity_by_cofactor(n, rng);
        }
        Self::try_two_adic_root_of_unity(n.trailing_zeros(), rng)
    }
}

// === operators ===
//
// Borrowed/borrowed is the base case; `impl_*_variants!` derives the owned and mixed forms.

impl<M: PrimeModulus256> ops::Add<Self> for &PrimeFieldElement256<M> {
    type Output = PrimeFieldElement256<M>;

    fn add(self, rhs: Self) -> Self::Output {
        PrimeFieldElement256 {
            value: montgomery_256::add(&self.value, &rhs.value, &M::MODULUS),
            modulus: PhantomData,
        }
    }
}

impl_add_variants!([M: PrimeModulus256], PrimeFieldElement256<M>);

impl<M: PrimeModulus256> ops::Sub<Self> for &PrimeFieldElement256<M> {
    type Output = PrimeFieldElement256<M>;

    fn sub(self, rhs: Self) -> Self::Output {
        PrimeFieldElement256 {
            value: montgomery_256::sub(&self.value, &rhs.value, &M::MODULUS),
            modulus: PhantomData,
        }
    }
}

impl_sub_variants!([M: PrimeModulus256], PrimeFieldElement256<M>);

impl<M: PrimeModulus256> ops::Mul<Self> for &PrimeFieldElement256<M> {
    type Output = PrimeFieldElement256<M>;

    fn mul(self, rhs: Self) -> Self::Output {
        PrimeFieldElement256 {
            value: montgomery_256::mul(
                &self.value,
                &rhs.value,
                &M::MODULUS,
                PrimeFieldElement256::<M>::P_PRIME,
            ),
            modulus: PhantomData,
        }
    }
}

impl_mul_variants!([M: PrimeModulus256], PrimeFieldElement256<M>);

impl<M: PrimeModulus256> ops::Div<Self> for &PrimeFieldElement256<M> {
    type Output = PrimeFieldElement256<M>;

    fn div(self, rhs: Self) -> Self::Output {
        self * &rhs.inverse()
    }
}

impl_div_variants!([M: PrimeModulus256], PrimeFieldElement256<M>);

impl<M: PrimeModulus256> ops::Neg for PrimeFieldElement256<M> {
    type Output = Self;

    fn neg(self) -> Self::Output {
        Self::ZERO - self
    }
}

impl<M: PrimeModulus256> ops::Neg for &PrimeFieldElement256<M> {
    type Output = PrimeFieldElement256<M>;

    fn neg(self) -> Self::Output {
        PrimeFieldElement256::ZERO - self
    }
}

// === serialization ===
//
// The wire format is the canonical residue, so the Montgomery representation is invisible to a
// stored or transmitted element. Serializing the stored limbs instead would make the encoding
// depend on an internal choice and would not round-trip through any other implementation.

impl<M: PrimeModulus256> Serialize for PrimeFieldElement256<M> {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let mut tuple = serializer.serialize_tuple(LIMBS)?;
        for limb in &self.canonical_limbs() {
            tuple.serialize_element(limb)?;
        }
        tuple.end()
    }
}

/// Reads the canonical residue back into an element.
struct CanonicalLimbsVisitor<M: PrimeModulus256> {
    modulus: PhantomData<M>,
}

impl<'de, M: PrimeModulus256> Visitor<'de> for CanonicalLimbsVisitor<M> {
    type Value = PrimeFieldElement256<M>;

    fn expecting(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "{LIMBS} limbs of a reduced residue")
    }

    fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let mut limbs = [0u64; LIMBS];
        for (i, limb) in limbs.iter_mut().enumerate() {
            *limb = seq
                .next_element()?
                .ok_or_else(|| de::Error::invalid_length(i, &self))?;
        }
        // Rejected rather than reduced, for the reason given on `from_canonical_limbs`.
        PrimeFieldElement256::from_canonical_limbs(limbs).ok_or_else(|| {
            de::Error::custom(format!(
                "{} is not a reduced residue modulo {}",
                BigUInt::new(&limbs),
                BigUInt::new(&M::MODULUS)
            ))
        })
    }
}

impl<'de, M: PrimeModulus256> Deserialize<'de> for PrimeFieldElement256<M> {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_tuple(
            LIMBS,
            CanonicalLimbsVisitor::<M> {
                modulus: PhantomData,
            },
        )
    }
}

#[cfg(any(test, feature = "proptest"))]
impl<M: PrimeModulus256> Arbitrary for PrimeFieldElement256<M> {
    type Parameters = ();

    fn arbitrary_with(_args: Self::Parameters) -> Self::Strategy {
        // Reduced rather than rejected, so that every draw yields a value and the strategy
        // shrinks. Uniformity is `random`'s job; coverage is this one's.
        any::<[u64; LIMBS]>()
            .prop_map(Self::from_limbs_reduced)
            .boxed()
    }

    type Strategy = BoxedStrategy<Self>;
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
