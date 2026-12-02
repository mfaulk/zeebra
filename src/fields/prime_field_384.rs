//! Prime fields of up to 384 bits, for the base fields of the BLS12 curves (#1369).
//!
//! [`PrimeFieldElement256`](super::PrimeFieldElement256) at six limbs: the same Montgomery
//! representation, canonical encoding and refusals, with `R = 2^384`. Use the 4-limb type for any
//! modulus that fits it, since a 6-limb product costs more than twice as many limb products.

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
        montgomery_256,
        montgomery_384::{self, LIMBS},
        trim_limbs, KnownOrder, RootOfUnityError,
    },
    identities::{One, Zero},
    impl_add_variants, impl_div_variants, impl_mul_variants, impl_sub_variants,
    integers::big_uint::BigUInt,
    FiniteField, ParseFieldElementError, Ring,
};

/// A prime modulus of at most 384 bits.
///
/// # Correctness
/// `MODULUS` must be an odd prime. Oddness is what makes `R = 2^384` invertible modulo p, and the
/// whole representation rests on it; a composite modulus yields a ring with zero divisors in which
/// [`FiniteField::inverse`] returns a silently wrong value for the non-units.
pub trait PrimeModulus384:
    Copy + Clone + Debug + Eq + PartialEq + Hash + Send + Sync + 'static
{
    /// p, as little-endian 64-bit limbs.
    const MODULUS: [u64; LIMBS];
}

/// Element of the prime field of order `M::MODULUS`.
pub struct PrimeFieldElement384<M: PrimeModulus384> {
    /// `a * R mod p`, with `R = 2^384`.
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

impl<M: PrimeModulus384> Clone for PrimeFieldElement384<M> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<M: PrimeModulus384> Copy for PrimeFieldElement384<M> {}

impl<M: PrimeModulus384> PartialEq for PrimeFieldElement384<M> {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}

impl<M: PrimeModulus384> Eq for PrimeFieldElement384<M> {}

impl<M: PrimeModulus384> Hash for PrimeFieldElement384<M> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.value.hash(state);
    }
}

impl<M: PrimeModulus384> Debug for PrimeFieldElement384<M> {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        // The canonical residue, not the stored limbs: a Montgomery representative is not a
        // number anyone wants to read in a test failure.
        write!(f, "{}", self.to_big_uint())
    }
}

impl<M: PrimeModulus384> Display for PrimeFieldElement384<M> {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.to_big_uint())
    }
}

impl<M: PrimeModulus384> Default for PrimeFieldElement384<M> {
    fn default() -> Self {
        Self::ZERO
    }
}

impl<M: PrimeModulus384> PrimeFieldElement384<M> {
    /// `-p^{-1} mod 2^64`.
    const P_PRIME: u64 = montgomery_256::n_prime(M::MODULUS[0]);

    /// `R mod p`, which is the Montgomery representative of one.
    const R: [u64; LIMBS] = montgomery_384::power_of_two_mod_p(384, &M::MODULUS);

    /// `R^2 mod p`, which converts a canonical residue into Montgomery form by one multiplication.
    const R_SQUARED: [u64; LIMBS] = montgomery_384::power_of_two_mod_p(768, &M::MODULUS);

    /// The order q = p, as limbs. See [`KnownOrder::order_limbs`].
    const ORDER_LIMBS: [u64; LIMBS] = M::MODULUS;

    /// The index of the modulus' highest nonzero limb.
    ///
    /// Five for the two provided fields, lower for a narrower modulus. Anything that derives a
    /// bit width from the modulus must go through this rather than assume `LIMBS - 1`.
    const TOP_LIMB: usize = montgomery_384::highest_occupied_limb(&M::MODULUS);

    /// The element whose canonical residue is `limbs`, or `None` if `limbs` is not reduced.
    ///
    /// Rejecting rather than reducing: a value outside `[0,p)` did not come from this field, so it
    /// signals corruption or a mismatched modulus, and reinterpreting it silently would hide that.
    /// Use [`Self::from_limbs_reduced`] where reduction is what is wanted.
    pub fn from_canonical_limbs(limbs: [u64; LIMBS]) -> Option<Self> {
        if !montgomery_384::less_than(&limbs, &M::MODULUS) {
            return None;
        }
        Some(Self {
            value: montgomery_384::mul(&limbs, &Self::R_SQUARED, &M::MODULUS, Self::P_PRIME),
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
        let one = [1u64, 0, 0, 0, 0, 0];
        montgomery_384::mul(&self.value, &one, &M::MODULUS, Self::P_PRIME)
    }

    /// The element's canonical residue in `[0,p)`.
    pub fn to_big_uint(&self) -> BigUInt {
        BigUInt::new(&self.canonical_limbs())
    }

    /// The canonical residue as 48 little-endian bytes.
    pub fn to_bytes_le(&self) -> [u8; 48] {
        let mut bytes = [0u8; 48];
        for (i, limb) in self.canonical_limbs().iter().enumerate() {
            bytes[i * 8..(i + 1) * 8].copy_from_slice(&limb.to_le_bytes());
        }
        bytes
    }

    /// The element encoded by 48 little-endian bytes, or `None` if they are not reduced.
    pub fn try_from_bytes_le(bytes: &[u8; 48]) -> Option<Self> {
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

impl<M: PrimeModulus384> Zero for PrimeFieldElement384<M> {
    const ZERO: Self = Self {
        value: [0u64; LIMBS],
        modulus: PhantomData,
    };
}

impl<M: PrimeModulus384> One for PrimeFieldElement384<M> {
    // One is `R mod p` in this representation, not the limbs of the integer one.
    const ONE: Self = Self {
        value: Self::R,
        modulus: PhantomData,
    };
}

impl<M: PrimeModulus384> Ring for PrimeFieldElement384<M> {}

impl<M: PrimeModulus384> FiniteField for PrimeFieldElement384<M> {
    #[inline]
    fn square(&self) -> Self {
        Self {
            value: montgomery_384::square(&self.value, &M::MODULUS, Self::P_PRIME),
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
        let limbs = [val, 0, 0, 0, 0, 0];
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
        // draws are rejected. Reducing a uniform 384-bit integer modulo a 381-bit prime would
        // favour the low residues instead.
        //
        // The mask comes from the highest *occupied* limb, and the limbs above it are left zero.
        // Taking it from `MODULUS[LIMBS - 1]` unconditionally would shift by 64 for any modulus
        // below 2^320 — an overflowing shift — and would draw into limbs the modulus cannot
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
        Self {
            value: montgomery_384::inverse(&self.value, &M::MODULUS, &Self::R_SQUARED),
            modulus: PhantomData,
        }
    }
}

impl<M: PrimeModulus384> KnownOrder for PrimeFieldElement384<M> {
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
    /// means factoring a 381-bit integer. That is not a computation this crate should start by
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
    /// alone (#1393). The second is what gives `Bls12_381Fq`, of two-adicity 1, roots beyond `-1`.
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

impl<M: PrimeModulus384> ops::Add<Self> for &PrimeFieldElement384<M> {
    type Output = PrimeFieldElement384<M>;

    fn add(self, rhs: Self) -> Self::Output {
        PrimeFieldElement384 {
            value: montgomery_384::add(&self.value, &rhs.value, &M::MODULUS),
            modulus: PhantomData,
        }
    }
}

impl_add_variants!([M: PrimeModulus384], PrimeFieldElement384<M>);

impl<M: PrimeModulus384> ops::Sub<Self> for &PrimeFieldElement384<M> {
    type Output = PrimeFieldElement384<M>;

    fn sub(self, rhs: Self) -> Self::Output {
        PrimeFieldElement384 {
            value: montgomery_384::sub(&self.value, &rhs.value, &M::MODULUS),
            modulus: PhantomData,
        }
    }
}

impl_sub_variants!([M: PrimeModulus384], PrimeFieldElement384<M>);

impl<M: PrimeModulus384> ops::Mul<Self> for &PrimeFieldElement384<M> {
    type Output = PrimeFieldElement384<M>;

    fn mul(self, rhs: Self) -> Self::Output {
        PrimeFieldElement384 {
            value: montgomery_384::mul(
                &self.value,
                &rhs.value,
                &M::MODULUS,
                PrimeFieldElement384::<M>::P_PRIME,
            ),
            modulus: PhantomData,
        }
    }
}

impl_mul_variants!([M: PrimeModulus384], PrimeFieldElement384<M>);

impl<M: PrimeModulus384> ops::Div<Self> for &PrimeFieldElement384<M> {
    type Output = PrimeFieldElement384<M>;

    fn div(self, rhs: Self) -> Self::Output {
        self * &rhs.inverse()
    }
}

impl_div_variants!([M: PrimeModulus384], PrimeFieldElement384<M>);

impl<M: PrimeModulus384> ops::Neg for PrimeFieldElement384<M> {
    type Output = Self;

    fn neg(self) -> Self::Output {
        Self::ZERO - self
    }
}

impl<M: PrimeModulus384> ops::Neg for &PrimeFieldElement384<M> {
    type Output = PrimeFieldElement384<M>;

    fn neg(self) -> Self::Output {
        PrimeFieldElement384::ZERO - self
    }
}

// === serialization ===
//
// The wire format is the canonical residue, so the Montgomery representation is invisible to a
// stored or transmitted element. Serializing the stored limbs instead would make the encoding
// depend on an internal choice and would not round-trip through any other implementation.

impl<M: PrimeModulus384> Serialize for PrimeFieldElement384<M> {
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
struct CanonicalLimbsVisitor<M: PrimeModulus384> {
    modulus: PhantomData<M>,
}

impl<'de, M: PrimeModulus384> Visitor<'de> for CanonicalLimbsVisitor<M> {
    type Value = PrimeFieldElement384<M>;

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
        PrimeFieldElement384::from_canonical_limbs(limbs).ok_or_else(|| {
            de::Error::custom(format!(
                "{} is not a reduced residue modulo {}",
                BigUInt::new(&limbs),
                BigUInt::new(&M::MODULUS)
            ))
        })
    }
}

impl<'de, M: PrimeModulus384> Deserialize<'de> for PrimeFieldElement384<M> {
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
impl<M: PrimeModulus384> Arbitrary for PrimeFieldElement384<M> {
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

// === the declared fields ===

/// The modulus of [`Bls12_381Fq`].
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct Bls12_381FqModulus;

impl PrimeModulus384 for Bls12_381FqModulus {
    const MODULUS: [u64; LIMBS] = [
        0xb9fe_ffff_ffff_aaab,
        0x1eab_fffe_b153_ffff,
        0x6730_d2a0_f6b0_f624,
        0x6477_4b84_f385_12bf,
        0x4b1b_a7b6_434b_acd7,
        0x1a01_11ea_397f_e69a,
    ];
}

/// The modulus of [`Bls12_377Fq`].
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct Bls12_377FqModulus;

impl PrimeModulus384 for Bls12_377FqModulus {
    const MODULUS: [u64; LIMBS] = [
        0x8508_c000_0000_0001,
        0x170b_5d44_3000_0000,
        0x1ef3_622f_ba09_4800,
        0x1a22_d9f3_00f5_138f,
        0xc63b_05c0_6ca1_493b,
        0x01ae_3a46_17c5_10ea,
    ];
}

/// The base field of BLS12-381, of 381 bits. Two-adicity 1, so it has no power-of-two NTT.
pub type Bls12_381Fq = PrimeFieldElement384<Bls12_381FqModulus>;

/// The base field of BLS12-377, of 377 bits and two-adicity 46.
pub type Bls12_377Fq = PrimeFieldElement384<Bls12_377FqModulus>;

/// The order of [`Bls12_381Fq`], in decimal.
pub const BLS12_381_FQ_MODULUS_DECIMAL: &str =
    "4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787";

/// The order of [`Bls12_377Fq`], in decimal.
pub const BLS12_377_FQ_MODULUS_DECIMAL: &str =
    "258664426012969094010652733694893533536393512754914660539884262666720468348340822774968888139573360124440321458177";

#[cfg(test)]
// As in `prime_field_256`: `MontConfig` expands to a check of ark-ff's own `asm` feature.
#[allow(unexpected_cfgs)]
mod tests {
    use ark_ff::{
        fields::{Fp384, MontBackend, MontConfig},
        PrimeField,
    };
    use rand::{prelude::StdRng, SeedableRng};

    use super::*;
    use crate::fields::{Bn254Fr, Bn254FrModulus, PrimeModulus256};

    // The oracle, declared from the published decimals as `prime_field_256`'s are.

    #[derive(MontConfig)]
    #[modulus = "4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787"]
    #[generator = "2"]
    struct ArkBls12_381FqConfig;
    type ArkBls12_381Fq = Fp384<MontBackend<ArkBls12_381FqConfig, 6>>;

    #[derive(MontConfig)]
    #[modulus = "258664426012969094010652733694893533536393512754914660539884262666720468348340822774968888139573360124440321458177"]
    #[generator = "258664426012969094010652733694893533536393512754914660539884262666720468348340822774968888139573360124440321458172"]
    struct ArkBls12_377FqConfig;
    type ArkBls12_377Fq = Fp384<MontBackend<ArkBls12_377FqConfig, 6>>;

    /// A full-width 384-bit prime, `2^384 - 2^128 - 2^96 + 2^32 - 1` (NIST P-384's), for the
    /// carries out of the top limb that a 381-bit modulus never reaches.
    #[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
    struct P384Modulus;

    impl PrimeModulus384 for P384Modulus {
        const MODULUS: [u64; LIMBS] = [
            0x0000_0000_ffff_ffff,
            0xffff_ffff_0000_0000,
            0xffff_ffff_ffff_fffe,
            u64::MAX,
            u64::MAX,
            u64::MAX,
        ];
    }

    #[derive(MontConfig)]
    #[modulus = "39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319"]
    #[generator = "19"]
    struct ArkP384Config;
    type ArkP384 = Fp384<MontBackend<ArkP384Config, 6>>;

    /// The BN254 scalar field held in six limbs, so two limbs of the modulus are zero.
    #[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
    struct NarrowModulus;

    impl PrimeModulus384 for NarrowModulus {
        const MODULUS: [u64; LIMBS] = {
            let p = Bn254FrModulus::MODULUS;
            [p[0], p[1], p[2], p[3], 0, 0]
        };
    }

    fn from_oracle<M: PrimeModulus384, O: PrimeField<BigInt = ark_ff::BigInt<6>>>(
        a: O,
    ) -> PrimeFieldElement384<M> {
        PrimeFieldElement384::from_canonical_limbs(a.into_bigint().0)
            .expect("the oracle's canonical form is reduced")
    }

    /// The modulus against its decimal and the oracle's, then every operation against the oracle
    /// on random pairs and on the pairs of 0, 1, 2, -1 and -2.
    fn field_is_the_published_one<M, O>(decimal: &str, bits: u32, seed: u64)
    where
        M: PrimeModulus384,
        O: PrimeField<BigInt = ark_ff::BigInt<6>>,
    {
        let parsed = BigUInt::from_dec_str(decimal).expect("valid decimal");
        assert_eq!(limbs_from_big_uint(&parsed), M::MODULUS);
        assert_eq!(384 - M::MODULUS[LIMBS - 1].leading_zeros(), bits);
        assert_eq!(O::MODULUS.0, M::MODULUS, "the oracle's modulus");

        let mut rng = StdRng::seed_from_u64(seed);
        let mut draw = || {
            let mut bytes = [0u8; 64];
            rng.fill_bytes(&mut bytes);
            O::from_le_bytes_mod_order(&bytes)
        };
        let mut pairs: Vec<(O, O)> = (0..5_000).map(|_| (draw(), draw())).collect();
        let two = O::ONE + O::ONE;
        let edges = [O::ZERO, O::ONE, two, -O::ONE, -two];
        for a in edges {
            pairs.extend(edges.map(|b| (a, b)));
        }

        for (a, b) in pairs {
            let (za, zb): (PrimeFieldElement384<M>, _) = (from_oracle(a), from_oracle(b));
            let same = |oracle: O, ours: PrimeFieldElement384<M>, operation: &str| {
                let oracle = oracle.into_bigint().0;
                assert_eq!(oracle, ours.canonical_limbs(), "{operation}: {za}, {zb}");
            };
            same(a + b, za + zb, "add");
            same(a - b, za - zb, "sub");
            same(a * b, za * zb, "mul");
            same(a.square(), za.square(), "square");
            same(-a, -za, "neg");
            if !a.is_zero() {
                same(a.inverse().expect("nonzero"), za.inverse(), "inverse");
                same(b / a, zb / za, "div");
            }
        }
    }

    #[test]
    fn test_bls12_381_fq_is_the_published_field() {
        field_is_the_published_one::<Bls12_381FqModulus, ArkBls12_381Fq>(
            BLS12_381_FQ_MODULUS_DECIMAL,
            381,
            1,
        );
    }

    #[test]
    fn test_bls12_377_fq_is_the_published_field() {
        field_is_the_published_one::<Bls12_377FqModulus, ArkBls12_377Fq>(
            BLS12_377_FQ_MODULUS_DECIMAL,
            377,
            2,
        );
    }

    #[test]
    fn test_a_full_width_modulus_agrees_with_the_oracle() {
        field_is_the_published_one::<P384Modulus, ArkP384>(
            "39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319",
            384,
            3,
        );
    }

    /// A modulus narrower than six limbs: `random` terminates, and the arithmetic is the 4-limb
    /// field's.
    #[test]
    fn test_a_narrow_modulus_agrees_with_the_4_limb_field() {
        type Narrow = PrimeFieldElement384<NarrowModulus>;
        let narrow = |x: Bn254Fr| {
            let l = x.canonical_limbs();
            Narrow::from_canonical_limbs([l[0], l[1], l[2], l[3], 0, 0]).expect("reduced")
        };
        let mut rng = StdRng::seed_from_u64(4);
        for _ in 0..200 {
            let (a, b) = (Bn254Fr::random(&mut rng), Bn254Fr::random(&mut rng));
            assert_eq!(narrow(a) * narrow(b), narrow(a * b));
            assert_eq!(narrow(a).square(), narrow(a.square()));
            assert_eq!(narrow(a) - narrow(b), narrow(a - b));
            assert_eq!(narrow(a).inverse(), narrow(a.inverse()));
            assert!(Narrow::random(&mut rng).to_big_uint() < BigUInt::new(&NarrowModulus::MODULUS));
        }
        assert_eq!(Narrow::order_limbs(), &Bn254FrModulus::MODULUS);
    }

    /// Bytes, limbs, decimal and serde carry the canonical residue, and refuse an unreduced one.
    #[test]
    fn test_encodings_round_trip_and_refuse_unreduced_values() {
        let mut rng = StdRng::seed_from_u64(5);
        for _ in 0..100 {
            let a = Bls12_381Fq::random(&mut rng);
            assert_eq!(Bls12_381Fq::try_from_bytes_le(&a.to_bytes_le()), Some(a));
            assert_eq!(
                Bls12_381Fq::from_canonical_limbs(a.canonical_limbs()),
                Some(a)
            );
            assert_eq!(Bls12_381Fq::from_str(&a.to_string()), Ok(a));
            let encoded = bincode::serialize(&a).unwrap();
            assert_eq!(encoded, a.to_bytes_le());
            assert_eq!(bincode::deserialize::<Bls12_381Fq>(&encoded).unwrap(), a);
        }
        let modulus = Bls12_381FqModulus::MODULUS;
        assert_eq!(Bls12_381Fq::from_canonical_limbs(modulus), None);
        assert!(Bls12_381Fq::from_limbs_reduced(modulus).is_zero());
        assert_eq!(Bls12_381Fq::try_from_bytes_le(&[0xff; 48]), None);
        let unreduced = bincode::serialize(&modulus).unwrap();
        assert!(bincode::deserialize::<Bls12_381Fq>(&unreduced).is_err());
    }

    /// Roots of unity: BLS12-377's 2^46, and an odd order over BLS12-381, whose two-adicity is 1.
    #[test]
    fn test_roots_of_unity() {
        let mut rng = StdRng::seed_from_u64(6);
        let root = Bls12_377Fq::try_root_of_unity(1 << 46, &mut rng).unwrap();
        assert_eq!(root.pow(1 << 45), -Bls12_377Fq::one());
        assert!(Bls12_377Fq::try_root_of_unity(1 << 47, &mut rng).is_err());

        assert_eq!(Bls12_381Fq::two_adicity(), 1);
        // q - 1 is divisible by 2, 3 and 11, and not by 5.
        let root = Bls12_381Fq::try_root_of_unity(33, &mut rng).unwrap();
        assert!(root.pow(33).is_one() && !root.pow(11).is_one() && !root.pow(3).is_one());
        assert!(Bls12_381Fq::try_root_of_unity(5, &mut rng).is_err());
        assert_eq!(
            Bls12_381Fq::try_primitive_element(&mut rng),
            Err(RootOfUnityError::NoKnownGenerator)
        );
    }

    #[test]
    #[should_panic(expected = "multiplicative inverse")]
    fn test_inverse_of_zero_panics() {
        Bls12_381Fq::zero().inverse();
    }
}
