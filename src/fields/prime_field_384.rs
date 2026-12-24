//! Prime fields of up to 384 bits, for the base fields of the BLS12 curves (#1369).
//!
//! [`PrimeFieldElement256`](super::PrimeFieldElement256) at six limbs: the same Montgomery
//! representation, canonical encoding and refusals, with `R = 2^384`. Use the 4-limb type for any
//! modulus that fits it, since a 6-limb product costs more than twice as many limb products.

use super::{montgomery_384, wide_prime_field::wide_prime_field};

wide_prime_field!(PrimeModulus384, PrimeFieldElement384, montgomery_384, 48);

impl<M: PrimeModulus384> PrimeFieldElement384<M> {
    #[inline]
    fn inverse_value(&self) -> [u64; LIMBS] {
        montgomery_384::inverse(&self.value, &M::MODULUS, &Self::R_SQUARED)
    }

    /// [`FiniteField::montgomery_representation`]: six limbs are not the four the lane reads.
    #[inline]
    fn stored_limbs() -> Option<super::MontgomeryRepresentation<Self>> {
        None
    }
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
