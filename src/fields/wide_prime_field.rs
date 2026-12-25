//! Shared field representation, traits and encoding for the fixed-width Montgomery kernels.

macro_rules! wide_prime_field {
    ($modulus:ident, $element:ident, $montgomery:ident, $bytes:literal) => {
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

        use $crate::{
            fields::{
                $montgomery::LIMBS,
                trim_limbs, KnownOrder, RootOfUnityError,
            },
            identities::{One, Zero},
            impl_add_variants, impl_div_variants, impl_mul_variants, impl_sub_variants,
            integers::big_uint::BigUInt,
            FiniteField, ParseFieldElementError, Ring,
        };

        /// A prime modulus that fits the field's limb width.
        ///
        /// # Correctness
        /// `MODULUS` must be an odd prime. Oddness makes the Montgomery radix `R` invertible
        /// modulo p. A composite modulus yields a ring with zero divisors in which
        /// [`FiniteField::inverse`] returns a silently wrong value for the non-units.
        pub trait $modulus:
            Copy + Clone + Debug + Eq + PartialEq + Hash + Send + Sync + 'static
        {
            /// p, as little-endian 64-bit limbs.
            const MODULUS: [u64; LIMBS];
        }

        /// Element of the prime field of order `M::MODULUS`.
        pub struct $element<M: $modulus> {
            /// `a * R mod p`.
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

        impl<M: $modulus> Clone for $element<M> {
            fn clone(&self) -> Self {
                *self
            }
        }

        impl<M: $modulus> Copy for $element<M> {}

        impl<M: $modulus> PartialEq for $element<M> {
            fn eq(&self, other: &Self) -> bool {
                self.value == other.value
            }
        }

        impl<M: $modulus> Eq for $element<M> {}

        impl<M: $modulus> Hash for $element<M> {
            fn hash<H: Hasher>(&self, state: &mut H) {
                self.value.hash(state);
            }
        }

        impl<M: $modulus> Debug for $element<M> {
            fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
                // The canonical residue, not the stored limbs: a Montgomery representative is not a
                // number anyone wants to read in a test failure.
                write!(f, "{}", self.to_big_uint())
            }
        }

        impl<M: $modulus> Display for $element<M> {
            fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
                write!(f, "{}", self.to_big_uint())
            }
        }

        impl<M: $modulus> Default for $element<M> {
            fn default() -> Self {
                Self::ZERO
            }
        }

        impl<M: $modulus> $element<M> {
            /// `-p^{-1} mod 2^64`.
            const P_PRIME: u64 = $crate::fields::residue::montgomery_factor(M::MODULUS[0], 6);

            /// `R mod p`, which is the Montgomery representative of one.
            const R: [u64; LIMBS] =
                $montgomery::power_of_two_mod_p(LIMBS as u32 * 64, &M::MODULUS);

            /// `R^2 mod p`, which converts a canonical residue into Montgomery form by one multiplication.
            const R_SQUARED: [u64; LIMBS] =
                $montgomery::power_of_two_mod_p(LIMBS as u32 * 128, &M::MODULUS);

            /// [`KnownOrder::two_sylow_generator`], in Montgomery form.
            const TWO_SYLOW_GENERATOR: Option<[u64; LIMBS]> =
                $montgomery::two_sylow_generator(&M::MODULUS, Self::P_PRIME);

            /// The order q = p, as limbs. See [`KnownOrder::order_limbs`].
            const ORDER_LIMBS: [u64; LIMBS] = M::MODULUS;

            /// The index of the modulus' highest nonzero limb.
            ///
            /// A narrow modulus can leave high limbs zero.
            const TOP_LIMB: usize = $montgomery::highest_occupied_limb(&M::MODULUS);

            /// The element whose canonical residue is `limbs`, or `None` if `limbs` is not reduced.
            ///
            /// Rejecting rather than reducing: a value outside `[0,p)` did not come from this field, so it
            /// signals corruption or a mismatched modulus, and reinterpreting it silently would hide that.
            /// Use [`Self::from_limbs_reduced`] where reduction is what is wanted.
            pub fn from_canonical_limbs(limbs: [u64; LIMBS]) -> Option<Self> {
                if !$montgomery::less_than(&limbs, &M::MODULUS) {
                    return None;
                }
                Some(Self {
                    value: $montgomery::mul(&limbs, &Self::R_SQUARED, &M::MODULUS, Self::P_PRIME),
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
                let mut one = [0u64; LIMBS];
                one[0] = 1;
                $montgomery::mul(&self.value, &one, &M::MODULUS, Self::P_PRIME)
            }

            /// The element's canonical residue in `[0,p)`.
            pub fn to_big_uint(&self) -> BigUInt {
                BigUInt::new(&self.canonical_limbs())
            }

            /// The canonical residue as little-endian bytes.
            pub fn to_bytes_le(&self) -> [u8; $bytes] {
                let mut bytes = [0u8; $bytes];
                for (i, limb) in self.canonical_limbs().iter().enumerate() {
                    bytes[i * 8..(i + 1) * 8].copy_from_slice(&limb.to_le_bytes());
                }
                bytes
            }

            /// The element encoded as little-endian bytes, or `None` if they are not reduced.
            pub fn try_from_bytes_le(bytes: &[u8; $bytes]) -> Option<Self> {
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

        impl<M: $modulus> Zero for $element<M> {
            const ZERO: Self = Self {
                value: [0u64; LIMBS],
                modulus: PhantomData,
            };
        }

        impl<M: $modulus> One for $element<M> {
            // One is `R mod p` in this representation, not the limbs of the integer one.
            const ONE: Self = Self {
                value: Self::R,
                modulus: PhantomData,
            };
        }

        impl<M: $modulus> Ring for $element<M> {}

        impl<M: $modulus> FiniteField for $element<M> {
            #[inline]
            fn square(&self) -> Self {
                Self {
                    value: $montgomery::square(&self.value, &M::MODULUS, Self::P_PRIME),
                    modulus: PhantomData,
                }
            }

            #[inline]
            fn double(&self) -> Self {
                Self {
                    value: $montgomery::double(&self.value, &M::MODULUS),
                    modulus: PhantomData,
                }
            }

            fn run_concurrent<J: crate::fields::ConcurrentJob<Self>>(job: J) -> Result<J::Output, J> {
                Ok(job.run())
            }

            fn new(val: u64) -> Self {
                let mut limbs = [0u64; LIMBS];
                limbs[0] = val;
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
                // Mask to the modulus's bit width before rejecting out-of-range samples. This
                // keeps the distribution uniform and rejects fewer than half of the draws.
                // For narrow moduli, use the highest occupied limb and leave the limbs above it
                // zero. Deriving the mask from a zero limb would shift by 64.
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

            #[inline]
            fn montgomery_representation(
            ) -> Option<$crate::fields::MontgomeryRepresentation<Self>> {
                Self::stored_limbs()
            }

            fn transform_root_of_unity(log_n: u32) -> Option<Self> {
                crate::fields::two_adic::deterministic_two_adic_root(log_n)
            }

            fn inverse(&self) -> Self {
                Self {
                    value: self.inverse_value(),
                    modulus: PhantomData,
                }
            }
        }

        impl<M: $modulus> KnownOrder for $element<M> {
            fn order_limbs() -> &'static [u64] {
                trim_limbs(&Self::ORDER_LIMBS)
            }

            fn characteristic_limbs() -> &'static [u64] {
                // Prime order, so q = p and k = 1.
                trim_limbs(&Self::ORDER_LIMBS)
            }

            fn prime_subfield_residue(&self) -> Option<Vec<u64>> {
                Some($crate::fields::finite_field::residue_limbs(
                    &self.canonical_limbs(),
                ))
            }

            #[inline]
            fn two_sylow_generator() -> Option<Self> {
                match Self::TWO_SYLOW_GENERATOR {
                    Some(value) => Some(Self {
                        value,
                        modulus: PhantomData,
                    }),
                    None => None,
                }
            }

            /// No generator: [`RootOfUnityError::NoKnownGenerator`], rather than a search.
            ///
            /// The default searches by testing candidate orders against the prime factors of q - 1, which
            /// means factoring a wide integer. That is not a computation this crate should start by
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
            /// alone (#1393). This also gives two-adicity-1 fields roots beyond `-1`.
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

        impl<M: $modulus> ops::Add<Self> for &$element<M> {
            type Output = $element<M>;

            fn add(self, rhs: Self) -> Self::Output {
                $element {
                    value: $montgomery::add(&self.value, &rhs.value, &M::MODULUS),
                    modulus: PhantomData,
                }
            }
        }

        impl_add_variants!([M: $modulus], $element<M>);

        impl<M: $modulus> ops::Sub<Self> for &$element<M> {
            type Output = $element<M>;

            fn sub(self, rhs: Self) -> Self::Output {
                $element {
                    value: $montgomery::sub(&self.value, &rhs.value, &M::MODULUS),
                    modulus: PhantomData,
                }
            }
        }

        impl_sub_variants!([M: $modulus], $element<M>);

        impl<M: $modulus> ops::Mul<Self> for &$element<M> {
            type Output = $element<M>;

            fn mul(self, rhs: Self) -> Self::Output {
                $element {
                    value: $montgomery::mul(
                        &self.value,
                        &rhs.value,
                        &M::MODULUS,
                        $element::<M>::P_PRIME,
                    ),
                    modulus: PhantomData,
                }
            }
        }

        impl_mul_variants!([M: $modulus], $element<M>);

        impl<M: $modulus> ops::Div<Self> for &$element<M> {
            type Output = $element<M>;

            fn div(self, rhs: Self) -> Self::Output {
                self * &rhs.inverse()
            }
        }

        impl_div_variants!([M: $modulus], $element<M>);

        impl<M: $modulus> ops::Neg for $element<M> {
            type Output = Self;

            fn neg(self) -> Self::Output {
                Self::ZERO - self
            }
        }

        impl<M: $modulus> ops::Neg for &$element<M> {
            type Output = $element<M>;

            fn neg(self) -> Self::Output {
                $element::ZERO - self
            }
        }

        // === serialization ===
        //
        // The wire format is the canonical residue, so the Montgomery representation is invisible to a
        // stored or transmitted element. Serializing the stored limbs instead would make the encoding
        // depend on an internal choice and would not round-trip through any other implementation.

        impl<M: $modulus> Serialize for $element<M> {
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
        struct CanonicalLimbsVisitor<M: $modulus> {
            modulus: PhantomData<M>,
        }

        impl<'de, M: $modulus> Visitor<'de> for CanonicalLimbsVisitor<M> {
            type Value = $element<M>;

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
                $element::from_canonical_limbs(limbs).ok_or_else(|| {
                    de::Error::custom(format!(
                        "{} is not a reduced residue modulo {}",
                        BigUInt::new(&limbs),
                        BigUInt::new(&M::MODULUS)
                    ))
                })
            }
        }

        impl<'de, M: $modulus> Deserialize<'de> for $element<M> {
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
        impl<M: $modulus> Arbitrary for $element<M> {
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
    };
}

pub(super) use wide_prime_field;
