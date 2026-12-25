//! Binary tower fields GF(2^8) through GF(2^128), in the tower Binius uses (#1371).
//!
//! The tower is Wiedemann's. `T_0 = GF(2)`, and each level is a quadratic extension of the one
//! below:
//!
//! ```text
//! T_1     = T_0[X_0] / (X_0² + X_0 + 1)
//! T_{k+1} = T_k[X_k] / (X_k² + X_{k-1} X_k + 1)
//! ```
//!
//! so `T_k = GF(2^(2^k))`. An element of `T_{k+1}` is `lo + hi·X_k`, and its bit pattern holds `lo`
//! in the low half. The low half of a pattern is therefore an element of the subfield, and an
//! element of a smaller field has the same pattern in every larger one.
//!
//! - **Multiplication** is Karatsuba at each level, down to GF(2^8), where it is a log-table lookup.
//!   A GF(2^128) product takes 81 of them.
//! - **Inversion** goes through the norm to the field below: one inversion there per level, and a
//!   table lookup at GF(2^8).
//!
//! These are the same fields as `BinaryFieldElement`'s at equal degree, in another basis, so
//! patterns do not carry over between the two types.
//!
//! # References
//! * Wiedemann, An Iterated Quadratic Extension of GF(2), Fibonacci Quarterly 26(4), 1988

use std::{
    fmt::{Debug, Display, Formatter},
    hash::Hash,
    ops,
};

#[cfg(any(test, feature = "proptest"))]
use proptest::{
    arbitrary::{any, Arbitrary},
    prelude::BoxedStrategy,
    strategy::Strategy,
};
use rand::{CryptoRng, RngCore};
use serde::{de::DeserializeOwned, Deserialize, Serialize};

use crate::{
    fields::{finite_field::root_of_unity_by_cofactor, KnownOrder, RootOfUnityError},
    identities::{One, Zero},
    impl_add_variants, impl_div_variants, impl_mul_variants, impl_sub_variants, FiniteField,
    ParseFieldElementError, Ring,
};

/// A generator of the multiplicative group of the tower's GF(2^8).
const GENERATOR_8: u8 = 0x2d;

/// The product in the tower level of `bits` bits, by the definition. Builds the GF(2^8) tables.
const fn multiply_by_definition(a: u8, b: u8, bits: u32) -> u8 {
    if bits == 1 {
        return a & b;
    }
    let half = bits / 2;
    let mask = (1u8 << half) - 1;
    let (a0, a1) = (a & mask, a >> half);
    let (b0, b1) = (b & mask, b >> half);
    let low = multiply_by_definition(a0, b0, half);
    let high = multiply_by_definition(a1, b1, half);
    let cross = multiply_by_definition(a0, b1, half) ^ multiply_by_definition(a1, b0, half);
    // X² = X_{k-1} X + 1, and X_{k-1} is the top half's unit in the field below: pattern
    // 1 << (half / 2), or 1 over GF(2).
    let alpha = 1u8 << (half / 2);
    let folded = multiply_by_definition(high, alpha, half);
    (low ^ high) | ((cross ^ folded) << half)
}

/// `EXP[i] = g^i` for `i < 510`, so a sum of two logarithms needs no reduction; `LOG[g^i] = i`.
const TABLES_8: ([u8; 510], [u8; 256]) = {
    let mut exp = [0u8; 510];
    let mut log = [0u8; 256];
    let mut power = 1u8;
    let mut i = 0;
    while i < 255 {
        exp[i] = power;
        exp[i + 255] = power;
        log[power as usize] = i as u8;
        power = multiply_by_definition(power, GENERATOR_8, 8);
        i += 1;
    }
    (exp, log)
};
static EXP_8: [u8; 510] = TABLES_8.0;
static LOG_8: [u8; 256] = TABLES_8.1;

mod sealed {
    pub trait Sealed {}
}

/// The bit pattern of a [`BinaryTower`] element, with that level's arithmetic: `u8` to `u128`.
pub trait TowerWord:
    sealed::Sealed
    + Copy
    + Eq
    + Hash
    + Debug
    + Default
    + Display
    + Send
    + Sync
    + ops::BitXor<Output = Self>
    + Serialize
    + DeserializeOwned
    + 'static
{
    /// The zero pattern.
    const ZERO: Self;
    /// The multiplicative identity's pattern.
    const ONE: Self;
    /// `2^bits`, little-endian, trimmed.
    const ORDER_LIMBS: &'static [u64];

    /// The tower product.
    fn tower_mul(self, rhs: Self) -> Self;
    /// `self` times the generator of this level over the one below: `X_{k-1}` in `T_k`.
    fn tower_mul_generator(self) -> Self;
    /// The tower square.
    fn tower_square(self) -> Self;
    /// The inverse of a nonzero element.
    fn tower_inverse(self) -> Self;
    /// The low bits of `value`.
    fn truncate(value: u128) -> Self;
    /// The pattern as an integer.
    fn widen(self) -> u128;
}

impl sealed::Sealed for u8 {}

impl TowerWord for u8 {
    const ZERO: Self = 0;
    const ONE: Self = 1;
    const ORDER_LIMBS: &'static [u64] = &[256];

    #[inline]
    fn tower_mul(self, rhs: Self) -> Self {
        if self == 0 || rhs == 0 {
            return 0;
        }
        EXP_8[LOG_8[self as usize] as usize + LOG_8[rhs as usize] as usize]
    }

    #[inline]
    fn tower_mul_generator(self) -> Self {
        // The generator of T_3 over T_2 is the low bit of the high nibble.
        self.tower_mul(0x10)
    }

    #[inline]
    fn tower_square(self) -> Self {
        self.tower_mul(self)
    }

    #[inline]
    fn tower_inverse(self) -> Self {
        EXP_8[255 - LOG_8[self as usize] as usize]
    }

    fn truncate(value: u128) -> Self {
        value as u8
    }

    fn widen(self) -> u128 {
        self.into()
    }
}

macro_rules! quadratic_level {
    ($word:ty, $half:ty, $order:expr) => {
        impl sealed::Sealed for $word {}

        impl TowerWord for $word {
            const ZERO: Self = 0;
            const ONE: Self = 1;
            const ORDER_LIMBS: &'static [u64] = $order;

            #[inline]
            fn tower_mul(self, rhs: Self) -> Self {
                let (a0, a1) = (self as $half, (self >> <$half>::BITS) as $half);
                let (b0, b1) = (rhs as $half, (rhs >> <$half>::BITS) as $half);
                let low = a0.tower_mul(b0);
                let high = a1.tower_mul(b1);
                let cross = (a0 ^ a1).tower_mul(b0 ^ b1) ^ low ^ high;
                join!(low ^ high, cross ^ high.tower_mul_generator(), $word, $half)
            }

            #[inline]
            fn tower_mul_generator(self) -> Self {
                let (a0, a1) = (self as $half, (self >> <$half>::BITS) as $half);
                join!(a1, a0 ^ a1.tower_mul_generator(), $word, $half)
            }

            #[inline]
            fn tower_square(self) -> Self {
                let (a0, a1) = (self as $half, (self >> <$half>::BITS) as $half);
                let high = a1.tower_square();
                join!(
                    a0.tower_square() ^ high,
                    high.tower_mul_generator(),
                    $word,
                    $half
                )
            }

            /// The conjugate of `X` is `X + α`, so `a`'s is `(a0 + α a1) + a1 X` and the norm
            /// `a0 (a0 + α a1) + a1²` lies in the field below.
            fn tower_inverse(self) -> Self {
                let (a0, a1) = (self as $half, (self >> <$half>::BITS) as $half);
                let conjugate = a0 ^ a1.tower_mul_generator();
                let scale = (a0.tower_mul(conjugate) ^ a1.tower_square()).tower_inverse();
                join!(
                    conjugate.tower_mul(scale),
                    a1.tower_mul(scale),
                    $word,
                    $half
                )
            }

            fn truncate(value: u128) -> Self {
                value as $word
            }

            fn widen(self) -> u128 {
                self.into()
            }
        }
    };
}

macro_rules! join {
    ($low:expr, $high:expr, $word:ty, $half:ty) => {
        <$word>::from($low) | (<$word>::from($high) << <$half>::BITS)
    };
}

quadratic_level!(u16, u8, &[1 << 16]);
quadratic_level!(u32, u16, &[1 << 32]);
quadratic_level!(u64, u32, &[0, 1]);
quadratic_level!(u128, u64, &[0, 0, 1]);

/// An element of the binary tower field whose bit pattern is a `T`.
///
/// Each level is `T_{k+1} = T_k[X_k] / (X_k² + X_{k-1} X_k + 1)`, from `X_0² + X_0 + 1` over GF(2).
/// The low half of a pattern is the part in the subfield.
///
/// ```
/// use zeebra::{fields::{BinaryTower8, BinaryTower128}, FiniteField, One};
///
/// let a = BinaryTower128::new(0x0123_4567_89ab_cdef_0011_2233_4455_6677);
/// assert_eq!(a * a.inverse(), BinaryTower128::one());
///
/// // A subfield element keeps its pattern.
/// let (b, c) = (BinaryTower8::new(0x1b), BinaryTower8::new(0xa8));
/// assert_eq!(BinaryTower128::from(b * c), BinaryTower128::from(b) * BinaryTower128::from(c));
/// ```
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq, Serialize, Deserialize)]
#[serde(transparent, bound = "")]
pub struct BinaryTower<T: TowerWord> {
    bits: T,
}

impl<T: TowerWord> BinaryTower<T> {
    /// The element with this bit pattern. Every pattern is an element.
    ///
    /// Takes a representation, where [`FiniteField::new`] embeds an integer and reaches only GF(2).
    pub const fn new(bits: T) -> Self {
        Self { bits }
    }

    /// The bit pattern.
    pub const fn bits(&self) -> T {
        self.bits
    }
}

macro_rules! embed {
    ($($small:ty => $($large:ty),+;)+) => {$($(
        impl From<BinaryTower<$small>> for BinaryTower<$large> {
            /// The subfield embedding, which keeps the pattern.
            fn from(a: BinaryTower<$small>) -> Self {
                Self::new(a.bits.into())
            }
        }
    )+)+};
}

embed! {
    u8 => u16, u32, u64, u128;
    u16 => u32, u64, u128;
    u32 => u64, u128;
    u64 => u128;
}

impl<T: TowerWord> Zero for BinaryTower<T> {
    const ZERO: Self = Self::new(T::ZERO);
}

impl<T: TowerWord> One for BinaryTower<T> {
    const ONE: Self = Self::new(T::ONE);
}

impl<T: TowerWord> Ring for BinaryTower<T> {}

/// The bit pattern in decimal, which [`FiniteField::from_str`] reads back.
impl<T: TowerWord> Display for BinaryTower<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        Display::fmt(&self.bits, f)
    }
}

impl<T: TowerWord> FiniteField for BinaryTower<T> {
    fn run_concurrent<J: crate::fields::ConcurrentJob<Self>>(job: J) -> Result<J::Output, J> {
        Ok(job.run())
    }

    /// `val mod 2`. Not the inherent [`BinaryTower::new`], which takes a bit pattern.
    fn new(val: u64) -> Self {
        if val.is_multiple_of(2) {
            Self::ZERO
        } else {
            Self::ONE
        }
    }

    /// A decimal integer, read as the bit pattern.
    fn from_str(value: &str) -> Result<Self, ParseFieldElementError> {
        let digits = value.strip_prefix('+').unwrap_or(value);
        if let Some(offender) = digits.bytes().find(|b| !b.is_ascii_digit()) {
            return Err(ParseFieldElementError::InvalidCharacter(
                offender.wrapping_sub(b'0'),
            ));
        }
        digits
            .parse()
            .ok()
            .and_then(Self::element_at)
            .ok_or(ParseFieldElementError::OutOfRange)
    }

    fn random<R: RngCore + CryptoRng>(rng: &mut R) -> Self {
        let (low, high) = (u128::from(rng.next_u64()), u128::from(rng.next_u64()));
        Self::new(T::truncate(low | (high << 64)))
    }

    #[inline]
    fn square(&self) -> Self {
        Self::new(self.bits.tower_square())
    }

    /// # Panics
    /// If `self` is zero.
    fn inverse(&self) -> Self {
        assert!(
            !self.is_zero(),
            "The zero element does not have a multiplicative inverse."
        );
        Self::new(self.bits.tower_inverse())
    }
}

impl<T: TowerWord> KnownOrder for BinaryTower<T> {
    fn order_limbs() -> &'static [u64] {
        T::ORDER_LIMBS
    }

    fn characteristic_limbs() -> &'static [u64] {
        &[2]
    }

    /// The prime subfield is zero and one.
    fn prime_subfield_residue(&self) -> Option<Vec<u64>> {
        if *self == Self::ZERO {
            Some(Vec::new())
        } else if *self == Self::ONE {
            Some(vec![1])
        } else {
            None
        }
    }

    /// Through the cofactor, which needs `n` factored and not `q - 1`, and serves 128 bits.
    fn try_root_of_unity<R: RngCore + CryptoRng>(
        n: u64,
        rng: &mut R,
    ) -> Result<Self, RootOfUnityError> {
        root_of_unity_by_cofactor(n, rng)
    }

    /// The bit pattern `index`. `None` past the field's order.
    fn element_at(index: u128) -> Option<Self> {
        let bits = T::truncate(index);
        (bits.widen() == index).then(|| Self::new(bits))
    }
}

impl<T: TowerWord> ops::Add<Self> for &BinaryTower<T> {
    type Output = BinaryTower<T>;

    #[allow(clippy::suspicious_arithmetic_impl)]
    fn add(self, rhs: Self) -> Self::Output {
        BinaryTower::new(self.bits ^ rhs.bits)
    }
}

impl_add_variants!([T: TowerWord], BinaryTower<T>);

impl<T: TowerWord> ops::Sub<Self> for &BinaryTower<T> {
    type Output = BinaryTower<T>;

    #[allow(clippy::suspicious_arithmetic_impl)]
    fn sub(self, rhs: Self) -> Self::Output {
        BinaryTower::new(self.bits ^ rhs.bits)
    }
}

impl_sub_variants!([T: TowerWord], BinaryTower<T>);

impl<T: TowerWord> ops::Neg for BinaryTower<T> {
    type Output = BinaryTower<T>;

    fn neg(self) -> Self::Output {
        self
    }
}

impl<T: TowerWord> ops::Neg for &BinaryTower<T> {
    type Output = BinaryTower<T>;

    fn neg(self) -> Self::Output {
        *self
    }
}

impl<T: TowerWord> ops::Mul<Self> for &BinaryTower<T> {
    type Output = BinaryTower<T>;

    #[inline]
    fn mul(self, rhs: Self) -> Self::Output {
        BinaryTower::new(self.bits.tower_mul(rhs.bits))
    }
}

impl_mul_variants!([T: TowerWord], BinaryTower<T>);

impl<T: TowerWord> ops::Div<Self> for &BinaryTower<T> {
    type Output = BinaryTower<T>;

    #[allow(clippy::suspicious_arithmetic_impl)]
    fn div(self, rhs: Self) -> Self::Output {
        self * rhs.inverse()
    }
}

impl_div_variants!([T: TowerWord], BinaryTower<T>);

#[cfg(any(test, feature = "proptest"))]
impl<T: TowerWord> Arbitrary for BinaryTower<T> {
    type Parameters = ();

    fn arbitrary_with(_args: Self::Parameters) -> Self::Strategy {
        any::<u128>()
            .prop_map(|bits| Self::new(T::truncate(bits)))
            .boxed()
    }

    type Strategy = BoxedStrategy<Self>;
}

#[cfg(test)]
mod tests {
    use rand::{rngs::StdRng, SeedableRng};

    use super::*;
    use crate::{
        fields::{
            BinaryTower128, BinaryTower16, BinaryTower32, BinaryTower64, BinaryTower8, Gf256,
        },
        roots, UnivariatePolynomial,
    };

    /// The product by the tower's definition, one bit at the bottom: no Karatsuba and no table.
    fn oracle(a: u128, b: u128, bits: u32) -> u128 {
        if bits == 1 {
            return a & b;
        }
        let half = bits / 2;
        let mask = (1u128 << half) - 1;
        let (a0, a1, b0, b1) = (a & mask, a >> half, b & mask, b >> half);
        let alpha = 1u128 << (half / 2);
        let high = oracle(a1, b1, half);
        let low = oracle(a0, b0, half) ^ high;
        let cross = oracle(a0, b1, half) ^ oracle(a1, b0, half) ^ oracle(high, alpha, half);
        low | (cross << half)
    }

    /// Field laws, the definition, and the round trips, at one level.
    fn laws<T: TowerWord>(bits: u32) {
        type E<T> = BinaryTower<T>;
        let mut rng = StdRng::seed_from_u64(1371);
        for _ in 0..64 {
            let (a, b, c) = (
                E::<T>::random(&mut rng),
                E::<T>::random(&mut rng),
                E::<T>::random(&mut rng),
            );
            assert_eq!(
                (a * b).bits.widen(),
                oracle(a.bits.widen(), b.bits.widen(), bits)
            );
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!(a.square(), a * a);
            let mut conjugate = a;
            for _ in 0..bits {
                conjugate = conjugate.square();
            }
            assert_eq!(conjugate, a, "a^(2^{bits}) = a");
            if !a.is_zero() {
                assert_eq!(a * a.inverse(), E::<T>::one());
            }
            assert_eq!(E::<T>::from_str(&a.to_string()), Ok(a));
            let bytes = bincode::serialize(&a).unwrap();
            assert_eq!(bytes.len() as u32, bits / 8);
            assert_eq!(bincode::deserialize::<E<T>>(&bytes).unwrap(), a);
        }
        // The generator of this level satisfies X² = αX + 1, with α the one below.
        let x = E::<T>::new(T::truncate(1 << (bits / 2)));
        let alpha = E::<T>::new(T::truncate(1 << (bits / 4)));
        assert_eq!(x * x, alpha * x + E::<T>::one());
        assert_eq!(x.bits, T::ONE.tower_mul_generator());
    }

    #[test]
    fn test_each_level_is_a_field() {
        laws::<u8>(8);
        laws::<u16>(16);
        laws::<u32>(32);
        laws::<u64>(64);
        laws::<u128>(128);
    }

    /// The table covers every pair of GF(2^8), and every nonzero element has its inverse.
    #[test]
    fn test_the_byte_level_exhaustively() {
        for a in 0..=255u8 {
            for b in 0..=255u8 {
                assert_eq!(
                    u128::from(a.tower_mul(b)),
                    oracle(a.into(), b.into(), 8),
                    "{a:#x} * {b:#x}"
                );
            }
            if a != 0 {
                assert_eq!(a.tower_mul(a.tower_inverse()), 1);
            }
        }
    }

    /// Products another implementation computes: Binius's own test values
    /// (`IrreducibleOSS/binius` `47675e19`, `crates/field/src/binary_field.rs`, Apache-2.0).
    #[test]
    fn test_agrees_with_binius() {
        for (a, b, product) in [(0x1b, 0xa8, 0x09), (0x76, 0x51, 0x84), (0x42, 0x66, 0xea)] {
            assert_eq!(
                BinaryTower8::new(a) * BinaryTower8::new(b),
                BinaryTower8::new(product)
            );
        }
        for (a, b, product) in [
            (0x48a8, 0xf8a4, 0x3656),
            (0x448b, 0x0585, 0x47d3),
            (0xf62c, 0xf62c, 0x37bb),
        ] {
            assert_eq!(
                BinaryTower16::new(a) * BinaryTower16::new(b),
                BinaryTower16::new(product)
            );
        }
        for (a, b, product) in [
            (0xc84d619110831cef, 0xa14f, 0x3565086d6b9ef595),
            (0xf404210706070403, 0x6b44, 0x790541c54ffa2ede),
            (0x6b44000404006b44, 0x6b44000404006b44, 0xc59751e6f1769000),
        ] {
            assert_eq!(
                BinaryTower64::new(a) * BinaryTower64::new(b),
                BinaryTower64::new(product)
            );
        }
    }

    /// The tower's GF(2^8) is isomorphic to the AES field: the powers of a root of the AES
    /// polynomial carry one multiplication table onto the other.
    #[test]
    fn test_the_byte_level_is_isomorphic_to_the_aes_field() {
        let modulus = [1u64, 1, 0, 1, 1, 0, 0, 0, 1].map(<BinaryTower8 as FiniteField>::new);
        let f = UnivariatePolynomial::new(&modulus);
        let found = roots(&f, &mut StdRng::seed_from_u64(1371));
        assert_eq!(found.len(), 8);
        let image = |pattern: u64| {
            (0..8)
                .filter(|i| pattern >> i & 1 == 1)
                .fold(BinaryTower8::ZERO, |sum, i| sum + found[0].pow(i))
        };
        for a in 0..256u64 {
            for b in 0..256u64 {
                let product = (Gf256::new(a) * Gf256::new(b)).coefficients();
                assert_eq!(image(a) * image(b), image(product));
            }
        }
    }

    /// The 128-bit level splits the GHASH polynomial `x^128 + x^7 + x^2 + x + 1`, as GF(2^128) must.
    #[test]
    fn test_the_ghash_polynomial_splits_at_128_bits() {
        let mut coefficients = [BinaryTower128::ZERO; 129];
        for i in [0, 1, 2, 7, 128] {
            coefficients[i] = BinaryTower128::ONE;
        }
        let f = UnivariatePolynomial::new(&coefficients);
        let found = roots(&f, &mut StdRng::seed_from_u64(1371));
        assert_eq!(found.len(), 128);
        let r = found[0];
        assert_eq!(
            r.pow(128) + r.pow(7) + r.square() + r + BinaryTower128::ONE,
            BinaryTower128::ZERO
        );
    }

    #[test]
    fn test_orders_indices_and_embeddings() {
        assert_eq!(BinaryTower8::order_u128(), Some(256));
        assert_eq!(BinaryTower32::order_u128(), Some(1 << 32));
        assert_eq!(BinaryTower64::order_u128(), Some(1 << 64));
        assert_eq!(BinaryTower128::order_u128(), None);
        assert_eq!(BinaryTower128::order_limbs(), &[0, 0, 1]);

        assert_eq!(BinaryTower16::element_at(1 << 16), None);
        assert_eq!(
            BinaryTower128::element_at(u128::MAX),
            Some(BinaryTower128::new(u128::MAX))
        );
        for text in ["256", "", "-1", "x"] {
            assert!(
                <BinaryTower8 as FiniteField>::from_str(text).is_err(),
                "{text}"
            );
        }
        assert_eq!(<BinaryTower64 as FiniteField>::new(5), BinaryTower64::ONE);

        let mut rng = StdRng::seed_from_u64(1371);
        for _ in 0..64 {
            let (a, b) = (
                BinaryTower32::random(&mut rng),
                BinaryTower32::random(&mut rng),
            );
            assert_eq!(
                BinaryTower128::from(a * b),
                BinaryTower128::from(a) * BinaryTower128::from(b)
            );
        }
    }

    /// 274177 divides 2^64 + 1, so this root lies in no smaller level.
    #[test]
    fn test_roots_of_unity_at_128_bits() {
        let mut rng = StdRng::seed_from_u64(1371);
        let root = BinaryTower128::try_root_of_unity(274177, &mut rng).unwrap();
        assert_ne!(root, BinaryTower128::ONE);
        assert_eq!(root.pow(274177), BinaryTower128::ONE);
        assert!(BinaryTower128::try_root_of_unity(2, &mut rng).is_err());
    }

    #[test]
    #[should_panic(expected = "does not have a multiplicative inverse")]
    fn test_zero_has_no_inverse() {
        let _ = BinaryTower128::ZERO.inverse();
    }
}
