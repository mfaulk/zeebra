//! Binomial extensions `F[x]/(x^D - W)` of a field of order `q < 2^64` (#1371): the challenge fields
//! of STARK systems. BabyBear⁴, KoalaBear⁴, Goldilocks², Goldilocks³, Mersenne-31² and its cubic
//! extension, whose base is itself a binomial extension. `q` is `p` when the base is prime.
//!
//! Three things are specialised where the generic
//! [`ExtensionFieldElement`](super::ExtensionFieldElement) uses general structure:
//!
//! - **Multiplication** is a schoolbook product in the base field, folded by `x^D = W`: `D²`
//!   base products and `D - 1` products by `W`. There is no polynomial division.
//! - **Frobenius** `a ↦ a^q` is coefficientwise: `x^q = W^{(q-1)/D} x` when `D | q - 1`, so
//!   coefficient `i` is multiplied by a precomputed constant `W^{i(q-1)/D}`.
//! - **Inversion** goes through the norm to the base field. `r = φ(a) φ²(a) ⋯ φ^{D-1}(a)` gives
//!   `a · r = N(a)`, a base element, so `a⁻¹ = r · N(a)⁻¹`. That is one base inversion where
//!   Fermat's little theorem would need about `D log p` extension products.
//!
//! The generic type stays the oracle: the tests check every product, square and inverse against
//! it at the same modulus wherever its `u128` order holds the field.

use std::{
    fmt::{Debug, Display, Formatter},
    hash::{Hash, Hasher},
    marker::PhantomData,
    ops,
};

use rand::{CryptoRng, RngCore};
use serde::{
    de::{self, SeqAccess, Visitor},
    ser::{Serialize, SerializeTuple, Serializer},
    Deserialize, Deserializer,
};

use crate::{
    fields::KnownOrder,
    identities::{One, Zero},
    impl_add_variants, impl_div_variants, impl_mul_variants, impl_sub_variants, FiniteField,
    ParseFieldElementError, Ring,
};

/// The modulus `x^D - W` of a binomial extension of `F`, and the constants derived from it.
///
/// Declared with [`binomial_extension!`](crate::binomial_extension), which computes the
/// constants once per process. `x^D - W` must be irreducible over `F`, whose order `q` must fit in
/// a `u64`, and `D` must divide `q - 1`; the declaration's tests check both.
pub trait BinomialModulus<F: KnownOrder + 'static, const D: usize>: 'static {
    /// `W`.
    fn w() -> F;

    /// `frobenius()[k][i] = W^{i k (q-1)/D}`: `φ^k` multiplies coefficient `i` by it.
    fn frobenius() -> &'static [[F; D]; D];

    /// `q^D`, little-endian, trimmed.
    fn order_limbs() -> &'static [u64];

    /// `[1, 0, ..., 0]`, the multiplicative identity.
    const ONE: [F; D];
}

/// An element `c_0 + c_1 x + ... + c_{D-1} x^{D-1}` of `F[x]/(x^D - W)`.
pub struct BinomialExtension<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> {
    coefficients: [F; D],
    modulus: PhantomData<M>,
}

// Written out rather than derived: a derive would bound the marker `M` by each trait.

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> Clone
    for BinomialExtension<F, D, M>
{
    fn clone(&self) -> Self {
        *self
    }
}

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> Copy
    for BinomialExtension<F, D, M>
{
}

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> PartialEq
    for BinomialExtension<F, D, M>
{
    fn eq(&self, other: &Self) -> bool {
        self.coefficients == other.coefficients
    }
}

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> Eq
    for BinomialExtension<F, D, M>
{
}

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> Hash
    for BinomialExtension<F, D, M>
{
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.coefficients.hash(state);
    }
}

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> Debug
    for BinomialExtension<F, D, M>
{
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        Display::fmt(self, f)
    }
}

/// `[c_0, c_1, ..., c_{D-1}]`, which [`FiniteField::from_str`] reads back.
impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> Display
    for BinomialExtension<F, D, M>
{
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "[")?;
        for (i, c) in self.coefficients.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{}", c)?;
        }
        write!(f, "]")
    }
}

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> Default
    for BinomialExtension<F, D, M>
{
    fn default() -> Self {
        Self::ZERO
    }
}

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> BinomialExtension<F, D, M> {
    /// The element with these coefficients, constant first.
    pub const fn new(coefficients: [F; D]) -> Self {
        Self {
            coefficients,
            modulus: PhantomData,
        }
    }

    /// The coefficients, constant first.
    pub fn coefficients(&self) -> &[F; D] {
        &self.coefficients
    }

    /// The base-field element `c`, embedded.
    pub fn from_base(c: F) -> Self {
        let mut coefficients = [F::ZERO; D];
        coefficients[0] = c;
        Self::new(coefficients)
    }

    /// `φ^k(self) = self^{q^k}`, from the precomputed constants, with `q` the order of `F`. It fixes `F`.
    pub fn frobenius(&self, k: usize) -> Self {
        let table = &M::frobenius()[k % D];
        let mut coefficients = self.coefficients;
        for (c, t) in coefficients.iter_mut().zip(table) {
            *c *= *t;
        }
        Self::new(coefficients)
    }

    /// The norm `N(a) = a φ(a) ⋯ φ^{D-1}(a)`, which lies in the base field.
    pub fn norm(&self) -> F {
        let conjugates = self.conjugate_product();
        self.constant_of_product(&conjugates)
    }

    /// `self²`: `D(D+1)/2` base products, not `D²`.
    pub fn square(&self) -> Self {
        let c = &self.coefficients;
        let mut wide = [[F::ZERO; D]; 2];
        for i in 0..D {
            let (high, low) = ((2 * i) / D, (2 * i) % D);
            wide[high][low] += c[i] * c[i];
            for j in i + 1..D {
                let product = c[i] * c[j];
                let (high, low) = ((i + j) / D, (i + j) % D);
                wide[high][low] += product.double();
            }
        }
        Self::fold(wide)
    }

    /// `φ(a) φ²(a) ⋯ φ^{D-1}(a)`.
    fn conjugate_product(&self) -> Self {
        let mut product = Self::ONE;
        for k in 1..D {
            product *= self.frobenius(k);
        }
        product
    }

    /// The constant coefficient of `self · other`, which is all a norm needs.
    fn constant_of_product(&self, other: &Self) -> F {
        let (a, b) = (&self.coefficients, &other.coefficients);
        let mut folded = F::ZERO;
        for i in 1..D {
            folded += a[i] * b[D - i];
        }
        a[0] * b[0] + M::w() * folded
    }

    /// `low + W · high`, where `wide = [low, high]` holds a product's `2D - 1` coefficients.
    fn fold(wide: [[F; D]; 2]) -> Self {
        let [mut low, high] = wide;
        let w = M::w();
        for (l, h) in low.iter_mut().zip(high) {
            *l += w * h;
        }
        Self::new(low)
    }
}

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> Zero
    for BinomialExtension<F, D, M>
{
    const ZERO: Self = Self::new([F::ZERO; D]);

    fn is_zero(&self) -> bool {
        self.coefficients.iter().all(|c| c.is_zero())
    }
}

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> One
    for BinomialExtension<F, D, M>
{
    const ONE: Self = Self::new(M::ONE);
}

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> Ring
    for BinomialExtension<F, D, M>
{
}

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> FiniteField
    for BinomialExtension<F, D, M>
{
    /// The base element `val`, embedded.
    fn new(val: u64) -> Self {
        Self::from_base(F::new(val))
    }

    /// `[c_0, ..., c_{D-1}]` as [`Display`] writes it, each coefficient as the base field reads
    /// one; or a bare decimal, read as the element's index ([`KnownOrder::element_at`]).
    fn from_str(value: &str) -> Result<Self, ParseFieldElementError> {
        let trimmed = value.trim();
        let Some(inner) = trimmed.strip_prefix('[') else {
            let digits = trimmed.strip_prefix('+').unwrap_or(trimmed);
            let index: u128 = digits
                .parse()
                .map_err(|_| ParseFieldElementError::OutOfRange)?;
            return Self::element_at(index).ok_or(ParseFieldElementError::OutOfRange);
        };
        let inner = inner
            .strip_suffix(']')
            .ok_or(ParseFieldElementError::OutOfRange)?;
        let parts = top_level_parts(inner);
        if parts.len() != D {
            return Err(ParseFieldElementError::OutOfRange);
        }
        let mut coefficients = [F::ZERO; D];
        for (c, part) in coefficients.iter_mut().zip(parts) {
            *c = F::from_str(part.trim())?;
        }
        Ok(Self::new(coefficients))
    }

    fn random<R: RngCore + CryptoRng>(rng: &mut R) -> Self {
        let mut coefficients = [F::ZERO; D];
        for c in coefficients.iter_mut() {
            *c = F::random(rng);
        }
        Self::new(coefficients)
    }

    /// Through the norm: `a⁻¹ = (φ(a) ⋯ φ^{D-1}(a)) · N(a)⁻¹`.
    ///
    /// # Panics
    /// If `self` is zero.
    fn inverse(&self) -> Self {
        assert!(
            !self.is_zero(),
            "The zero element does not have a multiplicative inverse."
        );
        let conjugates = self.conjugate_product();
        let norm = self.constant_of_product(&conjugates);
        let scale = norm.inverse();
        let mut coefficients = conjugates.coefficients;
        for c in coefficients.iter_mut() {
            *c *= scale;
        }
        Self::new(coefficients)
    }
}

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> KnownOrder
    for BinomialExtension<F, D, M>
{
    fn order_limbs() -> &'static [u64] {
        M::order_limbs()
    }

    fn characteristic_limbs() -> &'static [u64] {
        F::characteristic_limbs()
    }

    /// The constant coefficient's coordinate, when every other coefficient is zero. The base may
    /// itself be an extension, and then its own coordinate decides.
    fn prime_subfield_residue(&self) -> Option<Vec<u64>> {
        if self.coefficients[1..].iter().all(|c| c.is_zero()) {
            self.coefficients[0].prime_subfield_residue()
        } else {
            None
        }
    }

    /// The base-`q` digits of `index` as coefficients, constant first, as for
    /// [`ExtensionFieldElement`](super::ExtensionFieldElement). `None` past the field's order.
    fn element_at(index: u128) -> Option<Self> {
        let q = u128::from(base_order::<F>());
        let mut coefficients = [F::ZERO; D];
        let mut remaining = index;
        for c in coefficients.iter_mut() {
            *c = F::element_at(remaining % q)?;
            remaining /= q;
        }
        (remaining == 0).then(|| Self::new(coefficients))
    }
}

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>>
    ops::Add<&BinomialExtension<F, D, M>> for &BinomialExtension<F, D, M>
{
    type Output = BinomialExtension<F, D, M>;

    fn add(self, rhs: &BinomialExtension<F, D, M>) -> Self::Output {
        let mut coefficients = self.coefficients;
        for (c, r) in coefficients.iter_mut().zip(&rhs.coefficients) {
            *c += *r;
        }
        BinomialExtension::new(coefficients)
    }
}

impl_add_variants!([F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>], BinomialExtension<F, D, M>);

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>>
    ops::Sub<&BinomialExtension<F, D, M>> for &BinomialExtension<F, D, M>
{
    type Output = BinomialExtension<F, D, M>;

    fn sub(self, rhs: &BinomialExtension<F, D, M>) -> Self::Output {
        let mut coefficients = self.coefficients;
        for (c, r) in coefficients.iter_mut().zip(&rhs.coefficients) {
            *c -= *r;
        }
        BinomialExtension::new(coefficients)
    }
}

impl_sub_variants!([F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>], BinomialExtension<F, D, M>);

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> ops::Neg
    for BinomialExtension<F, D, M>
{
    type Output = BinomialExtension<F, D, M>;

    fn neg(self) -> Self::Output {
        -&self
    }
}

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> ops::Neg
    for &BinomialExtension<F, D, M>
{
    type Output = BinomialExtension<F, D, M>;

    fn neg(self) -> Self::Output {
        let mut coefficients = self.coefficients;
        for c in coefficients.iter_mut() {
            *c = -*c;
        }
        BinomialExtension::new(coefficients)
    }
}

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> ops::Mul<Self>
    for &BinomialExtension<F, D, M>
{
    type Output = BinomialExtension<F, D, M>;

    /// Schoolbook in the base field, folded by `x^D = W`.
    fn mul(self, rhs: Self) -> Self::Output {
        let (a, b) = (&self.coefficients, &rhs.coefficients);
        let mut wide = [[F::ZERO; D]; 2];
        for i in 0..D {
            for j in 0..D {
                let (high, low) = ((i + j) / D, (i + j) % D);
                wide[high][low] += a[i] * b[j];
            }
        }
        BinomialExtension::fold(wide)
    }
}

impl_mul_variants!([F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>], BinomialExtension<F, D, M>);

impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> ops::Div<Self>
    for &BinomialExtension<F, D, M>
{
    type Output = BinomialExtension<F, D, M>;

    fn div(self, rhs: Self) -> Self::Output {
        self * &rhs.inverse()
    }
}

impl_div_variants!([F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>], BinomialExtension<F, D, M>);

/// The `D` coefficients as a tuple: `D`, `F` and the modulus are carried by the type.
impl<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> Serialize
    for BinomialExtension<F, D, M>
{
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut tuple = serializer.serialize_tuple(D)?;
        for c in &self.coefficients {
            tuple.serialize_element(c)?;
        }
        tuple.end()
    }
}

struct CoefficientsVisitor<F, const D: usize, M>(PhantomData<(F, M)>);

impl<'de, F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> Visitor<'de>
    for CoefficientsVisitor<F, D, M>
{
    type Value = BinomialExtension<F, D, M>;

    fn expecting(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} base-field coefficients", D)
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
        let mut coefficients = [F::ZERO; D];
        for (i, c) in coefficients.iter_mut().enumerate() {
            *c = seq
                .next_element()?
                .ok_or_else(|| de::Error::invalid_length(i, &self))?;
        }
        Ok(BinomialExtension::new(coefficients))
    }
}

impl<'de, F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>> Deserialize<'de>
    for BinomialExtension<F, D, M>
{
    fn deserialize<De: Deserializer<'de>>(deserializer: De) -> Result<Self, De::Error> {
        deserializer.deserialize_tuple(D, CoefficientsVisitor::<F, D, M>(PhantomData))
    }
}

/// The comma-separated parts of `text` outside any brackets: a coefficient of an extension base is
/// itself a bracketed list.
fn top_level_parts(text: &str) -> Vec<&str> {
    let (mut parts, mut depth, mut start) = (Vec::new(), 0i32, 0);
    for (i, c) in text.char_indices() {
        match c {
            '[' => depth += 1,
            ']' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(&text[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&text[start..]);
    parts
}

/// The order of the base field.
///
/// # Panics
/// If it does not fit in a `u64`.
#[doc(hidden)]
pub fn base_order<F: KnownOrder>() -> u64 {
    match F::order_limbs() {
        [q] => *q,
        _ => panic!("a binomial extension needs a base field of order below 2^64"),
    }
}

/// `p^d` as little-endian limbs, trimmed. For [`binomial_extension!`](crate::binomial_extension).
#[doc(hidden)]
pub fn power_limbs(p: u64, d: usize) -> Vec<u64> {
    let mut limbs = vec![1u64];
    for _ in 0..d {
        let mut carry = 0u128;
        for limb in limbs.iter_mut() {
            let product = u128::from(*limb) * u128::from(p) + carry;
            *limb = product as u64;
            carry = product >> 64;
        }
        if carry > 0 {
            limbs.push(carry as u64);
        }
    }
    limbs
}

/// The Frobenius table of `x^D - w` over a field of order `q`: row `k`, column `i`, is
/// `w^{i k (q-1)/D}`.
#[doc(hidden)]
pub fn frobenius_table<F: KnownOrder + 'static, const D: usize>(w: F) -> [[F; D]; D] {
    let gamma = w.pow(u128::from((base_order::<F>() - 1) / D as u64));
    let mut table = [[F::ONE; D]; D];
    for (k, row) in table.iter_mut().enumerate() {
        // x^{q^k} = gamma^{(q^k - 1)/(q - 1)} x, and gamma^{(q^k-1)/(q-1)} = prod_{j<k} gamma^{q^j}
        // = gamma^k, because gamma lies in F and so is fixed by the q-th power.
        let step = gamma.pow(k as u128);
        let mut power = F::ONE;
        for c in row.iter_mut() {
            *c = power;
            power *= step;
        }
    }
    table
}

/// Declare a binomial extension `F[x]/(x^D - W)`: a modulus type and an alias for the field.
///
/// ```
/// use zeebra::{binomial_extension, fields::BabyBear, FiniteField, One};
///
/// binomial_extension!(MyBabyBear4, MyBabyBear4Modulus, BabyBear, 4, 11, "BabyBear⁴.");
/// let a = MyBabyBear4::new([1, 2, 3, 4].map(BabyBear::new));
/// assert_eq!(a * a.inverse(), MyBabyBear4::one());
/// ```
///
/// `W` is an integer literal, or `(expression)` of the base field's type when it is not an integer.
#[macro_export]
macro_rules! binomial_extension {
    ($name:ident, $modulus:ident, $base:ty, $d:literal, $w:literal, $doc:literal) => {
        $crate::binomial_extension!(
            $name,
            $modulus,
            $base,
            $d,
            (<$base as $crate::FiniteField>::new($w)),
            $doc
        );
    };
    ($name:ident, $modulus:ident, $base:ty, $d:literal, ($w:expr), $doc:literal) => {
        #[doc = concat!("The modulus of [`", stringify!($name), "`].")]
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        pub struct $modulus;

        impl $crate::fields::BinomialModulus<$base, $d> for $modulus {
            fn w() -> $base {
                $w
            }

            fn frobenius() -> &'static [[$base; $d]; $d] {
                static TABLE: std::sync::OnceLock<[[$base; $d]; $d]> = std::sync::OnceLock::new();
                TABLE.get_or_init(|| {
                    $crate::fields::binomial_frobenius_table::<$base, $d>(Self::w())
                })
            }

            fn order_limbs() -> &'static [u64] {
                static ORDER: std::sync::OnceLock<Vec<u64>> = std::sync::OnceLock::new();
                ORDER.get_or_init(|| {
                    let q = $crate::fields::binomial_base_order::<$base>();
                    $crate::fields::binomial_power_limbs(q, $d)
                })
            }

            const ONE: [$base; $d] = {
                let mut one = [<$base as $crate::Zero>::ZERO; $d];
                one[0] = <$base as $crate::One>::ONE;
                one
            };
        }

        #[doc = $doc]
        pub type $name = $crate::fields::BinomialExtension<$base, $d, $modulus>;
    };
}

#[cfg(test)]
mod tests {
    use rand::{rngs::StdRng, SeedableRng};

    use super::*;
    use crate::fields::{
        BabyBear, BabyBear4, ExtensionFieldElement, Goldilocks2, Goldilocks3,
        IrreduciblePolynomial, KoalaBear, KoalaBear4, Mersenne31, Mersenne31Complex,
        Mersenne31Complex3, Zp18446744069414584321,
    };

    type Goldilocks = Zp18446744069414584321;

    /// `x^D - W` is irreducible: for `D` a power of two with `q ≡ 1 mod 4` (or `D = 2`), iff `W`
    /// is not a square; for `D = 3` with `3 | q - 1`, iff it is not a cube. And `D | q - 1`.
    fn irreducible<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>>() {
        let q = base_order::<F>();
        assert_eq!((q - 1) % D as u64, 0, "D divides q - 1");
        let w = M::w();
        match D {
            2 | 4 => {
                assert_ne!(w.pow(u128::from((q - 1) / 2)), F::ONE, "W is a square");
                if D == 4 {
                    assert_eq!(q % 4, 1);
                }
            }
            3 => assert_ne!(w.pow(u128::from((q - 1) / 3)), F::ONE, "W is a cube"),
            _ => unreachable!(),
        }
    }

    fn laws<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>>() {
        type E<F, const D: usize, M> = BinomialExtension<F, D, M>;
        irreducible::<F, D, M>();
        let mut rng = StdRng::seed_from_u64(1371);
        let q = base_order::<F>();
        for _ in 0..64 {
            let (a, b, c) = (
                E::<F, D, M>::random(&mut rng),
                E::<F, D, M>::random(&mut rng),
                E::<F, D, M>::random(&mut rng),
            );
            assert_eq!(a * b, b * a);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!(a.square(), a * a);
            assert_eq!(a.frobenius(1), a.pow(u128::from(q)));
            assert_eq!(a.frobenius(D), a);
            assert_eq!(a.frobenius(1) * b.frobenius(1), (a * b).frobenius(1));
            let norm = E::<F, D, M>::from_base(a.norm());
            let mut product = a;
            for k in 1..D {
                product *= a.frobenius(k);
            }
            assert_eq!(product, norm);
            if !a.is_zero() {
                assert_eq!(a * a.inverse(), E::<F, D, M>::one());
                assert_eq!(a.inverse(), a.pow_limbs(&order_minus_two::<F, D, M>()));
            }
            assert_eq!(E::<F, D, M>::from_str(&a.to_string()), Ok(a));
            let bytes = bincode::serialize(&a).unwrap();
            assert_eq!(bincode::deserialize::<E<F, D, M>>(&bytes).unwrap(), a);
        }
        let x = {
            let mut c = [F::ZERO; D];
            c[1 % D] = F::ONE;
            E::<F, D, M>::new(c)
        };
        assert_eq!(x.pow(D as u128), E::<F, D, M>::from_base(M::w()));
    }

    fn order_minus_two<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>>(
    ) -> Vec<u64> {
        let mut limbs = M::order_limbs().to_vec();
        let mut borrow = 2u64;
        for limb in limbs.iter_mut() {
            let (value, under) = limb.overflowing_sub(borrow);
            *limb = value;
            borrow = u64::from(under);
        }
        limbs
    }

    #[test]
    fn test_each_declared_extension_is_a_field() {
        laws::<BabyBear, 4, super::super::BabyBear4Modulus>();
        laws::<KoalaBear, 4, super::super::KoalaBear4Modulus>();
        laws::<Goldilocks, 2, super::super::Goldilocks2Modulus>();
        laws::<Goldilocks, 3, super::super::Goldilocks3Modulus>();
        laws::<Mersenne31, 2, super::super::Mersenne31ComplexModulus>();
        laws::<Mersenne31Complex, 3, super::super::Mersenne31Complex3Modulus>();
        assert_eq!(
            BabyBear4::order_limbs(),
            power_limbs(2013265921, 4).as_slice()
        );
        assert_eq!(Goldilocks3::order_limbs().len(), 3);
        let _ = (KoalaBear4::ONE, Goldilocks2::ONE, Mersenne31Complex::ONE);
    }

    /// The cubic extension over an extension base: Plonky3's `DTH_ROOT` for `W = 5i`, the order
    /// `p^6`, and the index and text forms, whose coefficients are themselves elements of a
    /// degree-2 field.
    #[test]
    fn test_the_cubic_extension_of_the_complex_extension() {
        let p = 2147483647u128;
        let root = Mersenne31Complex::from_base(Mersenne31::new(634005911));
        assert_eq!(
            super::super::Mersenne31Complex3Modulus::frobenius()[1][1],
            root
        );
        assert_eq!(
            Mersenne31Complex3::order_limbs(),
            power_limbs(p as u64, 6).as_slice()
        );
        assert_eq!(Mersenne31Complex3::characteristic_limbs(), &[p as u64]);

        let complex = |re, im| Mersenne31Complex::new([Mersenne31::new(re), Mersenne31::new(im)]);
        let a = Mersenne31Complex3::new([complex(1, 2), complex(3, 4), complex(0, 0)]);
        assert_eq!(
            Mersenne31Complex3::element_at(1 + 2 * p + 3 * p * p + 4 * p * p * p),
            Some(a)
        );
        assert_eq!(a.to_string(), "[[1, 2], [3, 4], [0, 0]]");
        assert_eq!(
            Mersenne31Complex3::from_str("[[1, 2], [3, 4], [0, 0]]"),
            Ok(a)
        );
        for text in [
            "[[1, 2], [3, 4]]",
            "[[1, 2], [3, 4], [0, 0]",
            "[1, 2, 3, 4, 0, 0]",
        ] {
            assert!(Mersenne31Complex3::from_str(text).is_err(), "{text}");
        }
    }

    /// The generic extension at the same modulus is the oracle.
    struct BabyBearX4Minus11;
    impl IrreduciblePolynomial<2013265921, 4> for BabyBearX4Minus11 {
        const COEFFICIENTS: [u64; 4] = [2013265921 - 11, 0, 0, 0];
    }
    struct KoalaBearX4Minus3;
    impl IrreduciblePolynomial<2130706433, 4> for KoalaBearX4Minus3 {
        const COEFFICIENTS: [u64; 4] = [2130706433 - 3, 0, 0, 0];
    }
    struct Mersenne31X2Plus1;
    impl IrreduciblePolynomial<2147483647, 2> for Mersenne31X2Plus1 {
        const COEFFICIENTS: [u64; 2] = [1, 0];
    }
    struct GoldilocksX2Minus7;
    impl IrreduciblePolynomial<18446744069414584321, 2> for GoldilocksX2Minus7 {
        const COEFFICIENTS: [u64; 2] = [18446744069414584321 - 7, 0];
    }

    fn agrees<F: KnownOrder + 'static, const D: usize, M: BinomialModulus<F, D>, const P: u64, G>()
    where
        G: IrreduciblePolynomial<P, D>,
    {
        let mut rng = StdRng::seed_from_u64(1371);
        let generic = |a: &BinomialExtension<F, D, M>| {
            ExtensionFieldElement::<P, D, G>::new(
                a.coefficients()
                    .map(|c| c.to_string().parse::<u64>().expect("a canonical residue")),
            )
        };
        for _ in 0..256 {
            let (a, b) = (
                BinomialExtension::<F, D, M>::random(&mut rng),
                BinomialExtension::<F, D, M>::random(&mut rng),
            );
            assert_eq!(generic(&(a * b)), generic(&a) * generic(&b));
            assert_eq!(generic(&a.square()), generic(&a) * generic(&a));
            assert_eq!(generic(&(a + b)), generic(&a) + generic(&b));
            if !a.is_zero() {
                assert_eq!(generic(&a.inverse()), generic(&a).inverse());
            }
        }
    }

    #[test]
    fn test_agrees_with_the_generic_extension() {
        agrees::<BabyBear, 4, super::super::BabyBear4Modulus, 2013265921, BabyBearX4Minus11>();
        agrees::<KoalaBear, 4, super::super::KoalaBear4Modulus, 2130706433, KoalaBearX4Minus3>();
        agrees::<
            Mersenne31,
            2,
            super::super::Mersenne31ComplexModulus,
            2147483647,
            Mersenne31X2Plus1,
        >();
        agrees::<
            Goldilocks,
            2,
            super::super::Goldilocks2Modulus,
            18446744069414584321,
            GoldilocksX2Minus7,
        >();
    }
}
