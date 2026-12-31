//! Finite fields

mod batch_inverse;
mod binary_field;
mod binary_tower;
mod binomial_extension;
mod budgeted_generator;
mod context_prime;
mod context_prime_slices;
mod discrete_log;
mod element_algebra;
mod extension_field;
mod finite_field;
mod irreducible_polynomials;
mod montgomery_256;
mod montgomery_384;
mod nth_root;
mod packed_schoolbook;
mod prime_field_256;
mod prime_field_32;
mod prime_field_384;
mod prime_field_64;
mod residue;
mod runtime_extension;
mod runtime_prime;
mod sqrt;
pub mod two_adic;
mod wide_prime_field;
mod word_representation;

pub use batch_inverse::{batch_inverse, batch_invert};
pub use binary_field::BinaryFieldElement;
pub use binary_tower::{BinaryTower, TowerWord};
pub use binomial_extension::{
    base_order as binomial_base_order, frobenius_table as binomial_frobenius_table,
    power_limbs as binomial_power_limbs, BinomialExtension, BinomialModulus,
};
pub use budgeted_generator::{try_primitive_element_with_budget, GeneratorSearchError};
pub use context_prime::{ContextPrimeElement, PrimeContextError, PrimeFieldContext};
pub use context_prime_slices::PrimeSliceError;
pub use discrete_log::{discrete_log, DiscreteLog, DiscreteLogBudget};
pub use element_algebra::{
    absolute_norm, absolute_trace, conjugates, degree_over_prime_field, extension_degree,
    frobenius, in_subfield, integer_image, is_primitive, minimal_polynomial, minimal_polynomial_in,
    multiplicative_order, prime_subfield_element, MultiplicativeOrderError, PrimeSubfieldError,
};
pub use extension_field::{ExtensionFieldElement, IrreduciblePolynomial};
pub use finite_field::{
    trim_limbs, ConcurrentJob, FiniteField, KnownOrder, ParseFieldElementError, PreparedFactor,
    RootOfUnityError,
};
pub use irreducible_polynomials::{Modulus13Pow4, X4_X_1, X5_X2_1, X8_X4_X3_X2_1, X8_X4_X3_X_1};
pub use nth_root::{all_nth_roots, is_nth_power, nth_root, NthRootError};
pub use prime_field_256::{
    Bls12_377Fr, Bls12_377FrModulus, Bls12_381Fr, Bls12_381FrModulus, Bn254Fq, Bn254FqModulus,
    Bn254Fr, Bn254FrModulus, Curve25519Fq, Curve25519FqModulus, Curve25519Fr, Curve25519FrModulus,
    PallasFq, PallasFr, PallasFrModulus, PrimeFieldElement256, PrimeModulus256, Proth68Fr,
    Proth68FrModulus, Secp256k1Fq, Secp256k1FqModulus, Secp256k1Fr, Secp256k1FrModulus, VestaFq,
    VestaFr, VestaFrModulus, BLS12_377_FR_MODULUS_DECIMAL, BLS12_381_FR_MODULUS_DECIMAL,
    BN254_FQ_MODULUS_DECIMAL, BN254_FR_MODULUS_DECIMAL, CURVE25519_FQ_MODULUS_DECIMAL,
    CURVE25519_FR_MODULUS_DECIMAL, PALLAS_FR_MODULUS_DECIMAL, SECP256K1_FQ_MODULUS_DECIMAL,
    SECP256K1_FR_MODULUS_DECIMAL, VESTA_FR_MODULUS_DECIMAL,
};
pub use prime_field_32::PrimeFieldElement32;
pub use prime_field_384::{
    Bls12_377Fq, Bls12_377FqModulus, Bls12_381Fq, Bls12_381FqModulus, PrimeFieldElement384,
    PrimeModulus384, BLS12_377_FQ_MODULUS_DECIMAL, BLS12_381_FQ_MODULUS_DECIMAL,
};
pub use prime_field_64::PrimeFieldElement64;
pub use runtime_extension::{
    ExtensionFieldError, RuntimeExtensionField, MAX_RUNTIME_EXTENSION_DEGREE,
};
pub use runtime_prime::{ModulusError, RuntimePrimeField, MAX_RUNTIME_MODULUS};
pub use sqrt::legendre_symbol;
pub use word_representation::{MontgomeryRepresentation, WordRepresentation};

// === non-prime fields ===
//
// Named here rather than left to callers because `for_each_field!` expands to these paths, and a
// test body generic over the field has to be able to say which fields it means.

/// GF(2^8) = GF(2)\[x\] / (x^8 + x^4 + x^3 + x + 1), the AES modulus.
pub type Gf256 = BinaryFieldElement<X8_X4_X3_X_1>;

/// GF(2^8) = GF(2)\[x\] / (x^8 + x^4 + x^3 + x^2 + 1), the Fukuoka MQ Challenge modulus.
///
/// Isomorphic to [`Gf256`] and **not interchangeable with it**: the two reduce modulo different
/// polynomials, so the same pair of bytes has two different products. A type alias rather than a
/// comment because the distinction has to be stated at the point where an instance names its field.
pub type Gf256Mq = BinaryFieldElement<X8_X4_X3_X2_1>;

/// GF(2^4) = GF(2)\[x\] / (x^4 + x + 1), the modulus Singular's `(2^4,a)` and M4GB use (#1791).
pub type Gf16 = BinaryFieldElement<X4_X_1>;

/// GF(2^5) = GF(2)\[x\] / (x^5 + x^2 + 1).
pub type Gf32 = BinaryFieldElement<X5_X2_1>;

/// GF(13^4) = GF(13)\[x\] / (x^4 + x^3 + 1), an extension of odd characteristic.
pub type Gf13Pow4 = ExtensionFieldElement<13, 4, Modulus13Pow4>;

// === 32-bit prime fields ===
//
// A residue below 2^32 fits in four bytes, and the dense elimination kernel is bandwidth-bound
// once the matrix leaves L2, so the same computation over one of these moves half the bytes it
// does over the 64-bit-backed type of the same modulus. See `docs/guide/finite-fields.md`,
// "A 32-bit prime field", for what that is worth measured, and `examples/field_width.rs` for the instrument.

/// GF(2), the coefficient field of Boolean polynomial systems.
///
/// The one declared modulus that is not odd, so it keeps the wide-remainder multiplication path
/// rather than reaching Montgomery form — `2^32` is not invertible modulo an even number. The
/// branch is on the const generic, so it costs nothing at run time. [`Gf32`] and [`Gf256`] are
/// extensions of this field, reached through a different type.
pub type Zp2 = PrimeFieldElement32<2>;

/// Z mod 31, a small odd prime for dense quadratic systems.
pub type Zp31 = PrimeFieldElement32<31>;

/// Z mod 32003, the 15-bit prime every published Gröbner timing table uses.
///
/// Allan Steel's Magma comparison runs its whole modular column over this field, because the
/// comparands "handle small primes only up to 16 bits" — so it is the arithmetic regime those
/// engines were tuned for. It is the corpus's small-prime reference characteristic
/// (`SMALL_PRIME_CHARACTERISTIC`),
/// and 32-bit rather than 64-bit so that the regime being measured is the narrow one.
pub type Zp32003 = PrimeFieldElement32<32003>;

/// Z mod 65537, Proth prime 2^16 + 1. [`Zp65537`] is the same field backed by a `u64`.
pub type Zp65537_32 = PrimeFieldElement32<65537>;

/// Z mod 3329, ML-KEM's modulus (FIPS 203). `3329 - 1 = 2^8 · 13`: 17 is a primitive 256th
/// root of unity and there is no 512th, so its ring's transform stops at quadratic factors
/// ([`NegacyclicDomain`](crate::NegacyclicDomain) with `leaf = 2`).
pub type Zp3329 = PrimeFieldElement32<3329>;

/// Z mod 12289, Falcon's modulus. `12289 - 1 = 2^12 · 3`, so the transform of its degree-512 and
/// degree-1024 rings is complete.
pub type Zp12289 = PrimeFieldElement32<12289>;

/// Z mod 8380417 = 2^23 - 2^13 + 1, ML-DSA's modulus (FIPS 204). 1753 is a primitive 512th root of
/// unity, so the transform of its degree-256 ring is complete.
pub type Zp8380417 = PrimeFieldElement32<8380417>;

/// Mersenne prime 2^31 - 1. [`Zp2147483647`] is the same field backed by a `u64`.
pub type Mersenne31 = PrimeFieldElement32<2147483647>;

/// BabyBear, 2^31 - 2^27 + 1 = 2013265921. NTT-friendly: 2^27 divides p - 1.
pub type BabyBear = PrimeFieldElement32<2013265921>;

/// KoalaBear, 2^31 - 2^24 + 1 = 2130706433, a 31-bit prime with two-adicity 24.
pub type KoalaBear = PrimeFieldElement32<2130706433>;

// === Binomial extensions of the STARK primes (#1371) ===
//
// The moduli are the ones Plonky3 uses, so challenge-field values carry over unchanged. See
// `docs/guide/finite-fields.md`, "Binomial extensions".

crate::binomial_extension!(
    BabyBear4,
    BabyBear4Modulus,
    BabyBear,
    4,
    11,
    "BabyBear⁴ = `BabyBear[x]/(x⁴ − 11)`, a 124-bit field."
);
crate::binomial_extension!(
    KoalaBear4,
    KoalaBear4Modulus,
    KoalaBear,
    4,
    3,
    "KoalaBear⁴ = `KoalaBear[x]/(x⁴ − 3)`, a 124-bit field."
);
crate::binomial_extension!(
    Goldilocks2,
    Goldilocks2Modulus,
    Zp18446744069414584321,
    2,
    7,
    "Goldilocks² = `GF(2⁶⁴ − 2³² + 1)[x]/(x² − 7)`, a 128-bit field."
);
crate::binomial_extension!(
    Goldilocks3,
    Goldilocks3Modulus,
    Zp18446744069414584321,
    3,
    2,
    "Goldilocks³ = `GF(2⁶⁴ − 2³² + 1)[x]/(x³ − 2)`, a 192-bit field."
);
crate::binomial_extension!(
    Mersenne31Complex,
    Mersenne31ComplexModulus,
    Mersenne31,
    2,
    2147483646,
    "Mersenne-31² = `GF(2³¹ − 1)[i]/(i² + 1)`, the complex extension Circle STARKs use."
);
crate::binomial_extension!(
    Mersenne31Complex3,
    Mersenne31Complex3Modulus,
    Mersenne31Complex,
    3,
    (Mersenne31Complex::new([0, 5].map(Mersenne31::new))),
    "(Mersenne-31²)³ = `Mersenne31Complex[x]/(x³ − 5i)`, a 186-bit field."
);

// === Binary towers (#1371) ===
//
// Binius's tower and basis. See `docs/guide/finite-fields.md`, "Binary towers".

/// GF(2^8) in the binary tower basis. Not interchangeable with [`Gf256`].
pub type BinaryTower8 = BinaryTower<u8>;

/// GF(2^16) in the binary tower basis.
pub type BinaryTower16 = BinaryTower<u16>;

/// GF(2^32) in the binary tower basis.
pub type BinaryTower32 = BinaryTower<u32>;

/// GF(2^64) in the binary tower basis.
pub type BinaryTower64 = BinaryTower<u64>;

/// GF(2^128) in the binary tower basis.
pub type BinaryTower128 = BinaryTower<u128>;

// === 64-bit prime fields ===

/// Z mod 7
pub type Zp7 = PrimeFieldElement64<7>;

/// Z mod 13
pub type Zp13 = PrimeFieldElement64<13>;

/// Z mod 541
pub type Zp541 = PrimeFieldElement64<541>;

/// Z mod 1091
pub type Zp1091 = PrimeFieldElement64<1091>;

/// Z mod 65537, Proth prime 2^16 + 1.
pub type Zp65537 = PrimeFieldElement64<65537>;

/// Z mod 2147483647, Mersenne prime 2^31 - 1.
pub type Zp2147483647 = PrimeFieldElement64<2147483647>;

/// Z mod 1481823929, the 31-bit prime of the shape-certificate experiments (ePrint 2025/814).
pub type Zp1481823929 = PrimeFieldElement64<1481823929>;

/// 2^62 - 111 * 2^39 + 1 = 4611624995532046337
pub type Zp4611624995532046337 = PrimeFieldElement64<4611624995532046337>;

/// 2^64 - 2^32 + 1 = 18446744069414584321
pub type Zp18446744069414584321 = PrimeFieldElement64<18446744069414584321>;

/// 2^64 - 59 = 18446744073709551557 is the largest 64-bit prime.
pub type Zp18446744073709551557 = PrimeFieldElement64<18446744073709551557>;

/// 2^64 - 353 = 18446744073709551263, a full-width 64-bit prime.
pub type Zp18446744073709551263 = PrimeFieldElement64<18446744073709551263>;

// A prime between 2^64 and 2^128 is a two-limb `PrimeModulus256`: see `Proth68Fr`. The `u128`
// field that used to serve that range was removed in #1719.
