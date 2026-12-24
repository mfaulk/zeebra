/// Conversion between field elements, stored residues, and canonical residues.
///
/// Stored residues must be in `0..modulus`. The two stored-residue conversions must be inverses
/// and `raw(a * b)` must equal `raw(a) * canonical(b) mod modulus`.
pub enum WordRepresentation<F> {
    U32 {
        modulus: u32,
        /// Whether to offer the small-word representation used by 32-bit field storage.
        small: bool,
        raw: fn(&F) -> u32,
        element: fn(u32) -> F,
        canonical: fn(&F) -> u32,
    },
    U64 {
        modulus: u64,
        raw: fn(&F) -> u64,
        element: fn(u64) -> F,
        canonical: fn(&F) -> u64,
        /// Reduce any double-word value modulo the field's modulus.
        fold: fn(u128) -> u64,
    },
}

/// A prime field's stored four-limb Montgomery residues, radix `2^256`, for the 9-limb lane
/// (`crate::linalg::lane::wide`, #1817).
///
/// `limbs` reads the stored residue `x * 2^256 mod modulus`, little-endian and below `modulus`.
/// `element` is its inverse on `[0, modulus)` and must be given a reduced residue.
pub struct MontgomeryRepresentation<F> {
    /// The odd prime, as little-endian limbs.
    pub modulus: [u64; 4],
    pub limbs: fn(&F) -> [u64; 4],
    pub element: fn([u64; 4]) -> F,
}
