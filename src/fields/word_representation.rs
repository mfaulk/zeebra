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
