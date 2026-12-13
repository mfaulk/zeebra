use super::MacaulayMatrix;
use crate::{util::Sha256, FiniteField};

/// The canonical encoding's version, in the digest's first line.
///
/// Bumped only when the encoding changes, which invalidates every pinned digest at once. A change
/// to the encoding that did not bump it would make a matrix that moved indistinguishable from one
/// that did not.
const ENCODING: &str = "zeebra-f4-matrix/1";

/// Why the field's identity is in the digest.
///
/// It was not, in the first cut, and the corpus caught it immediately: `cyclic-5` over `Zp2` and
/// over `Gf256Mq` digested **identically**. Cyclic's coefficients are `±1`, `Display` writes `1` for
/// the one of every field in this crate, and the matrices really are entry-for-entry equal — so a
/// digest over the entries alone cannot tell a GF(2) corpus entry from a GF(2^8) one, and the two
/// would have been interchangeable in a per-field-width comparison. Which is the exact axis #262
/// and H14 exist to measure.
const FIELD_LINE: &str = "field";

/// The digest of a matrix: the first 16 hex digits of the sha256 of its canonical encoding.
///
/// Streamed rather than built as one string, because the largest corpus matrices have hundreds of
/// thousands of entries and the digest must not cost more than the elimination it labels.
///
/// Field elements go in through [`std::fmt::Display`], whose round trip is the `FiniteField`
/// contract — so the encoding is canonical over every field in the crate, including the extensions
/// where an integer embedding is not injective.
pub fn digest_of<const N: usize, F: FiniteField>(matrix: &MacaulayMatrix<N, F>) -> String {
    let mut hasher = Sha256::new();
    let mut line = String::new();

    hasher.update(ENCODING.as_bytes());
    hasher.update(b"\n");
    line.clear();
    line.push_str(&format!(
        "{} {}\ndim {} {} {}\n",
        FIELD_LINE,
        std::any::type_name::<F>(),
        matrix.num_rows(),
        matrix.num_columns(),
        matrix.nonzeros()
    ));
    hasher.update(line.as_bytes());

    for (index, monomial) in matrix.columns().iter().enumerate() {
        line.clear();
        line.push_str(&format!("col {} {}\n", index, monomial));
        hasher.update(line.as_bytes());
    }

    for (index, origin) in matrix.row_origins().iter().enumerate() {
        line.clear();
        line.push_str(&format!(
            "row {} {:?} {} {}\n",
            index, origin.kind, origin.basis_index, origin.multiplier
        ));
        hasher.update(line.as_bytes());

        for (column, value) in matrix.matrix().row(index).entries() {
            line.clear();
            line.push_str(&format!("  {} {}\n", column, value));
            hasher.update(line.as_bytes());
        }
    }

    hasher.hex()[..16].to_string()
}
