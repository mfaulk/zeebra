//! `GF(p^k)` on the command line (#2395): the field line `p^k/m`.
//!
//! The solver is generic over its field, and the library's dispatch serves
//! `RuntimeExtensionField`, so an extension runs the same code as a prime. What differs is the
//! text of an element. On the way in, the polynomial parser reads an integer coefficient as the
//! element at that index, the one whose base-`p` digits are its coordinates over the generator:
//! the convention of the field line itself, and over `GF(2^8)` the byte. On the way out the
//! solver prints an element as its bracketed coordinates, which [`indexed`] turns back into the
//! index, so the answer is in the input's own convention and reads back.

use zeebra::fields::{MAX_RUNTIME_EXTENSION_DEGREE, MAX_RUNTIME_MODULUS};
use zeebra::runtime_ring::Field;

/// Why a field line names no field this build serves.
#[derive(Debug)]
pub enum Refusal {
    /// A field this build does not serve: the characteristic or the degree is past its range.
    Unserved(String),
    /// Not a field: the line contradicts itself.
    Malformed(String),
}

/// The field `p^degree/modulus` names: `GF(p)[a] / (m)`, where the base-`p` digits of `modulus`
/// are the coefficients of `m`, constant term first.
pub fn field(p: u64, degree: u32, modulus: u64) -> Result<Field, Refusal> {
    if p < 2 {
        return Err(Refusal::Malformed(format!(
            "characteristic {} is not a prime",
            p
        )));
    }
    let characteristic = u32::try_from(p)
        .ok()
        .filter(|p| *p <= MAX_RUNTIME_MODULUS)
        .ok_or_else(|| {
            Refusal::Unserved(format!(
                "the characteristic is above {}",
                MAX_RUNTIME_MODULUS
            ))
        })?;
    if degree == 0 || degree as usize > MAX_RUNTIME_EXTENSION_DEGREE {
        return Err(Refusal::Unserved(format!(
            "the degree is outside 1 to {}",
            MAX_RUNTIME_EXTENSION_DEGREE
        )));
    }
    let mut digits = Vec::new();
    let mut rest = modulus;
    while rest > 0 {
        digits.push(rest % p);
        rest /= p;
    }
    if digits.len() != degree as usize + 1 {
        return Err(Refusal::Malformed(format!(
            "the modulus {} has degree {} in base {}, and the field line says {}",
            modulus,
            digits.len().saturating_sub(1),
            p,
            degree
        )));
    }
    Field::extension_modulo(characteristic, &digits)
        .map_err(|error| Refusal::Malformed(error.to_string()))
}

/// `text` with every bracketed coordinate list `[c0, c1, ...]` replaced by the index
/// `c0 + c1*p + ...` in decimal.
pub fn indexed(text: &str, p: u64) -> Result<String, String> {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(open) = rest.find('[') {
        out.push_str(&rest[..open]);
        let close = rest[open..]
            .find(']')
            .ok_or_else(|| format!("an unclosed element in {:?}", text))?
            + open;
        let mut index = 0u128;
        for coordinate in rest[open + 1..close].rsplit(',') {
            let coordinate: u64 = coordinate
                .trim()
                .parse()
                .map_err(|_| format!("the coordinate {:?} in {:?}", coordinate, text))?;
            index = index
                .checked_mul(u128::from(p))
                .and_then(|shifted| shifted.checked_add(u128::from(coordinate)))
                .ok_or_else(|| format!("an element's index in {:?} passes 2^128", text))?;
        }
        out.push_str(&index.to_string());
        rest = &rest[close + 1..];
    }
    out.push_str(rest);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_the_field_line_names_a_modulus_by_its_digits() {
        // 283 = 0b100011011: x^8 + x^4 + x^3 + x + 1.
        assert_eq!(
            field(2, 8, 283).unwrap().extension_modulus(),
            Some(vec![1, 1, 0, 1, 1, 0, 0, 0, 1])
        );
        // 3^2 + 2*3 + 2 = 17: x^2 + 2x + 2 over GF(3).
        assert_eq!(
            field(3, 2, 17).unwrap().extension_modulus(),
            Some(vec![2, 2, 1])
        );
        assert!(
            matches!(field(2, 8, 27), Err(Refusal::Malformed(_))),
            "degree 4, not 8"
        );
        assert!(
            matches!(field(3, 2, 26), Err(Refusal::Malformed(_))),
            "not monic"
        );
        assert!(matches!(field(2, 9, 529), Err(Refusal::Unserved(_))));
        assert!(matches!(field(1 << 40, 2, 5), Err(Refusal::Unserved(_))));
        assert!(matches!(field(0, 1, 5), Err(Refusal::Malformed(_))));
    }

    #[test]
    fn test_coordinates_become_indices() {
        assert_eq!(
            indexed("[1, 1, 0, 1]*x^2*y^1+[0, 0]*y^1+[1]", 2).unwrap(),
            "11*x^2*y^1+0*y^1+1"
        );
        assert_eq!(indexed("[2, 1]", 3).unwrap(), "5");
        assert_eq!(
            indexed("[65520, 65520]", 65521).unwrap(),
            (65521u64 * 65521 - 1).to_string()
        );
        assert_eq!(indexed("x^1+7", 2).unwrap(), "x^1+7");
        assert!(indexed("[1, 2", 3).is_err());
        assert!(indexed("[1, a]", 3).is_err());
    }
}
