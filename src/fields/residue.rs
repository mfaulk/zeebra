use serde::{de::Error, Deserialize, Deserializer};
use std::fmt::Display;

/// Newton iteration doubles the number of correct low bits on each step for an odd modulus.
/// Five steps suffice for a 32-bit radix and six for a 64-bit radix.
pub(super) const fn montgomery_factor(p: u64, steps: u32) -> u64 {
    let mut inverse = 1u64;
    let mut step = 0;
    while step < steps {
        inverse = inverse.wrapping_mul(2u64.wrapping_sub(p.wrapping_mul(inverse)));
        step += 1;
    }
    inverse.wrapping_neg()
}

/// Read a canonical single-word residue, checking the modulus after decoding the word.
pub(super) fn read_reduced<'de, T, D>(
    deserializer: D,
    modulus: impl FnOnce() -> Option<T>,
) -> Result<T, D::Error>
where
    T: Deserialize<'de> + Ord + Display,
    D: Deserializer<'de>,
{
    let value = T::deserialize(deserializer)?;
    let p = modulus().ok_or_else(|| D::Error::custom("the runtime modulus is not set"))?;
    if value >= p {
        return Err(D::Error::custom(format!(
            "{value} is not a reduced residue modulo {p}"
        )));
    }
    Ok(value)
}
