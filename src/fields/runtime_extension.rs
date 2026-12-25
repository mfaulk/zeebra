//! Extension field `GF(p^k)` whose characteristic, degree and modulus polynomial are chosen at
//! run time, one field per process at a time, for any prime `p` below 2^31 and any degree up to
//! [`MAX_RUNTIME_EXTENSION_DEGREE`] (#2394).
//!
//! [`ExtensionFieldElement`](super::ExtensionFieldElement) and
//! [`BinomialExtension`](super::BinomialExtension) write all three in their type, so a front end
//! that reads a field from its input cannot name one. This type serves every such field from one
//! copy of the code, after [`RuntimePrimeField`](super::RuntimePrimeField) and under the same
//! contract: the field is process state, set with [`RuntimeExtensionField::set_field`] before
//! the first element is made, and changed only by [`RuntimeExtensionField::replace_field`].
//!
//! An element is a fixed array of [`MAX_RUNTIME_EXTENSION_DEGREE`] canonical residues, low order
//! first, whatever the degree in force, so zero and one are constants that need no parameters.
//! The entries from the degree up are zero. A field of degree 2 therefore carries six unused
//! words in each element; that is the price of one type for every degree.
//!
//! What the runtime prime field learned is kept (#1315, #1742): the parameters are a plain static
//! and not an atomic, every conditional correction is a
//! [`select_unpredictable`](std::hint::select_unpredictable), and deserialization, the one path
//! around a constructor, validates what it reads. The modulus is checked irreducible before it
//! is put in force, by Rabin's test on this module's own arithmetic, so that check does not need
//! the runtime prime field's process state as well.

use std::{
    fmt::{Debug, Display, Formatter},
    hint::select_unpredictable,
    ops,
    sync::{
        atomic::{AtomicPtr, Ordering},
        Mutex,
    },
};

use rand::{CryptoRng, Rng, RngCore};
use serde::{de::Error as _, Deserialize, Deserializer, Serialize};

use crate::{
    conway_polynomial_coefficients,
    fields::{
        finite_field::residue_limbs, runtime_prime::validated as validated_prime, KnownOrder,
        ModulusError,
    },
    identities::{One, Zero},
    impl_add_variants, impl_div_variants, impl_mul_variants, impl_sub_variants,
    integers::big_uint::BigUInt,
    FiniteField, ParseFieldElementError, Ring,
};

/// The largest extension degree [`RuntimeExtensionField`] holds.
///
/// The element is this many 32-bit residues, 32 bytes, at every degree.
pub const MAX_RUNTIME_EXTENSION_DEGREE: usize = 8;

const MAX: usize = MAX_RUNTIME_EXTENSION_DEGREE;

type Coefficients = [u32; MAX];

/// What arithmetic reads. All zero until a field is set, and then no operation writes a
/// coefficient.
#[derive(Clone, Copy)]
struct Parameters {
    p: u32,
    /// Barrett's `(2^64 - 1) / p`.
    reciprocal: u64,
    degree: usize,
    /// `x^degree` reduced: `negated[i]` is minus the modulus's coefficient of `x^i`.
    negated: Coefficients,
}

/// Written by [`install`] alone. A plain static with branch-free corrections, for the reasons on
/// the runtime prime field's own parameters.
static mut PARAMETERS: Parameters = Parameters {
    p: 0,
    reciprocal: 0,
    degree: 0,
    negated: [0; MAX],
};

/// What is read outside an arithmetic loop: the field in force and its orders as limbs.
struct Record {
    characteristic: [u64; 1],
    /// The monic modulus, constant term first, `degree + 1` coefficients.
    modulus: Vec<u64>,
    /// `p^degree`, little-endian, trimmed.
    order: Vec<u64>,
}

/// Null until a field is set. Each record is leaked, because [`KnownOrder::order_limbs`] hands
/// out `'static` limbs: a few machine words for each time the field changes.
static RECORD: AtomicPtr<Record> = AtomicPtr::new(std::ptr::null_mut());

/// Held by the call that writes [`PARAMETERS`] and [`RECORD`].
static WRITER: Mutex<()> = Mutex::new(());

fn record() -> Option<&'static Record> {
    // SAFETY: null, or a leaked box that is never written or freed again.
    unsafe { RECORD.load(Ordering::Acquire).as_ref() }
}

/// The field in force, panicking if none was set.
fn checked_record() -> &'static Record {
    record().expect("RuntimeExtensionField::set_field must be called before the field is used")
}

#[inline(always)]
fn parameters() -> Parameters {
    // SAFETY: written only by `install`, whose contract orders every read on another thread
    // either before or after that write.
    unsafe { PARAMETERS }
}

/// Put a validated field in force.
///
/// # Safety
/// The caller holds [`WRITER`], and no other thread uses the field during the call.
unsafe fn install(field: Parameters, modulus: &[u64]) {
    let p = u64::from(field.p);
    let mut order = BigUInt::new_from_u64(1);
    for _ in 0..field.degree {
        order = order * &BigUInt::new_from_u64(p);
    }
    let record = Record {
        characteristic: [p],
        modulus: modulus.to_vec(),
        order: residue_limbs(order.as_le_words()),
    };
    PARAMETERS = field;
    RECORD.store(Box::into_raw(Box::new(record)), Ordering::Release);
}

/// `t mod p` for `t < 2^62`, by Barrett reduction with one branch-free correction.
#[inline(always)]
fn reduce(t: u64, field: &Parameters) -> u32 {
    let p = u64::from(field.p);
    let q = ((t as u128 * field.reciprocal as u128) >> 64) as u64;
    let r = t - q * p;
    select_unpredictable(r >= p, r.wrapping_sub(p), r) as u32
}

/// The product in `GF(p)[x] / (modulus)`: the schoolbook product, then `x^degree` and above
/// folded down from the top.
#[inline(always)]
fn multiply(a: &Coefficients, b: &Coefficients, field: &Parameters) -> Coefficients {
    let degree = field.degree;
    // Each product is reduced before it is added, so a slot holds at most 2 * MAX residues: 35
    // bits.
    let mut wide = [0u64; 2 * MAX];
    for i in 0..degree {
        for j in 0..degree {
            wide[i + j] += u64::from(reduce(u64::from(a[i]) * u64::from(b[j]), field));
        }
    }
    for top in (degree..(2 * degree).saturating_sub(1)).rev() {
        let lead = u64::from(reduce(wide[top], field));
        for j in 0..degree {
            wide[top - degree + j] += u64::from(reduce(lead * u64::from(field.negated[j]), field));
        }
    }
    let mut c = [0; MAX];
    for i in 0..degree {
        c[i] = reduce(wide[i], field);
    }
    c
}

/// `base^exponent` in `GF(p)[x] / (modulus)`.
fn power(base: &Coefficients, exponent: u32, field: &Parameters) -> Coefficients {
    let mut result = [0; MAX];
    result[0] = 1 % field.p;
    for bit in (0..u32::BITS - exponent.leading_zeros()).rev() {
        result = multiply(&result, &result, field);
        if (exponent >> bit) & 1 == 1 {
            result = multiply(&result, base, field);
        }
    }
    result
}

/// The inverse of a nonzero residue modulo the prime `p`, by extended Euclid.
fn inverse_residue(a: u32, p: u32) -> u32 {
    let p = i64::from(p);
    let (mut r0, mut r1) = (p, i64::from(a));
    let (mut t0, mut t1) = (0i64, 1i64);
    while r1 != 0 {
        let q = r0 / r1;
        (r0, r1) = (r1, r0 - q * r1);
        (t0, t1) = (t1, t0 - q * t1);
    }
    t0.rem_euclid(p) as u32
}

/// A polynomial over `GF(p)` of degree at most `MAX`, low order first.
type Polynomial = [u32; MAX + 1];

/// The degree of a nonzero polynomial.
fn degree_of(f: &Polynomial) -> Option<usize> {
    f.iter().rposition(|c| *c != 0)
}

/// `target -= scale * x^shift * source`, coefficients modulo `p`.
fn subtract_shifted(
    target: &mut Polynomial,
    source: &Polynomial,
    scale: u32,
    shift: usize,
    field: &Parameters,
) {
    let p = field.p;
    for i in 0..=MAX - shift {
        let term = reduce(u64::from(scale) * u64::from(source[i]), field);
        let (difference, borrow) = target[i + shift].overflowing_sub(term);
        target[i + shift] = select_unpredictable(borrow, difference.wrapping_add(p), difference);
    }
}

/// The inverse of `a` modulo the field's modulus, or `None` if the two share a factor, which
/// for an irreducible modulus is `a = 0` alone.
///
/// Extended Euclid on the modulus and `a`, tracking the cofactor of `a`: each remainder `r`
/// keeps a `t` with `r = t a` modulo the modulus. A cofactor's degree is the modulus's minus the
/// previous remainder's, so it fits the array.
fn inverse_modulo(a: &Coefficients, field: &Parameters) -> Option<Coefficients> {
    let k = field.degree;
    let p = field.p;
    let mut r0: Polynomial = [0; MAX + 1];
    for i in 0..k {
        r0[i] = select_unpredictable(field.negated[i] == 0, 0, p.wrapping_sub(field.negated[i]));
    }
    r0[k] = 1 % p;
    let mut r1: Polynomial = [0; MAX + 1];
    r1[..MAX].copy_from_slice(a);
    let mut t0: Polynomial = [0; MAX + 1];
    let mut t1: Polynomial = [0; MAX + 1];
    t1[0] = 1 % p;

    while let Some(d1) = degree_of(&r1) {
        let lead_inverse = inverse_residue(r1[d1], p);
        while let Some(d0) = degree_of(&r0).filter(|d0| *d0 >= d1) {
            let scale = reduce(u64::from(r0[d0]) * u64::from(lead_inverse), field);
            subtract_shifted(&mut r0, &r1, scale, d0 - d1, field);
            subtract_shifted(&mut t0, &t1, scale, d0 - d1, field);
        }
        std::mem::swap(&mut r0, &mut r1);
        std::mem::swap(&mut t0, &mut t1);
    }
    // r0 is the gcd, and t0 a = r0.
    if degree_of(&r0) != Some(0) {
        return None;
    }
    let scale = inverse_residue(r0[0], p);
    let mut inverse = [0; MAX];
    for i in 0..k {
        inverse[i] = reduce(u64::from(t0[i]) * u64::from(scale), field);
    }
    Some(inverse)
}

/// Whether the modulus of `field` is irreducible over `GF(p)`, by Rabin's test.
///
/// A monic `f` of degree `k` is irreducible exactly when `x^(p^k) = x` modulo `f` and, for each
/// prime `r` dividing `k`, `x^(p^(k/r)) - x` is coprime to `f`. The powers are taken in the
/// quotient ring, whose arithmetic needs no irreducibility, and coprime to `f` is invertible
/// there.
fn is_irreducible(field: &Parameters) -> bool {
    let k = field.degree;
    if k == 1 {
        return true;
    }
    let mut x = [0; MAX];
    x[1] = 1;
    // frobenius[i] = x^(p^i).
    let mut frobenius = vec![x];
    for i in 0..k {
        frobenius.push(power(&frobenius[i], field.p, field));
    }
    if frobenius[k] != x {
        return false;
    }
    [2, 3, 5, 7]
        .into_iter()
        .filter(|r| k.is_multiple_of(*r))
        .all(|r| {
            let mut difference = frobenius[k / r];
            // Subtract x, which is one in slot 1.
            difference[1] = select_unpredictable(
                difference[1] == 0,
                field.p - 1,
                difference[1].wrapping_sub(1),
            );
            inverse_modulo(&difference, field).is_some()
        })
}

/// Why [`RuntimeExtensionField::set_field`] refused a field.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExtensionFieldError {
    /// The characteristic is not a prime the runtime fields hold: out of range, or not prime.
    Characteristic(ModulusError),
    /// The degree is zero or above [`MAX_RUNTIME_EXTENSION_DEGREE`]. A modulus's degree is one
    /// less than the number of coefficients given.
    DegreeOutOfRange(usize),
    /// The modulus's leading coefficient is not one.
    NotMonic,
    /// A coefficient of the modulus is not a residue below the characteristic.
    CoefficientOutOfRange {
        /// The power of `x` the coefficient belongs to.
        index: usize,
        /// The coefficient given.
        value: u64,
    },
    /// The modulus factors over `GF(p)`, so the quotient is not a field.
    NotIrreducible,
    /// A different field is in force, and [`RuntimeExtensionField::set_field`] does not replace
    /// one.
    AlreadySet {
        /// The characteristic in force.
        characteristic: u64,
        /// The modulus in force, constant term first.
        modulus: Vec<u64>,
    },
}

impl Display for ExtensionFieldError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Characteristic(error) => write!(f, "{error}"),
            Self::DegreeOutOfRange(degree) => write!(
                f,
                "degree {degree} is outside the runtime extension field's range \
                 1..={MAX_RUNTIME_EXTENSION_DEGREE}"
            ),
            Self::NotMonic => write!(f, "the modulus's leading coefficient is not one"),
            Self::CoefficientOutOfRange { index, value } => write!(
                f,
                "the modulus's coefficient {value} of x^{index} is not below the characteristic"
            ),
            Self::NotIrreducible => write!(
                f,
                "the modulus is not irreducible over the prime field, so the quotient is not a \
                 field"
            ),
            Self::AlreadySet {
                characteristic,
                modulus,
            } => write!(
                f,
                "the runtime extension field is already GF({characteristic}^{}) with modulus \
                 {modulus:?} in this process; another cannot replace it",
                modulus.len() - 1
            ),
        }
    }
}

impl std::error::Error for ExtensionFieldError {}

/// The arithmetic parameters of `GF(p)[x] / (modulus)`, with everything checked but
/// irreducibility.
fn candidate(p: u64, modulus: &[u64]) -> Result<Parameters, ExtensionFieldError> {
    let p = validated_prime(p).map_err(ExtensionFieldError::Characteristic)?;
    let degree = modulus.len().saturating_sub(1);
    if !(1..=MAX).contains(&degree) {
        return Err(ExtensionFieldError::DegreeOutOfRange(degree));
    }
    if modulus[degree] != 1 {
        return Err(ExtensionFieldError::NotMonic);
    }
    let mut negated = [0; MAX];
    for (index, &value) in modulus[..degree].iter().enumerate() {
        if value >= p {
            return Err(ExtensionFieldError::CoefficientOutOfRange { index, value });
        }
        negated[index] = ((p - value) % p) as u32;
    }
    Ok(Parameters {
        p: p as u32,
        reciprocal: u64::MAX / p,
        degree,
        negated,
    })
}

/// [`candidate`], and the modulus is irreducible.
fn validated(p: u64, modulus: &[u64]) -> Result<Parameters, ExtensionFieldError> {
    let field = candidate(p, modulus)?;
    if is_irreducible(&field) {
        Ok(field)
    } else {
        Err(ExtensionFieldError::NotIrreducible)
    }
}

/// Whether some `x^n - a` is irreducible over `GF(p)`: every prime factor of `n` divides `p - 1`,
/// and 4 does when it divides `n` (Lidl and Niederreiter, Theorem 3.75).
fn has_irreducible_binomial(p: u64, n: usize) -> bool {
    [2, 3, 5, 7]
        .into_iter()
        .filter(|r| n.is_multiple_of(*r))
        .chain(n.is_multiple_of(4).then_some(4))
        .all(|r| p % r as u64 == 1)
}

/// Element of `GF(p^k)` for the field this process set at run time.
///
/// ```
/// use zeebra::{fields::RuntimeExtensionField, FiniteField, KnownOrder};
///
/// // GF(7^2) = GF(7)[a] / (a^2 + 6a + 3), the Conway polynomial, constant term first.
/// let modulus = RuntimeExtensionField::default_modulus(7, 2).unwrap();
/// assert_eq!(modulus, [3, 6, 1]);
/// // SAFETY: no other thread exists yet.
/// unsafe { RuntimeExtensionField::set_field(7, &modulus) }.unwrap();
/// assert_eq!(RuntimeExtensionField::order_u128(), Some(49));
///
/// let a = RuntimeExtensionField::generator();
/// // a^2 = -6a - 3 = a + 4.
/// assert_eq!((a * a).to_string(), "[4, 1]");
/// assert_eq!((a * a).to_polynomial_string("a"), "a + 4");
/// assert_eq!(a * a.inverse(), RuntimeExtensionField::new(1));
/// // The field is fixed for the life of the process, and a reducible modulus is refused.
/// assert!(unsafe { RuntimeExtensionField::set_field(7, &[6, 0, 1]) }.is_err());
/// ```
#[derive(Copy, Clone, Default, Eq, Hash, PartialEq, Serialize)]
pub struct RuntimeExtensionField {
    /// Canonical residues, low order first; zero from the degree in force up. Private so that
    /// invariant holds.
    c: Coefficients,
}

impl RuntimeExtensionField {
    /// Fix this process's field to `GF(p)[x] / (modulus)`.
    ///
    /// `modulus` is monic and irreducible over `GF(p)`, constant term first and ending with the
    /// leading one, each coefficient in `0..p`: the form [`Self::default_modulus`] and
    /// [`conway_polynomial_coefficients`] return. Its degree is the extension's, at most
    /// [`MAX_RUNTIME_EXTENSION_DEGREE`], and `p` is a prime at most
    /// [`MAX_RUNTIME_MODULUS`](super::MAX_RUNTIME_MODULUS).
    ///
    /// Setting the field already in force again is a no-op. Call it before making any element.
    ///
    /// # Errors
    /// [`ExtensionFieldError`]: the characteristic or the modulus is not one this type holds, the
    /// modulus is reducible, or a different field was set first
    /// ([`ExtensionFieldError::AlreadySet`]). The same characteristic and degree with another
    /// modulus is a different field.
    ///
    /// # Safety
    /// As [`RuntimePrimeField::set_modulus`](super::RuntimePrimeField::set_modulus). The call
    /// that first sets the field writes the parameters arithmetic reads, without
    /// synchronization. While it runs, no other thread may use this type at all, `ZERO` and
    /// `ONE` included, and every thread that uses the type afterwards must be ordered after the
    /// call. Later calls write nothing.
    pub unsafe fn set_field(p: u64, modulus: &[u64]) -> Result<(), ExtensionFieldError> {
        let field = validated(p, modulus)?;
        let _writer = WRITER.lock().unwrap_or_else(|e| e.into_inner());
        match record() {
            // SAFETY: the lock is held, and the caller's contract keeps every reader on another
            // thread off until this returns.
            None => unsafe { install(field, modulus) },
            Some(current) if current.characteristic != [p] || current.modulus != modulus => {
                return Err(ExtensionFieldError::AlreadySet {
                    characteristic: current.characteristic[0],
                    modulus: current.modulus.clone(),
                })
            }
            Some(_) => {}
        }
        Ok(())
    }

    /// Put `GF(p)[x] / (modulus)` in force in place of whatever field is, or set the first one.
    ///
    /// For a long-lived process that works over one field after another. Replacing a field with
    /// itself writes nothing.
    ///
    /// # Errors
    /// As [`Self::set_field`] less `AlreadySet`; a refused field leaves the one in force.
    ///
    /// # Safety
    /// [`Self::set_field`]'s contract, for every call and not only the first: no other thread
    /// uses this type during the call, and every later use is ordered after it. Also, no element
    /// made before the call is used after it. An element does not record its field, so an old
    /// one would be read as coefficients of the new field, possibly unreduced or of too high a
    /// degree.
    pub unsafe fn replace_field(p: u64, modulus: &[u64]) -> Result<(), ExtensionFieldError> {
        let field = validated(p, modulus)?;
        let _writer = WRITER.lock().unwrap_or_else(|e| e.into_inner());
        let unchanged = record()
            .is_some_and(|current| current.characteristic == [p] && current.modulus == modulus);
        if !unchanged {
            // SAFETY: the lock is held, and the rest is this function's contract.
            unsafe { install(field, modulus) };
        }
        Ok(())
    }

    /// The modulus this type uses for `GF(p^degree)` when the caller names none, constant term
    /// first and ending with the leading one.
    ///
    /// The Conway polynomial where the crate's table has one
    /// ([`conway_polynomial_coefficients`]), which is the modulus Sage, Magma and GAP build that
    /// field with. Otherwise the first monic irreducible polynomial in the order
    /// [`first_irreducible`](crate::first_irreducible) searches, which over a prime field is
    /// Sage's `irreducible_element(n, algorithm='first_lexicographic')`. It reads no process
    /// state and sets none.
    ///
    /// # Errors
    /// [`ExtensionFieldError::Characteristic`] or [`ExtensionFieldError::DegreeOutOfRange`].
    pub fn default_modulus(p: u64, degree: usize) -> Result<Vec<u64>, ExtensionFieldError> {
        validated_prime(p).map_err(ExtensionFieldError::Characteristic)?;
        if !(1..=MAX).contains(&degree) {
            return Err(ExtensionFieldError::DegreeOutOfRange(degree));
        }
        if let Some(conway) = conway_polynomial_coefficients(p, degree as u32) {
            return Ok(conway);
        }
        let mut modulus = vec![0; degree + 1];
        modulus[degree] = 1;
        // No binomial is irreducible: skip all p of them, as `first_irreducible` does.
        if degree >= 2 && !has_irreducible_binomial(p, degree) {
            modulus[1] = 1;
        }
        loop {
            if validated(p, &modulus).is_ok() {
                return Ok(modulus);
            }
            // The next tail: add one to a base-p counter whose lowest digit is the constant term.
            for digit in modulus[..degree].iter_mut() {
                *digit += 1;
                if *digit < p {
                    break;
                }
                *digit = 0;
            }
            assert!(
                modulus[..degree].iter().any(|c| *c != 0),
                "an irreducible polynomial of every degree exists"
            );
        }
    }

    /// The characteristic of the field set for this process, if one has been.
    pub fn characteristic() -> Option<u32> {
        record().map(|current| current.characteristic[0] as u32)
    }

    /// The degree of the field set for this process over its prime field, if one has been.
    pub fn degree() -> Option<usize> {
        record().map(|current| current.modulus.len() - 1)
    }

    /// The modulus of the field set for this process, constant term first and ending with the
    /// leading one, if one has been.
    pub fn modulus() -> Option<&'static [u64]> {
        record().map(|current| current.modulus.as_slice())
    }

    /// The element with these coefficients, low order first, each reduced modulo `p`. Missing
    /// high coefficients are zero.
    ///
    /// # Panics
    /// If more coefficients are given than the degree in force.
    pub fn from_coefficients(coefficients: &[u64]) -> Self {
        let Parameters { p, degree, .. } = parameters();
        assert!(
            coefficients.len() <= degree,
            "{} coefficients for an element of a field of degree {degree}",
            coefficients.len()
        );
        let mut c = [0; MAX];
        for (slot, value) in c.iter_mut().zip(coefficients) {
            *slot = (value % u64::from(p)) as u32;
        }
        Self { c }
    }

    /// The element's coefficients, low order first: canonical residues, as many as the degree in
    /// force.
    pub fn coefficients(&self) -> &[u32] {
        &self.c[..parameters().degree]
    }

    /// The class of `x`: a root of the modulus, and a generator of the field over `GF(p)`. In a
    /// field of degree one it is the residue that root is.
    pub fn generator() -> Self {
        let field = parameters();
        let mut c = [0; MAX];
        if field.degree == 1 {
            c[0] = field.negated[0];
        } else {
            c[1] = 1;
        }
        Self { c }
    }

    /// The element as a polynomial in a generator named `generator`, highest power first:
    /// `3*a^2 + a + 5`. Zero is `0`.
    pub fn to_polynomial_string(&self, generator: &str) -> String {
        let terms: Vec<String> = self
            .coefficients()
            .iter()
            .enumerate()
            .rev()
            .filter(|(_, c)| **c != 0)
            .map(|(i, c)| {
                let power = match i {
                    0 => String::new(),
                    1 => generator.to_string(),
                    _ => format!("{generator}^{i}"),
                };
                match (*c, i) {
                    (_, 0) => c.to_string(),
                    (1, _) => power,
                    _ => format!("{c}*{power}"),
                }
            })
            .collect();
        if terms.is_empty() {
            "0".to_string()
        } else {
            terms.join(" + ")
        }
    }

    /// Read a polynomial in a generator named `generator`: terms `c`, `a`, `c*a`, `a^e` and
    /// `c*a^e` joined by `+` or `-`, with an optional leading sign and any spacing. What
    /// [`Self::to_polynomial_string`] writes is read back. A coefficient is any decimal integer
    /// and is reduced modulo `p`; an exponent at or above the degree is reduced by the modulus.
    ///
    /// # Errors
    /// [`ParseFieldElementError`] if the text is not of that form.
    pub fn from_polynomial_str(
        text: &str,
        generator: &str,
    ) -> Result<Self, ParseFieldElementError> {
        let p = u64::from(parameters().p);
        let compact: String = text.chars().filter(|c| !c.is_whitespace()).collect();
        let mut rest = compact.as_str();
        let unexpected = |rest: &str| match rest.bytes().next() {
            Some(byte) => ParseFieldElementError::InvalidCharacter(byte.wrapping_sub(b'0')),
            None => ParseFieldElementError::OutOfRange,
        };
        let mut sum = Self::ZERO;
        let mut first = true;
        while !rest.is_empty() || first {
            let negative = match rest.bytes().next() {
                Some(b'-') => true,
                Some(b'+') => false,
                _ if first => false,
                _ => return Err(unexpected(rest)),
            };
            if matches!(rest.bytes().next(), Some(b'+' | b'-')) {
                rest = &rest[1..];
            }
            first = false;

            let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
            let mut term = if digits > 0 {
                // Horner over the decimal digits, modulo p.
                let residue = rest[..digits]
                    .bytes()
                    .fold(0u64, |r, digit| (r * 10 + u64::from(digit - b'0')) % p);
                Some(Self::new(residue))
            } else {
                None
            };
            rest = &rest[digits..];
            let star = term.is_some() && rest.starts_with('*');
            let after_star = if star { &rest[1..] } else { rest };
            let names_generator = !generator.is_empty() && after_star.starts_with(generator);
            // A coefficient is joined to the generator by `*`, never by juxtaposition.
            if names_generator && (star || term.is_none()) {
                rest = &after_star[generator.len()..];
                let mut exponent = 1u128;
                if let Some(tail) = rest.strip_prefix('^') {
                    let digits = tail.bytes().take_while(u8::is_ascii_digit).count();
                    exponent = tail[..digits].parse().map_err(|_| unexpected(tail))?;
                    rest = &tail[digits..];
                }
                let power = Self::generator().pow(exponent);
                term = Some(term.map_or(power, |coefficient| coefficient * power));
            } else if star {
                return Err(unexpected(after_star));
            }
            let term = term.ok_or_else(|| unexpected(rest))?;
            sum = if negative { sum - term } else { sum + term };
        }
        Ok(sum)
    }

    /// The element at `index` among the `p^k`: the base-`p` digits of the decimal `digits`, as
    /// coefficients, constant first.
    fn from_decimal_index(digits: &str) -> Result<Self, ParseFieldElementError> {
        let Parameters { p, degree, .. } = parameters();
        let p = u64::from(p);
        let digits = digits.strip_prefix('+').unwrap_or(digits);
        if digits.is_empty() {
            return Err(ParseFieldElementError::OutOfRange);
        }
        let mut c = [0u32; MAX];
        for byte in digits.bytes() {
            if !byte.is_ascii_digit() {
                return Err(ParseFieldElementError::InvalidCharacter(
                    byte.wrapping_sub(b'0'),
                ));
            }
            // Times ten plus the digit, in base p.
            let mut carry = u64::from(byte - b'0');
            for slot in c.iter_mut().take(degree) {
                let value = u64::from(*slot) * 10 + carry;
                *slot = (value % p) as u32;
                carry = value / p;
            }
            if carry != 0 {
                return Err(ParseFieldElementError::OutOfRange);
            }
        }
        Ok(Self { c })
    }
}

impl<'de> Deserialize<'de> for RuntimeExtensionField {
    /// Accepts coefficients only if each is a reduced residue and none sits at or above the
    /// degree in force.
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        struct Raw {
            c: Coefficients,
        }
        let Raw { c } = Raw::deserialize(deserializer)?;
        let current = record().ok_or_else(|| D::Error::custom("the runtime field is not set"))?;
        let (p, degree) = (current.characteristic[0], current.modulus.len() - 1);
        if let Some(i) = c[..degree].iter().position(|x| u64::from(*x) >= p) {
            return Err(D::Error::custom(format!(
                "{} is not a reduced residue modulo {p}",
                c[i]
            )));
        }
        if c[degree..].iter().any(|x| *x != 0) {
            return Err(D::Error::custom(format!(
                "a coefficient at or above the field's degree {degree} is not zero"
            )));
        }
        Ok(Self { c })
    }
}

impl Debug for RuntimeExtensionField {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        // Every slot, so that it reads no process state.
        write!(f, "{:?}", self.c)
    }
}

impl Display for RuntimeExtensionField {
    /// The bracketed coefficient list, low order first, as
    /// [`ExtensionFieldElement`](super::ExtensionFieldElement) writes it.
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", self.coefficients())
    }
}

impl Zero for RuntimeExtensionField {
    const ZERO: Self = Self { c: [0; MAX] };
}

impl One for RuntimeExtensionField {
    // Canonical residues: one is 1 in slot 0 in every field, including characteristic 2.
    const ONE: Self = Self {
        c: [1, 0, 0, 0, 0, 0, 0, 0],
    };
}

impl Ring for RuntimeExtensionField {}

impl FiniteField for RuntimeExtensionField {
    fn new(val: u64) -> Self {
        let p = checked_record().characteristic[0];
        let mut c = [0; MAX];
        c[0] = (val % p) as u32;
        Self { c }
    }

    /// A bracketed list of exactly `k` coefficients, low order first and each reduced modulo
    /// `p`, which is what `Display` writes; or a bare decimal, the element's index, whose
    /// base-`p` digits are the coefficients. The second agrees with `new` on `0..p`.
    fn from_str(value: &str) -> Result<Self, ParseFieldElementError> {
        let current = checked_record();
        let (p, degree) = (current.characteristic[0], current.modulus.len() - 1);
        let trimmed = value.trim();
        let Some(inner) = trimmed.strip_prefix('[') else {
            return Self::from_decimal_index(trimmed);
        };
        let inner = inner
            .strip_suffix(']')
            .ok_or(ParseFieldElementError::OutOfRange)?;
        let mut c = [0; MAX];
        let mut count = 0;
        for field in inner.split(',') {
            if count == degree {
                return Err(ParseFieldElementError::OutOfRange);
            }
            let parsed = BigUInt::from_dec_str(field.trim())?;
            let residue = parsed % &BigUInt::new_from_u64(p);
            c[count] = *residue.as_le_words().first().unwrap_or(&0) as u32;
            count += 1;
        }
        if count != degree {
            return Err(ParseFieldElementError::OutOfRange);
        }
        Ok(Self { c })
    }

    fn random<R: RngCore + CryptoRng>(rng: &mut R) -> Self {
        let current = checked_record();
        let (p, degree) = (current.characteristic[0] as u32, current.modulus.len() - 1);
        let mut c = [0; MAX];
        for slot in c.iter_mut().take(degree) {
            *slot = rng.gen_range(0..p);
        }
        Self { c }
    }

    /// Extended Euclid against the modulus: a few dozen coefficient operations at degree 8,
    /// where Fermat's little theorem would take some 250 squarings in the field.
    fn inverse(&self) -> Self {
        assert_ne!(
            *self,
            Self::zero(),
            "The zero element does not have a multiplicative inverse."
        );
        Self {
            c: inverse_modulo(&self.c, &parameters())
                .expect("a nonzero element is coprime to an irreducible modulus"),
        }
    }

    fn run_concurrent<J: crate::fields::ConcurrentJob<Self>>(job: J) -> Result<J::Output, J> {
        Ok(job.run())
    }
}

impl KnownOrder for RuntimeExtensionField {
    fn order_limbs() -> &'static [u64] {
        &checked_record().order
    }

    fn characteristic_limbs() -> &'static [u64] {
        &checked_record().characteristic
    }

    /// The constant coefficient, when every other coefficient is zero.
    fn prime_subfield_residue(&self) -> Option<Vec<u64>> {
        self.c[1..]
            .iter()
            .all(|c| *c == 0)
            .then(|| residue_limbs(&[u64::from(self.c[0])]))
    }

    /// The base-`p` digits of `index` as coefficients, constant first, as for
    /// [`ExtensionFieldElement`](super::ExtensionFieldElement). `None` past the field's order.
    fn element_at(index: u128) -> Option<Self> {
        let current = checked_record();
        let (p, degree) = (
            u128::from(current.characteristic[0]),
            current.modulus.len() - 1,
        );
        let mut c = [0; MAX];
        let mut remaining = index;
        for slot in c.iter_mut().take(degree) {
            *slot = (remaining % p) as u32;
            remaining /= p;
        }
        (remaining == 0).then_some(Self { c })
    }
}

/// Borrowed + Borrowed
impl ops::Add<&RuntimeExtensionField> for &RuntimeExtensionField {
    type Output = RuntimeExtensionField;

    fn add(self, rhs: &RuntimeExtensionField) -> Self::Output {
        let Parameters { p, degree, .. } = parameters();
        let mut c = [0; MAX];
        for i in 0..degree {
            // Both residues are below p <= 2^31 - 1, so the sum fits a u32.
            let sum = self.c[i] + rhs.c[i];
            c[i] = select_unpredictable(sum >= p, sum.wrapping_sub(p), sum);
        }
        RuntimeExtensionField { c }
    }
}

impl_add_variants!([], RuntimeExtensionField);

/// Borrowed - Borrowed
impl ops::Sub for &RuntimeExtensionField {
    type Output = RuntimeExtensionField;

    fn sub(self, rhs: Self) -> Self::Output {
        let Parameters { p, degree, .. } = parameters();
        let mut c = [0; MAX];
        for i in 0..degree {
            let (difference, borrow) = self.c[i].overflowing_sub(rhs.c[i]);
            c[i] = select_unpredictable(borrow, difference.wrapping_add(p), difference);
        }
        RuntimeExtensionField { c }
    }
}

impl_sub_variants!([], RuntimeExtensionField);

/// Borrowed * Borrowed
impl ops::Mul<&RuntimeExtensionField> for &RuntimeExtensionField {
    type Output = RuntimeExtensionField;

    fn mul(self, rhs: &RuntimeExtensionField) -> Self::Output {
        RuntimeExtensionField {
            c: multiply(&self.c, &rhs.c, &parameters()),
        }
    }
}

impl_mul_variants!([], RuntimeExtensionField);

impl ops::Neg for RuntimeExtensionField {
    type Output = RuntimeExtensionField;

    fn neg(self) -> Self::Output {
        Self::zero() - self
    }
}

impl ops::Neg for &RuntimeExtensionField {
    type Output = RuntimeExtensionField;

    fn neg(self) -> Self::Output {
        RuntimeExtensionField::zero() - self
    }
}

/// Borrowed / Borrowed
impl ops::Div<Self> for &RuntimeExtensionField {
    type Output = RuntimeExtensionField;

    fn div(self, rhs: Self) -> Self::Output {
        self * rhs.inverse()
    }
}

impl_div_variants!([], RuntimeExtensionField);
