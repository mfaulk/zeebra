//! PROTOTYPE for #2358. Thrown away with the RFC; not for merge.
//!
//! `GF(p^k)` whose characteristic, degree and modulus polynomial are process state, after
//! [`RuntimePrimeField`](super::RuntimePrimeField): one type, so one monomorphization of every
//! engine serves every extension with `p < 2^31` and `k <= MAX_DEGREE`.
//!
//! The element is a fixed array of `MAX_DEGREE` residues, low-order first, whatever `k` is. Zero
//! and one need no parameters. The prototype does not check that the modulus is irreducible.

use std::{
    fmt::{Display, Formatter},
    ops,
    sync::atomic::{AtomicPtr, Ordering},
};

use rand::{CryptoRng, Rng, RngCore};
use serde::{Deserialize, Serialize};

use crate::{
    fields::KnownOrder,
    identities::{One, Zero},
    impl_add_variants, impl_div_variants, impl_mul_variants, impl_sub_variants,
    integers::big_uint::BigUInt,
    FiniteField, ParseFieldElementError, Ring,
};

/// The largest extension degree the prototype holds.
pub const MAX_DEGREE: usize = 8;

#[derive(Clone, Copy)]
struct Parameters {
    p: u32,
    reciprocal: u64,
    degree: usize,
    /// `c_0..c_{k-1}` of the monic modulus `x^k + c_{k-1} x^{k-1} + ... + c_0`.
    modulus: [u32; MAX_DEGREE],
}

static mut PARAMETERS: Parameters = Parameters {
    p: 0,
    reciprocal: 0,
    degree: 0,
    modulus: [0; MAX_DEGREE],
};

/// `(order, characteristic, order - 2)` as limbs, leaked on each change.
static LIMBS: AtomicPtr<(Vec<u64>, [u64; 1], Vec<u64>)> = AtomicPtr::new(std::ptr::null_mut());

#[inline(always)]
fn parameters() -> Parameters {
    // SAFETY: written only by `replace_field`, whose contract orders every read after the write.
    unsafe { PARAMETERS }
}

fn limbs() -> &'static (Vec<u64>, [u64; 1], Vec<u64>) {
    // SAFETY: null or a leaked box that is never written or freed.
    unsafe { LIMBS.load(Ordering::Acquire).as_ref() }
        .expect("RuntimeExtensionField::replace_field must be called before the field is used")
}

#[inline(always)]
fn reduce(t: u64) -> u32 {
    let Parameters { p, reciprocal, .. } = parameters();
    let p = u64::from(p);
    let q = ((t as u128 * reciprocal as u128) >> 64) as u64;
    let r = t - q * p;
    (if r >= p { r - p } else { r }) as u32
}

/// Element of `GF(p^k)` for the field this process set at run time.
#[derive(Copy, Clone, Debug, Default, Eq, Hash, PartialEq, Deserialize, Serialize)]
pub struct RuntimeExtensionField {
    c: [u32; MAX_DEGREE],
}

impl RuntimeExtensionField {
    /// Put `GF(p)[x] / (x^k + modulus[k-1] x^(k-1) + ... + modulus[0])` in force.
    ///
    /// # Safety
    /// As [`RuntimePrimeField::replace_modulus`](super::RuntimePrimeField::replace_modulus): no
    /// other thread uses the type during the call, every later use is ordered after it, and no
    /// element made before the call is used after it.
    pub unsafe fn replace_field(p: u32, modulus: &[u32]) {
        let degree = modulus.len();
        assert!((1..=MAX_DEGREE).contains(&degree) && (2..1 << 31).contains(&p));
        let mut low = [0; MAX_DEGREE];
        low[..degree].copy_from_slice(modulus);
        PARAMETERS = Parameters {
            p,
            reciprocal: u64::MAX / u64::from(p),
            degree,
            modulus: low,
        };
        let mut order = BigUInt::new_from_u64(1);
        for _ in 0..degree {
            order = order * &BigUInt::new_from_u64(u64::from(p));
        }
        let minus_two = order.clone() - &BigUInt::new_from_u64(2);
        let record = (
            order.as_le_words().to_vec(),
            [u64::from(p)],
            minus_two.as_le_words().to_vec(),
        );
        LIMBS.store(Box::into_raw(Box::new(record)), Ordering::Release);
    }

    /// The element with these coefficients, low-order first.
    pub fn from_coefficients(coefficients: &[u32]) -> Self {
        let Parameters { p, degree, .. } = parameters();
        assert!(coefficients.len() <= degree);
        let mut c = [0; MAX_DEGREE];
        for (slot, value) in c.iter_mut().zip(coefficients) {
            *slot = value % p;
        }
        Self { c }
    }

    /// The coefficients, low-order first, `MAX_DEGREE` of them.
    pub fn coefficients(&self) -> &[u32; MAX_DEGREE] {
        &self.c
    }
}

impl Zero for RuntimeExtensionField {
    const ZERO: Self = Self { c: [0; MAX_DEGREE] };
}

impl One for RuntimeExtensionField {
    const ONE: Self = Self {
        c: [1, 0, 0, 0, 0, 0, 0, 0],
    };
}

impl Ring for RuntimeExtensionField {}

impl FiniteField for RuntimeExtensionField {
    fn new(val: u64) -> Self {
        let mut c = [0; MAX_DEGREE];
        c[0] = (val % u64::from(parameters().p)) as u32;
        Self { c }
    }

    fn from_str(value: &str) -> Result<Self, ParseFieldElementError> {
        let parsed = BigUInt::from_dec_str(value)?;
        let residue = parsed % &BigUInt::new_from_u64(u64::from(parameters().p));
        let mut c = [0; MAX_DEGREE];
        c[0] = *residue.as_le_words().first().unwrap_or(&0) as u32;
        Ok(Self { c })
    }

    fn random<R: RngCore + CryptoRng>(rng: &mut R) -> Self {
        let Parameters { p, degree, .. } = parameters();
        let mut c = [0; MAX_DEGREE];
        for slot in c.iter_mut().take(degree) {
            *slot = rng.gen_range(0..p);
        }
        Self { c }
    }

    fn inverse(&self) -> Self {
        assert_ne!(*self, Self::zero(), "zero has no inverse");
        self.pow_limbs(&limbs().2)
    }
}

impl KnownOrder for RuntimeExtensionField {
    fn order_limbs() -> &'static [u64] {
        &limbs().0
    }

    fn characteristic_limbs() -> &'static [u64] {
        &limbs().1
    }
}

impl Display for RuntimeExtensionField {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", &self.c[..parameters().degree])
    }
}

impl ops::Add<&RuntimeExtensionField> for &RuntimeExtensionField {
    type Output = RuntimeExtensionField;

    fn add(self, rhs: &RuntimeExtensionField) -> Self::Output {
        let Parameters { p, degree, .. } = parameters();
        let mut c = [0; MAX_DEGREE];
        for i in 0..degree {
            let sum = self.c[i] + rhs.c[i];
            c[i] = if sum >= p { sum - p } else { sum };
        }
        RuntimeExtensionField { c }
    }
}

impl_add_variants!([], RuntimeExtensionField);

impl ops::Sub for &RuntimeExtensionField {
    type Output = RuntimeExtensionField;

    fn sub(self, rhs: Self) -> Self::Output {
        let Parameters { p, degree, .. } = parameters();
        let mut c = [0; MAX_DEGREE];
        for i in 0..degree {
            let (difference, borrow) = self.c[i].overflowing_sub(rhs.c[i]);
            c[i] = if borrow {
                difference.wrapping_add(p)
            } else {
                difference
            };
        }
        RuntimeExtensionField { c }
    }
}

impl_sub_variants!([], RuntimeExtensionField);

impl ops::Mul<&RuntimeExtensionField> for &RuntimeExtensionField {
    type Output = RuntimeExtensionField;

    fn mul(self, rhs: &RuntimeExtensionField) -> Self::Output {
        let Parameters {
            p,
            degree,
            modulus,
            ..
        } = parameters();
        let p = u64::from(p);
        // Each entry stays below p: a reduced product is added to a reduced sum.
        let mut wide = [0u64; 2 * MAX_DEGREE];
        for i in 0..degree {
            for j in 0..degree {
                let t = wide[i + j]
                    + u64::from(reduce(u64::from(self.c[i]) * u64::from(rhs.c[j])));
                wide[i + j] = if t >= p { t - p } else { t };
            }
        }
        // x^k = -(c_{k-1} x^{k-1} + ... + c_0).
        for top in (degree..2 * degree - 1).rev() {
            let lead = wide[top];
            if lead == 0 {
                continue;
            }
            for j in 0..degree {
                let t = u64::from(reduce(lead * u64::from(modulus[j])));
                let slot = &mut wide[top - degree + j];
                *slot = if *slot >= t { *slot - t } else { *slot + p - t };
            }
        }
        let mut c = [0; MAX_DEGREE];
        for i in 0..degree {
            c[i] = wide[i] as u32;
        }
        RuntimeExtensionField { c }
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

impl ops::Div<Self> for &RuntimeExtensionField {
    type Output = RuntimeExtensionField;

    fn div(self, rhs: Self) -> Self::Output {
        self * rhs.inverse()
    }
}

impl_div_variants!([], RuntimeExtensionField);
