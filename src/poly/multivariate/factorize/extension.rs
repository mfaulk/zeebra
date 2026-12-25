//! Factoring over a finite extension of the coefficient field, and taking norms back.
//!
//! A polynomial over `GF(q)` can have no usable evaluation point in `GF(q)`. Over `GF(q^k)` there
//! are more points, the same lifting applies, and the factors found there come in orbits under
//! the Frobenius map `c ↦ c^q` applied to coefficients. The product of an orbit has coefficients
//! in `GF(q)` and is irreducible there: a proper factor over `GF(q)` would be a union of orbits.
//! The number of factors over `GF(q^k)` of a polynomial irreducible over `GF(q)` is `gcd(r, k)`,
//! with `r` the number of its absolutely irreducible factors, which is what
//! `is_absolutely_irreducible` reads.
//!
//! The extension is [`Extension`], `F[t]/(m)` for a monic irreducible `m` chosen at run time. No
//! type names that field for a generic `F`, and the lifting is written over [`KnownOrder`], whose
//! order and whose `random` are functions of the type alone. So the modulus is not in the
//! elements: it is in [`Context`], which is in force on the current thread between
//! [`install`] and the drop of the guard it returns. The type is private to the factorization,
//! and no element outlives the call that installed its context.
//!
//! # References
//! * Modern Computer Algebra by von zur Gathen and Gerhard, 15.6 (factoring over small fields)

use std::{
    any::type_name,
    cell::Cell,
    fmt::{Display, Formatter},
    marker::PhantomData,
    ops,
    sync::Mutex,
};

use rand::{CryptoRng, RngCore};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::{lex_monic, FactorizeBudget, MultivariateFactorizeError, Poly};
use crate::{
    first_irreducible, impl_add_variants, impl_div_variants, impl_mul_variants, impl_sub_variants,
    integers::big_uint::BigUInt, random_irreducible, FiniteField, KnownOrder, Monomial, One,
    ParseFieldElementError, Polynomial, Ring, UnivariatePolynomial, Zero,
};

/// The largest extension degree: the number of base-field coefficients an [`Extension`] holds.
pub(super) const MAX_DEGREE: usize = 16;

/// `F[t]/(m)` for the modulus of the [`Context`] in force: the coefficients of `1, t, t^2, ...`,
/// zero from the context's degree on.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct Extension<F: KnownOrder> {
    coefficients: [F; MAX_DEGREE],
}

/// What the arithmetic of an [`Extension`] reads besides its operands.
struct Context<F: KnownOrder> {
    degree: usize,
    /// The monic irreducible modulus `m`, of degree `degree`.
    modulus: UnivariatePolynomial<F>,
    /// `t^degree` reduced: the negated coefficients of `m` below its leading one.
    reduction: [F; MAX_DEGREE],
    /// `q^degree`, little-endian and trimmed.
    order: &'static [u64],
}

impl<F: KnownOrder> Context<F> {
    /// The extension of degree `degree`, which must be in `2..=MAX_DEGREE`.
    fn new<R: RngCore + CryptoRng>(degree: usize, rng: &mut R) -> Self {
        assert!((2..=MAX_DEGREE).contains(&degree));
        let modulus = first_irreducible::<F>(degree as u32)
            .or_else(|_| random_irreducible::<F, R>(degree as u32, rng))
            .expect("the degree is not zero");
        let mut reduction = [F::ZERO; MAX_DEGREE];
        for (slot, coefficient) in reduction.iter_mut().zip(&modulus.coefficients()[..degree]) {
            *slot = coefficient.neg();
        }
        let order = BigUInt::new(F::order_limbs()).pow(&BigUInt::new_from_u64(degree as u64));
        Self {
            degree,
            modulus,
            reduction,
            order: interned(order.as_le_words()),
        }
    }
}

/// A `'static` copy of `limbs`, the same one for equal limbs.
///
/// [`KnownOrder::order_limbs`] hands out `'static` limbs. One copy is leaked per distinct order,
/// and the orders are `q^k` for the fields of the process and `k` up to [`MAX_DEGREE`].
fn interned(limbs: &[u64]) -> &'static [u64] {
    static ORDERS: Mutex<Vec<&'static [u64]>> = Mutex::new(Vec::new());
    let limbs = match limbs.iter().rposition(|limb| *limb != 0) {
        Some(last) => &limbs[..=last],
        None => limbs,
    };
    let mut orders = ORDERS
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    if let Some(known) = orders.iter().find(|known| **known == limbs) {
        return known;
    }
    let leaked: &'static [u64] = Box::leak(limbs.to_vec().into_boxed_slice());
    orders.push(leaked);
    leaked
}

/// The context in force on this thread, with its base field's type erased.
#[derive(Clone, Copy)]
struct Slot {
    context: *const (),
    /// The name of the base field's type: a check on the cast, not what makes it sound.
    field: &'static str,
}

thread_local! {
    static IN_FORCE: Cell<Slot> = const {
        Cell::new(Slot {
            context: std::ptr::null(),
            field: "",
        })
    };
}

/// Keeps a [`Context`] in force, and puts the previous one back when dropped.
struct Installed<'a> {
    previous: Slot,
    context: PhantomData<&'a ()>,
}

impl Drop for Installed<'_> {
    fn drop(&mut self) {
        IN_FORCE.with(|slot| slot.set(self.previous));
    }
}

/// Put `context` in force on this thread until the guard is dropped.
fn install<F: KnownOrder>(context: &Context<F>) -> Installed<'_> {
    let previous = IN_FORCE.with(|slot| {
        slot.replace(Slot {
            context: std::ptr::from_ref(context).cast(),
            field: type_name::<F>(),
        })
    });
    Installed {
        previous,
        context: PhantomData,
    }
}

/// Run `read` on the context in force.
///
/// # Panics
/// If none is in force for `F`.
#[inline]
fn in_force<F: KnownOrder, T>(read: impl FnOnce(&Context<F>) -> T) -> T {
    let slot = IN_FORCE.with(Cell::get);
    assert!(
        !slot.context.is_null() && slot.field == type_name::<F>(),
        "an extension element was used outside the factorization that made it"
    );
    // SAFETY: the slot is written by `install` alone, with a `Context` the guard borrows, so the
    // pointer is live until the guard restores the previous slot. Guards are locals of
    // `factor_separable`, so they nest, and the slot is the innermost one. An `Extension<F>`
    // exists only inside the `factor_separable::<_, F, _>` call that made it, whose own context
    // is the innermost one whenever its code runs: anything nested inside that call, such as a
    // caller's rng that factors over another field, has restored the slot before it returns.
    // So the pointee is a `Context<F>`.
    read(unsafe { &*slot.context.cast::<Context<F>>() })
}

impl<F: KnownOrder> Extension<F> {
    fn from_base(c: F) -> Self {
        let mut coefficients = [F::ZERO; MAX_DEGREE];
        coefficients[0] = c;
        Self { coefficients }
    }

    /// The element of the base field this is, if it is one.
    fn to_base(self) -> Option<F> {
        self.coefficients[1..]
            .iter()
            .all(|c| c.is_zero())
            .then_some(self.coefficients[0])
    }

    /// `c * self` for `c` in the base field.
    fn scale(&self, c: F) -> Self {
        let mut coefficients = self.coefficients;
        for coefficient in coefficients.iter_mut() {
            *coefficient *= c;
        }
        Self { coefficients }
    }
}

impl<F: KnownOrder> Default for Extension<F> {
    fn default() -> Self {
        Self::ZERO
    }
}

/// `[c_0, c_1, ...]` up to the last nonzero coefficient.
impl<F: KnownOrder> Display for Extension<F> {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        let len = self
            .coefficients
            .iter()
            .rposition(|c| !c.is_zero())
            .map_or(1, |last| last + 1);
        write!(f, "[")?;
        for (i, c) in self.coefficients[..len].iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{c}")?;
        }
        write!(f, "]")
    }
}

impl<F: KnownOrder> Serialize for Extension<F> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.coefficients.serialize(serializer)
    }
}

impl<'de, F: KnownOrder> Deserialize<'de> for Extension<F> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        <[F; MAX_DEGREE]>::deserialize(deserializer).map(|coefficients| Self { coefficients })
    }
}

impl<F: KnownOrder> Zero for Extension<F> {
    const ZERO: Self = Self {
        coefficients: [F::ZERO; MAX_DEGREE],
    };
}

impl<F: KnownOrder> One for Extension<F> {
    const ONE: Self = {
        let mut coefficients = [F::ZERO; MAX_DEGREE];
        coefficients[0] = F::ONE;
        Self { coefficients }
    };
}

impl<F: KnownOrder> Ring for Extension<F> {}

impl<F: KnownOrder> FiniteField for Extension<F> {
    fn new(val: u64) -> Self {
        Self::from_base(F::new(val))
    }

    /// An element of the base field, as the base field reads it.
    fn from_str(value: &str) -> Result<Self, ParseFieldElementError> {
        F::from_str(value).map(Self::from_base)
    }

    fn random<R: RngCore + CryptoRng>(rng: &mut R) -> Self {
        let degree = in_force::<F, _>(|context| context.degree);
        let mut coefficients = [F::ZERO; MAX_DEGREE];
        for c in coefficients[..degree].iter_mut() {
            *c = F::random(rng);
        }
        Self { coefficients }
    }

    /// By the extended Euclidean algorithm against the modulus.
    fn inverse(&self) -> Self {
        assert!(
            !self.is_zero(),
            "The zero element does not have a multiplicative inverse."
        );
        if let Some(c) = self.to_base() {
            return Self::from_base(c.inverse());
        }
        in_force::<F, _>(|context| {
            let element = UnivariatePolynomial::new(&self.coefficients[..context.degree]);
            let (gcd, inverse, _) = crate::xgcd(&element, &context.modulus);
            assert!(gcd.is_one(), "the modulus is irreducible");
            let inverse = &inverse % &context.modulus;
            let mut coefficients = [F::ZERO; MAX_DEGREE];
            for (slot, c) in coefficients.iter_mut().zip(inverse.coefficients()) {
                *slot = *c;
            }
            Self { coefficients }
        })
    }
}

impl<F: KnownOrder> KnownOrder for Extension<F> {
    fn order_limbs() -> &'static [u64] {
        in_force::<F, _>(|context| context.order)
    }

    fn characteristic_limbs() -> &'static [u64] {
        F::characteristic_limbs()
    }

    /// The base-field element's coordinate, when this is an element of the base field.
    fn prime_subfield_residue(&self) -> Option<Vec<u64>> {
        self.to_base()?.prime_subfield_residue()
    }

    /// The base-`q` digits of `index` as coefficients, constant first.
    fn element_at(index: u128) -> Option<Self> {
        let q = F::order_u128()?;
        let degree = in_force::<F, _>(|context| context.degree);
        let mut coefficients = [F::ZERO; MAX_DEGREE];
        let mut remaining = index;
        for c in coefficients[..degree].iter_mut() {
            *c = F::element_at(remaining % q)?;
            remaining /= q;
        }
        (remaining == 0).then_some(Self { coefficients })
    }
}

impl<F: KnownOrder> ops::Add<&Extension<F>> for &Extension<F> {
    type Output = Extension<F>;

    fn add(self, rhs: &Extension<F>) -> Self::Output {
        let mut coefficients = self.coefficients;
        for (c, r) in coefficients.iter_mut().zip(&rhs.coefficients) {
            *c += *r;
        }
        Extension { coefficients }
    }
}

impl_add_variants!([F: KnownOrder], Extension<F>);

impl<F: KnownOrder> ops::Sub<&Extension<F>> for &Extension<F> {
    type Output = Extension<F>;

    fn sub(self, rhs: &Extension<F>) -> Self::Output {
        let mut coefficients = self.coefficients;
        for (c, r) in coefficients.iter_mut().zip(&rhs.coefficients) {
            *c -= *r;
        }
        Extension { coefficients }
    }
}

impl_sub_variants!([F: KnownOrder], Extension<F>);

impl<F: KnownOrder> ops::Neg for Extension<F> {
    type Output = Extension<F>;

    fn neg(self) -> Self::Output {
        -&self
    }
}

impl<F: KnownOrder> ops::Neg for &Extension<F> {
    type Output = Extension<F>;

    fn neg(self) -> Self::Output {
        let mut coefficients = self.coefficients;
        for c in coefficients.iter_mut() {
            *c = -*c;
        }
        Extension { coefficients }
    }
}

impl<F: KnownOrder> ops::Mul<Self> for &Extension<F> {
    type Output = Extension<F>;

    /// Schoolbook in the base field, then reduced by the modulus.
    fn mul(self, rhs: Self) -> Self::Output {
        if let Some(c) = rhs.to_base() {
            return self.scale(c);
        }
        if let Some(c) = self.to_base() {
            return rhs.scale(c);
        }
        in_force::<F, _>(|context| {
            let degree = context.degree;
            let (a, b) = (&self.coefficients, &rhs.coefficients);
            let mut wide = [F::ZERO; 2 * MAX_DEGREE];
            for i in 0..degree {
                if a[i].is_zero() {
                    continue;
                }
                for j in 0..degree {
                    wide[i + j] += a[i] * b[j];
                }
            }
            for i in (degree..2 * degree - 1).rev() {
                let top = wide[i];
                if top.is_zero() {
                    continue;
                }
                for j in 0..degree {
                    wide[i - degree + j] += top * context.reduction[j];
                }
            }
            let mut coefficients = [F::ZERO; MAX_DEGREE];
            coefficients[..degree].copy_from_slice(&wide[..degree]);
            Extension { coefficients }
        })
    }
}

impl_mul_variants!([F: KnownOrder], Extension<F>);

impl<F: KnownOrder> ops::Div<Self> for &Extension<F> {
    type Output = Extension<F>;

    fn div(self, rhs: Self) -> Self::Output {
        self * &rhs.inverse()
    }
}

impl_div_variants!([F: KnownOrder], Extension<F>);

/// The images of `1, t, ..., t^(degree - 1)` under the Frobenius map `c ↦ c^q` of the extension
/// over its base field, which is linear over the base field.
fn frobenius_images<F: KnownOrder>(degree: usize) -> Vec<Extension<F>> {
    let mut t = Extension::<F>::ZERO;
    t.coefficients[1] = F::ONE;
    let image = t.pow_limbs(F::order_limbs());
    let mut images = Vec::with_capacity(degree);
    let mut power = Extension::<F>::ONE;
    for _ in 0..degree {
        images.push(power);
        power *= image;
    }
    images
}

/// `element^q`, from the images of the basis.
fn frobenius<F: KnownOrder>(element: &Extension<F>, images: &[Extension<F>]) -> Extension<F> {
    let mut image = Extension::<F>::ZERO;
    for (c, basis) in element.coefficients.iter().zip(images) {
        if !c.is_zero() {
            image += basis.scale(*c);
        }
    }
    image
}

/// `p` with the Frobenius map applied to every coefficient.
fn conjugate<const N: usize, F: KnownOrder>(
    p: &Poly<N, Extension<F>>,
    images: &[Extension<F>],
) -> Poly<N, Extension<F>> {
    let terms: Vec<(Monomial<N>, Extension<F>)> = p
        .terms()
        .iter()
        .map(|(monomial, coefficient)| (*monomial, frobenius(coefficient, images)))
        .collect();
    Poly::new(&terms)
}

/// The factors of a polynomial over the base field, found over an extension of it.
pub(super) struct ExtensionFactors<const N: usize, F: KnownOrder> {
    /// The irreducible factors over the base field, up to units.
    pub(super) factors: Vec<Poly<N, F>>,
    /// How many irreducible factors the polynomial has over the extension.
    pub(super) over_extension: usize,
}

/// The irreducible factors over `F`, up to units, of a squarefree `g` every factor of which has a
/// nonzero derivative in `x`, by factoring over the extension of `F` of degree `degree`.
///
/// # Errors
/// As [`super::factor_separable`] over the extension: its
/// [`MultivariateFactorizeError::FieldTooSmall`] reports the extension's order.
pub(super) fn factor_separable<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    g: &Poly<N, F>,
    x: usize,
    degree: usize,
    budget: &FactorizeBudget,
    rng: &mut R,
) -> Result<ExtensionFactors<N, F>, MultivariateFactorizeError> {
    let context = Context::<F>::new(degree, rng);
    let _installed = install(&context);

    let terms: Vec<(Monomial<N>, Extension<F>)> = g
        .terms()
        .iter()
        .map(|(monomial, coefficient)| (*monomial, Extension::from_base(*coefficient)))
        .collect();
    let lifted = Poly::new(&terms);
    let mut pending: Vec<Poly<N, Extension<F>>> = super::factor_separable(&lifted, x, budget, rng)?
        .iter()
        .map(lex_monic)
        .collect();
    let over_extension = pending.len();

    // The product of each orbit of the Frobenius map on the normalized factors.
    let images = frobenius_images::<F>(degree);
    let mut factors = Vec::new();
    while let Some(first) = pending.pop() {
        let mut product = first.clone();
        let mut next = conjugate(&first, &images);
        while next != first {
            let at = pending
                .iter()
                .position(|factor| factor == &next)
                .ok_or(MultivariateFactorizeError::VerificationFailed)?;
            pending.swap_remove(at);
            product = &product * &next;
            next = conjugate(&next, &images);
        }
        let terms: Option<Vec<(Monomial<N>, F)>> = product
            .terms()
            .iter()
            .map(|(monomial, coefficient)| Some((*monomial, coefficient.to_base()?)))
            .collect();
        factors.push(Poly::new(
            &terms.ok_or(MultivariateFactorizeError::VerificationFailed)?,
        ));
    }
    Ok(ExtensionFactors {
        factors,
        over_extension,
    })
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use rand::{prelude::StdRng, SeedableRng};

    use super::{frobenius, frobenius_images, install, Context, Extension, MAX_DEGREE};
    use crate::{
        fields::{Bn254Fr, Zp13, Zp2},
        integers::big_uint::BigUInt,
        FiniteField, KnownOrder, One, Zero,
    };

    /// The field laws the factorization leans on, in the extension of `F` of degree `degree`.
    fn assert_is_the_extension<F: KnownOrder>(degree: usize) {
        let mut rng = StdRng::seed_from_u64(0x2370);
        let context = Context::<F>::new(degree, &mut rng);
        let _installed = install(&context);

        let order = BigUInt::new(F::order_limbs()).pow(&BigUInt::new_from_u64(degree as u64));
        assert_eq!(Extension::<F>::order_limbs(), order.as_le_words());
        assert_eq!(
            Extension::<F>::characteristic_limbs(),
            F::characteristic_limbs()
        );

        let images = frobenius_images::<F>(degree);
        for _ in 0..20 {
            let (a, b, c) = (
                Extension::<F>::random(&mut rng),
                Extension::<F>::random(&mut rng),
                Extension::<F>::random(&mut rng),
            );
            assert_eq!((a + b) * c, a * c + b * c);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * b, b * a);
            assert_eq!(a + b - b, a);
            assert_eq!(a + (-a), Extension::ZERO);
            if !a.is_zero() {
                assert_eq!(a * a.inverse(), Extension::ONE);
                assert_eq!(b / a * a, b);
            }
            // The whole field is fixed by the q^degree-th power, and the Frobenius map is the
            // q-th power.
            assert_eq!(a.pow_limbs(Extension::<F>::order_limbs()), a);
            assert_eq!(frobenius(&a, &images), a.pow_limbs(F::order_limbs()));
            let mut conjugate = a;
            for _ in 0..degree {
                conjugate = frobenius(&conjugate, &images);
            }
            assert_eq!(conjugate, a);
        }
    }

    #[test]
    fn test_the_extension_is_a_field_of_the_right_order() {
        assert_is_the_extension::<Zp2>(2);
        assert_is_the_extension::<Zp2>(3);
        assert_is_the_extension::<Zp2>(MAX_DEGREE);
        assert_is_the_extension::<Zp13>(2);
        assert_is_the_extension::<Zp13>(5);
        assert_is_the_extension::<Bn254Fr>(3);
    }

    #[test]
    fn test_element_at_enumerates_the_extension() {
        let mut rng = StdRng::seed_from_u64(0x2370);
        let context = Context::<Zp2>::new(3, &mut rng);
        let _installed = install(&context);
        let elements: HashSet<Extension<Zp2>> = (0..8)
            .map(|index| Extension::element_at(index).unwrap())
            .collect();
        assert_eq!(elements.len(), 8);
        assert_eq!(Extension::<Zp2>::element_at(8), None);
        assert_eq!(Extension::<Zp2>::element_at(1), Some(Extension::ONE));
        // Every nonzero element has an inverse, so the modulus is irreducible.
        for element in elements.iter().filter(|element| !element.is_zero()) {
            assert_eq!(*element * element.inverse(), Extension::ONE);
        }
    }

    /// An element has a prime-subfield coordinate when it lies in the base field and has one
    /// there, and reading it needs no context.
    #[test]
    fn test_the_prime_subfield_coordinate_is_the_base_field_s() {
        let five = Extension::<Zp13>::new(5);
        assert_eq!(five.prime_subfield_residue(), Some(vec![5]));
        assert_eq!(
            Extension::<Zp13>::ZERO.prime_subfield_residue(),
            Some(vec![])
        );
        let mut outside = five;
        outside.coefficients[1] = Zp13::new(1);
        assert_eq!(outside.prime_subfield_residue(), None);
    }

    /// A context put in force inside another gives way to it again when it is dropped.
    #[test]
    fn test_contexts_nest() {
        let mut rng = StdRng::seed_from_u64(0x2370);
        let outer = Context::<Zp2>::new(2, &mut rng);
        let _outer = install(&outer);
        assert_eq!(Extension::<Zp2>::order_u128(), Some(4));
        {
            let inner = Context::<Zp13>::new(3, &mut rng);
            let _inner = install(&inner);
            assert_eq!(Extension::<Zp13>::order_u128(), Some(2197));
        }
        assert_eq!(Extension::<Zp2>::order_u128(), Some(4));
    }

    #[test]
    #[should_panic(expected = "outside the factorization")]
    fn test_an_element_without_a_context_panics() {
        let _ = Extension::<Zp13>::order_limbs();
    }
}
