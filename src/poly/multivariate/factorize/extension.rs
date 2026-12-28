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
//! Before any of that, [`conjugate_count_multiple`] reads the degrees of the factors of a few
//! univariate images over `GF(q)`, which often shows a polynomial absolutely irreducible without
//! leaving `GF(q)`.
//!
//! The extension is [`Extension`], `F[t]/(m)` for a monic irreducible `m` chosen at run time. No
//! type names that field for a generic `F`, and the lifting is written over [`KnownOrder`], whose
//! order and whose `random` are functions of the type alone. So the modulus is not in the
//! elements: it is in [`Context`], which is in force on the current thread between
//! [`install`] and the drop of the guard it returns. The type is private to the factorization,
//! and no element outlives the call that installed its context.
//!
//! An element is `Copy`, so it holds a fixed number of base-field coefficients, its capacity.
//! There are two capacities, [`SMALL_DEGREE`] and [`MAX_DEGREE`], and [`factor_separable`] picks
//! the smaller one that holds the degree asked for: over a 256-bit field an element of the
//! extension of degree 2 is 256 bytes and not 1,024. Each capacity is one more instantiation of
//! the lifting for every `(N, F)` a caller factors at, which is why there are two and not one
//! per degree.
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

use rand::{prelude::StdRng, CryptoRng, RngCore, SeedableRng};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::{
    gcd as integer_gcd, image, lex_monic, FactorizeBudget, MultivariateFactorizeError, Points, Poly,
};
use crate::{
    first_irreducible, impl_add_variants, impl_div_variants, impl_mul_variants, impl_sub_variants,
    integers::big_uint::BigUInt, random_irreducible, FiniteField, KnownOrder, Monomial, One,
    ParseFieldElementError, Polynomial, Ring, UnivariatePolynomial, Zero,
};

/// The largest extension degree: the larger of the two capacities of an [`Extension`].
pub(super) const MAX_DEGREE: usize = 32;

/// The smaller capacity, which holds the extensions of prime degree 2, 3, 5 and 7.
const SMALL_DEGREE: usize = 8;

/// The good univariate images [`conjugate_count_multiple`] reads per main variable.
const FILTER_POINTS: usize = 4;

/// The points [`coprime_over_extension`] tries at each degree.
const COPRIME_POINTS: usize = 8;

/// `F[t]/(m)` for the modulus of the [`Context`] in force: the coefficients of `1, t, t^2, ...`,
/// zero from the context's degree on. `C` is the capacity, and the degree is at most `C`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct Extension<F: KnownOrder, const C: usize> {
    coefficients: [F; C],
}

/// What the arithmetic of an [`Extension`] reads besides its operands.
struct Context<F: KnownOrder> {
    degree: usize,
    /// The monic irreducible modulus `m`, of degree `degree`.
    modulus: UnivariatePolynomial<F>,
    /// `t^degree` reduced: the `degree` negated coefficients of `m` below its leading one.
    reduction: Vec<F>,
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
        let reduction = modulus.coefficients()[..degree]
            .iter()
            .map(|coefficient| coefficient.neg())
            .collect();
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
///
/// `capacity` is the caller's: an element holds the context's degree only if it is at least that.
#[inline]
fn in_force<F: KnownOrder, T>(capacity: usize, read: impl FnOnce(&Context<F>) -> T) -> T {
    let slot = IN_FORCE.with(Cell::get);
    assert!(
        !slot.context.is_null() && slot.field == type_name::<F>(),
        "an extension element was used outside the factorization that made it"
    );
    // SAFETY: the slot is written by `install` alone, with a `Context` the guard borrows, so the
    // pointer is live until the guard restores the previous slot. Guards are locals of
    // `factor_separable_at`, `separable_variable_at` and `coprime_at`, so they nest, and the slot
    // is the innermost one. An `Extension<F, C>` exists only inside the call of one of them, over
    // `F`, that made it, whose own context is the innermost one whenever its code runs:
    // anything nested inside that call, such as a caller's rng that factors over another field,
    // has restored the slot before it returns.
    // So the pointee is a `Context<F>`.
    let context = unsafe { &*slot.context.cast::<Context<F>>() };
    assert!(
        context.degree <= capacity,
        "an extension element is too small for the context in force"
    );
    read(context)
}

impl<F: KnownOrder, const C: usize> Extension<F, C> {
    fn from_base(c: F) -> Self {
        let mut coefficients = [F::ZERO; C];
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

impl<F: KnownOrder, const C: usize> Default for Extension<F, C> {
    fn default() -> Self {
        Self::ZERO
    }
}

/// `[c_0, c_1, ...]` up to the last nonzero coefficient.
impl<F: KnownOrder, const C: usize> Display for Extension<F, C> {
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

impl<F: KnownOrder, const C: usize> Serialize for Extension<F, C> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.coefficients.as_slice().serialize(serializer)
    }
}

impl<'de, F: KnownOrder, const C: usize> Deserialize<'de> for Extension<F, C> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let coefficients = Vec::<F>::deserialize(deserializer)?;
        <[F; C]>::try_from(coefficients)
            .map(|coefficients| Self { coefficients })
            .map_err(|_| serde::de::Error::custom("the wrong number of coefficients"))
    }
}

impl<F: KnownOrder, const C: usize> Zero for Extension<F, C> {
    const ZERO: Self = Self {
        coefficients: [F::ZERO; C],
    };
}

impl<F: KnownOrder, const C: usize> One for Extension<F, C> {
    const ONE: Self = {
        let mut coefficients = [F::ZERO; C];
        coefficients[0] = F::ONE;
        Self { coefficients }
    };
}

impl<F: KnownOrder, const C: usize> Ring for Extension<F, C> {}

impl<F: KnownOrder, const C: usize> FiniteField for Extension<F, C> {
    fn new(val: u64) -> Self {
        Self::from_base(F::new(val))
    }

    /// An element of the base field, as the base field reads it.
    fn from_str(value: &str) -> Result<Self, ParseFieldElementError> {
        F::from_str(value).map(Self::from_base)
    }

    fn random<R: RngCore + CryptoRng>(rng: &mut R) -> Self {
        let degree = in_force::<F, _>(C, |context| context.degree);
        let mut coefficients = [F::ZERO; C];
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
        in_force::<F, _>(C, |context| {
            let element = UnivariatePolynomial::new(&self.coefficients[..context.degree]);
            let (gcd, inverse, _) = crate::xgcd(&element, &context.modulus);
            assert!(gcd.is_one(), "the modulus is irreducible");
            let inverse = &inverse % &context.modulus;
            let mut coefficients = [F::ZERO; C];
            for (slot, c) in coefficients.iter_mut().zip(inverse.coefficients()) {
                *slot = *c;
            }
            Self { coefficients }
        })
    }
}

impl<F: KnownOrder, const C: usize> KnownOrder for Extension<F, C> {
    fn order_limbs() -> &'static [u64] {
        in_force::<F, _>(C, |context| context.order)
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
        let degree = in_force::<F, _>(C, |context| context.degree);
        let mut coefficients = [F::ZERO; C];
        let mut remaining = index;
        for c in coefficients[..degree].iter_mut() {
            *c = F::element_at(remaining % q)?;
            remaining /= q;
        }
        (remaining == 0).then_some(Self { coefficients })
    }
}

impl<F: KnownOrder, const C: usize> ops::Add<&Extension<F, C>> for &Extension<F, C> {
    type Output = Extension<F, C>;

    fn add(self, rhs: &Extension<F, C>) -> Self::Output {
        let mut coefficients = self.coefficients;
        for (c, r) in coefficients.iter_mut().zip(&rhs.coefficients) {
            *c += *r;
        }
        Extension { coefficients }
    }
}

impl_add_variants!([F: KnownOrder, const C: usize], Extension<F, C>);

impl<F: KnownOrder, const C: usize> ops::Sub<&Extension<F, C>> for &Extension<F, C> {
    type Output = Extension<F, C>;

    fn sub(self, rhs: &Extension<F, C>) -> Self::Output {
        let mut coefficients = self.coefficients;
        for (c, r) in coefficients.iter_mut().zip(&rhs.coefficients) {
            *c -= *r;
        }
        Extension { coefficients }
    }
}

impl_sub_variants!([F: KnownOrder, const C: usize], Extension<F, C>);

impl<F: KnownOrder, const C: usize> ops::Neg for Extension<F, C> {
    type Output = Extension<F, C>;

    fn neg(self) -> Self::Output {
        -&self
    }
}

impl<F: KnownOrder, const C: usize> ops::Neg for &Extension<F, C> {
    type Output = Extension<F, C>;

    fn neg(self) -> Self::Output {
        let mut coefficients = self.coefficients;
        for c in coefficients.iter_mut() {
            *c = -*c;
        }
        Extension { coefficients }
    }
}

impl<F: KnownOrder, const C: usize> ops::Mul<Self> for &Extension<F, C> {
    type Output = Extension<F, C>;

    /// Schoolbook in the base field, then reduced by the modulus.
    fn mul(self, rhs: Self) -> Self::Output {
        if let Some(c) = rhs.to_base() {
            return self.scale(c);
        }
        if let Some(c) = self.to_base() {
            return rhs.scale(c);
        }
        in_force::<F, _>(C, |context| {
            let degree = context.degree;
            let (a, b) = (&self.coefficients, &rhs.coefficients);
            // Two rows of `C` hold the product's `2 * degree - 1` coefficients.
            let mut wide = [[F::ZERO; C]; 2];
            let wide = wide.as_flattened_mut();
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
            let mut coefficients = [F::ZERO; C];
            coefficients[..degree].copy_from_slice(&wide[..degree]);
            Extension { coefficients }
        })
    }
}

impl_mul_variants!([F: KnownOrder, const C: usize], Extension<F, C>);

impl<F: KnownOrder, const C: usize> ops::Div<Self> for &Extension<F, C> {
    type Output = Extension<F, C>;

    fn div(self, rhs: Self) -> Self::Output {
        self * &rhs.inverse()
    }
}

impl_div_variants!([F: KnownOrder, const C: usize], Extension<F, C>);

/// The images of `1, t, ..., t^(degree - 1)` under the Frobenius map `c ↦ c^q` of the extension
/// over its base field, which is linear over the base field.
fn frobenius_images<F: KnownOrder, const C: usize>(degree: usize) -> Vec<Extension<F, C>> {
    let mut t = Extension::<F, C>::ZERO;
    t.coefficients[1] = F::ONE;
    let image = t.pow_limbs(F::order_limbs());
    let mut images = Vec::with_capacity(degree);
    let mut power = Extension::<F, C>::ONE;
    for _ in 0..degree {
        images.push(power);
        power *= image;
    }
    images
}

/// `element^q`, from the images of the basis.
fn frobenius<F: KnownOrder, const C: usize>(
    element: &Extension<F, C>,
    images: &[Extension<F, C>],
) -> Extension<F, C> {
    let mut image = Extension::<F, C>::ZERO;
    for (c, basis) in element.coefficients.iter().zip(images) {
        if !c.is_zero() {
            image += basis.scale(*c);
        }
    }
    image
}

/// `p` with the Frobenius map applied to every coefficient.
fn conjugate<const N: usize, F: KnownOrder, const C: usize>(
    p: &Poly<N, Extension<F, C>>,
    images: &[Extension<F, C>],
) -> Poly<N, Extension<F, C>> {
    let terms: Vec<(Monomial<N>, Extension<F, C>)> = p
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
    if degree <= SMALL_DEGREE {
        factor_separable_at::<N, F, R, SMALL_DEGREE>(g, x, degree, budget, rng)
    } else {
        factor_separable_at::<N, F, R, MAX_DEGREE>(g, x, degree, budget, rng)
    }
}

/// [`factor_separable`] with elements of capacity `C`, which must be at least `degree`.
fn factor_separable_at<const N: usize, F: KnownOrder, R: RngCore + CryptoRng, const C: usize>(
    g: &Poly<N, F>,
    x: usize,
    degree: usize,
    budget: &FactorizeBudget,
    rng: &mut R,
) -> Result<ExtensionFactors<N, F>, MultivariateFactorizeError> {
    let context = Context::<F>::new(degree, rng);
    let _installed = install(&context);

    let mut pending: Vec<Poly<N, Extension<F, C>>> =
        super::factor_separable(&lift::<N, F, C>(g), x, budget, rng)?
            .iter()
            .map(lex_monic)
            .collect();
    let over_extension = pending.len();

    // The product of each orbit of the Frobenius map on the normalized factors.
    let images = frobenius_images::<F, C>(degree);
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

/// A main variable `x` of `f` and an extension degree `k` at which a point of `GF(q^k)` certifies
/// `f` separable in `x`, as [`super::separable_variable`] does with points of `GF(q)` (#2501).
///
/// Separability is a property of `f` and not of the field the point is in: an image that keeps
/// its degree and is squarefree shows that the factors of `f` in which `x` occurs are distinct
/// and separable in `x`, whichever field the image is taken over. So the certificate lets the
/// factorization skip the squarefree decomposition where `GF(q)` is too small to give one. That
/// decomposition's GCD can be the whole cost: on #2501's degree-32 shape the subresultant PRS
/// grows its operands from a thousand terms to hundreds of thousands and does not return.
///
/// The degrees are tried from two up to the budget's, and none once a field of at least
/// `2 d^2` elements has failed, `d` the degree of `f`, the coefficient field included. The
/// images a squarefree `f` has no certificate at are the zeros of a leading coefficient and a
/// discriminant, of degree below `2 d^2`, so by then a failure says that `f` has a repeated
/// factor, which the squarefree decomposition is for. A large field is never extended here: a
/// modulus is not cheap to find over every one of them.
pub(super) fn separable_variable<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    f: &Poly<N, F>,
    budget: &FactorizeBudget,
    rng: &mut R,
) -> Option<(usize, usize)> {
    let enough = BigUInt::new_from_u64(2 * f.degree().saturating_mul(f.degree()));
    let base = BigUInt::new(F::order_limbs());
    let mut order = base.clone();
    for degree in 2..=budget.extension_degree as usize {
        if order >= enough {
            return None;
        }
        order = &order * &base;
        let x = if degree <= SMALL_DEGREE {
            separable_variable_at::<N, F, R, SMALL_DEGREE>(f, degree, budget, rng)
        } else {
            separable_variable_at::<N, F, R, MAX_DEGREE>(f, degree, budget, rng)
        };
        if let Some(x) = x {
            return Some((x, degree));
        }
    }
    None
}

/// [`separable_variable`] at one degree, with elements of capacity `C`.
fn separable_variable_at<const N: usize, F: KnownOrder, R: RngCore + CryptoRng, const C: usize>(
    f: &Poly<N, F>,
    degree: usize,
    budget: &FactorizeBudget,
    rng: &mut R,
) -> Option<usize> {
    let context = Context::<F>::new(degree, rng);
    let _installed = install(&context);
    super::separable_variable(&lift::<N, F, C>(f), budget, rng)
}

/// Whether an image at a point of an extension `GF(q^k)` shows `a` and `b`, primitive in
/// `variable`, coprime (`SparseMultiPoly::coprime_by_images`), for a field too small to have
/// such a point of its own (#2552).
///
/// The degrees are tried from two up, with [`COPRIME_POINTS`] points each, and none once a field
/// of at least `2 D` elements has failed, `D = d_a d_b + d_a + d_b` for the total degrees `d_a`
/// and `d_b`: the points at which coprime polynomials have no certificate are zeros of the
/// leading coefficients and the resultant in `variable`, whose product has degree at most `D`,
/// so in such a field at least half the points are good, and a failure there says the
/// polynomials most likely have a common factor, which the remainder sequence finds. A large
/// field is never extended, as in [`separable_variable`].
///
/// `false`, without a try, while another extension's context is in force: an element of an
/// extension of that extension would need both contexts at once.
pub(super) fn coprime_over_extension<const N: usize, F: KnownOrder>(
    a: &Poly<N, F>,
    b: &Poly<N, F>,
    variable: usize,
) -> bool {
    if !IN_FORCE.with(Cell::get).context.is_null() {
        return false;
    }
    let (da, db) = (a.degree(), b.degree());
    let zeros = da.saturating_mul(db).saturating_add(da).saturating_add(db);
    let enough = BigUInt::new_from_u64(zeros.saturating_mul(2));
    let base = BigUInt::new(F::order_limbs());
    let mut order = base.clone();
    let mut rng = StdRng::seed_from_u64(0x2552);
    for degree in 2..=MAX_DEGREE {
        if order >= enough {
            return false;
        }
        order = &order * &base;
        let coprime = if degree <= SMALL_DEGREE {
            coprime_at::<N, F, SMALL_DEGREE>(a, b, variable, degree, &mut rng)
        } else {
            coprime_at::<N, F, MAX_DEGREE>(a, b, variable, degree, &mut rng)
        };
        if coprime {
            return true;
        }
    }
    false
}

/// [`coprime_over_extension`] at one degree, with elements of capacity `C`.
fn coprime_at<const N: usize, F: KnownOrder, const C: usize>(
    a: &Poly<N, F>,
    b: &Poly<N, F>,
    variable: usize,
    degree: usize,
    rng: &mut StdRng,
) -> bool {
    let context = Context::<F>::new(degree, rng);
    let _installed = install(&context);
    Poly::coprime_by_images(
        &lift::<N, F, C>(a),
        &lift::<N, F, C>(b),
        variable,
        COPRIME_POINTS,
        rng,
    )
}

/// `g` with its coefficients in the extension.
fn lift<const N: usize, F: KnownOrder, const C: usize>(g: &Poly<N, F>) -> Poly<N, Extension<F, C>> {
    let terms: Vec<(Monomial<N>, Extension<F, C>)> = g
        .terms()
        .iter()
        .map(|(monomial, coefficient)| (*monomial, Extension::from_base(*coefficient)))
        .collect();
    Poly::new(&terms)
}

/// A multiple of the number `r` of absolutely irreducible factors of `f`, which must be
/// irreducible over `F`: the greatest common divisor of `common`, itself a multiple of `r`, and
/// the degrees of the irreducible factors of a few univariate images of `f` over `F`.
///
/// One is the answer that `f` is absolutely irreducible, found without an extension.
///
/// Why `r` divides those degrees. Over `GF(q^r)`, `f` is the product of `g, σg, ..., σ^(r-1) g`
/// for the Frobenius map `σ` on coefficients. A point `a` with coordinates in `GF(q)` is fixed
/// by `σ`, so the image `f(x, a)` is the product of the `σ^i` of `g(x, a)`. When that image is
/// squarefree those are pairwise coprime. An irreducible factor `h` of the image over `GF(q)`
/// splits over `GF(q^r)` into conjugates that `σ` permutes, and `σ` carries the ones dividing
/// `σ^i g(x, a)` onto the ones dividing `σ^(i+1) g(x, a)`. So each of the `r` images holds the
/// same number of them, and `r` divides `gcd(deg h, r)`, the number there are.
pub(super) fn conjugate_count_multiple<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    f: &Poly<N, F>,
    main_variables: &[usize],
    common: u64,
    budget: &FactorizeBudget,
    rng: &mut R,
) -> u64 {
    let mut multiple = common;
    for &x in main_variables {
        let others: Vec<usize> = (0..N).filter(|&i| i != x && f.degree_in(i) > 0).collect();
        // A polynomial in `x` alone has one image, itself, whose one factor has degree `common`.
        if multiple == 1 || others.is_empty() {
            break;
        }
        let derivative = f.derivative(x);
        let mut points = Points::<N, F>::new(x, &others, budget);
        let mut good = 0;
        while good < FILTER_POINTS && multiple > 1 {
            let Some(point) = points.next(rng) else {
                break;
            };
            let at_point = image(f, x, &point);
            // The argument needs a squarefree image and not one of full degree.
            if at_point.is_zero() || at_point.degree() == 0 {
                continue;
            }
            if !crate::gcd(&at_point, &image(&derivative, x, &point)).is_one() {
                continue;
            }
            good += 1;
            for (factor, _) in crate::factorize(&at_point, rng) {
                multiple = integer_gcd(multiple, u64::from(factor.degree()));
            }
        }
    }
    multiple
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use rand::{prelude::StdRng, SeedableRng};

    use super::{
        conjugate_count_multiple, frobenius, frobenius_images, install, Context, Extension,
        MAX_DEGREE, SMALL_DEGREE,
    };
    use crate::{
        fields::{Bn254Fr, Zp13, Zp2, Zp7},
        integers::big_uint::BigUInt,
        poly::multivariate::factorize::FactorizeBudget,
        FiniteField, KnownOrder, MultivariatePolynomial, One, Zero,
    };

    /// The field laws the factorization leans on, in the extension of `F` of degree `degree`,
    /// with elements of capacity `C`.
    fn assert_is_the_extension<F: KnownOrder, const C: usize>(degree: usize) {
        let mut rng = StdRng::seed_from_u64(0x2370);
        let context = Context::<F>::new(degree, &mut rng);
        let _installed = install(&context);

        let order = BigUInt::new(F::order_limbs()).pow(&BigUInt::new_from_u64(degree as u64));
        let mut limbs = order.as_le_words().to_vec();
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        assert_eq!(Extension::<F, C>::order_limbs(), limbs);
        assert_eq!(
            Extension::<F, C>::characteristic_limbs(),
            F::characteristic_limbs()
        );

        let images = frobenius_images::<F, C>(degree);
        for _ in 0..20 {
            let (a, b, c) = (
                Extension::<F, C>::random(&mut rng),
                Extension::<F, C>::random(&mut rng),
                Extension::<F, C>::random(&mut rng),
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
            assert_eq!(a.pow_limbs(Extension::<F, C>::order_limbs()), a);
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
        assert_is_the_extension::<Zp2, SMALL_DEGREE>(2);
        assert_is_the_extension::<Zp2, SMALL_DEGREE>(3);
        assert_is_the_extension::<Zp2, SMALL_DEGREE>(SMALL_DEGREE);
        assert_is_the_extension::<Zp13, SMALL_DEGREE>(2);
        assert_is_the_extension::<Zp13, SMALL_DEGREE>(5);
        assert_is_the_extension::<Bn254Fr, SMALL_DEGREE>(3);
    }

    /// The larger capacity holds every degree, the small ones included.
    #[test]
    fn test_the_larger_capacity_is_the_same_field() {
        assert_is_the_extension::<Zp2, MAX_DEGREE>(3);
        assert_is_the_extension::<Zp2, MAX_DEGREE>(SMALL_DEGREE + 1);
        assert_is_the_extension::<Zp2, MAX_DEGREE>(MAX_DEGREE);
        assert_is_the_extension::<Zp13, MAX_DEGREE>(17);
        // An element is its capacity in base-field elements, whatever the degree.
        assert_eq!(
            size_of::<super::Extension<Bn254Fr, SMALL_DEGREE>>(),
            SMALL_DEGREE * size_of::<Bn254Fr>()
        );
        assert_eq!((SMALL_DEGREE, MAX_DEGREE), (8, 32));
    }

    /// A context of a degree past an element's capacity is refused, not read out of bounds.
    #[test]
    #[should_panic(expected = "too small for the context")]
    fn test_an_element_smaller_than_the_context_panics() {
        let mut rng = StdRng::seed_from_u64(0x2400);
        let context = Context::<Zp2>::new(SMALL_DEGREE + 1, &mut rng);
        let _installed = install(&context);
        let _ = Extension::<Zp2, SMALL_DEGREE>::random(&mut rng);
    }

    fn multiple<F: KnownOrder>(f: &str, common: u64, budget: &FactorizeBudget, seed: u64) -> u64 {
        let f = MultivariatePolynomial::<2, F>::parse(f, ["x", "y"]).unwrap();
        let mut rng = StdRng::seed_from_u64(seed);
        conjugate_count_multiple(&f, &[0, 1], common, budget, &mut rng)
    }

    /// The degrees of the factors of the images are multiples of the number of absolutely
    /// irreducible factors: they never rule out the true count, and usually leave only it.
    #[test]
    fn test_the_image_degrees_bound_the_number_of_conjugate_factors() {
        let budget = FactorizeBudget::default();
        for seed in 0..20 {
            // Absolutely irreducible, with degrees that share 17, 2 and 3.
            assert_eq!(multiple::<Zp13>("x^17 + y^17 + 1", 17, &budget, seed), 1);
            assert_eq!(multiple::<Zp13>("x^2 + y^2 + 1", 2, &budget, seed), 1);
            assert_eq!(multiple::<Zp7>("x^3 + y^3 + 1", 3, &budget, seed), 1);
            // Norms from GF(7^3), GF(13^2) and GF(4): three, two and two conjugate factors.
            assert_eq!(multiple::<Zp7>("x^3 - 2*y^3", 3, &budget, seed), 3);
            assert_eq!(multiple::<Zp13>("x^2 - 2*y^2", 2, &budget, seed), 2);
            assert_eq!(multiple::<Zp2>("x^2 + x*y + y^2", 2, &budget, seed), 2);
            // The norm from GF(4) of x^2 + a*y + 1: two factors, though the degrees share 4.
            let quartic = multiple::<Zp2>("x^4 + x^2*y + y^2 + y + 1", 2, &budget, seed);
            assert_eq!(quartic, 2);
        }
        // With no point to evaluate at, nothing is learned.
        let none = FactorizeBudget::default().with_evaluation_points(0);
        assert_eq!(multiple::<Zp13>("x^17 + y^17 + 1", 17, &none, 0), 17);
        // A polynomial in one variable is its own image.
        assert_eq!(multiple::<Zp13>("x^2 - 2", 2, &budget, 0), 2);
    }

    #[test]
    fn test_element_at_enumerates_the_extension() {
        let mut rng = StdRng::seed_from_u64(0x2370);
        let context = Context::<Zp2>::new(3, &mut rng);
        let _installed = install(&context);
        let elements: HashSet<Extension<Zp2, SMALL_DEGREE>> = (0..8)
            .map(|index| Extension::element_at(index).unwrap())
            .collect();
        assert_eq!(elements.len(), 8);
        assert_eq!(Extension::<Zp2, SMALL_DEGREE>::element_at(8), None);
        assert_eq!(
            Extension::<Zp2, SMALL_DEGREE>::element_at(1),
            Some(Extension::ONE)
        );
        // Every nonzero element has an inverse, so the modulus is irreducible.
        for element in elements.iter().filter(|element| !element.is_zero()) {
            assert_eq!(*element * element.inverse(), Extension::ONE);
        }
    }

    /// An element has a prime-subfield coordinate when it lies in the base field and has one
    /// there, and reading it needs no context.
    #[test]
    fn test_the_prime_subfield_coordinate_is_the_base_field_s() {
        let five = Extension::<Zp13, SMALL_DEGREE>::new(5);
        assert_eq!(five.prime_subfield_residue(), Some(vec![5]));
        assert_eq!(
            Extension::<Zp13, SMALL_DEGREE>::ZERO.prime_subfield_residue(),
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
        assert_eq!(Extension::<Zp2, SMALL_DEGREE>::order_u128(), Some(4));
        {
            let inner = Context::<Zp13>::new(3, &mut rng);
            let _inner = install(&inner);
            assert_eq!(Extension::<Zp13, MAX_DEGREE>::order_u128(), Some(2197));
        }
        assert_eq!(Extension::<Zp2, SMALL_DEGREE>::order_u128(), Some(4));
    }

    #[test]
    #[should_panic(expected = "outside the factorization")]
    fn test_an_element_without_a_context_panics() {
        let _ = Extension::<Zp13, SMALL_DEGREE>::order_limbs();
    }
}
