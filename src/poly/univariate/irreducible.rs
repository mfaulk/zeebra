//! Constructing polynomials over `GF(q)`: irreducible and primitive ones, the cyclotomic
//! polynomials, and a small table of Conway polynomials (#2350).
//!
//! [`is_irreducible`] tests a polynomial; this module produces one, which is what building
//! `GF(q^n)` for a new `n` needs. Everything is generic over [`KnownOrder`], with `q` the order of
//! the coefficient field `F`.
//!
//! Two costs here depend on an integer and not on the degree alone. Primitivity needs the prime
//! factors of `q^n - 1`, so [`is_primitive_polynomial`] and [`random_primitive`] take the
//! [`EcmBudget`] that [`is_primitive`](crate::fields::is_primitive) takes and report a budget that
//! did not finish as a typed error. The searches for an irreducible polynomial take none: an
//! irreducible polynomial of every degree exists, and about one monic polynomial in `n` is one.

use rand::{CryptoRng, RngCore};
use std::fmt::{Display, Formatter};

use super::{
    factorize::{is_irreducible, make_monic, variable},
    pow_mod::pow_mod_limbs,
};
use crate::{
    fields::MultiplicativeOrderError,
    integers::{big_uint::BigUInt, factor_with_budget, EcmBudget},
    FiniteField, KnownOrder, Polynomial, UnivariatePolynomial,
};

/// Why a search for an irreducible or a primitive polynomial returned nothing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PolynomialSearchError {
    /// Degree zero was asked for: a constant is a unit, and neither irreducible nor primitive.
    ZeroDegree,
    /// The field does not enumerate its elements through [`KnownOrder::element_at`], so it has no
    /// order to be least in. No field in this crate reports it.
    FieldNotEnumerable,
    /// [`first_irreducible`] tested its budget of `2^17` candidates and none was irreducible. The
    /// least one exists but is far along the order, as for degree 2 over the binary tower
    /// `GF(2^128)`, where every constant term below `2^64` lies in the subfield `GF(2^64)`
    /// (#2551). [`random_irreducible`] finds one.
    CandidateBudgetExhausted {
        /// The candidates tested.
        tested: u64,
    },
    /// The budget ran out before `q^n - 1` was fully factored, so no polynomial can be certified
    /// primitive: these are the composite cofactors a larger budget would have to split.
    IncompleteFactorization {
        /// The unsplit cofactors of `q^n - 1`, in increasing order.
        unfactored: Vec<BigUInt>,
    },
}

impl Display for PolynomialSearchError {
    fn fmt(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ZeroDegree => write!(formatter, "there is no such polynomial of degree zero"),
            Self::FieldNotEnumerable => write!(
                formatter,
                "the field does not enumerate its elements, so no polynomial is the least"
            ),
            Self::CandidateBudgetExhausted { tested } => write!(
                formatter,
                "none of the first {tested} candidates is irreducible; the least one is further on"
            ),
            Self::IncompleteFactorization { unfactored } => {
                let cofactors: Vec<String> = unfactored.iter().map(BigUInt::to_dec_str).collect();
                write!(
                    formatter,
                    "the effort budget did not finish factoring q^n - 1; the unsplit cofactors: {}",
                    cofactors.join(", ")
                )
            }
        }
    }
}

impl std::error::Error for PolynomialSearchError {}

/// A uniformly random monic irreducible polynomial of degree `degree` over `F`.
///
/// Rejection sampling: uniformly random monic polynomials are drawn until one passes
/// [`is_irreducible`], so every monic irreducible polynomial of that degree is equally likely.
/// About one monic polynomial in `degree` is irreducible ([`count_irreducibles`]), so that is the
/// expected number of tests.
///
/// # Errors
/// [`PolynomialSearchError::ZeroDegree`] for degree zero.
pub fn random_irreducible<F: KnownOrder, R: RngCore + CryptoRng>(
    degree: u32,
    rng: &mut R,
) -> Result<UnivariatePolynomial<F>, PolynomialSearchError> {
    if degree == 0 {
        return Err(PolynomialSearchError::ZeroDegree);
    }
    loop {
        let mut coefficients: Vec<F> = (0..degree).map(|_| F::random(rng)).collect();
        coefficients.push(F::one());
        let candidate = UnivariatePolynomial::new(&coefficients);
        if is_irreducible(&candidate) {
            return Ok(candidate);
        }
    }
}

/// How many candidates [`first_irreducible`] tests before it refuses.
///
/// About `n` candidates are often enough at degree `n`, but a field with subfields can need
/// tens of thousands: `GF(2^8)` tests 66,056 at degree 4 and 65,841 at degree 6, and the binary
/// tower `GF(2^32)` 65,537 at degree 2. This is twice that. A refusal costs what the tests cost:
/// in a release build 2.4 s over the tower `GF(2^64)` and 11 s over `GF(2^128)`, where a
/// candidate's test takes 80 µs.
const FIRST_IRREDUCIBLE_CANDIDATES: u64 = 1 << 17;

/// The lexicographically least monic irreducible polynomial of degree `degree` over `F`.
///
/// Deterministic. Two polynomials are compared at the highest power of `x` where they differ, and
/// two coefficients by their index in [`KnownOrder::element_at`]: the integer for a prime field,
/// the bit pattern for a binary field, the base-`p` value of the coefficient list for an
/// extension. Zero and one come first in every field, so the search tries the sparse candidates
/// first, `x^n + c` and then `x^n + x + c`, and the answer has the lowest-degree tail there is.
/// Over a prime field it is Sage's `irreducible_element(n, algorithm='first_lexicographic')`.
///
/// The candidates are tested in order with [`is_irreducible`], with one shortcut that keeps the
/// search finite in practice over a large field: `x^n - a` is irreducible for some `a` only if
/// every prime factor of `n` divides `q - 1`, and 4 divides `q - 1` when it divides `n` (Lidl and
/// Niederreiter, Theorem 3.75). When that fails all `q` binomials are skipped untested. An
/// irreducible polynomial often turns up among about `n` candidates, but no theorem bounds the
/// count, and a field whose enumeration starts with a subfield can put the least one out of
/// reach: over the binary tower `GF(2^128)` every polynomial of even degree with coefficients in
/// `GF(2^64)` is reducible, and those come first. So the search stops after `2^17` candidates
/// (#2551).
///
/// # Errors
/// [`PolynomialSearchError::ZeroDegree`] for degree zero,
/// [`PolynomialSearchError::FieldNotEnumerable`] over a field with no enumeration, and
/// [`PolynomialSearchError::CandidateBudgetExhausted`] past the budget, where
/// [`random_irreducible`] is the way to an irreducible polynomial.
pub fn first_irreducible<F: KnownOrder>(
    degree: u32,
) -> Result<UnivariatePolynomial<F>, PolynomialSearchError> {
    if degree == 0 {
        return Err(PolynomialSearchError::ZeroDegree);
    }
    let n = degree as usize;
    // `indices[i]` is the `element_at` index of the coefficient of `x^i`.
    let mut indices = vec![0u128; n];
    let mut coefficients = vec![F::zero(); n + 1];
    coefficients[n] = F::one();
    if n >= 2 && !has_irreducible_binomial::<F>(degree) {
        indices[1] = 1;
        coefficients[1] = F::one();
    }

    for _ in 0..FIRST_IRREDUCIBLE_CANDIDATES {
        let candidate = UnivariatePolynomial::new(&coefficients);
        if is_irreducible(&candidate) {
            return Ok(candidate);
        }
        // The next tail: add one to a base-q counter whose lowest digit is the constant term.
        let mut i = 0;
        loop {
            if i == n {
                return Err(PolynomialSearchError::FieldNotEnumerable);
            }
            indices[i] += 1;
            if let Some(element) = F::element_at(indices[i]) {
                coefficients[i] = element;
                break;
            }
            indices[i] = 0;
            coefficients[i] = F::zero();
            i += 1;
        }
    }
    Err(PolynomialSearchError::CandidateBudgetExhausted {
        tested: FIRST_IRREDUCIBLE_CANDIDATES,
    })
}

/// Whether some `x^n - a` is irreducible over `F`.
fn has_irreducible_binomial<F: KnownOrder>(n: u32) -> bool {
    prime_divisors(n)
        .into_iter()
        .chain(n.is_multiple_of(4).then_some(4))
        .all(|r| order_modulo::<F>(r) == 1)
}

/// The field's order `q` modulo `m`, for `m >= 1`.
fn order_modulo<F: KnownOrder>(m: u32) -> u32 {
    let m = u128::from(m);
    let residue = F::order_limbs()
        .iter()
        .rev()
        .fold(0u128, |high, &limb| ((high << 64) | u128::from(limb)) % m);
    residue as u32
}

/// The distinct primes dividing `n`, in increasing order.
fn prime_divisors(mut n: u32) -> Vec<u32> {
    let mut primes = Vec::new();
    let mut d = 2;
    while u64::from(d) * u64::from(d) <= u64::from(n) {
        if n.is_multiple_of(d) {
            primes.push(d);
            while n.is_multiple_of(d) {
                n /= d;
            }
        }
        d += 1;
    }
    if n > 1 {
        primes.push(n);
    }
    primes
}

/// What is known of the prime factors of `q^n - 1`.
struct GroupOrder {
    /// `q^n - 1`.
    order: BigUInt,
    /// Its distinct prime factors found, in increasing order.
    primes: Vec<BigUInt>,
    /// The composite cofactors the budget could not split, in increasing order.
    unsplit: Vec<BigUInt>,
}

impl GroupOrder {
    /// Factor `q^n - 1` under `budget`.
    ///
    /// `q^n - 1` is the product of `Phi_d(q)` over the divisors `d` of `n`, and each of those is
    /// factored on its own: the pieces are far smaller than the product, which is what an
    /// effort-bounded method is sensitive to.
    fn new<F: KnownOrder, R: RngCore + CryptoRng>(n: u32, budget: &EcmBudget, rng: &mut R) -> Self {
        let q = BigUInt::new(F::order_limbs());
        let one = BigUInt::one();
        let mut primes = Vec::new();
        let mut unsplit = Vec::new();
        // `pieces[i]` is `(d, Phi_d(q))` for the divisors `d` of `n` in increasing order.
        let mut pieces: Vec<(u32, BigUInt)> = Vec::new();
        for d in (1..=n).filter(|d| n.is_multiple_of(*d)) {
            let mut piece = &q.pow(&BigUInt::new_from_u64(u64::from(d))) - &one;
            for (e, smaller) in &pieces {
                if d.is_multiple_of(*e) {
                    piece = &piece / smaller;
                }
            }
            // `Phi_1(2) = 1` has nothing to factor.
            if !piece.is_one() {
                let factorization = factor_with_budget(&piece, budget, rng);
                primes.extend(factorization.primes);
                unsplit.extend(factorization.unfactored.into_iter().map(|(c, _)| c));
            }
            pieces.push((d, piece));
        }
        primes.sort();
        primes.dedup();
        unsplit.sort();
        unsplit.dedup();
        let order = &q.pow(&BigUInt::new_from_u64(u64::from(n))) - &one;
        Self {
            order,
            primes,
            unsplit,
        }
    }

    /// Whether `x` generates the multiplicative group of `F[x]/(f)`, for a monic irreducible `f`
    /// of the degree this order was built for, other than `x` itself.
    fn is_generated_by_x<F: KnownOrder>(
        &self,
        f: &UnivariatePolynomial<F>,
    ) -> Result<bool, MultiplicativeOrderError> {
        // A non-generator's order divides `(q^n - 1) / r` for a prime `r`, and then also
        // `(q^n - 1) / c` for any divisor `c` of `q^n - 1` that `r` divides.
        let x = variable::<F>();
        let refuted = self.primes.iter().chain(&self.unsplit).any(|divisor| {
            let exponent = &self.order / divisor;
            pow_mod_limbs(&x, exponent.as_le_words(), f).is_one()
        });
        if refuted {
            Ok(false)
        } else if self.unsplit.is_empty() {
            Ok(true)
        } else {
            Err(MultiplicativeOrderError::IncompleteFactorization {
                unfactored: self.unsplit.clone(),
            })
        }
    }
}

/// Whether `f` is a primitive polynomial over `F`: irreducible, with a root that generates the
/// multiplicative group of `GF(q^n)`, `n` its degree.
///
/// Equivalently `x` has order `q^n - 1` in `F[x]/(f)`. The leading coefficient is immaterial, as
/// it is to [`is_irreducible`]. Zero, a constant, a reducible polynomial and a multiple of `x` are
/// not primitive; `x - a` is primitive exactly when `a` is a primitive element of `F`.
///
/// `q^n - 1` is factored with [`factor_with_budget`], one cyclotomic factor `Phi_d(q)` at a time,
/// and the test is one modular exponentiation of `x` per distinct prime divisor. As with
/// [`is_primitive`](crate::fields::is_primitive), an incomplete factorization can still refute
/// and can never confirm.
///
/// # Errors
/// [`MultiplicativeOrderError::IncompleteFactorization`] when `budget` did not finish factoring
/// `q^n - 1` and `f` passed every test the partial factorization allows.
pub fn is_primitive_polynomial<F: KnownOrder, R: RngCore + CryptoRng>(
    f: &UnivariatePolynomial<F>,
    budget: &EcmBudget,
    rng: &mut R,
) -> Result<bool, MultiplicativeOrderError> {
    if f.coefficients()[0].is_zero() || !is_irreducible(f) {
        return Ok(false);
    }
    GroupOrder::new::<F, R>(f.degree(), budget, rng).is_generated_by_x(&make_monic(f))
}

/// A random monic primitive polynomial of degree `degree` over `F`.
///
/// `q^n - 1` is factored once under `budget`, and then [`random_irreducible`] polynomials are
/// drawn until one is primitive. The share of irreducible polynomials that are primitive is
/// `phi(q^n - 1) / (q^n - 1)`, which is never small, so a handful of draws is expected. Every
/// monic primitive polynomial of that degree is equally likely.
///
/// # Errors
/// [`PolynomialSearchError::ZeroDegree`] for degree zero, and
/// [`PolynomialSearchError::IncompleteFactorization`] when `budget` did not finish factoring
/// `q^n - 1`: nothing can then be certified, so nothing is drawn.
pub fn random_primitive<F: KnownOrder, R: RngCore + CryptoRng>(
    degree: u32,
    budget: &EcmBudget,
    rng: &mut R,
) -> Result<UnivariatePolynomial<F>, PolynomialSearchError> {
    if degree == 0 {
        return Err(PolynomialSearchError::ZeroDegree);
    }
    let group_order = GroupOrder::new::<F, R>(degree, budget, rng);
    if !group_order.unsplit.is_empty() {
        return Err(PolynomialSearchError::IncompleteFactorization {
            unfactored: group_order.unsplit,
        });
    }
    loop {
        let candidate = random_irreducible::<F, R>(degree, rng)?;
        let is_x = candidate.coefficients()[0].is_zero();
        if !is_x && group_order.is_generated_by_x(&candidate) == Ok(true) {
            return Ok(candidate);
        }
    }
}

/// The number of monic irreducible polynomials of degree `degree` over a field of `q` elements.
///
/// Gauss's necklace formula, `(1/n) * sum over d | n of mu(d) * q^(n/d)`, which is exact for
/// every prime power `q`. It is zero for degree zero. `q` is not checked to be a prime power: for
/// any other `q` the value is the number of aperiodic necklaces of `n` beads in `q` colours.
pub fn count_irreducibles(q: &BigUInt, degree: u32) -> BigUInt {
    if degree == 0 {
        return BigUInt::zero();
    }
    let mut positive = BigUInt::zero();
    let mut negative = BigUInt::zero();
    for d in (1..=degree).filter(|d| degree.is_multiple_of(*d)) {
        // mu(d) is zero unless d is squarefree, and then its sign is the parity of its primes.
        let primes = prime_divisors(d);
        if primes.iter().map(|&r| u64::from(r)).product::<u64>() != u64::from(d) {
            continue;
        }
        let term = q.pow(&BigUInt::new_from_u64(u64::from(degree / d)));
        if primes.len().is_multiple_of(2) {
            positive = &positive + &term;
        } else {
            negative = &negative + &term;
        }
    }
    &(&positive - &negative) / &BigUInt::new_from_u64(u64::from(degree))
}

/// Why a cyclotomic polynomial was not produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CyclotomicError {
    /// There is no cyclotomic polynomial of index zero.
    ZeroIndex,
}

impl Display for CyclotomicError {
    fn fmt(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ZeroIndex => write!(formatter, "there is no cyclotomic polynomial of index zero"),
        }
    }
}

impl std::error::Error for CyclotomicError {}

/// The `n`-th cyclotomic polynomial `Phi_n` over `F`: the integer polynomial whose roots are the
/// primitive `n`-th roots of unity, with its coefficients reduced into `F`.
///
/// Monic of degree `phi(n)`, and `x^n - 1` is the product of `Phi_d` over the divisors `d` of
/// `n`. It is built from `Phi_1 = x - 1` by `Phi_(m*r)(x) = Phi_m(x^r) / Phi_m(x)` for each prime
/// `r` dividing `n`, and then `Phi_n(x) = Phi_rad(n)(x^(n / rad(n)))`: exact divisions by monic
/// polynomials, so they are the same over `F` as over the integers. The result is dense, with
/// `phi(n) + 1` coefficients, and that is the cost.
///
/// Over `F` it is usually reducible: [`cyclotomic_factor_pattern`] says how, without factoring.
/// When the characteristic `p` divides `n = m * p^k`, it is `Phi_m` to the power `phi(p^k)`.
///
/// # Errors
/// [`CyclotomicError::ZeroIndex`] for `n = 0`.
pub fn cyclotomic_polynomial<F: FiniteField>(
    n: u32,
) -> Result<UnivariatePolynomial<F>, CyclotomicError> {
    if n == 0 {
        return Err(CyclotomicError::ZeroIndex);
    }
    let mut phi = UnivariatePolynomial::new(&[F::zero() - F::one(), F::one()]);
    let mut radical = 1;
    for r in prime_divisors(n) {
        let (quotient, _zero) = inflate(&phi, r).div_with_remainder(&phi);
        phi = quotient;
        radical *= r;
    }
    Ok(inflate(&phi, n / radical))
}

/// `f(x^k)`, for `k >= 1`.
fn inflate<F: FiniteField>(f: &UnivariatePolynomial<F>, k: u32) -> UnivariatePolynomial<F> {
    let k = k as usize;
    let mut coefficients = vec![F::zero(); (f.coefficients().len() - 1) * k + 1];
    for (i, c) in f.coefficients().iter().enumerate() {
        coefficients[i * k] = *c;
    }
    UnivariatePolynomial::new(&coefficients)
}

/// How a cyclotomic polynomial factors over a field: `factors` distinct irreducible factors, each
/// of degree `degree`, each to the power `multiplicity`.
///
/// `factors * degree * multiplicity` is the polynomial's degree, `phi(n)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CyclotomicFactorPattern {
    /// The number of distinct irreducible factors.
    pub factors: u32,
    /// The degree every one of them has.
    pub degree: u32,
    /// The power every one of them appears to: one unless the characteristic divides the index.
    pub multiplicity: u32,
}

/// The factorization pattern of `Phi_n` over `F`, from the order of `q` modulo `n` and without
/// factoring anything.
///
/// Write `n = m * p^k` with `p` the characteristic and `p` not dividing `m`. The roots of `Phi_m`
/// are the elements of order `m`, which lie in `GF(q^d)` for `d` the multiplicative order of `q`
/// modulo `m` and in no smaller extension of `F`. So `Phi_m` is a product of `phi(m) / d` distinct
/// irreducible polynomials of degree `d`, and `Phi_n` is that product to the power `phi(p^k)`.
/// In particular `Phi_n` is irreducible over `F` exactly when `p` does not divide `n` and `q`
/// generates the units modulo `n`.
///
/// The work is trial division of integers below `2^32`, whatever the field.
///
/// # Errors
/// [`CyclotomicError::ZeroIndex`] for `n = 0`.
pub fn cyclotomic_factor_pattern<F: KnownOrder>(
    n: u32,
) -> Result<CyclotomicFactorPattern, CyclotomicError> {
    if n == 0 {
        return Err(CyclotomicError::ZeroIndex);
    }
    // A characteristic of more than 32 bits does not divide `n`.
    let characteristic = match F::characteristic_limbs() {
        [p] => u32::try_from(*p).ok(),
        _ => None,
    };
    let mut m = n;
    if let Some(p) = characteristic {
        while m.is_multiple_of(p) {
            m /= p;
        }
    }
    let multiplicity = match characteristic {
        Some(p) if m != n => (n / m) / p * (p - 1),
        _ => 1,
    };
    let totient = euler_phi(m);
    let degree = multiplicative_order_modulo(order_modulo::<F>(m), m, totient);
    Ok(CyclotomicFactorPattern {
        factors: totient / degree,
        degree,
        multiplicity,
    })
}

/// Euler's totient of `m >= 1`.
fn euler_phi(m: u32) -> u32 {
    prime_divisors(m)
        .into_iter()
        .fold(m, |phi, r| phi / r * (r - 1))
}

/// The order of the unit `a` modulo `m`, given `totient = phi(m)`. One when `m` is one.
fn multiplicative_order_modulo(a: u32, m: u32, totient: u32) -> u32 {
    if m == 1 {
        return 1;
    }
    let power = |exponent: u32| -> u64 {
        let (mut result, mut base, mut e) = (1u64, u64::from(a), exponent);
        while e > 0 {
            if e & 1 == 1 {
                result = result * base % u64::from(m);
            }
            base = base * base % u64::from(m);
            e >>= 1;
        }
        result
    };
    // `order` stays a multiple of the true order throughout.
    let mut order = totient;
    for r in prime_divisors(totient) {
        while order.is_multiple_of(r) && power(order / r) == 1 {
            order /= r;
        }
    }
    order
}

/// The Conway polynomials `C_{p,n}` shipped with the crate: for each prime `p`, the values
/// `C_{p,n}(p)` for `n = 1, 2, ...`, with the coefficients read as integers in `[0, p)`. The
/// base-`p` digits of a value are the coefficients, constant term first.
///
/// Source and licence. These numbers were not copied from a database. A Conway polynomial is
/// fixed by its definition (R. Parker's; stated in [`conway_polynomial`]), and every entry was
/// computed from that definition by `tools/reference/2350-conway.sage`, which then checked each
/// one against the corresponding entry of SageMath's Conway database (the `conway_polynomials`
/// package 0.10, a copy of Frank Lübeck's table at
/// <https://www.math.rwth-aachen.de/~Frank.Luebeck/data/ConwayPol/index.html>) and found all 199
/// equal. Lübeck's page states no licence and Sage's package is GPL-3.0-or-later, which is why
/// the table is this crate's own computation, under the crate's licence, and not an extract.
///
/// The degrees stop where that computation stopped being cheap: 12 for `p <= 7`, 8 for
/// `p <= 19` and 7 for `p <= 97`.
#[rustfmt::skip]
const CONWAY_TABLE: &[(u64, &[u64])] = &[
    (2, &[3, 7, 11, 19, 37, 91, 131, 285, 529, 1135, 2053, 4331]),
    (3, &[4, 17, 34, 137, 250, 908, 2206, 7154, 19759, 61160, 177166, 532505]),
    (5, &[8, 47, 143, 747, 3148, 16777, 78143, 391347, 1953383, 9777232, 48828143, 244237462]),
    (7, &[11, 94, 641, 2677, 16818, 122006, 823589, 5766484, 40368402, 282619774, 1977326754, 13857330931]),
    (11, &[20, 200, 1362, 15721, 162270, 1821613, 19487224, 214470885]),
    (13, &[24, 327, 2234, 29226, 371356, 4850783, 62748567, 815985952]),
    (17, &[31, 564, 4944, 85717, 1419888, 24307555, 410338891, 6976735233]),
    (19, &[36, 705, 6952, 131254, 2476211, 47168737, 893871870, 16983779339]),
    (23, &[41, 1017, 12231, 281870, 6436430, 148430022, 3404825948]),
    (29, &[56, 1539, 24474, 709400, 20511263, 596155003, 17249876394]),
    (31, &[59, 1863, 29850, 926903, 28629396, 888085337, 27512614170]),
    (37, &[72, 2592, 50910, 1883265, 69344362, 2567505852, 94931877427]),
    (41, &[76, 3245, 68997, 2826710, 115924050, 4763747489, 194754274162]),
    (43, &[83, 3658, 79590, 3429855, 147008827, 6322926360, 271818689106]),
    (47, &[89, 4329, 104006, 4899238, 229345096, 10792630309, 506623121069]),
    (53, &[104, 5408, 149087, 7917778, 418195703, 22173307372, 1174711140365]),
    (59, &[116, 6905, 205731, 12126685, 714924828, 42208597465, 2488651485466]),
    (61, &[120, 7383, 227467, 13859446, 844597092, 51531509364, 3142742836202]),
    (67, &[132, 8712, 301230, 20190653, 1350125306, 90477553886, 6060711605857]),
    (71, &[135, 9947, 358259, 25434763, 1804230693, 128129342311, 9095120158597]),
    (73, &[141, 10444, 389231, 28487598, 2073072318, 151351858130, 11047398519895]),
    (79, &[155, 12406, 493826, 38967780, 3077056870, 243097003385, 19203908986551]),
    (83, &[164, 13697, 572117, 47489365, 3939041471, 327031509363, 27136050989957]),
    (89, &[175, 15222, 705322, 62780336, 5584059624, 497102475678, 44231334896238]),
    (97, &[189, 18726, 913638, 88593500, 8587340640, 833056525108, 80798284478690]),
];

/// The coefficients of the Conway polynomial `C_{p,n}`, constant term first and ending with the
/// leading one, as integers in `[0, p)`; `None` outside the shipped table.
///
/// The table holds every prime `p <= 97`, to degree 12 for `p <= 7`, degree 8 for `p <= 19` and
/// degree 7 beyond. See [`conway_polynomial`] for what a Conway polynomial is and for the same
/// polynomial over a field type.
pub fn conway_polynomial_coefficients(p: u64, degree: u32) -> Option<Vec<u64>> {
    let (_, row) = CONWAY_TABLE.iter().find(|(prime, _)| *prime == p)?;
    let mut value = *row.get((degree as usize).checked_sub(1)?)?;
    let mut coefficients = Vec::with_capacity(degree as usize + 1);
    for _ in 0..=degree {
        coefficients.push(value % p);
        value /= p;
    }
    Some(coefficients)
}

/// The Conway polynomial `C_{p,n}` of degree `degree`, with `p` the characteristic of `F`, or
/// `None` outside the shipped table.
///
/// `C_{p,n}` is the standard modulus for `GF(p^n)`, the one Sage, Magma and GAP build that field
/// with, so an element written against it means the same thing in all of them. It is the least
/// polynomial, in the order below, among the monic primitive polynomials `f` of degree `n` over
/// `GF(p)` that are compatible with `C_{p,m}` for every proper divisor `m` of `n`: for a root `b`
/// of `f`, the element `b^((p^n - 1) / (p^m - 1))` is a root of `C_{p,m}`. The order: write
/// `f = x^n - a_(n-1) x^(n-1) + a_(n-2) x^(n-2) - ...` with every `a_i` in `[0, p)` and compare
/// the words `a_(n-1) ... a_0` lexicographically.
///
/// The crate ships a table and does not compute new entries: it covers every prime `p <= 97`, to
/// degree 12 for `p <= 7`, degree 8 for `p <= 19` and degree 7 beyond.
/// [`conway_polynomial_coefficients`] reads the same table without a field type.
///
/// The coefficients lie in the prime subfield. `F` is usually the prime field itself; over an
/// extension of it the same polynomial is returned, which is no longer irreducible when its
/// degree shares a factor with the extension's.
pub fn conway_polynomial<F: KnownOrder>(degree: u32) -> Option<UnivariatePolynomial<F>> {
    let [p] = F::characteristic_limbs() else {
        return None;
    };
    let coefficients: Vec<F> = conway_polynomial_coefficients(*p, degree)?
        .into_iter()
        .map(<F as FiniteField>::new)
        .collect();
    Some(UnivariatePolynomial::new(&coefficients))
}

#[cfg(test)]
mod tests {
    use rand::{prelude::StdRng, SeedableRng};

    use super::*;
    use crate::fields::{Gf16, PrimeFieldElement64, Zp13, Zp2, Zp7};

    type Zp3 = PrimeFieldElement64<3>;

    /// Every monic polynomial of degree `n` over `F`, in the order [`first_irreducible`] defines:
    /// the tail's coefficients are the base-q digits of a counter.
    fn monic_polynomials<F: KnownOrder>(n: u32) -> impl Iterator<Item = UnivariatePolynomial<F>> {
        let q = F::order_u128().unwrap();
        (0..q.pow(n)).map(move |mut counter| {
            let mut coefficients: Vec<F> = (0..n)
                .map(|_| {
                    let digit = F::element_at(counter % q).unwrap();
                    counter /= q;
                    digit
                })
                .collect();
            coefficients.push(F::one());
            UnivariatePolynomial::new(&coefficients)
        })
    }

    fn assert_first_is_the_least<F: KnownOrder>(degrees: std::ops::RangeInclusive<u32>) {
        for n in degrees {
            let least = monic_polynomials::<F>(n).find(is_irreducible).unwrap();
            assert_eq!(first_irreducible::<F>(n), Ok(least), "degree {n}");
        }
    }

    /// The binomial shortcut is exercised where it fires: no prime divides `q - 1` over GF(2), 3
    /// does not over GF(3) or GF(16), and 4 divides `n` but not `q - 1` over GF(3) and GF(7).
    #[test]
    fn test_first_irreducible_is_the_least_by_enumeration() {
        assert_first_is_the_least::<Zp2>(1..=12);
        assert_first_is_the_least::<Zp3>(1..=8);
        assert_first_is_the_least::<Zp7>(1..=5);
        assert_first_is_the_least::<Zp13>(1..=4);
        assert_first_is_the_least::<Gf16>(1..=3);
    }

    #[test]
    fn test_the_binomial_criterion_agrees_with_enumeration() {
        fn check<F: KnownOrder>(degrees: std::ops::RangeInclusive<u32>) {
            for n in degrees {
                let q = F::order_u128().unwrap();
                let exists = (1..q).any(|index| {
                    let mut coefficients = vec![F::zero(); n as usize + 1];
                    coefficients[0] = F::element_at(index).unwrap();
                    coefficients[n as usize] = F::one();
                    is_irreducible(&UnivariatePolynomial::new(&coefficients))
                });
                assert_eq!(has_irreducible_binomial::<F>(n), exists, "degree {n}");
            }
        }
        check::<Zp2>(2..=12);
        check::<Zp3>(2..=12);
        check::<Zp7>(2..=12);
        check::<Zp13>(2..=12);
        check::<Gf16>(2..=12);
    }

    #[test]
    fn test_the_count_matches_exhaustive_enumeration() {
        fn check<F: KnownOrder>(degrees: std::ops::RangeInclusive<u32>) {
            let q = BigUInt::new(F::order_limbs());
            for n in degrees {
                let counted = monic_polynomials::<F>(n).filter(is_irreducible).count();
                assert_eq!(
                    count_irreducibles(&q, n),
                    BigUInt::new_from_u64(counted as u64),
                    "degree {n}"
                );
            }
        }
        check::<Zp2>(1..=12);
        check::<Zp3>(1..=7);
        check::<Zp7>(1..=4);
        check::<Zp13>(1..=3);
        check::<Gf16>(1..=3);
        assert_eq!(
            count_irreducibles(&BigUInt::new_from_u64(7), 0),
            BigUInt::zero()
        );
    }

    #[test]
    fn test_primitivity_is_the_order_of_x_by_enumeration() {
        fn check<F: KnownOrder>(degrees: std::ops::RangeInclusive<u32>) {
            let mut rng = StdRng::seed_from_u64(2350);
            let budget = EcmBudget::for_digits(10);
            let x = variable::<F>();
            for n in degrees {
                let group_order = F::order_u128().unwrap().pow(n) - 1;
                for f in monic_polynomials::<F>(n) {
                    // The order of x in F[x]/(f), by walking its powers.
                    let expected = is_irreducible(&f) && !f.coefficients()[0].is_zero() && {
                        let mut power = &x % &f;
                        let mut order = 1u128;
                        while !power.is_one() {
                            power = &(&power * &x) % &f;
                            order += 1;
                        }
                        order == group_order
                    };
                    assert_eq!(
                        is_primitive_polynomial(&f, &budget, &mut rng),
                        Ok(expected),
                        "{f}"
                    );
                }
            }
        }
        check::<Zp2>(1..=7);
        check::<Zp3>(1..=4);
        check::<Zp7>(1..=3);
        check::<Gf16>(1..=2);
    }

    /// Arithmetic in `GF(p)[x]/(f)` on plain integers, so that the Conway table is checked
    /// without instantiating a field type per prime.
    struct Quotient {
        p: u64,
        /// The monic modulus, constant term first.
        f: Vec<u64>,
    }

    impl Quotient {
        fn multiply(&self, a: &[u64], b: &[u64]) -> Vec<u64> {
            let n = self.f.len() - 1;
            let mut product = vec![0u64; 2 * n - 1];
            for (i, x) in a.iter().enumerate() {
                for (j, y) in b.iter().enumerate() {
                    product[i + j] = (product[i + j] + x * y) % self.p;
                }
            }
            for top in (n..product.len()).rev() {
                let lead = product[top];
                for (i, c) in self.f.iter().enumerate() {
                    let at = top - n + i;
                    product[at] = (product[at] + (self.p - c) * lead) % self.p;
                }
            }
            product.truncate(n);
            product
        }

        fn one(&self) -> Vec<u64> {
            let mut one = vec![0u64; self.f.len() - 1];
            one[0] = 1;
            one
        }

        /// `x^exponent`.
        fn x_to_the(&self, mut exponent: u64) -> Vec<u64> {
            let n = self.f.len() - 1;
            let mut base = vec![0u64; n];
            if n == 1 {
                base[0] = (self.p - self.f[0]) % self.p;
            } else {
                base[1] = 1;
            }
            let mut result = self.one();
            while exponent > 0 {
                if exponent & 1 == 1 {
                    result = self.multiply(&result, &base);
                }
                base = self.multiply(&base, &base);
                exponent >>= 1;
            }
            result
        }

        /// Whether `x` has order exactly `p^n - 1`, which makes `f` irreducible and primitive.
        fn x_is_primitive(&self) -> bool {
            let n = self.f.len() as u32 - 1;
            let group_order = self.p.pow(n) - 1;
            if self.x_to_the(group_order) != self.one() {
                return false;
            }
            let mut rng = StdRng::seed_from_u64(2350);
            let (primes, _) =
                crate::integers::factor(&BigUInt::new_from_u64(group_order), &mut rng);
            primes.iter().all(|r| {
                let r = r.as_le_words()[0];
                self.x_to_the(group_order / r) != self.one()
            })
        }

        /// `g` evaluated at the element `a`.
        fn evaluate(&self, g: &[u64], a: &[u64]) -> Vec<u64> {
            let mut value = vec![0u64; self.f.len() - 1];
            for c in g.iter().rev() {
                value = self.multiply(&value, a);
                value[0] = (value[0] + c) % self.p;
            }
            value
        }
    }

    /// Whether `f` meets every condition of the definition except being the least.
    fn is_conway_candidate(p: u64, f: &[u64]) -> bool {
        let n = f.len() as u32 - 1;
        let quotient = Quotient { p, f: f.to_vec() };
        quotient.x_is_primitive()
            && (1..n).filter(|m| n.is_multiple_of(*m)).all(|m| {
                let smaller = conway_polynomial_coefficients(p, m).unwrap();
                let image = quotient.x_to_the((p.pow(n) - 1) / (p.pow(m) - 1));
                quotient.evaluate(&smaller, &image).iter().all(|c| *c == 0)
            })
    }

    #[test]
    fn test_every_conway_entry_is_primitive_and_compatible() {
        let mut entries = 0;
        for (p, row) in CONWAY_TABLE {
            for n in 1..=row.len() as u32 {
                let f = conway_polynomial_coefficients(*p, n).unwrap();
                assert_eq!(f.len(), n as usize + 1, "C({p},{n})");
                assert_eq!(f[n as usize], 1, "C({p},{n}) is monic");
                assert!(is_conway_candidate(*p, &f), "C({p},{n})");
                entries += 1;
            }
            assert_eq!(
                conway_polynomial_coefficients(*p, row.len() as u32 + 1),
                None
            );
            assert_eq!(conway_polynomial_coefficients(*p, 0), None);
        }
        assert_eq!(entries, 199);
        assert_eq!(CONWAY_TABLE.len(), 25);
        assert_eq!(conway_polynomial_coefficients(101, 1), None);
        assert_eq!(conway_polynomial_coefficients(4, 1), None);
    }

    /// The definition in full, minimality included, wherever the candidates can be enumerated.
    #[test]
    fn test_small_conway_entries_are_the_least_by_enumeration() {
        for (p, max_degree) in [(2u64, 9u32), (3, 6), (5, 4), (7, 4), (11, 3), (13, 3)] {
            for n in 1..=max_degree {
                // Candidates in the definition's order: the word a_(n-1) ... a_0 counts upward,
                // and the coefficient of x^i is (-1)^(n-i) a_i.
                let least = (0..p.pow(n))
                    .map(|mut word| {
                        let mut f = vec![0u64; n as usize + 1];
                        f[n as usize] = 1;
                        for i in 0..n {
                            let a = word % p;
                            word /= p;
                            f[i as usize] = if (n - i).is_multiple_of(2) {
                                a
                            } else {
                                (p - a) % p
                            };
                        }
                        f
                    })
                    .find(|f| is_conway_candidate(p, f))
                    .unwrap();
                assert_eq!(
                    conway_polynomial_coefficients(p, n),
                    Some(least),
                    "C({p},{n})"
                );
            }
        }
    }

    #[test]
    fn test_the_modular_helpers() {
        assert_eq!(prime_divisors(1), Vec::<u32>::new());
        assert_eq!(prime_divisors(360), vec![2, 3, 5]);
        assert_eq!(prime_divisors(4294967291), vec![4294967291]);
        assert_eq!(euler_phi(1), 1);
        assert_eq!(euler_phi(360), 96);
        assert_eq!(multiplicative_order_modulo(2, 7, 6), 3);
        assert_eq!(multiplicative_order_modulo(3, 7, 6), 6);
        assert_eq!(multiplicative_order_modulo(0, 1, 1), 1);
        assert_eq!(order_modulo::<Zp13>(5), 3);
        assert_eq!(order_modulo::<crate::fields::Bn254Fr>(1_000_003), 604_939);
    }
}
