//! Prime field whose modulus is chosen at run time, one per process at a time, for any prime below
//! 2^31.
//!
//! Every other prime field here fixes its modulus as a const generic, so each prime is another
//! monomorphization of everything generic over the field: about 12 s of release-build CPU and
//! 0.8 MB of binary per (prime, variable count) pair in the `zeebra` CLI (#1315). That cannot
//! cover an arbitrary prime. This type serves every prime from one copy: the modulus is process
//! state, set with [`RuntimePrimeField::set_modulus`] before the first element is made, and changed
//! only by [`RuntimePrimeField::replace_modulus`].
//!
//! Elements hold the canonical residue, so zero and one are true constants that need no modulus.
//! Multiplication reduces by Barrett with a reciprocal computed when the modulus is set. Both
//! elimination lanes take their modulus at run time, so F4's dense kernels serve this field too.

use std::{
    fmt::{Display, Formatter},
    hint::select_unpredictable,
    ops,
    sync::{
        atomic::{AtomicPtr, Ordering},
        Mutex,
    },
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

/// The largest modulus [`RuntimePrimeField::set_modulus`] accepts, 2^31 - 1.
///
/// The 31-bit elimination lane's ceiling, and the bound that keeps a sum of two residues inside a
/// `u32`.
pub const MAX_RUNTIME_MODULUS: u32 = (1 << 31) - 1;

/// The modulus as limbs, null until it is set.
///
/// Every read outside an arithmetic loop goes through this, so it synchronizes with the call that
/// set it. Each modulus is leaked, because [`KnownOrder::order_limbs`] hands out `'static` limbs:
/// eight bytes for each time the modulus changes.
static ORDER: AtomicPtr<[u64; 1]> = AtomicPtr::new(std::ptr::null_mut());

/// Held by the call that writes [`PARAMETERS`] and [`ORDER`].
static WRITER: Mutex<()> = Mutex::new(());

fn order() -> Option<&'static [u64; 1]> {
    // SAFETY: `ORDER` is null or points at a leaked box, which is never written or freed again.
    unsafe { ORDER.load(Ordering::Acquire).as_ref() }
}

/// What arithmetic reads: the modulus and Barrett's `(2^64 - 1) / p`, zero until set.
#[derive(Clone, Copy)]
struct Parameters {
    modulus: u32,
    reciprocal: u64,
}

/// Written by [`install`] alone.
///
/// A plain static, not an atomic. LLVM does not hoist an atomic load out of a loop, so with
/// atomics every add and multiply re-read the modulus, and F4 on Katsura-9 ran 1.8x slower than
/// over the const-generic fields (#1315). Plain reads put it level with them. The price is that
/// [`RuntimePrimeField::set_modulus`] is `unsafe`; see its contract.
///
/// Because the modulus is a load and not a constant, LLVM's x86 back end turns each
/// `if x >= p { x - p } else { x }` into a branch, where with a constant it emits `cmov`. On
/// random residues that branch mispredicts about half the time: Cyclic-7's eliminations ran 2.5
/// times slower than over the const-generic fields on x86-64 and not at all slower on AArch64
/// (#1742). The corrections below are therefore [`select_unpredictable`], which keeps them
/// branch-free on every target.
static mut PARAMETERS: Parameters = Parameters {
    modulus: 0,
    reciprocal: 0,
};

#[inline(always)]
fn parameters() -> Parameters {
    // SAFETY: written only by `install`, whose contract orders every read on another thread either
    // before or after that write.
    unsafe { PARAMETERS }
}

/// Put the prime `p` in force.
///
/// # Safety
/// The caller holds [`WRITER`], and no other thread uses the field during the call.
unsafe fn install(p: u64) {
    PARAMETERS = Parameters {
        modulus: p as u32,
        reciprocal: u64::MAX / p,
    };
    ORDER.store(Box::into_raw(Box::new([p])), Ordering::Release);
}

/// `p` if it is a prime this field can hold.
fn validated(p: u64) -> Result<u64, ModulusError> {
    if !(2..=u64::from(MAX_RUNTIME_MODULUS)).contains(&p) {
        return Err(ModulusError::OutOfRange(p));
    }
    if !is_prime(p as u32) {
        return Err(ModulusError::NotPrime(p));
    }
    Ok(p)
}

/// Why [`RuntimePrimeField::set_modulus`] refused a modulus.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModulusError {
    /// Below 2 or above [`MAX_RUNTIME_MODULUS`].
    OutOfRange(u64),
    /// Not a prime, so the integers modulo it are not a field.
    NotPrime(u64),
    /// A different modulus is in force, and [`RuntimePrimeField::set_modulus`] does not replace one.
    AlreadySet {
        /// The modulus in force.
        current: u64,
        /// The one asked for.
        requested: u64,
    },
}

impl Display for ModulusError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::OutOfRange(p) => write!(
                f,
                "{} is outside the runtime prime field's range 2..={}",
                p, MAX_RUNTIME_MODULUS
            ),
            Self::NotPrime(p) => write!(f, "{} is not prime, so GF({}) is not a field", p, p),
            Self::AlreadySet { current, requested } => write!(
                f,
                "the runtime modulus is already {} in this process; {} cannot replace it",
                current, requested
            ),
        }
    }
}

impl std::error::Error for ModulusError {}

/// Whether `n` is prime, by trial division: at most 23,170 odd divisors below 2^31.
fn is_prime(n: u32) -> bool {
    if n < 2 {
        return false;
    }
    if n.is_multiple_of(2) {
        return n == 2;
    }
    let mut d: u32 = 3;
    while d <= n / d {
        if n.is_multiple_of(d) {
            return false;
        }
        d += 2;
    }
    true
}

/// The modulus, panicking if it was never set.
fn checked_modulus() -> u32 {
    RuntimePrimeField::modulus()
        .expect("RuntimePrimeField::set_modulus must be called before the first element is made")
}

/// Element of `GF(p)` for the prime `p` this process set at run time.
///
/// ```
/// use zeebra::{fields::RuntimePrimeField, FiniteField, KnownOrder};
///
/// // SAFETY: no other thread exists yet.
/// unsafe { RuntimePrimeField::set_modulus(65521) }.unwrap();
/// let a = RuntimePrimeField::new(65520);
/// assert_eq!((a * a).value(), 1);
/// assert_eq!(RuntimePrimeField::order_u128(), Some(65521));
/// // The modulus is fixed for the life of the process.
/// assert!(unsafe { RuntimePrimeField::set_modulus(7919) }.is_err());
/// ```
#[derive(Copy, Clone, Debug, Default, Eq, Hash, PartialEq, Deserialize, Serialize)]
pub struct RuntimePrimeField {
    /// The canonical residue, below the modulus. Private so that invariant holds; deserialization,
    /// the one path that bypasses a constructor, validates it.
    #[serde(deserialize_with = "reduced_residue")]
    value: u32,
}

/// Accepts a residue only if it is already reduced modulo the runtime modulus.
fn reduced_residue<'de, D>(deserializer: D) -> Result<u32, D::Error>
where
    D: serde::Deserializer<'de>,
{
    super::residue::read_reduced(deserializer, RuntimePrimeField::modulus)
}

impl RuntimePrimeField {
    /// Fix this process's modulus to the prime `p`, which must be at most
    /// [`MAX_RUNTIME_MODULUS`].
    ///
    /// Setting the modulus already in force again is a no-op, so independent callers may each
    /// set the one they need. Call it before making any element.
    ///
    /// # Errors
    /// [`ModulusError::OutOfRange`] or [`ModulusError::NotPrime`] if `p` is not a prime in range,
    /// and [`ModulusError::AlreadySet`] if a different modulus was set first.
    ///
    /// # Safety
    /// The call that first sets the modulus writes the parameters arithmetic reads, without
    /// synchronization. While it runs, no other thread may use this type at all, `ZERO` and `ONE`
    /// included. Every thread that uses the type afterwards must be ordered after the call:
    /// spawned later, or handed its work through a channel, lock or join. Setting the modulus at
    /// the start of a program, before any other thread exists, satisfies this. Later calls write
    /// nothing.
    pub unsafe fn set_modulus(p: u64) -> Result<(), ModulusError> {
        validated(p)?;
        let _writer = WRITER.lock().unwrap_or_else(|e| e.into_inner());
        match order() {
            // SAFETY: the lock is held, and the caller's contract keeps every reader on another
            // thread off until this returns.
            None => unsafe { install(p) },
            Some(&[current]) if current != p => {
                return Err(ModulusError::AlreadySet {
                    current,
                    requested: p,
                })
            }
            Some(_) => {}
        }
        Ok(())
    }

    /// Put the prime `p` in force in place of whatever modulus is, or set the first one.
    ///
    /// For a long-lived process that solves over one prime after another, such as the Python
    /// bindings (#1344). Replacing a modulus with itself writes nothing.
    ///
    /// # Errors
    /// [`ModulusError::OutOfRange`] or [`ModulusError::NotPrime`], which leave the modulus in force.
    ///
    /// # Safety
    /// [`Self::set_modulus`]'s contract, for every call and not only the first: no other thread
    /// uses this type during the call, and every later use is ordered after it. Also, no element
    /// made before the call is used after it. Elements are residues that do not record their
    /// modulus, so an old one would be read as a residue of the new field, possibly unreduced.
    pub unsafe fn replace_modulus(p: u64) -> Result<(), ModulusError> {
        validated(p)?;
        let _writer = WRITER.lock().unwrap_or_else(|e| e.into_inner());
        if order() != Some(&[p]) {
            // SAFETY: the lock is held, and the rest is this function's contract.
            unsafe { install(p) };
        }
        Ok(())
    }

    /// The modulus set for this process, if one has been.
    pub fn modulus() -> Option<u32> {
        order().map(|&[p]| p as u32)
    }

    /// The element's canonical residue in `[0, p)`.
    pub fn value(&self) -> u32 {
        self.value
    }

    /// `t mod p` for `t < 2^62`, by Barrett reduction.
    ///
    /// With `m = (2^64 - 1) / p` the quotient estimate is at most one short when `t < 2^63`, so a
    /// single conditional subtraction finishes it.
    #[inline(always)]
    fn reduce(t: u64) -> u32 {
        let Parameters {
            modulus,
            reciprocal: m,
        } = parameters();
        let p = u64::from(modulus);
        let q = ((t as u128 * m as u128) >> 64) as u64;
        let r = t - q * p;
        select_unpredictable(r >= p, r.wrapping_sub(p), r) as u32
    }
}

impl Zero for RuntimePrimeField {
    const ZERO: Self = Self { value: 0 };
}

impl One for RuntimePrimeField {
    // Canonical residues: one is 1 under every modulus, including p = 2.
    const ONE: Self = Self { value: 1 };
}

impl Ring for RuntimePrimeField {}

impl FiniteField for RuntimePrimeField {
    fn new(val: u64) -> Self {
        Self {
            value: (val % u64::from(checked_modulus())) as u32,
        }
    }

    fn from_str(value: &str) -> Result<Self, ParseFieldElementError> {
        let parsed = BigUInt::from_dec_str(value)?;
        let residue = parsed % &BigUInt::new_from_u64(u64::from(checked_modulus()));
        Ok(Self {
            value: *residue.as_le_words().first().unwrap_or(&0) as u32,
        })
    }

    fn random<R: RngCore + CryptoRng>(rng: &mut R) -> Self {
        Self {
            value: rng.gen_range(0..checked_modulus()),
        }
    }

    fn transform_root_of_unity(log_n: u32) -> Option<Self> {
        crate::fields::two_adic::deterministic_two_adic_root(log_n)
    }

    fn word_residue(&self) -> Option<u64> {
        Some(u64::from(self.value))
    }

    fn inverse(&self) -> Self {
        assert_ne!(
            *self,
            Self::zero(),
            "The zero element does not have a multiplicative inverse."
        );
        // Extended Euclid on the residue and the modulus, tracking only the residue's cofactor.
        let p = i64::from(checked_modulus());
        let (mut r0, mut r1) = (p, i64::from(self.value));
        let (mut t0, mut t1) = (0i64, 1i64);
        while r1 != 0 {
            let q = r0 / r1;
            (r0, r1) = (r1, r0 - q * r1);
            (t0, t1) = (t1, t0 - q * t1);
        }
        Self {
            value: t0.rem_euclid(p) as u32,
        }
    }

    fn concurrent_elimination() -> Option<crate::linalg::concurrent::Dispatch<Self>> {
        Some(crate::linalg::concurrent::Dispatch::new())
    }

    fn run_concurrent<J: crate::fields::ConcurrentJob<Self>>(job: J) -> Result<J::Output, J> {
        Ok(job.run())
    }

    fn small_prime_lane() -> Option<crate::linalg::lane::Lane<Self>> {
        // The stored value is the canonical residue, so raw and canonical are one map.
        crate::linalg::lane::Lane::new(
            checked_modulus(),
            Self::value,
            |raw| Self { value: raw },
            Self::value,
        )
    }

    fn prime31_lane() -> Option<crate::linalg::lane::Lane<Self>> {
        let p = checked_modulus();
        if p <= crate::linalg::lane::MAX_LANE_PRIME {
            return None;
        }
        crate::linalg::lane::Lane::new_31(p, Self::value, |raw| Self { value: raw }, Self::value)
    }
}

impl KnownOrder for RuntimePrimeField {
    fn order_limbs() -> &'static [u64] {
        order().expect("RuntimePrimeField::set_modulus must be called before the field is used")
    }

    fn characteristic_limbs() -> &'static [u64] {
        // Prime order, so q = p and k = 1.
        Self::order_limbs()
    }
}

impl Display for RuntimePrimeField {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.value)
    }
}

/// Borrowed + Borrowed
impl ops::Add<&RuntimePrimeField> for &RuntimePrimeField {
    type Output = RuntimePrimeField;

    fn add(self, rhs: &RuntimePrimeField) -> Self::Output {
        // Both residues are below p <= 2^31 - 1, so the sum fits a u32.
        let p = parameters().modulus;
        let sum = self.value + rhs.value;
        RuntimePrimeField {
            value: select_unpredictable(sum >= p, sum.wrapping_sub(p), sum),
        }
    }
}

impl_add_variants!([], RuntimePrimeField);

/// Borrowed * Borrowed
impl ops::Mul<&RuntimePrimeField> for &RuntimePrimeField {
    type Output = RuntimePrimeField;

    fn mul(self, rhs: &RuntimePrimeField) -> Self::Output {
        RuntimePrimeField {
            value: RuntimePrimeField::reduce(u64::from(self.value) * u64::from(rhs.value)),
        }
    }
}

impl_mul_variants!([], RuntimePrimeField);

/// Borrowed - Borrowed
impl ops::Sub for &RuntimePrimeField {
    type Output = RuntimePrimeField;

    fn sub(self, rhs: Self) -> Self::Output {
        let (difference, borrow) = self.value.overflowing_sub(rhs.value);
        RuntimePrimeField {
            value: select_unpredictable(
                borrow,
                difference.wrapping_add(parameters().modulus),
                difference,
            ),
        }
    }
}

impl_sub_variants!([], RuntimePrimeField);

impl ops::Neg for RuntimePrimeField {
    type Output = RuntimePrimeField;

    fn neg(self) -> Self::Output {
        Self::zero() - self
    }
}

impl ops::Neg for &RuntimePrimeField {
    type Output = RuntimePrimeField;

    fn neg(self) -> Self::Output {
        RuntimePrimeField::zero() - self
    }
}

/// Borrowed / Borrowed
impl ops::Div<Self> for &RuntimePrimeField {
    type Output = RuntimePrimeField;

    fn div(self, rhs: Self) -> Self::Output {
        self * rhs.inverse()
    }
}

impl_div_variants!([], RuntimePrimeField);

#[cfg(test)]
mod tests {
    use rand::{rngs::StdRng, SeedableRng};

    use super::*;
    use crate::{
        fields::PrimeFieldElement64,
        grobner::{differential::polynomial_to_string, f4},
        MonomialOrder, MultivariatePolynomial,
    };

    /// The one modulus this test process uses: the module's state is process-wide, so every test
    /// here sets the same prime. 2^31 - 1 is the range's top, where Barrett's bound is tightest.
    const P: u64 = MAX_RUNTIME_MODULUS as u64;
    type Oracle = PrimeFieldElement64<P>;

    fn set(p: u64) -> Result<(), ModulusError> {
        // SAFETY: every test that does arithmetic calls `setup` first. A concurrent first call
        // blocks on `WRITER` until the write is done, and a refused modulus writes
        // nothing.
        unsafe { RuntimePrimeField::set_modulus(p) }
    }

    fn setup() {
        set(P).expect("the test modulus");
    }

    fn residue(x: &Oracle) -> u32 {
        x.to_string().parse().unwrap()
    }

    #[test]
    fn test_set_modulus_refuses_non_primes_and_out_of_range() {
        for p in [0, 1, 2_147_483_648, 1 << 40] {
            assert_eq!(set(p), Err(ModulusError::OutOfRange(p)));
        }
        // 46337^2 is the square of a prime just below 2^31: trial division must reach its root.
        for p in [4, 15, 91, 65535, 2_147_483_645, 46_337 * 46_337] {
            assert_eq!(set(p), Err(ModulusError::NotPrime(p)));
        }
    }

    #[test]
    fn test_the_modulus_is_set_once() {
        setup();
        setup();
        assert_eq!(RuntimePrimeField::modulus(), Some(P as u32));
        assert_eq!(
            set(65521),
            Err(ModulusError::AlreadySet {
                current: P,
                requested: 65521
            })
        );
        assert_eq!(RuntimePrimeField::order_u128(), Some(P as u128));
        assert_eq!(RuntimePrimeField::characteristic_u128(), Some(P as u128));
    }

    #[test]
    fn test_primality_agrees_with_a_sieve() {
        let limit = 10_000usize;
        let mut composite = vec![false; limit];
        for i in 2..limit {
            if !composite[i] {
                for j in (i * i..limit).step_by(i) {
                    composite[j] = true;
                }
            }
            assert_eq!(is_prime(i as u32), !composite[i], "{}", i);
        }
        assert!(is_prime(MAX_RUNTIME_MODULUS));
    }

    #[test]
    fn test_arithmetic_agrees_with_the_const_generic_field() {
        setup();
        let mut rng = StdRng::seed_from_u64(1315);
        let edges = [0, 1, 2, P - 2, P - 1, P / 2, 1 << 30];
        let mut values: Vec<u64> = edges.to_vec();
        values.extend((0..200).map(|_| rng.gen_range(0..P)));
        for &a in &values {
            for &b in values.iter().step_by(7) {
                let (x, y) = (RuntimePrimeField::new(a), RuntimePrimeField::new(b));
                let (u, v) = (Oracle::new(a), Oracle::new(b));
                assert_eq!((x + y).value(), residue(&(u + v)), "{a} + {b}");
                assert_eq!((x - y).value(), residue(&(u - v)), "{a} - {b}");
                assert_eq!((x * y).value(), residue(&(u * v)), "{a} * {b}");
                assert_eq!((-x).value(), residue(&(-u)), "-{a}");
                if b != 0 {
                    assert_eq!((x / y).value(), residue(&(u / v)), "{a} / {b}");
                }
            }
        }
        let x = RuntimePrimeField::new(123_456_789);
        assert_eq!(x * x.inverse(), RuntimePrimeField::one());
        assert_eq!(x.pow(P as u128 - 1), RuntimePrimeField::one());
    }

    #[test]
    fn test_construction_reduces_and_serde_validates() {
        setup();
        assert_eq!(RuntimePrimeField::new(P + 5).value(), 5);
        assert_eq!(
            RuntimePrimeField::new(u64::MAX).value(),
            (u64::MAX % P) as u32
        );
        let big = "340282366920938463463374607431768211455"; // 2^128 - 1
        let expected = u128::MAX % P as u128;
        assert_eq!(
            RuntimePrimeField::from_str(big).unwrap().value() as u128,
            expected
        );
        // The wire format is the canonical residue as a u32, and a residue at or above p is refused.
        let x = RuntimePrimeField::new(42);
        let bytes = bincode::serialize(&x).unwrap();
        assert_eq!(bytes, bincode::serialize(&42u32).unwrap());
        assert_eq!(
            bincode::deserialize::<RuntimePrimeField>(&bytes).unwrap(),
            x
        );
        let unreduced = bincode::serialize(&(P as u32)).unwrap();
        assert!(bincode::deserialize::<RuntimePrimeField>(&unreduced).is_err());
    }

    #[test]
    fn test_the_wide_lane_serves_this_modulus() {
        setup();
        assert!(RuntimePrimeField::small_prime_lane().is_none());
        assert!(RuntimePrimeField::prime31_lane().is_some());
    }

    #[test]
    fn test_f4_agrees_with_the_const_generic_field() {
        setup();
        let names = ["x", "y", "z"];
        let system = [
            format!("x^2+y*z+{}", P - 3),
            format!("y^2+{}*x*z+1", P - 1),
            format!("z^2+x*y+{}*x+5", P - 2),
        ];
        let ours: Vec<MultivariatePolynomial<3, RuntimePrimeField>> = system
            .iter()
            .map(|g| MultivariatePolynomial::parse(g, names).unwrap())
            .collect();
        let theirs: Vec<MultivariatePolynomial<3, Oracle>> = system
            .iter()
            .map(|g| MultivariatePolynomial::parse(g, names).unwrap())
            .collect();
        let order = MonomialOrder::GradedReverseLexicographic;
        fn render<F: FiniteField>(
            basis: Vec<MultivariatePolynomial<3, F>>,
            order: MonomialOrder,
        ) -> Vec<String> {
            let mut text: Vec<String> = basis
                .iter()
                .map(|g| polynomial_to_string(g, &["x", "y", "z"], order))
                .collect();
            text.sort();
            text
        }
        let ours = render(f4(&ours, order).unwrap(), order);
        let theirs = render(f4(&theirs, order).unwrap(), order);
        assert!(ours.len() > 3, "a nontrivial basis: {:?}", ours);
        assert_eq!(ours, theirs);
    }
}
