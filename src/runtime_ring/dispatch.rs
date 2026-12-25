//! The one `match` from a variable count held at run time onto `MultivariatePolynomial<N, F>`.
//!
//! The engines are generic over the variable count and the field at compile time, so a front end
//! that takes a ring at run time has to pick one of a list of compiled widths. That choice is
//! made here and nowhere else: a front end writes a [`RingJob`], and [`with_ring`] runs it at
//! the width and field it was asked for.
//!
//! Everything here is generic over the job, so the library compiles none of it. A job is
//! compiled in the crate that writes it, once for every (field, width) pair its entry point
//! lists: [`with_ring`] lists all of them, [`at_width`] and [`at_wide_width`] one field's.
//! [`with_field`] is the same for work that has a field and no ring.
//!
//! ```
//! use zeebra::runtime_ring::{with_ring, Field, RingError, RingJob, ServedField};
//! use zeebra::{Monomial, MultivariatePolynomial, Polynomial};
//!
//! /// The number of terms of `(x_1 + ... + x_N)^2`.
//! struct SquareOfTheSum;
//!
//! impl RingJob for SquareOfTheSum {
//!     type Output = usize;
//!
//!     fn run<const N: usize, const M: usize, F: ServedField>(self) -> usize {
//!         let terms: Vec<(Monomial<N>, F)> = (0..N)
//!             .map(|i| {
//!                 let mut exponents = [0u32; N];
//!                 exponents[i] = 1;
//!                 (Monomial::new(&exponents), F::new(1))
//!             })
//!             .collect();
//!         let sum = MultivariatePolynomial::new(&terms);
//!         (&sum * &sum).terms().len()
//!     }
//! }
//!
//! let field = Field::from_decimal("65521").unwrap();
//! assert_eq!(with_ring(field, 3, SquareOfTheSum), Ok(6));
//! // In characteristic 2 the cross terms cancel.
//! assert_eq!(with_ring(Field::Prime(2), 3, SquareOfTheSum), Ok(3));
//! assert_eq!(
//!     with_ring(Field::Bn254Fr, 11, SquareOfTheSum),
//!     Err(RingError::Width { width: 11, limit: 10 })
//! );
//! ```

use std::sync::{Condvar, Mutex};

use crate::fields::{
    integer_image, Bls12_381Fr, Bn254Fr, ExtensionFieldError, ModulusError, RuntimeExtensionField,
    RuntimePrimeField, Zp18446744069414584321, BLS12_381_FR_MODULUS_DECIMAL,
    BN254_FR_MODULUS_DECIMAL, MAX_RUNTIME_EXTENSION_DEGREE, MAX_RUNTIME_MODULUS,
};
use crate::KnownOrder;

/// A field the dispatch serves: one whose elements cross a job's boundary as plain words.
///
/// A job returns no field element ([`with_ring`]), so it needs each element as data and back.
/// Over a prime field the words are the residue in `[0, p)` as little-endian 64-bit limbs. Over
/// [`RuntimeExtensionField`] they are the element's coefficients over the generator, constant
/// term first, each in `[0, p)`. Either way there is no trailing zero word, so zero is the empty
/// list, and equal elements have equal words.
pub trait ServedField: KnownOrder {
    /// The element as words.
    fn to_words(&self) -> Vec<u64>;

    /// The element `words` name: the inverse of [`Self::to_words`]. A word outside `[0, p)` is
    /// reduced.
    ///
    /// # Panics
    /// Over an extension, if there are more words than the degree in force.
    fn from_words(words: &[u64]) -> Self;

    /// The generator the words of an extension are written over, and `None` over a prime field.
    fn generator() -> Option<Self> {
        None
    }
}

fn trimmed(mut words: Vec<u64>) -> Vec<u64> {
    while words.last() == Some(&0) {
        words.pop();
    }
    words
}

macro_rules! served_prime_field {
    ($($field:ty),+) => {$(
        impl ServedField for $field {
            fn to_words(&self) -> Vec<u64> {
                trimmed(
                    self.prime_subfield_residue()
                        .expect("every element of a prime field has a residue"),
                )
            }

            fn from_words(words: &[u64]) -> Self {
                integer_image(words)
            }
        }
    )+};
}

served_prime_field!(
    RuntimePrimeField,
    Zp18446744069414584321,
    Bn254Fr,
    Bls12_381Fr
);

impl ServedField for RuntimeExtensionField {
    fn to_words(&self) -> Vec<u64> {
        trimmed(self.coefficients().iter().map(|c| u64::from(*c)).collect())
    }

    fn from_words(words: &[u64]) -> Self {
        Self::from_coefficients(words)
    }

    fn generator() -> Option<Self> {
        Some(RuntimeExtensionField::generator())
    }
}

/// Work to do in the polynomial ring of `N` variables over `F`, with `N` and `F` chosen by the
/// dispatch.
pub trait RingJob {
    /// What the job returns.
    type Output;

    /// Run at `N` variables over `F`.
    ///
    /// `M` is `N + 1`, for an operation that adds a variable (saturation, a quotient, an
    /// intersection, radical membership): stable Rust cannot write `N + 1` in a const argument.
    fn run<const N: usize, const M: usize, F: ServedField>(self) -> Self::Output;
}

/// Work to do over a field `F` chosen by the dispatch, with no polynomial ring: element,
/// univariate and matrix operations.
///
/// A [`RingJob`] that ignored its width would be compiled once per width all the same, which
/// is why this is a trait of its own.
pub trait FieldJob {
    /// What the job returns.
    type Output;

    /// Run over `F`.
    fn run<F: KnownOrder>(self) -> Self::Output;
}

/// The most variables a prime field up to [`MAX_RUNTIME_MODULUS`] is served at.
pub const MAX_WIDTH: usize = 14;

/// The most variables a field wider than 31 bits is served at.
///
/// Each (field, width) pair is a copy of every engine a job reaches, and a wide field's copy is
/// the larger, so its list is the shorter.
pub const MAX_WIDE_WIDTH: usize = 10;

macro_rules! width_dispatch {
    ($(#[$doc:meta])* $name:ident, $(($n:literal, $m:literal)),+) => {
        $(#[$doc])*
        pub fn $name<F: ServedField, J: RingJob>(width: usize, job: J) -> Option<J::Output> {
            match width {
                $( $n => Some(job.run::<$n, $m, F>()), )+
                _ => None,
            }
        }
    };
}

width_dispatch!(
    /// `job` at `width` variables over `F`, or `None` outside `1..=MAX_WIDTH`.
    ///
    /// The list of widths is the function and not an argument. A limit checked at run time does
    /// not stop the compiler instantiating every arm, so a class of field served at fewer widths
    /// has a function of its own, [`at_wide_width`].
    ///
    /// This takes no lock. Over [`RuntimePrimeField`] the caller answers for the modulus:
    /// [`with_ring`] is the entry point that does.
    at_width,
    (1, 2),
    (2, 3),
    (3, 4),
    (4, 5),
    (5, 6),
    (6, 7),
    (7, 8),
    (8, 9),
    (9, 10),
    (10, 11),
    (11, 12),
    (12, 13),
    (13, 14),
    (14, 15)
);

width_dispatch!(
    /// `job` at `width` variables over a wide field or an extension field `F`, or `None` outside
    /// `1..=MAX_WIDE_WIDTH`.
    at_wide_width,
    (1, 2),
    (2, 3),
    (3, 4),
    (4, 5),
    (5, 6),
    (6, 7),
    (7, 8),
    (8, 9),
    (9, 10),
    (10, 11)
);

/// Goldilocks, `2^64 - 2^32 + 1`, in decimal.
pub const GOLDILOCKS_MODULUS_DECIMAL: &str = "18446744069414584321";

/// A coefficient field named at run time.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Field {
    /// `GF(p)` through [`RuntimePrimeField`]. [`with_ring`] refuses a `p` that is not a prime
    /// in `2..=MAX_RUNTIME_MODULUS`.
    Prime(u32),
    /// `GF(2^64 - 2^32 + 1)`.
    Goldilocks,
    /// The BN254 scalar field.
    Bn254Fr,
    /// The BLS12-381 scalar field.
    Bls12_381Fr,
    /// `GF(p^k)` through [`RuntimeExtensionField`]: `GF(p)[a] / (m)` for a monic irreducible `m`
    /// of degree `k`. [`Field::extension`] and [`Field::extension_modulo`] build one;
    /// [`with_ring`] refuses a `p` that is not a prime in range and an `m` that is reducible.
    Extension {
        /// The characteristic.
        p: u32,
        /// The degree, `1..=MAX_RUNTIME_EXTENSION_DEGREE`.
        k: u8,
        /// The modulus without its leading one: the coefficients of `a^0` to `a^(k - 1)`, and
        /// zero from there on.
        modulus: [u32; MAX_RUNTIME_EXTENSION_DEGREE],
    },
}

impl Field {
    /// The three fields wider than 31 bits.
    pub const WIDE: [Self; 3] = [Self::Goldilocks, Self::Bn254Fr, Self::Bls12_381Fr];

    /// The field of this characteristic, written in decimal.
    ///
    /// `None` for a number that is neither a wide field's modulus nor at most
    /// [`MAX_RUNTIME_MODULUS`]. Primality is not checked here: [`with_ring`] reports it.
    pub fn from_decimal(modulus: &str) -> Option<Self> {
        match modulus {
            GOLDILOCKS_MODULUS_DECIMAL => Some(Self::Goldilocks),
            BN254_FR_MODULUS_DECIMAL => Some(Self::Bn254Fr),
            BLS12_381_FR_MODULUS_DECIMAL => Some(Self::Bls12_381Fr),
            _ => modulus
                .parse::<u32>()
                .ok()
                .filter(|p| *p <= MAX_RUNTIME_MODULUS)
                .map(Self::Prime),
        }
    }

    /// `GF(p^k)` with the modulus [`RuntimeExtensionField::default_modulus`] gives: the Conway
    /// polynomial where the crate's table has one, which is the field Sage's `GF(p^k)` is.
    ///
    /// # Errors
    /// [`ExtensionFieldError`] for a `p` that is not a prime in range or a `k` outside
    /// `1..=MAX_RUNTIME_EXTENSION_DEGREE`.
    pub fn extension(p: u32, k: usize) -> Result<Self, ExtensionFieldError> {
        let modulus = RuntimeExtensionField::default_modulus(u64::from(p), k)?;
        Self::extension_modulo(p, &modulus)
    }

    /// `GF(p)[a] / (modulus)`, the modulus monic with its constant term first and its leading
    /// one last, each coefficient in `[0, p)`.
    ///
    /// Irreducibility is checked when the field is first used, by [`with_ring`].
    ///
    /// # Errors
    /// [`ExtensionFieldError`] for a modulus of degree outside
    /// `1..=MAX_RUNTIME_EXTENSION_DEGREE`, one that is not monic, or a coefficient out of range.
    pub fn extension_modulo(p: u32, modulus: &[u64]) -> Result<Self, ExtensionFieldError> {
        let k = modulus.len().saturating_sub(1);
        if !(1..=MAX_RUNTIME_EXTENSION_DEGREE).contains(&k) {
            return Err(ExtensionFieldError::DegreeOutOfRange(k));
        }
        if modulus[k] != 1 {
            return Err(ExtensionFieldError::NotMonic);
        }
        let mut low = [0; MAX_RUNTIME_EXTENSION_DEGREE];
        for (index, (slot, value)) in low.iter_mut().zip(&modulus[..k]).enumerate() {
            *slot = u32::try_from(*value).ok().filter(|c| *c < p).ok_or(
                ExtensionFieldError::CoefficientOutOfRange {
                    index,
                    value: *value,
                },
            )?;
        }
        Ok(Self::Extension {
            p,
            k: k as u8,
            modulus: low,
        })
    }

    /// The modulus of an extension, constant term first and ending with its leading one, and
    /// `None` for a prime field.
    pub fn extension_modulus(&self) -> Option<Vec<u64>> {
        let Self::Extension { k, modulus, .. } = self else {
            return None;
        };
        let k = usize::from(*k).min(MAX_RUNTIME_EXTENSION_DEGREE);
        let mut full: Vec<u64> = modulus[..k].iter().map(|c| u64::from(*c)).collect();
        full.push(1);
        Some(full)
    }

    /// The characteristic in decimal.
    pub fn decimal(&self) -> String {
        match self {
            Self::Prime(p) | Self::Extension { p, .. } => p.to_string(),
            Self::Goldilocks => GOLDILOCKS_MODULUS_DECIMAL.into(),
            Self::Bn254Fr => BN254_FR_MODULUS_DECIMAL.into(),
            Self::Bls12_381Fr => BLS12_381_FR_MODULUS_DECIMAL.into(),
        }
    }

    /// The field's name, as the front ends print it.
    pub fn name(&self) -> String {
        match self {
            Self::Prime(p) => format!("GF({})", p),
            Self::Goldilocks => "Goldilocks".into(),
            Self::Bn254Fr => "BN254 scalar field".into(),
            Self::Bls12_381Fr => "BLS12-381 scalar field".into(),
            Self::Extension { p, k, .. } => format!("GF({}^{})", p, k),
        }
    }

    /// The most variables this field is served at.
    pub fn max_width(&self) -> usize {
        match self {
            Self::Prime(_) => MAX_WIDTH,
            _ => MAX_WIDE_WIDTH,
        }
    }
}

/// Why [`with_ring`] did not run a job.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RingError {
    /// The field is not served at this many variables.
    Width {
        /// The width asked for.
        width: usize,
        /// The most the field is served at.
        limit: usize,
    },
    /// The runtime modulus was refused: out of range, or not a prime.
    Modulus(ModulusError),
    /// The extension field was refused: its characteristic, its degree or its modulus.
    Extension(ExtensionFieldError),
}

impl std::fmt::Display for RingError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Width { width, limit } => {
                write!(f, "{} variables is outside 1..={}", width, limit)
            }
            Self::Modulus(error) => error.fmt(f),
            Self::Extension(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for RingError {}

/// The number of jobs now running over [`RuntimePrimeField`], all under one modulus.
static RUNTIME_JOBS: Mutex<usize> = Mutex::new(0);

/// Signalled when [`RUNTIME_JOBS`] falls to zero.
static RUNTIME_IDLE: Condvar = Condvar::new();

/// One running job's share of the runtime modulus, given back when the job returns or unwinds.
struct RuntimeUser;

impl RuntimeUser {
    /// Wait until `p` is, or can be made, the modulus in force, and count one more job under it.
    fn enter(p: u32) -> Result<Self, ModulusError> {
        let mut jobs = RUNTIME_JOBS.lock().unwrap_or_else(|e| e.into_inner());
        while RuntimePrimeField::modulus() != Some(p) {
            if *jobs == 0 {
                // SAFETY: the count is zero and its lock is held, so no job is running and none
                // can start, and by `with_ring`'s contract no element made in an earlier job is
                // still in use. That covers every user of the type in a process that reaches it
                // only through `with_ring`, which is the condition `with_ring` documents.
                unsafe { RuntimePrimeField::replace_modulus(u64::from(p)) }?;
            } else {
                jobs = RUNTIME_IDLE.wait(jobs).unwrap_or_else(|e| e.into_inner());
            }
        }
        *jobs += 1;
        Ok(Self)
    }
}

impl Drop for RuntimeUser {
    fn drop(&mut self) {
        let mut jobs = RUNTIME_JOBS.lock().unwrap_or_else(|e| e.into_inner());
        *jobs -= 1;
        if *jobs == 0 {
            RUNTIME_IDLE.notify_all();
        }
    }
}

/// The number of jobs now running over [`RuntimeExtensionField`], all over one field.
static EXTENSION_JOBS: Mutex<usize> = Mutex::new(0);

/// Signalled when [`EXTENSION_JOBS`] falls to zero.
static EXTENSION_IDLE: Condvar = Condvar::new();

/// One running job's share of the runtime extension field, as [`RuntimeUser`] is of the prime.
struct ExtensionUser;

impl ExtensionUser {
    /// Wait until `GF(p)[a] / (modulus)` is, or can be made, the field in force, and count one
    /// more job over it.
    fn enter(p: u32, modulus: &[u64]) -> Result<Self, ExtensionFieldError> {
        let mut jobs = EXTENSION_JOBS.lock().unwrap_or_else(|e| e.into_inner());
        let in_force = || {
            RuntimeExtensionField::characteristic() == Some(p)
                && RuntimeExtensionField::modulus() == Some(modulus)
        };
        while !in_force() {
            if *jobs == 0 {
                // SAFETY: as in `RuntimeUser::enter`. The count is zero and its lock is held, so
                // no job over the type is running and none can start, and by `with_ring`'s
                // contract no element made in an earlier job is still in use.
                unsafe { RuntimeExtensionField::replace_field(u64::from(p), modulus) }?;
            } else {
                jobs = EXTENSION_IDLE.wait(jobs).unwrap_or_else(|e| e.into_inner());
            }
        }
        *jobs += 1;
        Ok(Self)
    }
}

impl Drop for ExtensionUser {
    fn drop(&mut self) {
        let mut jobs = EXTENSION_JOBS.lock().unwrap_or_else(|e| e.into_inner());
        *jobs -= 1;
        if *jobs == 0 {
            EXTENSION_IDLE.notify_all();
        }
    }
}

/// Run `job` in the ring of `width` variables over `field`.
///
/// This is the owner of [`RuntimePrimeField`]'s modulus for a process that takes its primes at
/// run time. Jobs over one prime run side by side. A job over another prime waits until those
/// have returned, then changes the modulus. So:
///
/// - **No [`RuntimePrimeField`] element outlives its job.** A job returns plain data: text,
///   integers, exponent vectors. An element kept past the job would be read under whatever
///   modulus a later job sets.
/// - **Nothing else in the process sets the modulus** while jobs run. A program that calls
///   `RuntimePrimeField::set_modulus` itself, once at start, uses [`at_width`] directly and does
///   not mix the two.
/// - A job may call `with_ring` again over the same prime, and must not over another: it would
///   wait for itself.
///
/// The wide fields are compiled types, need no lock, and are not affected by any of this.
///
/// [`RuntimeExtensionField`] has one field per process too, and a [`Field::Extension`] is under
/// the same discipline with a count of its own: jobs over one `GF(p)[a] / (m)` run side by side,
/// a job over another waits, no element outlives its job, and nothing else in the process sets
/// the field. The two counts are independent, so a job over a prime and a job over an extension
/// run side by side.
///
/// # Errors
///
/// [`RingError::Width`] if `width` is zero or past the field's list, [`RingError::Modulus`]
/// if `field` is a [`Field::Prime`] that `RuntimePrimeField` refuses, and
/// [`RingError::Extension`] if it is a [`Field::Extension`] that `RuntimeExtensionField`
/// refuses. None runs the job or changes the field in force.
pub fn with_ring<J: RingJob>(field: Field, width: usize, job: J) -> Result<J::Output, RingError> {
    let limit = field.max_width();
    if width == 0 || width > limit {
        return Err(RingError::Width { width, limit });
    }
    let served = match field {
        Field::Goldilocks => at_wide_width::<Zp18446744069414584321, J>(width, job),
        Field::Bn254Fr => at_wide_width::<Bn254Fr, J>(width, job),
        Field::Bls12_381Fr => at_wide_width::<Bls12_381Fr, J>(width, job),
        Field::Prime(p) => {
            let _user = RuntimeUser::enter(p).map_err(RingError::Modulus)?;
            at_width::<RuntimePrimeField, J>(width, job)
        }
        Field::Extension { p, .. } => {
            let modulus = field.extension_modulus().expect("an extension");
            let _user = ExtensionUser::enter(p, &modulus).map_err(RingError::Extension)?;
            at_wide_width::<RuntimeExtensionField, J>(width, job)
        }
    };
    Ok(served.expect("the width was checked against the field's list"))
}

/// Run `job` over `field`, under [`with_ring`]'s contract for the runtime modulus: the two share
/// one lock, so a [`FieldJob`] and a [`RingJob`] over one prime run side by side.
///
/// # Errors
///
/// [`RingError::Modulus`] if `field` is a [`Field::Prime`] that `RuntimePrimeField` refuses, and
/// [`RingError::Extension`] if it is a [`Field::Extension`] that `RuntimeExtensionField` refuses.
pub fn with_field<J: FieldJob>(field: Field, job: J) -> Result<J::Output, RingError> {
    Ok(match field {
        Field::Goldilocks => job.run::<Zp18446744069414584321>(),
        Field::Bn254Fr => job.run::<Bn254Fr>(),
        Field::Bls12_381Fr => job.run::<Bls12_381Fr>(),
        Field::Prime(p) => {
            let _user = RuntimeUser::enter(p).map_err(RingError::Modulus)?;
            job.run::<RuntimePrimeField>()
        }
        Field::Extension { p, .. } => {
            let modulus = field.extension_modulus().expect("an extension");
            let _user = ExtensionUser::enter(p, &modulus).map_err(RingError::Extension)?;
            job.run::<RuntimeExtensionField>()
        }
    })
}
