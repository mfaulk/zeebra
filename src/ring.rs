//! PROTOTYPE for #2358. Thrown away with the RFC; not for merge.
//!
//! A ring chosen at run time, served by one width dispatch. Two layers:
//!
//! - [`RingJob`], [`at_width`] and [`with_ring`]: the dispatch. A job is generic over the variable
//!   count and the field, and is compiled where it is written, once per (field, width) the dispatch
//!   lists.
//! - `PolynomialRing` (feature `proto-ring-facade`): non-generic functions over that dispatch,
//!   compiled into this crate.

use std::sync::RwLock;

use crate::fields::{
    Bls12_381Fr, Bn254Fr, ModulusError, RuntimePrimeField, Zp18446744069414584321,
    BLS12_381_FR_MODULUS_DECIMAL, BN254_FR_MODULUS_DECIMAL, MAX_RUNTIME_MODULUS,
};
use crate::KnownOrder;

/// Work to do in `k[x_1..x_N]` over `F`, with `N` and `F` chosen by the dispatch.
pub trait RingJob {
    /// What the job returns.
    type Output;

    /// Run at `N` variables over `F`. `M` is `N + 1`, for an operation that adds a variable.
    fn run<const N: usize, const M: usize, F: KnownOrder>(self) -> Self::Output;
}

/// The most variables any field is served at.
pub const MAX_WIDTH: usize = 14;

/// The most variables a field wider than 31 bits is served at.
pub const MAX_WIDE_WIDTH: usize = 10;

macro_rules! width_dispatch {
    ($(#[$doc:meta])* $name:ident, $(($n:literal, $m:literal)),+) => {
        $(#[$doc])*
        pub fn $name<F: KnownOrder, J: RingJob>(width: usize, job: J) -> Option<J::Output> {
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
    /// The list of widths is the function, not an argument: every arm is compiled whatever the
    /// run-time width, so a field served at fewer widths needs its own list.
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
    /// `job` at `width` variables over a wide field `F`, or `None` outside `1..=MAX_WIDE_WIDTH`.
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

/// A coefficient field named at run time.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Field {
    /// `GF(p)` for a prime up to [`MAX_RUNTIME_MODULUS`], through [`RuntimePrimeField`].
    Prime(u32),
    /// `GF(2^64 - 2^32 + 1)`.
    Goldilocks,
    /// The BN254 scalar field.
    Bn254Fr,
    /// The BLS12-381 scalar field.
    Bls12_381Fr,
}

/// Goldilocks, `2^64 - 2^32 + 1`.
pub const GOLDILOCKS_DECIMAL: &str = "18446744069414584321";

impl Field {
    /// The field of this characteristic in decimal, if it is one of the fields served.
    pub fn from_decimal(modulus: &str) -> Option<Self> {
        match modulus {
            GOLDILOCKS_DECIMAL => Some(Self::Goldilocks),
            BN254_FR_MODULUS_DECIMAL => Some(Self::Bn254Fr),
            BLS12_381_FR_MODULUS_DECIMAL => Some(Self::Bls12_381Fr),
            _ => modulus
                .parse::<u32>()
                .ok()
                .filter(|p| *p <= MAX_RUNTIME_MODULUS)
                .map(Self::Prime),
        }
    }

    /// The characteristic in decimal.
    pub fn decimal(&self) -> String {
        match self {
            Self::Prime(p) => p.to_string(),
            Self::Goldilocks => GOLDILOCKS_DECIMAL.into(),
            Self::Bn254Fr => BN254_FR_MODULUS_DECIMAL.into(),
            Self::Bls12_381Fr => BLS12_381_FR_MODULUS_DECIMAL.into(),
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
    /// The runtime modulus was refused.
    Modulus(ModulusError),
}

impl std::fmt::Display for RingError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Width { width, limit } => {
                write!(f, "{} variables is outside 1..={}", width, limit)
            }
            Self::Modulus(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for RingError {}

/// Held shared while a job uses [`RuntimePrimeField`], and exclusively to change its modulus.
static RUNTIME_MODULUS: RwLock<()> = RwLock::new(());

/// `job` in the ring of `width` variables over `field`.
///
/// Jobs over one runtime prime run side by side; a job over another prime waits for them. A job
/// must not let a [`RuntimePrimeField`] element outlive its call.
pub fn with_ring<J: RingJob>(field: Field, width: usize, job: J) -> Result<J::Output, RingError> {
    let refused = |limit| RingError::Width { width, limit };
    match field {
        Field::Goldilocks => at_wide_width::<Zp18446744069414584321, J>(width, job)
            .ok_or(refused(MAX_WIDE_WIDTH)),
        Field::Bn254Fr => {
            at_wide_width::<Bn254Fr, J>(width, job).ok_or(refused(MAX_WIDE_WIDTH))
        }
        Field::Bls12_381Fr => {
            at_wide_width::<Bls12_381Fr, J>(width, job).ok_or(refused(MAX_WIDE_WIDTH))
        }
        Field::Prime(p) => {
            if width == 0 || width > MAX_WIDTH {
                return Err(refused(MAX_WIDTH));
            }
            let p = u64::from(p);
            loop {
                {
                    let _reading = RUNTIME_MODULUS.read().unwrap_or_else(|e| e.into_inner());
                    if RuntimePrimeField::modulus().map(u64::from) == Some(p) {
                        return at_width::<RuntimePrimeField, J>(width, job)
                            .ok_or(refused(MAX_WIDTH));
                    }
                }
                let _writing = RUNTIME_MODULUS.write().unwrap_or_else(|e| e.into_inner());
                // SAFETY: the prototype assumes this function is the field's only user in the
                // process. With the write lock held no job is running, and no element survives a
                // job by `with_ring`'s contract.
                unsafe { RuntimePrimeField::replace_modulus(p) }.map_err(RingError::Modulus)?;
            }
        }
    }
}

#[cfg(feature = "proto-ring-facade")]
pub use facade::{PolynomialRing, RingElement};

#[cfg(feature = "proto-ring-facade")]
mod facade {
    use std::sync::Arc;

    use super::{with_ring, Field, RingError, RingJob};
    use crate::grobner::differential::polynomial_to_string;
    use crate::grobner::external::{Limits, Measurement, RunStatus, Task, ZeebraSolver};
    use crate::grobner::{f4_with_options, saturate, F4Options};
    use crate::{KnownOrder, MonomialOrder, MultivariatePolynomial};

    /// A polynomial ring `GF(q)[names]` under a monomial order, chosen at run time.
    #[derive(Clone, Debug)]
    pub struct PolynomialRing {
        shared: Arc<Shared>,
    }

    #[derive(Debug)]
    struct Shared {
        field: Field,
        names: Vec<String>,
        order: MonomialOrder,
    }

    /// An element of a [`PolynomialRing`]: the ring and the polynomial in canonical text.
    ///
    /// It holds no field element, so it outlives a change of the runtime modulus, and elements
    /// of rings over two primes coexist.
    #[derive(Clone, Debug)]
    pub struct RingElement {
        ring: PolynomialRing,
        text: String,
    }

    impl std::fmt::Display for RingElement {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str(&self.text)
        }
    }

    impl RingElement {
        /// The ring this element belongs to.
        pub fn ring(&self) -> &PolynomialRing {
            &self.ring
        }
    }

    fn names<const N: usize>(ring: &Shared) -> [&str; N] {
        std::array::from_fn(|i| ring.names[i].as_str())
    }

    fn read<const N: usize, F: KnownOrder>(
        ring: &Shared,
        text: &str,
    ) -> Result<MultivariatePolynomial<N, F>, String> {
        MultivariatePolynomial::parse(text, names::<N>(ring)).map_err(|error| error.to_string())
    }

    fn show<const N: usize, F: KnownOrder>(
        ring: &Shared,
        polynomial: &MultivariatePolynomial<N, F>,
    ) -> String {
        polynomial_to_string(polynomial, &names::<N>(ring), ring.order)
    }

    struct Parse<'a>(&'a Shared, &'a str);
    impl RingJob for Parse<'_> {
        type Output = Result<String, String>;
        fn run<const N: usize, const M: usize, F: KnownOrder>(self) -> Self::Output {
            Ok(show(self.0, &read::<N, F>(self.0, self.1)?))
        }
    }

    enum Binary {
        Add,
        Mul,
    }
    struct Arithmetic<'a>(&'a Shared, Binary, &'a str, &'a str);
    impl RingJob for Arithmetic<'_> {
        type Output = String;
        fn run<const N: usize, const M: usize, F: KnownOrder>(self) -> Self::Output {
            let a = read::<N, F>(self.0, self.2).expect("canonical text parses");
            let b = read::<N, F>(self.0, self.3).expect("canonical text parses");
            let c = match self.1 {
                Binary::Add => a + b,
                Binary::Mul => a * b,
            };
            show(self.0, &c)
        }
    }

    struct Basis<'a>(&'a Shared, &'a [RingElement], &'a F4Options);
    impl RingJob for Basis<'_> {
        type Output = Result<Vec<String>, String>;
        fn run<const N: usize, const M: usize, F: KnownOrder>(self) -> Self::Output {
            let system: Vec<MultivariatePolynomial<N, F>> = self
                .1
                .iter()
                .map(|g| read::<N, F>(self.0, &g.text))
                .collect::<Result<_, _>>()?;
            let (basis, _) =
                f4_with_options(&system, self.0.order, self.2).map_err(|e| e.to_string())?;
            Ok(basis.iter().map(|g| show(self.0, g)).collect())
        }
    }

    struct Saturation<'a>(&'a Shared, &'a [RingElement], &'a RingElement, &'a F4Options);
    impl RingJob for Saturation<'_> {
        type Output = Result<Vec<String>, String>;
        fn run<const N: usize, const M: usize, F: KnownOrder>(self) -> Self::Output {
            let system: Vec<MultivariatePolynomial<N, F>> = self
                .1
                .iter()
                .map(|g| read::<N, F>(self.0, &g.text))
                .collect::<Result<_, _>>()?;
            let by = read::<N, F>(self.0, &self.2.text)?;
            let basis = saturate::<N, M, F>(&system, &by, self.0.order, self.3)
                .map_err(|e| e.to_string())?;
            Ok(basis.iter().map(|g| show(self.0, g)).collect())
        }
    }

    struct Solve<'a>(&'a Shared, &'a ZeebraSolver, &'a [String], Task, &'a Limits);
    impl RingJob for Solve<'_> {
        type Output = (RunStatus, Measurement);
        fn run<const N: usize, const M: usize, F: KnownOrder>(self) -> Self::Output {
            self.1
                .run_over::<N, F>(&self.0.names, self.2, self.0.order, self.3, self.4)
        }
    }

    impl PolynomialRing {
        /// `GF(field)[names]` under `order`.
        pub fn new(field: Field, names: &[&str], order: MonomialOrder) -> Self {
            Self {
                shared: Arc::new(Shared {
                    field,
                    names: names.iter().map(|n| n.to_string()).collect(),
                    order,
                }),
            }
        }

        fn with<J: RingJob>(&self, job: J) -> Result<J::Output, RingError> {
            with_ring(self.shared.field, self.shared.names.len(), job)
        }

        fn element(&self, text: String) -> RingElement {
            RingElement {
                ring: self.clone(),
                text,
            }
        }

        /// The element `text` names, with this ring's variable names.
        pub fn parse(&self, text: &str) -> Result<RingElement, String> {
            let text = self
                .with(Parse(&self.shared, text))
                .map_err(|e| e.to_string())??;
            Ok(self.element(text))
        }

        /// `a + b`.
        pub fn add(&self, a: &RingElement, b: &RingElement) -> Result<RingElement, RingError> {
            self.with(Arithmetic(&self.shared, Binary::Add, &a.text, &b.text))
                .map(|text| self.element(text))
        }

        /// `a * b`.
        pub fn mul(&self, a: &RingElement, b: &RingElement) -> Result<RingElement, RingError> {
            self.with(Arithmetic(&self.shared, Binary::Mul, &a.text, &b.text))
                .map(|text| self.element(text))
        }

        /// The reduced Gröbner basis of the ideal `generators` span, under the ring's order.
        pub fn groebner_basis(&self, generators: &[RingElement]) -> Result<Vec<RingElement>, String> {
            let options = F4Options::default();
            let basis = self
                .with(Basis(&self.shared, generators, &options))
                .map_err(|e| e.to_string())??;
            Ok(basis.into_iter().map(|text| self.element(text)).collect())
        }

        /// `⟨generators⟩ : by^∞`.
        pub fn saturate(
            &self,
            generators: &[RingElement],
            by: &RingElement,
        ) -> Result<Vec<RingElement>, String> {
            let options = F4Options::default();
            let basis = self
                .with(Saturation(&self.shared, generators, by, &options))
                .map_err(|e| e.to_string())??;
            Ok(basis.into_iter().map(|text| self.element(text)).collect())
        }

        /// A contract task on `system`, as the command line runs it.
        pub fn run_task(
            &self,
            solver: &ZeebraSolver,
            system: &[String],
            task: Task,
            limits: &Limits,
        ) -> Result<(RunStatus, Measurement), RingError> {
            self.with(Solve(&self.shared, solver, system, task, limits))
        }
    }
}

#[cfg(all(test, feature = "proto-ring-harness-test"))]
mod tests {
    use crate as zeebra;
    include!("../tests/proto/ring_dispatch_body.rs");
}
