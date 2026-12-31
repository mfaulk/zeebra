//! Independent prime-field contexts for operations that must not select a process-wide modulus.

use std::fmt::{Display, Formatter};

use super::runtime_prime::{validated, ModulusError};

/// A validated prime below 2^31, stored as a canonical `u32` modulus.
///
/// Unlike [`super::RuntimePrimeField`], this descriptor owns its modulus. Copies can be used on
/// different threads and dropping one does not affect elements or another context.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct PrimeFieldContext {
    modulus: u32,
}

/// An element carrying the identity of the prime field it belongs to.
///
/// `residue` is always canonical, in `0..context.modulus()`. Neither this type nor its context
/// uses the process-wide runtime field selection.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ContextPrimeElement {
    context: PrimeFieldContext,
    residue: u32,
}

/// An invalid residue, mixed field operation or division by zero.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PrimeContextError {
    /// The imported integer is not a canonical residue of the field.
    NonCanonical { value: u64, modulus: u32 },
    /// An element belongs to another prime field.
    FieldMismatch { expected: u32, actual: u32 },
    /// Zero has no multiplicative inverse.
    DivisionByZero,
}

impl Display for PrimeContextError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NonCanonical { value, modulus } => {
                write!(f, "{} is not a canonical residue modulo {}", value, modulus)
            }
            Self::FieldMismatch { expected, actual } => {
                write!(f, "expected GF({}), got GF({})", expected, actual)
            }
            Self::DivisionByZero => write!(f, "zero has no multiplicative inverse"),
        }
    }
}

impl std::error::Error for PrimeContextError {}

impl PrimeFieldContext {
    /// Validate a prime in `2..=2^31-1`. Composite and out-of-range values are rejected.
    pub fn new(modulus: u64) -> Result<Self, ModulusError> {
        validated(modulus)?;
        Ok(Self {
            modulus: modulus as u32,
        })
    }

    /// The field's characteristic and order.
    pub const fn modulus(self) -> u32 {
        self.modulus
    }

    /// Import an integer already in canonical `0..p` form, without reducing it.
    pub fn import(self, value: u64) -> Result<ContextPrimeElement, PrimeContextError> {
        if value >= u64::from(self.modulus) {
            return Err(PrimeContextError::NonCanonical {
                value,
                modulus: self.modulus,
            });
        }
        Ok(ContextPrimeElement {
            context: self,
            residue: value as u32,
        })
    }

    /// Reduce an unsigned integer modulo the field's characteristic explicitly.
    pub fn reduce(self, value: u64) -> ContextPrimeElement {
        ContextPrimeElement {
            context: self,
            residue: (value % u64::from(self.modulus)) as u32,
        }
    }

    /// Check an element's field before consuming its canonical residue.
    pub fn export(self, element: ContextPrimeElement) -> Result<u32, PrimeContextError> {
        if self != element.context {
            return Err(PrimeContextError::FieldMismatch {
                expected: self.modulus,
                actual: element.context.modulus,
            });
        }
        Ok(element.residue)
    }

    /// Add two elements of this field.
    pub fn add(
        self,
        left: ContextPrimeElement,
        right: ContextPrimeElement,
    ) -> Result<ContextPrimeElement, PrimeContextError> {
        let a = self.export(left)?;
        let b = self.export(right)?;
        Ok(self.reduce(u64::from(a) + u64::from(b)))
    }

    /// Subtract two elements of this field.
    pub fn sub(
        self,
        left: ContextPrimeElement,
        right: ContextPrimeElement,
    ) -> Result<ContextPrimeElement, PrimeContextError> {
        let a = self.export(left)?;
        let b = self.export(right)?;
        Ok(self.reduce(u64::from(a) + u64::from(self.modulus) - u64::from(b)))
    }

    /// Multiply two elements of this field.
    pub fn mul(
        self,
        left: ContextPrimeElement,
        right: ContextPrimeElement,
    ) -> Result<ContextPrimeElement, PrimeContextError> {
        let a = self.export(left)?;
        let b = self.export(right)?;
        Ok(self.reduce(u64::from(a) * u64::from(b)))
    }

    /// Negate one element of this field.
    pub fn neg(self, value: ContextPrimeElement) -> Result<ContextPrimeElement, PrimeContextError> {
        self.sub(self.import(0).expect("zero is canonical"), value)
    }

    /// The multiplicative inverse, or an error for zero or an element of another field.
    pub fn inverse(
        self,
        value: ContextPrimeElement,
    ) -> Result<ContextPrimeElement, PrimeContextError> {
        if self.export(value)? == 0 {
            return Err(PrimeContextError::DivisionByZero);
        }
        Ok(self.pow_unsigned(value, u64::from(self.modulus - 2)))
    }

    /// Divide two elements of this field.
    pub fn div(
        self,
        left: ContextPrimeElement,
        right: ContextPrimeElement,
    ) -> Result<ContextPrimeElement, PrimeContextError> {
        self.export(left)?;
        self.mul(left, self.inverse(right)?)
    }

    /// Raise an element to an integer power. `0^0` is one; a negative power of zero is an error.
    pub fn pow(
        self,
        value: ContextPrimeElement,
        exponent: i64,
    ) -> Result<ContextPrimeElement, PrimeContextError> {
        self.export(value)?;
        let base = if exponent < 0 {
            self.inverse(value)?
        } else {
            value
        };
        Ok(self.pow_unsigned(base, exponent.unsigned_abs()))
    }

    fn pow_unsigned(self, mut base: ContextPrimeElement, mut exponent: u64) -> ContextPrimeElement {
        let mut result = self.import(1).expect("one is canonical in a prime field");
        while exponent > 0 {
            if exponent & 1 != 0 {
                result = self
                    .mul(result, base)
                    .expect("both elements have this field");
            }
            exponent >>= 1;
            if exponent > 0 {
                base = self.mul(base, base).expect("both elements have this field");
            }
        }
        result
    }
}

impl ContextPrimeElement {
    /// The field this element belongs to, retained independently of the original context value.
    pub const fn context(self) -> PrimeFieldContext {
        self.context
    }

    /// Its canonical residue. Use [`PrimeFieldContext::export`] when a specific field is required.
    pub const fn residue(self) -> u32 {
        self.residue
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn invalid_moduli_and_residues() {
        for modulus in [0, 1, u64::from(super::super::MAX_RUNTIME_MODULUS) + 1] {
            assert!(matches!(
                PrimeFieldContext::new(modulus),
                Err(ModulusError::OutOfRange(_))
            ));
        }
        assert_eq!(PrimeFieldContext::new(9), Err(ModulusError::NotPrime(9)));
        let field = PrimeFieldContext::new(7).unwrap();
        assert_eq!(
            field.import(7),
            Err(PrimeContextError::NonCanonical {
                value: 7,
                modulus: 7
            })
        );
        assert_eq!(
            field.import(u64::MAX),
            Err(PrimeContextError::NonCanonical {
                value: u64::MAX,
                modulus: 7
            })
        );
        assert_eq!(field.reduce(15).residue(), 1);
    }

    #[test]
    fn independent_fields_and_lifetime() {
        let retained = {
            let seven = PrimeFieldContext::new(7).unwrap();
            let retained = seven.import(6).unwrap();
            assert_eq!(
                seven
                    .add(retained, seven.import(3).unwrap())
                    .unwrap()
                    .residue(),
                2
            );
            retained
        };
        let hundred_one = PrimeFieldContext::new(101).unwrap();
        assert_eq!(
            hundred_one.export(retained),
            Err(PrimeContextError::FieldMismatch {
                expected: 101,
                actual: 7
            })
        );
        let barrier = std::sync::Arc::new(std::sync::Barrier::new(2));
        let worker_barrier = barrier.clone();
        let worker = std::thread::spawn(move || {
            worker_barrier.wait();
            let a = hundred_one.import(100).unwrap();
            for _ in 0..1000 {
                assert_eq!(hundred_one.mul(a, a).unwrap().residue(), 1);
            }
        });
        barrier.wait();
        let seven = retained.context();
        for _ in 0..1000 {
            assert_eq!(seven.add(retained, retained).unwrap().residue(), 5);
        }
        worker.join().unwrap();
        assert_eq!(retained.context().modulus(), 7);
        assert_eq!(retained.residue(), 6);
    }

    #[test]
    fn arithmetic_checks_both_operands() {
        let seven = PrimeFieldContext::new(7).unwrap();
        let eleven = PrimeFieldContext::new(11).unwrap();
        let a = seven.import(6).unwrap();
        let b = seven.import(3).unwrap();
        assert_eq!(seven.sub(b, a).unwrap().residue(), 4);
        assert_eq!(seven.mul(a, b).unwrap().residue(), 4);
        assert!(matches!(
            seven.add(a, eleven.import(3).unwrap()),
            Err(PrimeContextError::FieldMismatch { .. })
        ));
        assert!(matches!(
            seven.mul(eleven.import(3).unwrap(), b),
            Err(PrimeContextError::FieldMismatch { .. })
        ));
    }
}
