//! Checked arithmetic on canonical prime-field residue slices.

use std::fmt::{Display, Formatter};

use super::{ContextPrimeElement, PrimeFieldContext};

/// Why a slice operation left its caller-provided output unchanged.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PrimeSliceError {
    /// A second input or output does not have the first input's length.
    LengthMismatch {
        /// `right` or `out`.
        operand: &'static str,
        /// The first input's length.
        expected: usize,
        /// The other slice's length.
        actual: usize,
    },
    /// An input contains a value outside `0..p`.
    NonCanonical {
        /// `left`, `right`, or `input`.
        operand: &'static str,
        /// The location of the invalid residue.
        index: usize,
        /// The invalid residue.
        value: u32,
        /// The field's characteristic.
        modulus: u32,
    },
    /// A divisor is zero, including a zero raised to a negative power.
    DivisionByZero {
        /// The location of zero.
        index: usize,
    },
}

impl Display for PrimeSliceError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::LengthMismatch {
                operand,
                expected,
                actual,
            } => {
                write!(
                    f,
                    "{} has length {}, expected {}",
                    operand, actual, expected
                )
            }
            Self::NonCanonical {
                operand,
                index,
                value,
                modulus,
            } => {
                write!(
                    f,
                    "{}[{}] = {} is not below {}",
                    operand, index, value, modulus
                )
            }
            Self::DivisionByZero { index } => write!(f, "zero divisor at index {}", index),
        }
    }
}

impl std::error::Error for PrimeSliceError {}

impl PrimeFieldContext {
    fn check_slice(self, values: &[u32], operand: &'static str) -> Result<(), PrimeSliceError> {
        for (index, &value) in values.iter().enumerate() {
            if value >= self.modulus() {
                return Err(PrimeSliceError::NonCanonical {
                    operand,
                    index,
                    value,
                    modulus: self.modulus(),
                });
            }
        }
        Ok(())
    }

    fn check_lengths(
        self,
        input: &[u32],
        right: Option<&[u32]>,
        out: &[u32],
    ) -> Result<(), PrimeSliceError> {
        for (operand, actual) in [
            ("right", right.map_or(input.len(), <[u32]>::len)),
            ("out", out.len()),
        ] {
            if actual != input.len() {
                return Err(PrimeSliceError::LengthMismatch {
                    operand,
                    expected: input.len(),
                    actual,
                });
            }
        }
        Ok(())
    }

    fn binary_slices(
        self,
        left: &[u32],
        right: &[u32],
        out: &mut [u32],
        needs_nonzero_right: bool,
        operation: impl Fn(Self, ContextPrimeElement, ContextPrimeElement) -> u32,
    ) -> Result<(), PrimeSliceError> {
        self.check_lengths(left, Some(right), out)?;
        self.check_slice(left, "left")?;
        self.check_slice(right, "right")?;
        if needs_nonzero_right {
            if let Some(index) = right.iter().position(|&value| value == 0) {
                return Err(PrimeSliceError::DivisionByZero { index });
            }
        }
        for ((&a, &b), cell) in left.iter().zip(right).zip(out.iter_mut()) {
            *cell = operation(
                self,
                self.import(u64::from(a)).expect("validated residue"),
                self.import(u64::from(b)).expect("validated residue"),
            );
        }
        Ok(())
    }

    fn unary_slices(
        self,
        input: &[u32],
        out: &mut [u32],
        needs_nonzero: bool,
        operation: impl Fn(Self, ContextPrimeElement) -> u32,
    ) -> Result<(), PrimeSliceError> {
        self.check_lengths(input, None, out)?;
        self.check_slice(input, "input")?;
        if needs_nonzero {
            if let Some(index) = input.iter().position(|&value| value == 0) {
                return Err(PrimeSliceError::DivisionByZero { index });
            }
        }
        for (&value, cell) in input.iter().zip(out.iter_mut()) {
            *cell = operation(
                self,
                self.import(u64::from(value)).expect("validated residue"),
            );
        }
        Ok(())
    }

    /// Add equal-length canonical residue slices into `out`.
    pub fn add_slices(
        self,
        left: &[u32],
        right: &[u32],
        out: &mut [u32],
    ) -> Result<(), PrimeSliceError> {
        self.binary_slices(left, right, out, false, |field, a, b| {
            field.add(a, b).unwrap().residue()
        })
    }

    /// Subtract equal-length canonical residue slices into `out`.
    pub fn sub_slices(
        self,
        left: &[u32],
        right: &[u32],
        out: &mut [u32],
    ) -> Result<(), PrimeSliceError> {
        self.binary_slices(left, right, out, false, |field, a, b| {
            field.sub(a, b).unwrap().residue()
        })
    }

    /// Multiply equal-length canonical residue slices into `out`.
    pub fn mul_slices(
        self,
        left: &[u32],
        right: &[u32],
        out: &mut [u32],
    ) -> Result<(), PrimeSliceError> {
        self.binary_slices(left, right, out, false, |field, a, b| {
            field.mul(a, b).unwrap().residue()
        })
    }

    /// Divide equal-length canonical residue slices into `out`; zero divisors are rejected.
    pub fn div_slices(
        self,
        left: &[u32],
        right: &[u32],
        out: &mut [u32],
    ) -> Result<(), PrimeSliceError> {
        self.binary_slices(left, right, out, true, |field, a, b| {
            field.div(a, b).unwrap().residue()
        })
    }

    /// Negate canonical residues into `out`.
    pub fn neg_slices(self, input: &[u32], out: &mut [u32]) -> Result<(), PrimeSliceError> {
        self.unary_slices(input, out, false, |field, value| {
            field.neg(value).unwrap().residue()
        })
    }

    /// Take reciprocals into `out`; zero inputs are rejected.
    pub fn reciprocal_slices(self, input: &[u32], out: &mut [u32]) -> Result<(), PrimeSliceError> {
        self.unary_slices(input, out, true, |field, value| {
            field.inverse(value).unwrap().residue()
        })
    }

    /// Raise each canonical residue to one signed exponent into `out`.
    ///
    /// `0^0` is one. A negative exponent of zero returns [`PrimeSliceError::DivisionByZero`].
    pub fn pow_slices(
        self,
        input: &[u32],
        exponent: i64,
        out: &mut [u32],
    ) -> Result<(), PrimeSliceError> {
        self.unary_slices(input, out, exponent < 0, |field, value| {
            field.pow(value, exponent).unwrap().residue()
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn agrees_with_scalar_arithmetic_on_small_and_large_primes() {
        for p in [2, 7, 101, 2_147_483_647] {
            let field = PrimeFieldContext::new(p).unwrap();
            let left = [0, 1, (p - 1) as u32, (p - 2) as u32];
            let right = [1, 1, 1, (p - 1) as u32];
            let mut out = [0; 4];
            field.add_slices(&left, &right, &mut out).unwrap();
            for i in 0..4 {
                let a = field.import(u64::from(left[i])).unwrap();
                let b = field.import(u64::from(right[i])).unwrap();
                assert_eq!(out[i], field.add(a, b).unwrap().residue());
            }
            field.sub_slices(&left, &right, &mut out).unwrap();
            for i in 0..4 {
                let a = field.import(u64::from(left[i])).unwrap();
                let b = field.import(u64::from(right[i])).unwrap();
                assert_eq!(out[i], field.sub(a, b).unwrap().residue());
            }
            field.mul_slices(&left, &right, &mut out).unwrap();
            for i in 0..4 {
                let a = field.import(u64::from(left[i])).unwrap();
                let b = field.import(u64::from(right[i])).unwrap();
                assert_eq!(out[i], field.mul(a, b).unwrap().residue());
            }
            field.div_slices(&left, &right, &mut out).unwrap();
            for i in 0..4 {
                let a = field.import(u64::from(left[i])).unwrap();
                let b = field.import(u64::from(right[i])).unwrap();
                assert_eq!(out[i], field.div(a, b).unwrap().residue());
            }
            field.neg_slices(&left, &mut out).unwrap();
            for i in 0..4 {
                let a = field.import(u64::from(left[i])).unwrap();
                assert_eq!(out[i], field.neg(a).unwrap().residue());
            }
            field.reciprocal_slices(&right, &mut out).unwrap();
            for i in 0..4 {
                let b = field.import(u64::from(right[i])).unwrap();
                assert_eq!(out[i], field.inverse(b).unwrap().residue());
            }
            field.pow_slices(&right, -3, &mut out).unwrap();
            for i in 0..4 {
                let b = field.import(u64::from(right[i])).unwrap();
                assert_eq!(out[i], field.pow(b, -3).unwrap().residue());
            }
        }
        let field = PrimeFieldContext::new(2_147_483_647).unwrap();
        let mut output = [0];
        field
            .mul_slices(&[2_147_483_646], &[2_147_483_646], &mut output)
            .unwrap();
        assert_eq!(output, [1]);
    }

    #[test]
    fn empty_and_failed_calls_leave_output_unchanged() {
        let field = PrimeFieldContext::new(7).unwrap();
        field.add_slices(&[], &[], &mut []).unwrap();
        field.sub_slices(&[], &[], &mut []).unwrap();
        field.mul_slices(&[], &[], &mut []).unwrap();
        field.div_slices(&[], &[], &mut []).unwrap();
        field.neg_slices(&[], &mut []).unwrap();
        field.reciprocal_slices(&[], &mut []).unwrap();
        field.pow_slices(&[], -1, &mut []).unwrap();
        let mut out = [99, 99, 99];
        assert!(matches!(
            field.add_slices(&[1, 2, 3], &[1, 2], &mut out),
            Err(PrimeSliceError::LengthMismatch {
                operand: "right",
                ..
            })
        ));
        assert_eq!(out, [99; 3]);
        assert!(matches!(
            field.mul_slices(&[1, 2, 3], &[1, 2, 7], &mut out),
            Err(PrimeSliceError::NonCanonical {
                operand: "right",
                index: 2,
                ..
            })
        ));
        assert_eq!(out, [99; 3]);
        assert!(matches!(
            field.add_slices(&[1, 2, 3], &[1, 2, 3], &mut out[..2]),
            Err(PrimeSliceError::LengthMismatch { operand: "out", .. })
        ));
        assert_eq!(out, [99; 3]);
        assert!(matches!(
            field.mul_slices(&[1, 2, 7], &[1, 2, 3], &mut out),
            Err(PrimeSliceError::NonCanonical {
                operand: "left",
                index: 2,
                ..
            })
        ));
        assert_eq!(out, [99; 3]);
        assert!(matches!(
            field.div_slices(&[1, 2, 3], &[1, 0, 1], &mut out),
            Err(PrimeSliceError::DivisionByZero { index: 1 })
        ));
        assert_eq!(out, [99; 3]);
        assert!(matches!(
            field.pow_slices(&[1, 0, 1], -1, &mut out),
            Err(PrimeSliceError::DivisionByZero { index: 1 })
        ));
        assert_eq!(out, [99; 3]);
        field.pow_slices(&[0, 1, 2], 0, &mut out).unwrap();
        assert_eq!(out, [1, 1, 1]);
        field.pow_slices(&[2], i64::MIN, &mut out[..1]).unwrap();
        assert_eq!(out[0], 2);
    }
}
