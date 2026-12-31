//! Bulk prime-field arithmetic for NumPy arrays after Python has broadcast and copied buffers.

use pyo3::{
    exceptions::{PyValueError, PyZeroDivisionError},
    prelude::*,
};
use zeebra::fields::{PrimeFieldContext, PrimeSliceError};

#[pyfunction]
#[pyo3(signature = (operation, modulus, left, right=None, exponent=None, exponents=None))]
pub fn prime_slice_op(
    operation: &str,
    modulus: u64,
    left: Vec<u32>,
    right: Option<Vec<u32>>,
    exponent: Option<i64>,
    exponents: Option<Vec<i64>>,
) -> PyResult<Vec<u32>> {
    let field = PrimeFieldContext::new(modulus)
        .map_err(|error| PyValueError::new_err(error.to_string()))?;
    let mut output = vec![0; left.len()];
    let result = match operation {
        "add" | "sub" | "mul" | "div" => {
            let right = right
                .as_deref()
                .ok_or_else(|| PyValueError::new_err("binary operation needs right input"))?;
            match operation {
                "add" => field.add_slices(&left, right, &mut output),
                "sub" => field.sub_slices(&left, right, &mut output),
                "mul" => field.mul_slices(&left, right, &mut output),
                "div" => field.div_slices(&left, right, &mut output),
                _ => unreachable!(),
            }
        }
        "neg" => field.neg_slices(&left, &mut output),
        "reciprocal" => field.reciprocal_slices(&left, &mut output),
        "pow" => field.pow_slices(
            &left,
            exponent.ok_or_else(|| PyValueError::new_err("power needs an exponent"))?,
            &mut output,
        ),
        "pow_each" => {
            let powers = exponents
                .as_deref()
                .ok_or_else(|| PyValueError::new_err("power needs exponents"))?;
            if powers.len() != left.len() {
                return Err(PyValueError::new_err(
                    "power exponents have the wrong length",
                ));
            }
            for (index, (&value, &power)) in left.iter().zip(powers).enumerate() {
                let element = field
                    .import(u64::from(value))
                    .map_err(|error| PyValueError::new_err(error.to_string()))?;
                output[index] = field
                    .pow(element, power)
                    .map_err(|error| {
                        if value == 0 && power < 0 {
                            PyZeroDivisionError::new_err(format!("zero divisor at index {index}"))
                        } else {
                            PyValueError::new_err(error.to_string())
                        }
                    })?
                    .residue();
            }
            Ok(())
        }
        _ => return Err(PyValueError::new_err("unsupported prime slice operation")),
    };
    result.map_err(|error| match error {
        PrimeSliceError::DivisionByZero { .. } => PyZeroDivisionError::new_err(error.to_string()),
        _ => PyValueError::new_err(error.to_string()),
    })?;
    Ok(output)
}
