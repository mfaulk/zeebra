//! BCH coding with explicit symbol and root-field representations.

use pyo3::{exceptions::PyValueError, prelude::*};
use zeebra::{
    codes::BchCode,
    fields::{Gf16, Gf256, Gf256Mq, Gf32, PrimeFieldElement64},
    FiniteField, KnownOrder, Polynomial,
};

type Info = (usize, usize, usize, Vec<u64>);
type Answer = (Vec<u64>, Vec<u64>, Vec<usize>);

fn code<const P: u64, E: KnownOrder>(
    length: usize,
    distance: usize,
    offset: usize,
    root: E,
) -> PyResult<BchCode<PrimeFieldElement64<P>, E>> {
    BchCode::new(length, root, offset, distance)
        .map_err(|error| PyValueError::new_err(error.to_string()))
}

fn info<const P: u64, E: KnownOrder>(
    length: usize,
    distance: usize,
    offset: usize,
    root: E,
) -> PyResult<Info> {
    let code = code::<P, E>(length, distance, offset, root)?;
    Ok((
        code.length(),
        code.dimension(),
        code.max_errors(),
        code.generator_polynomial()
            .coefficients()
            .iter()
            .map(|value| value.value())
            .collect(),
    ))
}

fn apply<const P: u64, E: KnownOrder>(
    operation: &str,
    length: usize,
    distance: usize,
    offset: usize,
    root: E,
    values: &[u64],
    encode_root: fn(E) -> u64,
) -> PyResult<Answer> {
    let code = code::<P, E>(length, distance, offset, root)?;
    if values.iter().any(|&value| value >= P) {
        return Err(PyValueError::new_err("code entries must be field residues"));
    }
    let word: Vec<_> = values
        .iter()
        .copied()
        .map(PrimeFieldElement64::<P>::new)
        .collect();
    match operation {
        "encode" => Ok((
            code.encode(&word)
                .map_err(|error| PyValueError::new_err(error.to_string()))?
                .iter()
                .map(|value| value.value())
                .collect(),
            Vec::new(),
            Vec::new(),
        )),
        "syndromes" => Ok((
            code.syndromes(&word)
                .map_err(|error| PyValueError::new_err(error.to_string()))?
                .into_iter()
                .map(encode_root)
                .collect(),
            Vec::new(),
            Vec::new(),
        )),
        "decode" => {
            let correction = code
                .decode(&word)
                .map_err(|error| PyValueError::new_err(error.to_string()))?;
            Ok((
                correction
                    .codeword
                    .iter()
                    .map(|value| value.value())
                    .collect(),
                correction
                    .message
                    .iter()
                    .map(|value| value.value())
                    .collect(),
                correction.error_positions,
            ))
        }
        _ => Err(PyValueError::new_err("unknown BCH operation")),
    }
}

fn validate(root_field_order: u64, root: u64) -> PyResult<()> {
    if root >= root_field_order {
        return Err(PyValueError::new_err("root must be a field residue"));
    }
    Ok(())
}

#[pyfunction]
pub fn bch_code_info(
    symbol_modulus: u64,
    root_field_order: u64,
    root_modulus: u64,
    length: usize,
    distance: usize,
    offset: usize,
    root: u64,
) -> PyResult<Info> {
    validate(root_field_order, root)?;
    match (symbol_modulus, root_field_order, root_modulus) {
        (2, 16, 0x13) => info::<2, Gf16>(length, distance, offset, Gf16::new(root)),
        (2, 32, 0x25) => info::<2, Gf32>(length, distance, offset, Gf32::new(root)),
        (2, 256, 0x11d) => info::<2, Gf256Mq>(length, distance, offset, Gf256Mq::new(root)),
        (2, 256, 0x11b) => info::<2, Gf256>(length, distance, offset, Gf256::new(root)),
        (7, 7, 0) => info::<7, PrimeFieldElement64<7>>(
            length,
            distance,
            offset,
            PrimeFieldElement64::<7>::new(root),
        ),
        _ => Err(PyValueError::new_err(
            "unsupported symbol or root-field representation",
        )),
    }
}

#[pyfunction]
// Keep the field and code parameters explicit in the Python call signature.
#[allow(clippy::too_many_arguments)]
pub fn bch_code_apply(
    operation: &str,
    symbol_modulus: u64,
    root_field_order: u64,
    root_modulus: u64,
    length: usize,
    distance: usize,
    offset: usize,
    root: u64,
    values: Vec<u64>,
) -> PyResult<Answer> {
    validate(root_field_order, root)?;
    match (symbol_modulus, root_field_order, root_modulus) {
        (2, 16, 0x13) => apply::<2, Gf16>(
            operation,
            length,
            distance,
            offset,
            Gf16::new(root),
            &values,
            |value| value.coefficients(),
        ),
        (2, 32, 0x25) => apply::<2, Gf32>(
            operation,
            length,
            distance,
            offset,
            Gf32::new(root),
            &values,
            |value| value.coefficients(),
        ),
        (2, 256, 0x11d) => apply::<2, Gf256Mq>(
            operation,
            length,
            distance,
            offset,
            Gf256Mq::new(root),
            &values,
            |value| value.coefficients(),
        ),
        (2, 256, 0x11b) => apply::<2, Gf256>(
            operation,
            length,
            distance,
            offset,
            Gf256::new(root),
            &values,
            |value| value.coefficients(),
        ),
        (7, 7, 0) => apply::<7, PrimeFieldElement64<7>>(
            operation,
            length,
            distance,
            offset,
            PrimeFieldElement64::<7>::new(root),
            &values,
            |value| value.value(),
        ),
        _ => Err(PyValueError::new_err(
            "unsupported symbol or root-field representation",
        )),
    }
}
