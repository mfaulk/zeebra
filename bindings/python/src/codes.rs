//! Field-array code operations backed by Zeebra's LinearCode and ReedSolomon types.

use pyo3::{exceptions::PyValueError, prelude::*};
use zeebra::{
    codes::{LinearCode, ReedSolomon},
    fields::PrimeFieldElement64,
    linalg::Matrix,
    FFTDomain, FiniteField,
};

type Info = (usize, usize, Vec<u64>, usize, Vec<u64>, usize, Vec<usize>);
type Answer = (Vec<u64>, Vec<u64>, Vec<usize>);

fn elements<const P: u64>(values: &[u64]) -> PyResult<Vec<PrimeFieldElement64<P>>> {
    if values.iter().any(|&value| value >= P) {
        return Err(PyValueError::new_err("code entries must be field residues"));
    }
    Ok(values
        .iter()
        .copied()
        .map(PrimeFieldElement64::<P>::new)
        .collect())
}

fn matrix<const P: u64>(
    rows: usize,
    columns: usize,
    values: &[u64],
) -> PyResult<Matrix<PrimeFieldElement64<P>>> {
    if rows.checked_mul(columns) != Some(values.len()) {
        return Err(PyValueError::new_err(
            "code matrix dimensions do not match its entries",
        ));
    }
    Ok(Matrix::new(rows, columns, &elements::<P>(values)?))
}

fn linear<const P: u64>(
    rows: usize,
    columns: usize,
    values: &[u64],
    parity: bool,
) -> PyResult<LinearCode<PrimeFieldElement64<P>>> {
    let input = matrix::<P>(rows, columns, values)?;
    Ok(if parity {
        LinearCode::from_parity_check(&input)
    } else {
        LinearCode::from_generator(&input)
    })
}

fn linear_info_typed<const P: u64>(
    rows: usize,
    columns: usize,
    values: &[u64],
    parity: bool,
) -> PyResult<Info> {
    let code = linear::<P>(rows, columns, values, parity)?;
    let generator = code.generator();
    let check = code.parity_check();
    Ok((
        code.length(),
        code.dimension(),
        generator
            .elements()
            .iter()
            .map(|entry| entry.value())
            .collect(),
        generator.num_rows(),
        check.elements().iter().map(|entry| entry.value()).collect(),
        check.num_rows(),
        code.information_set().to_vec(),
    ))
}

fn linear_apply_typed<const P: u64>(
    operation: &str,
    rows: usize,
    columns: usize,
    values: &[u64],
    parity: bool,
    word: &[u64],
    budget: u64,
) -> PyResult<Answer> {
    let code = linear::<P>(rows, columns, values, parity)?;
    let word = elements::<P>(word)?;
    match operation {
        "encode" => Ok((
            code.encode(&word)
                .map_err(|error| PyValueError::new_err(error.to_string()))?
                .iter()
                .map(|entry| entry.value())
                .collect(),
            Vec::new(),
            Vec::new(),
        )),
        "encode_systematic" => Ok((
            code.encode_systematic(&word)
                .map_err(|error| PyValueError::new_err(error.to_string()))?
                .iter()
                .map(|entry| entry.value())
                .collect(),
            Vec::new(),
            Vec::new(),
        )),
        "syndrome" => Ok((
            code.syndrome(&word)
                .map_err(|error| PyValueError::new_err(error.to_string()))?
                .iter()
                .map(|entry| entry.value())
                .collect(),
            Vec::new(),
            Vec::new(),
        )),
        "decode" => {
            let table = code
                .syndrome_table(budget)
                .map_err(|error| PyValueError::new_err(error.to_string()))?;
            let correction = table
                .decode(&word)
                .map_err(|error| PyValueError::new_err(error.to_string()))?;
            Ok((
                correction
                    .codeword
                    .iter()
                    .map(|entry| entry.value())
                    .collect(),
                correction
                    .message
                    .iter()
                    .map(|entry| entry.value())
                    .collect(),
                correction.error_positions,
            ))
        }
        _ => Err(PyValueError::new_err("unknown linear code operation")),
    }
}

fn rs<const P: u64>(
    length: usize,
    message_length: usize,
    root: u64,
) -> PyResult<ReedSolomon<PrimeFieldElement64<P>>> {
    if length == 0 || !length.is_power_of_two() || !(P - 1).is_multiple_of(length as u64) {
        return Err(PyValueError::new_err(
            "block length must be a power of two dividing p - 1",
        ));
    }
    if root >= P {
        return Err(PyValueError::new_err("root must be a field residue"));
    }
    let domain = FFTDomain::try_from_generator(PrimeFieldElement64::<P>::new(root), length)
        .map_err(|error| PyValueError::new_err(format!("root is not primitive: {error}")))?;
    ReedSolomon::new(domain, message_length)
        .map_err(|error| PyValueError::new_err(error.to_string()))
}

fn rs_apply_typed<const P: u64>(
    operation: &str,
    length: usize,
    message_length: usize,
    root: u64,
    values: &[u64],
    erasures: &[usize],
) -> PyResult<Answer> {
    let code = rs::<P>(length, message_length, root)?;
    let word = elements::<P>(values)?;
    match operation {
        "check" => Ok((Vec::new(), Vec::new(), Vec::new())),
        "encode" => Ok((
            code.encode(&word)
                .map_err(|error| PyValueError::new_err(error.to_string()))?
                .iter()
                .map(|entry| entry.value())
                .collect(),
            Vec::new(),
            Vec::new(),
        )),
        "encode_systematic" => Ok((
            code.encode_systematic(&word)
                .map_err(|error| PyValueError::new_err(error.to_string()))?
                .iter()
                .map(|entry| entry.value())
                .collect(),
            Vec::new(),
            Vec::new(),
        )),
        "syndromes" => Ok((
            code.syndromes(&word)
                .map_err(|error| PyValueError::new_err(error.to_string()))?
                .iter()
                .map(|entry| entry.value())
                .collect(),
            Vec::new(),
            Vec::new(),
        )),
        "decode" | "recover_erasures" => {
            let correction = if operation == "decode" {
                code.decode(&word)
            } else {
                code.recover_erasures(&word, erasures)
            }
            .map_err(|error| PyValueError::new_err(error.to_string()))?;
            Ok((
                correction
                    .codeword
                    .iter()
                    .map(|entry| entry.value())
                    .collect(),
                correction
                    .message
                    .iter()
                    .map(|entry| entry.value())
                    .collect(),
                correction.error_positions,
            ))
        }
        _ => Err(PyValueError::new_err("unknown Reed-Solomon operation")),
    }
}

#[pyfunction]
pub fn linear_code_info(
    modulus: u64,
    rows: usize,
    columns: usize,
    values: Vec<u64>,
    parity: bool,
) -> PyResult<Info> {
    match modulus {
        2 => linear_info_typed::<2>(rows, columns, &values, parity),
        17 => linear_info_typed::<17>(rows, columns, &values, parity),
        _ => Err(PyValueError::new_err(
            "field is unsupported by the Python code binding",
        )),
    }
}

#[pyfunction]
// Keep the matrix, operation, and budget parameters explicit for Python callers.
#[allow(clippy::too_many_arguments)]
pub fn linear_code_apply(
    operation: &str,
    modulus: u64,
    rows: usize,
    columns: usize,
    values: Vec<u64>,
    parity: bool,
    word: Vec<u64>,
    budget: u64,
) -> PyResult<Answer> {
    match modulus {
        2 => linear_apply_typed::<2>(operation, rows, columns, &values, parity, &word, budget),
        17 => linear_apply_typed::<17>(operation, rows, columns, &values, parity, &word, budget),
        _ => Err(PyValueError::new_err(
            "field is unsupported by the Python code binding",
        )),
    }
}

#[pyfunction]
pub fn rs_code_apply(
    operation: &str,
    modulus: u64,
    length: usize,
    message_length: usize,
    root: u64,
    values: Vec<u64>,
    erasures: Vec<usize>,
) -> PyResult<Answer> {
    match modulus {
        17 => rs_apply_typed::<17>(operation, length, message_length, root, &values, &erasures),
        257 => rs_apply_typed::<257>(operation, length, message_length, root, &values, &erasures),
        _ => Err(PyValueError::new_err(
            "field is unsupported by the Python code binding",
        )),
    }
}
