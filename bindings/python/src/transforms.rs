//! Python array entry points for the existing exact FFT and polynomial product.

use pyo3::{exceptions::PyValueError, prelude::*};
use rand::{rngs::StdRng, SeedableRng};
use zeebra::{
    evaluate, fields::PrimeFieldElement64, multiply, try_interpolate, FFTDomain, FiniteField,
    Polynomial, UnivariatePolynomial,
};

fn transform<const P: u64>(values: &[u64], root: u64, inverse: bool) -> PyResult<Vec<u64>> {
    let n = values.len();
    if n == 0 || !n.is_power_of_two() || !(P - 1).is_multiple_of(n as u64) {
        return Err(PyValueError::new_err(
            "transform length must be a positive power of two dividing p - 1",
        ));
    }
    if root >= P || values.iter().any(|&value| value >= P) {
        return Err(PyValueError::new_err(
            "transform root and values must be field residues",
        ));
    }
    let domain = FFTDomain::try_from_generator(PrimeFieldElement64::<P>::new(root), n)
        .map_err(|error| PyValueError::new_err(format!("root is not primitive: {error}")))?;
    if values.iter().all(|&value| value == 0) {
        return Ok(vec![0; n]);
    }
    let entries: Vec<_> = values
        .iter()
        .copied()
        .map(PrimeFieldElement64::<P>::new)
        .collect();
    let output = if inverse {
        let polynomial = try_interpolate(&entries, &domain)
            .map_err(|error| PyValueError::new_err(error.to_string()))?;
        polynomial
            .coefficients()
            .iter()
            .map(|entry| entry.value())
            .collect::<Vec<_>>()
    } else {
        let polynomial = UnivariatePolynomial::new(&entries);
        evaluate(&polynomial, &domain)
            .iter()
            .map(|entry| entry.value())
            .collect()
    };
    let mut output = output;
    output.resize(n, 0);
    Ok(output)
}

fn convolution<const P: u64>(left: &[u64], right: &[u64]) -> PyResult<Vec<u64>> {
    if left.iter().chain(right).any(|&value| value >= P) {
        return Err(PyValueError::new_err(
            "convolution values must be field residues",
        ));
    }
    if left.is_empty() || right.is_empty() {
        return Ok(Vec::new());
    }
    let a = UnivariatePolynomial::new(
        &left
            .iter()
            .copied()
            .map(PrimeFieldElement64::<P>::new)
            .collect::<Vec<_>>(),
    );
    let b = UnivariatePolynomial::new(
        &right
            .iter()
            .copied()
            .map(PrimeFieldElement64::<P>::new)
            .collect::<Vec<_>>(),
    );
    let mut rng = StdRng::seed_from_u64(0);
    let product = multiply(&a, &b, &mut rng);
    let mut result: Vec<_> = product
        .coefficients()
        .iter()
        .map(|entry| entry.value())
        .collect();
    result.resize(left.len() + right.len() - 1, 0);
    Ok(result)
}

#[pyfunction]
pub fn prime_ntt(modulus: u64, values: Vec<u64>, root: u64, inverse: bool) -> PyResult<Vec<u64>> {
    match modulus {
        17 => transform::<17>(&values, root, inverse),
        257 => transform::<257>(&values, root, inverse),
        998_244_353 => transform::<998_244_353>(&values, root, inverse),
        _ => Err(PyValueError::new_err(
            "field is unsupported by the Python transform binding",
        )),
    }
}

#[pyfunction]
pub fn prime_convolution(modulus: u64, left: Vec<u64>, right: Vec<u64>) -> PyResult<Vec<u64>> {
    match modulus {
        17 => convolution::<17>(&left, &right),
        257 => convolution::<257>(&left, &right),
        998_244_353 => convolution::<998_244_353>(&left, &right),
        _ => Err(PyValueError::new_err(
            "field is unsupported by the Python transform binding",
        )),
    }
}
