//! NumPy integer-array bridge used to establish the ownership rules for field arrays.

use numpy::{
    ndarray::{ArrayD, IxDyn},
    Element, PyArrayDescrMethods, PyArrayDyn, PyArrayMethods, PyUntypedArray,
    PyUntypedArrayMethods,
};
use pyo3::{
    exceptions::{PyTypeError, PyValueError},
    prelude::*,
    types::PyDict,
};

fn copy_to_owned<'py, T: Element + Copy>(
    py: Python<'py>,
    input: &Bound<'_, PyUntypedArray>,
) -> PyResult<Bound<'py, PyAny>> {
    let typed = input.cast::<PyArrayDyn<T>>()?;
    // Keep the GIL throughout this borrow and copy. A Python thread or a foreign writer must not
    // mutate the same data while Rust holds the immutable slice.
    let borrowed = typed.try_readonly()?;
    let values = borrowed
        .as_slice()
        .map_err(|_| PyValueError::new_err("input must be aligned and C contiguous"))?
        .to_vec();
    let shape = IxDyn(input.shape());
    let owned = ArrayD::from_shape_vec(shape, values)
        .map_err(|error| PyValueError::new_err(error.to_string()))?;
    Ok(PyArrayDyn::from_owned_array(py, owned).into_any())
}

/// Copy a native-endian integer ndarray through one native call, preserving its shape and dtype.
///
/// This is the buffer contract probe for the later `FieldArray` implementation. It borrows aligned,
/// C-contiguous input while the GIL is held and copies into Rust-owned memory before producing a
/// new NumPy array. NumPy copies sliced or unaligned input to aligned C-contiguous storage first.
/// An optional output is written only after the input borrow ends, so overlapping views are safe.
#[pyfunction]
#[pyo3(signature = (input, out=None))]
pub fn buffer_roundtrip(
    py: Python<'_>,
    input: &Bound<'_, PyAny>,
    out: Option<&Bound<'_, PyAny>>,
) -> PyResult<Py<PyAny>> {
    let numpy = py.import("numpy")?;
    let input = input.cast::<PyUntypedArray>().map_err(|_| {
        PyTypeError::new_err("input must be a NumPy ndarray with a native integer dtype")
    })?;
    let dtype = input.dtype();
    if dtype.is_native_byteorder() == Some(false) {
        return Err(PyTypeError::new_err(
            "byte-swapped integer dtype is unsupported",
        ));
    }
    let output = if let Some(out) = out {
        let output = out.cast::<PyUntypedArray>().map_err(|_| {
            PyTypeError::new_err("out must be a NumPy ndarray with the same integer dtype")
        })?;
        if !output.dtype().is_equiv_to(&dtype)
            || output.dtype().is_native_byteorder() == Some(false)
        {
            return Err(PyTypeError::new_err(
                "out must have the same native integer dtype",
            ));
        }
        if output.shape() != input.shape() {
            return Err(PyValueError::new_err(
                "out must have the same shape as input",
            ));
        }
        Some(output)
    } else {
        None
    };

    let contiguous = if input.is_aligned() && input.is_c_contiguous() {
        input.clone()
    } else {
        let kwargs = PyDict::new(py);
        kwargs.set_item("requirements", ["C", "A"])?;
        numpy
            .getattr("require")?
            .call((input,), Some(&kwargs))?
            .cast_into::<PyUntypedArray>()?
    };
    macro_rules! dispatch {
        ($($kind:ty),+ $(,)?) => {{
            $(if dtype.is_equiv_to(&numpy::dtype::<$kind>(py)) {
                copy_to_owned::<$kind>(py, &contiguous)?
            } else)+ {
                return Err(PyTypeError::new_err(format!("unsupported integer dtype: {dtype}")));
            }
        }};
    }
    let result = dispatch!(u8, u16, u32, u64, i8, i16, i32, i64);
    if let Some(output) = output {
        numpy.getattr("copyto")?.call1((output, &result))?;
        Ok(output.clone().into_any().unbind())
    } else {
        Ok(result.unbind())
    }
}
