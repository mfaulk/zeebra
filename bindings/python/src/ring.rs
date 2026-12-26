//! Ring objects (#2396): a polynomial ring as a value, its elements, and the ideal operations of
//! the library's `runtime_ring::PolynomialRing`.
//!
//! An object here holds plain data and a ring handle, never a field element, so rings over
//! different fields coexist. `python/zeebra/_rings.py` is the public half: it names the field,
//! and builds the ideal on [`ring_ideal`].

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use pyo3::prelude::*;
use pyo3::types::{PyBytes, PyInt, PyString, PyTuple};
use zeebra::grobner::{HilbertSeries, RadicalOptions, SolveOptions};
use zeebra::runtime_ring::{Field, IdealOptions, PolynomialRing, PolynomialRingError, RingElement};
use zeebra::MonomialOrder;

use crate::ideal::{raise, Failure, PyHilbertSeries};

fn fail(py: Python<'_>, error: PolynomialRingError) -> PyErr {
    raise(py, error.into())
}

fn input(py: Python<'_>, message: String) -> PyErr {
    raise(py, Failure::Input(message))
}

/// The ring itself. `zeebra.PolynomialRing` is its subclass, which reads the field.
#[pyclass(frozen, subclass, module = "zeebra", name = "_Ring")]
pub struct PyRing {
    ring: PolynomialRing,
}

/// An element of a ring: its terms, and the ring.
#[pyclass(frozen, module = "zeebra", name = "RingElement")]
pub struct PyElement {
    ring: Py<PyRing>,
    value: RingElement,
}

fn wrap(ring: &Bound<'_, PyRing>, value: RingElement) -> PyResult<Py<PyElement>> {
    Py::new(
        ring.py(),
        PyElement {
            ring: ring.clone().unbind(),
            value,
        },
    )
}

fn wrapped(
    ring: &Bound<'_, PyRing>,
    value: Result<RingElement, PolynomialRingError>,
) -> PyResult<Py<PyElement>> {
    wrap(ring, value.map_err(|error| fail(ring.py(), error))?)
}

/// `text` in the ring, with Python's `**` for the grammar's `^`.
fn parse(ring: &Bound<'_, PyRing>, text: &str) -> PyResult<Py<PyElement>> {
    wrapped(ring, ring.get().ring.parse(&text.replace("**", "^")))
}

/// `value` as an element of `ring`: an element of it, an element of a ring over a subfield, an
/// integer, or with `text` a string. `None` for anything else.
fn element_of(
    ring: &Bound<'_, PyRing>,
    value: &Bound<'_, PyAny>,
    text: bool,
) -> PyResult<Option<Py<PyElement>>> {
    let py = ring.py();
    let lib = &ring.get().ring;
    if let Ok(element) = value.cast::<PyElement>() {
        let held = &element.get().value;
        if held.ring() == lib {
            return Ok(Some(element.clone().unbind()));
        }
        return wrapped(ring, lib.embed(held)).map(Some);
    }
    if value.is_instance_of::<PyInt>() {
        // An integer is its image in the field, which the characteristic decides.
        let characteristic = py
            .import("builtins")?
            .getattr("int")?
            .call1((lib.field().decimal(),))?;
        let residue = value.rem(characteristic)?.str()?;
        return parse(ring, &residue.extract::<String>()?).map(Some);
    }
    if text {
        if let Ok(text) = value.cast::<PyString>() {
            return parse(ring, &text.extract::<String>()?).map(Some);
        }
    }
    Ok(None)
}

/// As [`element_of`], and an error for a value that is none of those.
fn coerced(ring: &Bound<'_, PyRing>, value: &Bound<'_, PyAny>) -> PyResult<Py<PyElement>> {
    element_of(ring, value, true)?.ok_or_else(|| {
        input(
            ring.py(),
            format!(
                "{} is not an element of the ring, an integer or a string",
                value
                    .repr()
                    .map_or_else(|_| "the value".into(), |r| r.to_string())
            ),
        )
    })
}

fn order_name(order: MonomialOrder) -> &'static str {
    match order {
        MonomialOrder::Lexicographic => "lex",
        MonomialOrder::GradedLexicographic => "deglex",
        _ => "grevlex",
    }
}

#[pymethods]
impl PyRing {
    /// The ring over `GF(characteristic)`, or with `modulus` over `GF(p)[a] / (modulus)`, the
    /// modulus's coefficients from the constant term to the leading one.
    #[new]
    #[pyo3(signature = (characteristic, modulus, generator, names, order))]
    fn new(
        py: Python<'_>,
        characteristic: &str,
        modulus: Option<Vec<u64>>,
        generator: Option<&str>,
        names: Vec<String>,
        order: &str,
    ) -> PyResult<Self> {
        let order = match order {
            "grevlex" | "degrevlex" => MonomialOrder::GradedReverseLexicographic,
            "lex" => MonomialOrder::Lexicographic,
            "deglex" | "grlex" => MonomialOrder::GradedLexicographic,
            other => {
                return Err(input(
                    py,
                    format!("unknown order {other:?}; the orders are grevlex, lex and deglex"),
                ))
            }
        };
        let field = field(py, characteristic, modulus.as_deref())?;
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        let ring = match generator {
            Some(generator) => PolynomialRing::with_generator(field, generator, &names, order),
            None => PolynomialRing::new(field, &names, order),
        };
        Ok(Self {
            ring: ring.map_err(|error| fail(py, error))?,
        })
    }

    /// The variable names, greatest first.
    #[getter]
    fn names<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        PyTuple::new(py, self.ring.names())
    }

    /// The monomial order: `"grevlex"`, `"lex"` or `"deglex"`.
    #[getter]
    fn order(&self) -> &'static str {
        order_name(self.ring.order())
    }

    /// The polynomial `text` is.
    fn parse(slf: &Bound<'_, Self>, text: &str) -> PyResult<Py<PyElement>> {
        parse(slf, text)
    }

    /// `value` in this ring: an element of it or of a ring over a subfield, an integer or a
    /// string.
    fn coerce(slf: &Bound<'_, Self>, value: &Bound<'_, PyAny>) -> PyResult<Py<PyElement>> {
        coerced(slf, value)
    }

    fn variables(slf: &Bound<'_, Self>) -> PyResult<Vec<Py<PyElement>>> {
        let ring = &slf.get().ring;
        ring.names()
            .iter()
            .map(|name| wrapped(slf, ring.variable(name)))
            .collect()
    }

    fn field_generator(slf: &Bound<'_, Self>) -> PyResult<Py<PyElement>> {
        wrapped(slf, slf.get().ring.generator())
    }

    fn same_ring(&self, other: &Bound<'_, PyAny>) -> bool {
        other
            .cast::<PyRing>()
            .is_ok_and(|other| other.get().ring == self.ring)
    }
}

/// The field a characteristic and an optional modulus name.
fn field(py: Python<'_>, characteristic: &str, modulus: Option<&[u64]>) -> PyResult<Field> {
    let unserved = || {
        raise(
            py,
            Failure::Unsupported(format!(
                "GF({characteristic}) is not served: a prime up to 2^31 - 1 or a named field; \
                 see docs/guide/python.md"
            )),
        )
    };
    match modulus {
        None => Field::from_decimal(characteristic).ok_or_else(unserved),
        Some(modulus) => {
            let p: u32 = characteristic.parse().map_err(|_| unserved())?;
            Field::extension_modulo(p, modulus).map_err(|error| input(py, error.to_string()))
        }
    }
}

/// The modulus of `GF(characteristic^degree)`: `modulus` checked, or the default one. Its
/// coefficients run from the constant term to the leading one.
#[pyfunction]
#[pyo3(signature = (characteristic, degree, modulus))]
pub fn extension_modulus(
    py: Python<'_>,
    characteristic: &str,
    degree: usize,
    modulus: Option<Vec<u64>>,
) -> PyResult<Vec<u64>> {
    let named = match &modulus {
        Some(modulus) => field(py, characteristic, Some(modulus))?,
        None => {
            let p: u32 = characteristic.parse().map_err(|_| {
                raise(
                    py,
                    Failure::Unsupported(format!(
                        "GF({characteristic}^{degree}) is not served: the characteristic is a \
                         prime up to 2^31 - 1"
                    )),
                )
            })?;
            Field::extension(p, degree).map_err(|error| input(py, error.to_string()))?
        }
    };
    // One variable serves every field, so this asks only whether the field is one.
    PolynomialRing::new(named, &["x"], MonomialOrder::Lexicographic)
        .map_err(|error| fail(py, error))?;
    let coefficients = named.extension_modulus().unwrap_or_default();
    if coefficients.len() != degree + 1 {
        return Err(input(
            py,
            format!(
                "the modulus has degree {}, and the field is GF({characteristic}^{degree})",
                coefficients.len().saturating_sub(1)
            ),
        ));
    }
    Ok(coefficients)
}

/// `limbs`, a little-endian integer, as a Python integer.
fn integer<'py>(py: Python<'py>, limbs: &[u64]) -> PyResult<Bound<'py, PyAny>> {
    let bytes: Vec<u8> = limbs.iter().flat_map(|limb| limb.to_le_bytes()).collect();
    py.import("builtins")?
        .getattr("int")?
        .call_method1("from_bytes", (PyBytes::new(py, &bytes), "little"))
}

fn trimmed(words: &[u64]) -> &[u64] {
    let length = words.iter().rposition(|w| *w != 0).map_or(0, |i| i + 1);
    &words[..length]
}

impl PyElement {
    fn is_over_extension(&self) -> bool {
        self.extension_degree().is_some()
    }

    fn extension_degree(&self) -> Option<usize> {
        match self.value.ring().field() {
            Field::Extension { k, .. } => Some(usize::from(k)),
            _ => None,
        }
    }

    /// The constant this element is where that constant is in the prime field, as an integer.
    fn prime_constant<'py>(&self, py: Python<'py>) -> PyResult<Option<Bound<'py, PyAny>>> {
        if !self.value.is_constant() {
            return Ok(None);
        }
        let Some((_, words)) = self.value.terms().next() else {
            return integer(py, &[]).map(Some);
        };
        if self.is_over_extension() && trimmed(words).len() > 1 {
            return Ok(None);
        }
        let words = if self.is_over_extension() {
            trimmed(words)
        } else {
            words
        };
        integer(py, words).map(Some)
    }

    fn binary(
        slf: &Bound<'_, Self>,
        other: &Bound<'_, PyAny>,
        operation: fn(&RingElement, &RingElement) -> Result<RingElement, PolynomialRingError>,
        reflected: bool,
    ) -> PyResult<Py<PyAny>> {
        let py = slf.py();
        let ring = slf.get().ring.bind(py);
        // A value this ring does not take is the other operand's to try.
        let Ok(Some(other)) = element_of(ring, other, false) else {
            return Ok(py.NotImplemented().into_any());
        };
        let (left, right) = match reflected {
            false => (&slf.get().value, &other.get().value),
            true => (&other.get().value, &slf.get().value),
        };
        let result = py.detach(|| operation(left, right));
        Ok(wrapped(ring, result)?.into_any())
    }
}

#[pymethods]
impl PyElement {
    /// The ring this is an element of.
    #[getter]
    fn ring(&self, py: Python<'_>) -> Py<PyRing> {
        self.ring.clone_ref(py)
    }

    /// The terms as `(coefficient, exponents)`, leading term first. A coefficient is an integer
    /// in `[0, p)`, or over an extension field its `k` coordinates over the generator, the
    /// constant term first.
    fn terms<'py>(
        &self,
        py: Python<'py>,
    ) -> PyResult<Vec<(Bound<'py, PyAny>, Bound<'py, PyTuple>)>> {
        self.value
            .terms()
            .map(|(exponents, words)| {
                let coefficient = match self.extension_degree() {
                    Some(degree) => {
                        let padded = (0..degree).map(|i| words.get(i).copied().unwrap_or(0));
                        PyTuple::new(py, padded)?.into_any()
                    }
                    None => integer(py, words)?,
                };
                Ok((coefficient, PyTuple::new(py, exponents)?))
            })
            .collect()
    }

    /// The total degree, and -1 for zero.
    fn degree(&self) -> i64 {
        self.value.total_degree().map_or(-1, |d| d as i64)
    }

    /// The leading term under the ring's order; zero for zero.
    fn leading_term(slf: &Bound<'_, Self>) -> PyResult<Py<PyElement>> {
        let this = slf.get();
        let ring = this.ring.bind(slf.py());
        match this.value.leading_term() {
            Some(term) => wrap(ring, term),
            None => Ok(slf.clone().unbind()),
        }
    }

    fn is_constant(&self) -> bool {
        self.value.is_constant()
    }

    /// This polynomial with `value` in place of the variable `name`.
    fn substitute(
        slf: &Bound<'_, Self>,
        name: &str,
        value: &Bound<'_, PyAny>,
    ) -> PyResult<Py<PyElement>> {
        let py = slf.py();
        let ring = slf.get().ring.bind(py);
        let value = coerced(ring, value)?;
        let (this, value) = (&slf.get().value, &value.get().value);
        wrapped(ring, py.detach(|| this.substitute(name, value)))
    }

    /// The value at a point: one constant for each variable, in the ring's variable order.
    #[pyo3(signature = (*point))]
    fn __call__(slf: &Bound<'_, Self>, point: &Bound<'_, PyTuple>) -> PyResult<Py<PyElement>> {
        let py = slf.py();
        let ring = slf.get().ring.bind(py);
        let point: Vec<Py<PyElement>> = point
            .iter()
            .map(|coordinate| coerced(ring, &coordinate))
            .collect::<PyResult<_>>()?;
        let point: Vec<RingElement> = point.iter().map(|c| c.get().value.clone()).collect();
        let this = &slf.get().value;
        wrapped(ring, py.detach(|| this.evaluate(&point)))
    }

    fn __add__(slf: &Bound<'_, Self>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        Self::binary(slf, other, RingElement::add, false)
    }

    fn __radd__(slf: &Bound<'_, Self>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        Self::binary(slf, other, RingElement::add, true)
    }

    fn __sub__(slf: &Bound<'_, Self>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        Self::binary(slf, other, RingElement::sub, false)
    }

    fn __rsub__(slf: &Bound<'_, Self>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        Self::binary(slf, other, RingElement::sub, true)
    }

    fn __mul__(slf: &Bound<'_, Self>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        Self::binary(slf, other, RingElement::mul, false)
    }

    fn __rmul__(slf: &Bound<'_, Self>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        Self::binary(slf, other, RingElement::mul, true)
    }

    fn __neg__(slf: &Bound<'_, Self>) -> PyResult<Py<PyElement>> {
        let ring = slf.get().ring.bind(slf.py());
        wrapped(ring, slf.get().value.neg())
    }

    fn __pos__(slf: &Bound<'_, Self>) -> Py<PyElement> {
        slf.clone().unbind()
    }

    fn __pow__(
        slf: &Bound<'_, Self>,
        exponent: u32,
        modulus: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyElement>> {
        let py = slf.py();
        if modulus.is_some() {
            return Err(input(py, "a power takes no modulus".into()));
        }
        let ring = slf.get().ring.bind(py);
        let this = &slf.get().value;
        wrapped(ring, py.detach(|| this.pow(exponent)))
    }

    fn __bool__(&self) -> bool {
        !self.value.is_zero()
    }

    fn __eq__(slf: &Bound<'_, Self>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        let py = slf.py();
        let ring = slf.get().ring.bind(py);
        let Ok(Some(other)) = element_of(ring, other, false) else {
            return Ok(py.NotImplemented().into_any());
        };
        let equal = other.get().value == slf.get().value;
        Ok(equal.into_pyobject(py)?.to_owned().into_any().unbind())
    }

    /// A constant of the prime field hashes as its integer, which it equals; any other element
    /// by its terms, so an element and its image in a ring over a larger field agree.
    fn __hash__(&self, py: Python<'_>) -> PyResult<isize> {
        if let Some(constant) = self.prime_constant(py)? {
            return constant.hash();
        }
        let mut hasher = DefaultHasher::new();
        for (exponents, words) in self.value.terms() {
            exponents.hash(&mut hasher);
            let words = match self.is_over_extension() {
                true => trimmed(words),
                false => words,
            };
            trimmed(words).hash(&mut hasher);
        }
        Ok(hasher.finish() as isize)
    }

    /// The residue of a constant of the prime field.
    fn __int__<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyAny>> {
        self.prime_constant(py)?.ok_or_else(|| {
            input(
                py,
                format!("{} is not a constant of the prime field", self.value),
            )
        })
    }

    fn __str__(&self) -> String {
        self.value.to_string()
    }

    fn __repr__(&self) -> String {
        self.value.to_string()
    }
}

/// What an ideal operation came to.
enum Answer {
    Elements(Vec<RingElement>),
    Element(RingElement),
    Flag(bool),
    Dimension(Option<usize>),
    Series(HilbertSeries),
    Points(Vec<Vec<RingElement>>),
}

/// The second argument of an ideal operation.
enum Argument {
    None,
    Element(RingElement),
    Elements(Vec<RingElement>),
    Names(Vec<String>),
}

/// An operation on the ideal `generators` span in `ring`, each the façade's method of that name.
///
/// `argument` is the operation's second argument: an element, a list of elements (the second
/// ideal's generators), or the names of the variables to eliminate. An ideal comes back as its
/// generators.
#[pyfunction]
#[pyo3(signature = (operation, ring, generators, argument, time_limit, threads, budgets))]
#[allow(clippy::too_many_arguments)]
pub fn ring_ideal(
    py: Python<'_>,
    operation: &str,
    ring: &Bound<'_, PyRing>,
    generators: Vec<Py<PyElement>>,
    argument: &Bound<'_, PyAny>,
    time_limit: Option<f64>,
    threads: Option<usize>,
    mut budgets: Vec<(String, usize)>,
) -> PyResult<Py<PyAny>> {
    let mut primary = crate::primary_options(&mut budgets);
    let limits = crate::limits(time_limit, budgets)?;
    if let Some(time_limit) = limits.max_wall_time {
        primary.spectral.max_duration = time_limit;
    }
    let f4 = crate::f4_options(limits, crate::available_threads(threads).max(1));
    let options = IdealOptions {
        radical: RadicalOptions {
            f4: f4.clone(),
            fglm: primary.fglm,
            spectral: primary.spectral,
        },
        solve: SolveOptions {
            f4: f4.clone(),
            ..SolveOptions::default()
        },
        f4,
    };
    let values = |elements: Vec<Py<PyElement>>| -> Vec<RingElement> {
        elements.iter().map(|e| e.get().value.clone()).collect()
    };
    let argument = match operation {
        "normal_form" | "contains" | "saturate" | "quotient" => {
            Argument::Element(argument.extract::<Py<PyElement>>()?.get().value.clone())
        }
        "intersect" => Argument::Elements(values(argument.extract()?)),
        "eliminate" => Argument::Names(argument.extract()?),
        _ => Argument::None,
    };
    let generators = values(generators);
    let lib = ring.get().ring.clone();
    let unknown = || input(py, format!("unknown operation {operation:?}"));
    let known = [
        "groebner_basis",
        "normal_form",
        "contains",
        "eliminate",
        "saturate",
        "quotient",
        "intersect",
        "dimension",
        "hilbert_series",
        "affine_hilbert_series",
        "radical",
        "solve",
    ];
    if !known.contains(&operation) {
        return Err(unknown());
    }

    let answer = py.detach(|| -> Result<Answer, PolynomialRingError> {
        let ideal = lib.ideal(&generators)?.with_options(options);
        Ok(match (operation, &argument) {
            ("groebner_basis", _) => Answer::Elements(ideal.groebner_basis()?),
            ("normal_form", Argument::Element(f)) => Answer::Element(ideal.normal_form(f)?),
            ("contains", Argument::Element(f)) => Answer::Flag(ideal.contains(f)?),
            ("eliminate", Argument::Names(names)) => {
                let names: Vec<&str> = names.iter().map(String::as_str).collect();
                Answer::Elements(ideal.eliminate(&names)?.generators())
            }
            ("saturate", Argument::Element(g)) => Answer::Elements(ideal.saturate(g)?.generators()),
            ("quotient", Argument::Element(g)) => Answer::Elements(ideal.quotient(g)?.generators()),
            ("intersect", Argument::Elements(second)) => {
                Answer::Elements(ideal.intersect(&lib.ideal(second)?)?.generators())
            }
            ("dimension", _) => Answer::Dimension(ideal.dimension()?),
            ("hilbert_series", _) => Answer::Series(ideal.hilbert_series()?),
            ("affine_hilbert_series", _) => Answer::Series(ideal.affine_hilbert_series()?),
            ("radical", _) => Answer::Elements(ideal.radical()?.generators()),
            _ => Answer::Points(ideal.solve()?),
        })
    });

    let elements = |elements: Vec<RingElement>| -> PyResult<Vec<Py<PyElement>>> {
        elements.into_iter().map(|e| wrap(ring, e)).collect()
    };
    Ok(match answer.map_err(|error| fail(py, error))? {
        Answer::Elements(basis) => elements(basis)?.into_pyobject(py)?.unbind(),
        Answer::Element(element) => wrap(ring, element)?.into_any(),
        Answer::Flag(flag) => flag.into_pyobject(py)?.to_owned().into_any().unbind(),
        Answer::Dimension(dimension) => dimension.into_pyobject(py)?.unbind(),
        Answer::Series(series) => Py::new(py, PyHilbertSeries(series))?.into_any(),
        Answer::Points(points) => points
            .into_iter()
            .map(|point| PyTuple::new(py, elements(point)?).map(Bound::unbind))
            .collect::<PyResult<Vec<_>>>()?
            .into_pyobject(py)?
            .unbind(),
    })
}
