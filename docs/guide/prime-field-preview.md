# Prime-field NumPy preview

Install the optional array dependency in a clean environment:

```sh
python -m venv .venv
. .venv/bin/activate
python -m pip install 'zeebra[numpy]'
```

The same wheel works without NumPy for scalar, polynomial, ring and Gröbner calls. The
[Python guide](python.md) covers the full API and its error rules. The wheel workflow builds
ABI3 wheels on Linux x86-64 and macOS arm64, then installs them with Python 3.9,
3.12 or 3.13 and NumPy 1.26 or 2.x. It runs a minimal install separately and
emits a coverage table from the installed-wheel pytest JUnit results. The optional
[SymPy extra](python.md#sympy) is then installed and tested on its own.

## Runnable array workflow

```python
import numpy as np
from zeebra import GF, Poly, field_array_class

F = field_array_class(13)
a = F([[1, 2], [3, 4]])
assert np.asarray(a + F([5, 6])).tolist() == [[6, 8], [8, 10]]
assert int(np.linalg.det(a)) == 11
assert a.null_space().shape == (0, 2)

f = Poly.from_coefficients([1, 2, 3], field=GF(13))  # descending, like galois.Poly
assert f(F([0, 1, 2])).tolist() == [3, 6, 11]
assert f.as_array(order="desc").tolist() == [1, 2, 3]

R = F.ring("x,y")
x, y = R.gens
points = F([[1, 2], [3, 4]])  # one point per row, coordinates on the last axis
assert F.evaluate(x + y, points).tolist() == [3, 7]

# Existing calls still work in the same installation.
assert int(GF(13)(15)) == 2
```

For a galois migration, replace `galois.GF(13)` with `field_array_class(13)` for arrays.
Keep `GF(13)` for Zeebra scalar and polynomial objects. `Poly.from_coefficients` accepts
highest-degree-first coefficients by default, matching `galois.Poly`; the original
`Poly(GF(13), coefficients)` constructor keeps its ascending order. Use `np.asarray(array)`
only when ordinary integer arithmetic is intended.

## Known differences

| Area | Preview behavior |
|---|---|
| Scalar operands | Wrap a scalar as `F(2)` or `GF(13)(2)` for field arithmetic. |
| NumPy operations | Supported arithmetic, folds, matrix calls and array manipulation keep the field. Unsupported mathematical functions such as `np.mean` raise `TypeError`. |
| Matrix shapes | Exact matrix products and linear algebra support one- and two-dimensional operands; batches with three or more dimensions are pending. |
| Polynomials | `Poly` objects use a scalar `GF` field; `as_array()` and array evaluation connect them to `FieldArray`. |
| Fields | This preview focuses on prime fields. Extension arrays and wide prime arrays are separate stages. |
| Transforms and codes | Explicit transform and coding APIs are separate stages; NumPy FFT does not dispatch on field arrays. |

The broader [galois compatibility inventory](galois-compatibility.md) records each operation
and migration rule. A passing test count here is evidence for the tested workload, not a claim
that every galois call is supported.

## Installed-wheel test coverage

The following table is generated from `pytest --junitxml` by
`bindings/python/generate_prime_preview_coverage.py`. CI uploads the XML and table for every
wheel matrix row.

<!-- preview-coverage:start -->
<!-- Generated from pytest JUnit XML by generate_prime_preview_coverage.py. -->
| Tested area | Passed | Skipped | Failed |
|---|---:|---:|---:|
| Array arithmetic | 4 | 1 | 0 |
| Array construction | 4 | 0 | 0 |
| Array reductions | 3 | 1 | 0 |
| Array views and assignment | 4 | 0 | 0 |
| Buffer bridge | 11 | 0 | 0 |
| Exact linear algebra | 3 | 1 | 0 |
| Existing Python API | 102 | 0 | 0 |
| Multivariate rings | 4 | 0 | 0 |
| Optional dependencies | 1 | 0 | 0 |
| Polynomial arrays | 2 | 1 | 0 |
| Polynomial construction | 4 | 1 | 0 |
| Subspaces | 3 | 1 | 0 |
| galois contract | 2 | 0 | 0 |
| **Total** | **147** | **6** | **0** |
<!-- preview-coverage:end -->
