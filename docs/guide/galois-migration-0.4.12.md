# Moving from galois 0.4.12 to Zeebra 0.4.0 alpha

This guide targets `galois==0.4.12` and the Zeebra 0.4.0 alpha Python API.
Install the NumPy extra for array work:

```sh
python -m pip install 'zeebra[numpy]'
```

The [operation inventory](galois-compatibility.md) links supported rows to passing
installed-wheel tests. The [prime-field preview](prime-field-preview.md) gives the wheel
matrix and its generated test counts. The examples below run in CI from this page.

## When an import change is enough

A small scalar calculation that only constructs `GF(p)` values, uses their arithmetic and
converts the result with `int()` can change `from galois import GF` to
`from zeebra import GF`. The object types differ, so do not rely on class identity or NumPy
behavior in this case.

```python
from zeebra import GF
F = GF(13)
assert int(F(5) + F(9)) == 1
```

For NumPy arrays, use `field_array_class(p)` in place of `galois.GF(p)` and construct
values with the returned class. This requires changing the field-construction line.
Arithmetic operands must belong to the same Zeebra class; wrap scalar operands as `F(2)`.

```python
import numpy as np
from zeebra import field_array_class
F = field_array_class(13)
a = F([[1, 2], [3, 4]])
assert np.asarray(a + F([2, 3])).tolist() == [[3, 5], [5, 7]]
assert int(np.linalg.det(a)) == 11
assert a.null_space().shape == (0, 2)
```

## Polynomials and extension-field representation

`galois.Poly` takes descending coefficients; `Zeebra.Poly(GF, coefficients)` retains its
older ascending constructor. Use `Poly.from_coefficients(..., field=GF)` for descending
input, and `as_array(order="desc")` on output. Extension arrays encode
`c0 + c1*p + ...` as the integer with those base-`p` digits, constant coefficient first.
The field's modulus and generator name are part of its identity; carry both across a
migration boundary. A default GF(16) uses `x^4 + x + 1`, so encoded `2` is `x`.

```python
from zeebra import GF, Poly, field_array_class
F13 = field_array_class(13)
f = Poly.from_coefficients([1, 0, 2], field=GF(13))
assert f(F13([0, 1])).tolist() == [2, 3]
assert f.as_array(order="desc").tolist() == [1, 0, 2]
K = GF(2, 4)
F16 = field_array_class(K)
coordinates = field_array_class(2)([[0, 1, 0, 0], [1, 1, 0, 0]])
assert F16.FromVector(coordinates).tolist() == [2, 3]
assert F16.Vector(F16([2, 3])).tolist() == coordinates.tolist()
```

`Poly(GF(p, k), ...)` supports extension arithmetic, array interpolation, roots and
factorization with [documented search limits](python.md). Scalar `Matrix` and
`FieldElement` objects remain prime-field APIs; exact extension matrices use field arrays.

## Transforms and coding conventions

Zeebra's `ntt` and `intt` are explicit finite-field calls. Match the primitive root and
normalization before comparing with another transform. `np.fft.fft` remains NumPy's
floating-point interface.

```python
from zeebra import field_array_class, ntt, intt, finite_convolve
F = field_array_class(17)
a = F([1, 2, 3, 4])
assert intt(ntt(a)).tolist() == a.tolist()
assert finite_convolve(F([1, 2, 3]), F([4, 5])).tolist() == [4, 13, 5, 15]
```

`ReedSolomon(F, n, k)` evaluates ascending message coefficients at
`1, root, ..., root^(n-1)`. `BCHCode(F, n, designed_distance)` multiplies an ascending
message polynomial by its generator; its default encoding is not systematic. Word index
zero is the constant coefficient. The BCH root lives in an explicitly chosen extension
field, and syndromes use that field. `galois.BCH(n, k)` defaults to systematic encoding and
descending words: compare with `galois.BCH(..., systematic=False)` and reverse message
and codeword arrays at that boundary.

```python
from zeebra import BCHCode, ReedSolomon, field_array_class
F17 = field_array_class(17)
rs = ReedSolomon(F17, 8, 4)
message = F17([1, 2, 3, 4])
assert rs.decode(rs.encode(message)).message.tolist() == message.tolist()
F2 = field_array_class(2)
bch = BCHCode(F2, 15, 5, root_field=field_array_class(16), root=2)
binary_message = F2([1, 0, 1, 1, 0, 0, 1])
word = bch.encode(binary_message)
received = word.copy()
received[3] = F2(1 - int(received[3]))
assert bch.decode(received).message.tolist() == binary_message.tolist()
```

## Compatibility status

- **Supported and tested:** construction, field-preserving views, arithmetic, folds,
  one- and two-dimensional exact matrix operations, polynomial array conversion and the
  existing scalar and ring calls. Each `supported` row in the
  [inventory](galois-compatibility.md) links a passing test and is checked against the
  installed-wheel JUnit result in CI.
- **Partially supported:** arbitrary named wide primes are lossless but unnamed wide
  primes are unavailable; matrix batches above two dimensions, some polynomial
  constructors, code `H` properties and NumPy FFT dispatch are not implemented.
  Extension factor and root searches have explicit limits. The inventory marks these rows.
- **Deliberately different:** `GF(p)` remains Zeebra's scalar descriptor, the legacy
  `Poly(GF, coefficients)` constructor is ascending, and BCH encoding is ascending and
  non-systematic. These differences preserve existing callers.
- **Untested combinations:** this report does not claim every qLDPC workflow, wide-field
  matrix workload, or large BCH parameter set. The CI wheel matrix covers the listed
  Python, NumPy and OS combinations; the [qLDPC fixture](qldpc-migration-check.md)
  covers one pinned classical-code path.

A one-line `galois` import replacement in unmodified qLDPC fails at its
`galois.FieldArray` type reference. Its `GF2` and class-identity uses also need an adapter;
`ClassicalCode(zeebra_array, field=2)` converts the input back to galois internally.
The pinned [qLDPC migration check](qldpc-migration-check.md) records the extracted
parity-check workflow and its limits.

Performance is reported separately in the [laptop comparison](https://github.com/mfaulk/zeebra/issues/2690)
and the [P620 issue](https://github.com/mfaulk/zeebra/issues/2691). Neither timing source changes the functional compatibility
status in this guide.
