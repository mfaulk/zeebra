# zeebra for Python

The [galois compatibility contract](../../docs/guide/galois-compatibility.md) records the
planned NumPy array API and the existing `GF` calls that retain their meaning.

Gröbner bases and polynomial system solving over prime fields, including the BN254 and BLS12-381
scalar fields, with field elements, univariate polynomials and matrices beside them.

```python
import zeebra

zeebra.solutions(["x", "y"], 13, ["x + y", "x*y - 1"])       # [(5, 8), (8, 5)]
zeebra.groebner_basis(["x", "y"], "BN254", ["x^2 - y", "x*y - 1"], time_limit=60)
zeebra.saturate(["x", "y"], 32003, ["x*y", "x^2 - x"], "x")    # [y, x - 1] as term lists
zeebra.hilbert_series(["x", "y"], 7, ["x^2", "y^2"]).degree()  # 4
zeebra.eliminate(["t", "x", "y"], 7, ["x - t^2", "y - t^3"], ["t"])  # (['x', 'y'], [x^3 - y^2])
zeebra.radical(["x", "y"], 2, ["x^2 + 1", "y^2 + x"])          # [y + 1, x + 1]
zeebra.minimal_primes(["x", "y"], 7, ["x^2 - 1", "y - x"])     # [[y + 1, x + 1], [y - 1, x - 1]]

F = zeebra.GF(13)
x = F.x()
(x**4 - 1).roots()                                             # 1, 5, 8, 12 as elements of GF(13)
zeebra.Matrix(F, [[1, 2], [2, 4]]).kernel()                    # Matrix(GF(13), [[1, 6]])

R = zeebra.PolynomialRing(zeebra.GF(2, 2), ["x", "y"])         # over GF(4) = GF(2)[a]/(a^2+a+1)
a, (x, y) = R.generator, R.gens
R.ideal(x + a * y, y**2 + y + 1).solutions()                   # [(1, a+1), (a+1, a)]
```

Tasks, ideal operations, rings as objects, the field, polynomial and matrix objects, budgets,
exceptions and the fields served are in
[the Python guide](https://github.com/mfaulk/zeebra/blob/main/docs/guide/python.md).

`pip install 'zeebra[sympy]'` adds `zeebra.sympy.groebner`, which takes SymPy polynomials and
returns the reduced basis over a prime field as SymPy `Poly` objects.

The optional NumPy bridge is installed with `pip install 'zeebra[numpy]'`.
`field_array_class(p)` constructs arrays with exact finite-field arithmetic; see
the Python guide for field identity, buffer ownership and error rules.

The [prime-field NumPy preview](https://github.com/mfaulk/zeebra/blob/main/docs/guide/prime-field-preview.md)
has a runnable array, linear algebra and polynomial example, an installed-wheel coverage
table, and a list of known differences from galois.

The [galois 0.4.12 migration guide](https://github.com/mfaulk/zeebra/blob/main/docs/guide/galois-migration-0.4.12.md)
shows constructor changes, extension encodings and coding conventions.

Field arrays also feed `zeebra.LinearCode(generator=G)` or
`zeebra.LinearCode(parity_check=H)` over GF(2) and GF(17), and
`zeebra.ReedSolomon(F, n, k)` over GF(17) and GF(257). Codewords, syndromes,
decoded messages and corrected words stay field arrays. The Python guide gives
the matrix orientation, evaluation points and correction bounds.
`BCHCode(F2, 15, 5, root_field=field_array_class(16), root=2)` exposes the
binary BCH code with two-error correction and explicit root-field conventions.

## Building from a clone

```sh
pip install maturin pytest
cd bindings/python
RUSTC_WRAPPER="" maturin develop   # unoptimized, for the tests; add --release to use it
pytest tests
```

For the small differential suite, use Python 3.12 and install the test-only oracle dependencies
into the same environment after `maturin develop`:

```sh
pip install -r requirements-differential.txt
pytest -q tests/test_differential.py tests/test_import_without_galois.py
```

The seeded cases cover GF(2), GF(7) and GF(101) and also check matrix products with integer
arithmetic modulo each prime. `tests/differential.py` compares residues, shapes and field identity;
it checks dtypes for arrays. The current `Matrix` and scalar objects do not have a NumPy dtype, so
their calls disable that check. Skipped cases mark array broadcasting and dtype selection, which
are not yet exposed. The base import test blocks `galois` in a fresh interpreter to verify that it
remains a test dependency.

The answers in `tests/agreement/` are checked against the Rust API by `tests/python_agreement.rs` at
the repository root, and against this package by `tests/test_zeebra.py`. A `.ms` case is a system
for the solving tasks and a `.ideal` case the arguments of the ideal operations. A `.algebra` case
is the input of the field, polynomial and matrix operations, and `tests/test_algebra.py` holds the
package to its `.algebra.answer`. A `.ring` case names a ring over an extension field and the
arguments of the ideal methods; `tests/runtime_ring.rs` records its `.ring.answer` from the
library's `PolynomialRing`, and `tests/test_rings.py` holds the ring objects to it and to the
`.ideal` answers.

Where Sage is installed, `sage -python tests/sage_agreement.py` (or Sage's own `python` where the
launcher has no `-python`) compares the ideal operations and
the field, polynomial and matrix objects with Sage's own answers, with this package built into
Sage's Python.

`tests/extension_encoding_cases.json` fixes the integer and polynomial representations of
GF(4), two presentations of GF(256), and GF(3^5). `test_extension_encoding.py` checks Zeebra
against those cases and, when the optional `galois==0.4.12` reference is installed, checks it too.
The [encoding guide](../../docs/guide/extension-field-encoding.md) explains defaults and field
identity.
