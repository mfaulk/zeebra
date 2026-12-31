# Python

For the pinned galois API inventory and migration decisions, see
[galois compatibility](galois-compatibility.md).

The `zeebra` Python package computes Gröbner bases, solves polynomial systems and operates on ideals
over prime fields, in process and without writing Rust. It also has
[field elements, univariate polynomials and matrices](#elements-polynomials-and-matrices), and
[polynomial rings as objects](#rings-as-objects), which also serve `GF(p^k)`. It lives in `bindings/python`, a separate crate built with
PyO3, so the core crate gains no dependency.

For a clean install and a runnable NumPy workflow, see the
[prime-field preview](prime-field-preview.md).
For users moving from galois 0.4.12, see the
[versioned migration guide](galois-migration-0.4.12.md).

An opt-in [qLDPC classical-code migration check](qldpc-migration-check.md) compares a pinned
downstream workflow with the unmodified galois baseline and records the class-identity gaps.

## Installing

```sh
pip install zeebra
```

For a local Zeebra/galois comparison after installing the Python test dependencies, run
`PYTHONPATH=bindings/python/python python bindings/python/benchmarks/compare_galois.py --profile laptop`.
The [benchmark README](../../bindings/python/benchmarks/README.md) shows how to save raw JSON
samples and a Markdown report, and describes the larger workstation profile. Import, conversion,
first call and warmed operations are recorded separately; unsupported cases have no timing claim.

### Field array construction

Install `zeebra[numpy]` to construct NumPy arrays tagged with a finite field:

```python
import numpy as np
from zeebra import field_array_class

F = field_array_class(13)
values = F([[1, 2], [3, 4]])
assert isinstance(values, F)
assert np.asarray(values).tolist() == [[1, 2], [3, 4]]
assert field_array_class(256) is field_array_class(2, 8)
```

The factory accepts a field order, a `(characteristic, degree)` pair as two arguments, or an
existing `GF` object. Equivalent specifications return the same class. `modulus=` takes ascending
coefficients for an extension field. The class exposes `characteristic`, `degree`, `order`,
`is_prime_field`, `is_extension_field`, and supported `dtypes`. It accepts a scalar, list, or
integer ndarray and provides `Zeros`, `Ones`, `Random(seed=...)`, `Identity`, and `Range`.

Entries must already be in `[0, order)`; construction does not reduce them. Validation happens
before conversion to the storage dtype. The default uses the smallest unsigned integer dtype
that holds every residue, or object dtype for very wide orders. `np.asarray(values)` gives the raw
integer residues; arithmetic on those raw values is ordinary integer arithmetic. Field array
arithmetic and field-preserving indexing are added in later stages. The existing `GF(13)(14)`
scalar constructor still reduces to 1.

Integer indexing returns a zero-dimensional field array. Basic slices, reversed strides,
`reshape`, and transpose share storage; advanced integer and boolean indexing, `copy`, `stack`,
and `concatenate` make independent arrays. Assignment checks every entry and field identity before
writing. `np.asarray(values)` and `values.view(np.ndarray)` expose an integer view that shares
storage and bypasses validation when written to; convert it back with `F(raw)` to validate it.
NumPy functions without a field-aware implementation raise `TypeError` while array operations
are being added.

Prime-field arrays support NumPy `add`, `subtract`, `multiply`, division, negation, reciprocal,
power, and comparisons with broadcasting. Arithmetic operands must be field arrays of the same
class or `FieldElement` values of that field; use `F(2)` or `GF(13)(2)` rather than a bare integer
for arithmetic. Exponents are ordinary signed integers or integer ndarrays, not field elements.
Comparisons with integer arrays use residue ordering and return boolean ndarrays. Unsupported
ufuncs raise `TypeError`.

An arithmetic `out=` must be a writable array of the same field and result shape. Inputs are
copied into native buffers before writing `out`, so overlapping and strided views use the values
they held at call entry. With `where=mask`, false positions in `out` stay unchanged; without
`out`, false positions are zero (or `False` for comparisons). A masked-off zero divisor does not
raise. Core arithmetic uses one bulk Rust call per NumPy ufunc and does not construct a Python
`FieldElement` for each array entry.

Extension-field arrays use the same defaults as `GF`: `field_array_class(256)` and
`field_array_class(2, 8)` are one class, with the same polynomial modulus. Class attributes
`characteristic`, `degree`, `order`, `modulus`, and `field` describe the representation. An
encoded value `c0 + c1*p + ...` stores the extension coordinates with the constant coefficient
first, as specified in the [extension encoding contract](extension-field-encoding.md).
`F.Vector(values)` returns a prime-field array with a final coordinate axis of length `degree`;
`F.FromVector(coordinates)` reverses that conversion. Arithmetic, broadcasting, powers, sums,
products, cumulative reductions, trace, norm and minimal polynomials use the existing ring's
Rust extension arithmetic. `F.Trace(values)` and `F.Norm(values)` return arrays over the prime
subfield; `F.MinimalPolynomial(encoded)` returns a prime-field `Poly`. Extension degrees 2 through
8 are supported where the runtime field constructor accepts the modulus. Distinct moduli or
generator names identify distinct fields and cannot be mixed in one operation. This path invokes
the ring's scalar arithmetic per entry and does not yet have the prime-array bulk slice kernel.

`@` and `np.dot` support field vectors and matrices with one or two dimensions, including
rectangular products. `np.linalg.matrix_rank`, `det`, `inv`, `solve`, and `matrix_power` use exact
Rust matrix operations. `solve` takes a vector or a matrix of right-hand sides and requires a
square nonsingular coefficient matrix; it raises `np.linalg.LinAlgError` when singular. This is
stricter than `Matrix.solve`, which can return one solution of a rectangular system. Determinants
and dot products preserve the field as zero-dimensional arrays; rank is a Python integer.
Zero-sized matrices follow the usual identities, including determinant one for a 0 by 0 matrix.
Matrix batches with three or more dimensions are not yet supported. A matrix product can write
to a same-field `out` array; it snapshots both operands before writing overlapping output.

For a two-dimensional field array, `row_reduce()` returns RREF with the original shape and zero
rows at the bottom. Each pivot is one, pivot columns are zero elsewhere, and pivots move right
down the rows. `row_space()` returns its nonzero rows as basis vectors in the column coordinate
space. `column_space()` returns basis vectors as rows in the row coordinate space.
`null_space()` returns right-kernel basis vectors as rows, so `H @ H.null_space().T` is zero;
`left_null_space()` returns left-kernel basis vectors as rows, so
`H.left_null_space() @ H` is zero. An empty basis has shape `(0, ambient_dimension)`.
These matrix and subspace calls also work for supported extension arrays. They use exact
Rust-backed ring coefficient operations, with one scalar ring call per elimination step.

`Poly(GF(p, k), coefficients)` uses the same ascending coefficient order as prime-field
`Poly`; `Poly.from_coefficients(..., field=GF(p, k))` accepts descending order by default.
`as_array`, array evaluation, `Poly.interpolate_arrays`, roots and factorization preserve the
chosen extension modulus and generator name. Roots enumerate at most 65,536 field values;
factorization tries at most 100,000 monic candidates, raising `UnsupportedError` beyond those
limits. This extension polynomial path supports arithmetic, division, powers, roots and
factorization. Other scalar `Poly` methods remain prime-field only.

For a binary parity-check matrix, a generator matrix is its right null-space basis:

```python
from zeebra import field_array_class

F2 = field_array_class(2)
H = F2([[1, 1, 0, 0], [0, 1, 1, 1]])
G = H.null_space()
assert (H @ G.T).shape == (2, 2)
assert (H @ G.T).tolist() == [[0, 0], [0, 0]]
```

`np.sum`, `np.prod`, `np.cumsum`, and `np.cumprod` use modular folds, as do the matching
`np.add` and `np.multiply` `reduce` and `accumulate` methods. Reductions accept negative and
multiple axes, `keepdims`, `initial`, boolean `where`, and same-field `out`. An empty sum is zero
and an empty product is one. Cumulative operations accept an axis and `out`; axis `None` flattens
the input. Results retain the field array class, including zero-dimensional results. Safe
metadata and boolean queries such as `np.shape`, `np.any`, and `np.count_nonzero` remain available.
Unsupported mathematical NumPy functions, such as `np.mean`, raise `TypeError` rather than
returning an integer or floating-point answer.
Field classes also construct multivariate rings and evaluate ring elements over a batch of
points:

```python
F = field_array_class(7)
R = F.ring("x,y")
x, y = R.gens
grid = F(np.stack(np.meshgrid(np.arange(7), np.arange(7), indexing="ij"), axis=-1))
values = F.evaluate(x*x + 3*x*y + y + 1, grid)
assert values.shape == (7, 7)
assert int(values[2, 4]) == int((x*x + 3*x*y + y + 1)(2, 4))
```

The last axis of `points` has one coordinate per ring variable; every preceding axis is a batch
axis. Empty and strided batches work. The polynomial and points must use the class's field,
including the extension modulus and generator name. Values in extension-field arrays are encoded
in base `p`, with the constant coefficient first, as in the field-array encoding contract.
`F.ring` uses the existing `PolynomialRing` API: prime fields through `2^31 - 1` support up to
14 variables; named prime fields and extension fields support up to 10. Batch evaluation uses
the ring's scalar evaluator for each point.

### Linear and Reed-Solomon codes

`LinearCode(generator=G)` reads each row of `G` as a length-`n` generator word;
`LinearCode(parity_check=H)` reads each row of `H` as a parity equation. Both
matrices have `n` columns. `generator` has shape `(k, n)` and `parity_check`
has shape `(n-k, n)`. Dependent rows are reduced to an independent basis.
`encode(message)` multiplies a length-`k` row vector by the generator, and
`encode(message, systematic=True)` places the message at `information_set`.
`syndrome(word)` returns the parity-check matrix times the word. The current
binding supports `GF(2)` and `GF(17)`; `decode` uses a bounded syndrome table
(`budget=100000` by default), so larger tables raise `CodeError`.

```python
from zeebra import LinearCode, ReedSolomon, field_array_class

F2 = field_array_class(2)
H = F2([[1, 1, 0, 1], [0, 1, 1, 1]])
code = LinearCode(parity_check=H)
word = code.encode(F2([1, 0]))
assert code.syndrome(word).tolist() == [0, 0]

F17 = field_array_class(17)
rs = ReedSolomon(F17, 8, 4)
message = F17([1, 2, 3, 4])
word = rs.encode(message)
assert rs.decode(word).message.tolist() == message.tolist()
```

`ReedSolomon(F, n, k)` uses the points `1, root, ..., root^(n-1)` in that
order, with a primitive `n`th root. By default it derives the root from 3;
pass `root=` to select another valid root. `encode` interprets the message as
ascending polynomial coefficients, while `systematic=True` interprets them
as values at the first `k` points. The latter has the message as the first
`k` codeword symbols. `syndromes` returns the last `n-k` coefficients of the
interpolated received word. `decode` corrects at most `floor((n-k)/2)` unknown
symbol errors; `recover_erasures` fills up to `n-k` known positions, ignoring
their placeholder values. Both return `Correction(codeword, message,
error_positions)`. Invalid shapes and fields raise `InputError`; unsuccessful
correction raises `CodeError`. A received word beyond the correction bound
has no guaranteed original message even if it happens to lie near a different
codeword. Current binding support is `GF(17)` and `GF(257)`, with power-of-two
`n` dividing `p-1`.

`BCHCode(F, n, designed_distance, root_field=E, root=..., offset=1)` has symbols in
the prime field `F` and its prescribed roots in `E`. `E` must have the same
characteristic. The binding supports binary symbols with roots in the default
GF(16), GF(32), GF(256), or GF(256) with the AES modulus
`[1, 1, 0, 1, 1, 0, 0, 0, 1]`; it also supports GF(7) symbols with roots in
GF(7). The binary default picks the smallest supported root field whose
multiplicative order is divisible by `n`. A supplied `root` must have exact
order `n` in that field. An unrecognized extension modulus is an `InputError`.

```python
from zeebra import BCHCode, field_array_class

F2 = field_array_class(2)
code = BCHCode(F2, 15, 5, root_field=field_array_class(16), root=2)
message = F2([1, 0, 1, 1, 0, 0, 1])
word = code.encode(message)
received = word.copy()
received[3] = F2(1 - int(received[3]))
received[11] = F2(1 - int(received[11]))
assert code.decode(received).message.tolist() == message.tolist()
```

`generator_polynomial` is monic with ascending coefficients. `encode` multiplies
the ascending message polynomial by it, so the word is not systematic. Word
positions are coefficient indices, starting at the constant term. `syndromes`
returns a root-field array of `designed_distance - 1` evaluations at
`root^offset, ..., root^(offset+designed_distance-2)`. `decode` returns the
same `Correction` shape as Reed-Solomon and corrects at most
`floor((designed_distance - 1)/2)` unknown symbol errors. An uncorrectable
received word raises `CodeError`; beyond the radius, the original message is
not guaranteed. `BchCode` is an alias of `BCHCode`.

For comparison, `galois.BCH(15, 7)` defaults to systematic encoding and uses
descending polynomial coefficients and codeword positions. Match this example
with `galois.BCH(15, 7, systematic=False)` and reverse the message and word
arrays at that boundary. `galois.BCH` takes `k` as its second argument;
Zeebra takes the designed distance and reports the resulting `dimension`.

### Exact finite-field transforms

`ntt(values, axis=-1, root=None)` evaluates polynomial coefficients at `1, root, ...,
root^(n-1)` in that order. `intt` reverses it, including the factor `1/n`; neither uses
floating-point arithmetic. The root must have exact order `n`. When omitted, the binding uses
the documented primitive generator 3 to derive it. The Python binding currently supports prime
fields 17, 257 and 998244353 at positive power-of-two lengths dividing `p - 1`. It rejects
unsupported fields, lengths and roots explicitly. Strided inputs and any axis are accepted; the
output is an independent field array.

```python
from zeebra import field_array_class, ntt, intt, finite_convolve

F = field_array_class(17)
coefficients = F([1, 2, 3, 4])
assert intt(ntt(coefficients)).tolist() == coefficients.tolist()
assert finite_convolve(F([1, 2, 3]), F([4, 5])).tolist() == [4, 13, 5, 15]
```

`finite_convolve` returns the full coefficient product with length `len(a) + len(b) - 1`, or an
empty array if either input is empty. It calls the existing Rust polynomial multiplication
dispatcher, which selects schoolbook, Karatsuba or transform routes as appropriate. `ntt` and
`intt` call the existing Rust FFT domain and evaluation/interpolation functions. NumPy's
`np.fft.fft` remains a floating-point API and is not dispatched on field arrays.

The existing named wide prime fields (`Goldilocks`, `BN254`, and `BLS12-381`) also have array
classes when passed as `GF` objects: `field_array_class(GF("BN254"))`. `Goldilocks` uses
`uint64` storage; `BN254` and `BLS12-381` use NumPy object storage, so Python integers round
trip beyond the signed and unsigned 64-bit limits.
Construction checks every value before storage; exporting with `np.asarray(array)` exposes those
integers without narrowing, and pickling preserves the field descriptor and values. Specify
`dtype=object` explicitly when exchanging data with code that otherwise chooses fixed-width
integers. A fixed-width dtype is rejected if it cannot hold every residue in the field. Copying
object arrays copies references to immutable integers and incurs Python object overhead;
arithmetic in this lane uses exact Python integers and is slower than the native small-prime
slice lane. Arbitrary unnamed primes above `2^31 - 1` are not accepted by `GF` or the array
factory; select a supported named field explicitly.

### NumPy buffer bridge

Install the optional NumPy support with `pip install 'zeebra[numpy]'`. The internal
`zeebra._native.buffer_roundtrip(array, out=None)` probe accepts native-endian `int8`, `int16`,
`int32`, `int64`, `uint8`, `uint16`, `uint32` and `uint64` NumPy arrays. It returns an independent
array of the same shape and dtype; with `out`, it writes to and returns that array. This is a
bridge contract for the later `FieldArray` API, not finite-field arithmetic.

An aligned C-contiguous input is borrowed while the GIL is held, then copied into Rust-owned
storage before any output is written. Sliced or unaligned input is first copied by NumPy to
aligned C-contiguous storage. A read-only input is accepted. The output write occurs after the
input borrow ends, so overlapping input and output views are safe. Byte-swapped, float, bool and
object dtypes are rejected, as are wrong output shape or dtype and read-only output.

The bridge uses NumPy's C API through `rust-numpy`. The base package does not import NumPy, and
the wheel remains `abi3-py39` for CPython 3.9 and newer. PyO3's generic `PyBuffer` is unavailable
at that abi3 floor, so this bridge uses NumPy-specific borrowing without changing wheel coverage.

[PyPI](https://pypi.org/project/zeebra/) has wheels for Linux x86-64 (glibc 2.28 or newer) and macOS
arm64. The first release is a pre-release, `0.4.0a1`; once a stable release exists, `pip` needs
`--pre` to pick a pre-release. On other platforms, build a wheel from a clone, with Rust 1.91 or
newer:

```sh
pip install maturin
cd bindings/python
RUSTC_WRAPPER="" maturin build --release --out dist
pip install dist/zeebra-*.whl
```

`RUSTC_WRAPPER=""` is needed because maturin does not accept the empty `rustc-wrapper` in this
repository's `.cargo/config.toml`. The wheel is abi3: one per platform serves CPython 3.9 and newer.
The `Python wheels` workflow builds Linux x86-64 and macOS arm64 wheels nightly and on a version tag,
and attaches them to its run. It uploads them to PyPI only when dispatched by hand from `main` with
`publish` ticked. Bump the version in `bindings/python/Cargo.toml` first, because PyPI accepts each
version once.

On x86-64 a wheel built as above targets x86-64-v3 (AVX2), the repository's floor. The workflow's
wheels set `RUSTFLAGS=""` and run on any x86-64 machine.

## Solving

```python
import zeebra

zeebra.solutions(["x", "y"], 13, ["x + y", "x*y - 1"])
# [(5, 8), (8, 5)]

variables = ["x", "y", "z"]
system = ["x^2 + y*z - 3", "y^2 - x*z + 1", "z^2 + x*y - 2*x + 5"]
basis = zeebra.groebner_basis(variables, "BN254", system, time_limit=60)
basis[0][0]
# (1, (0, 0, 2)), the leading term z^2
```

Every task takes the variables (greatest first), the field, and the generators as strings.

| Function | Returns |
|---|---|
| `groebner_basis` | The reduced basis under grevlex |
| `lex_basis` | The reduced lex basis, by FGLM. Needs a zero-dimensional ideal |
| `eliminant` | The polynomial in the last variable that generates the elimination ideal |
| `solutions` | Every point over `GF(p)`, sorted |
| `one_solution` | One point over `GF(p)`, or `None` |

A polynomial is a list of `(coefficient, exponents)` terms, leading term first, and a point is a
tuple. Coefficients and coordinates are plain integers in `[0, p)`. The zero polynomial is the empty
list. A basis is sorted by increasing leading monomial. Every answer is exact.

Generators use the [command line](cli.md)'s grammar: integer coefficients of any size, `*` and `^`,
no parentheses. `**` is accepted for `^`. A polynomial in the returned form, a list of terms, is
accepted wherever a string is, so one function's basis is another's input. `parse_msolve` reads an msolve-format file into the
arguments of any task:

```python
zeebra.groebner_basis(*zeebra.parse_msolve(open("system.ms").read()))
```

## Ideal operations

```python
import zeebra

ring = ["x", "y"], 32003
ideal = ["x*y", "x^2 - x"]           # the line x = 0 and the point (1, 0)

zeebra.saturate(*ring, ideal, "x")   # the point: [y, x - 1]
# [[(1, (0, 1))], [(1, (1, 0)), (32002, (0, 0))]]
zeebra.krull_dimension(*ring, ideal)
# 1
zeebra.normal_form(*ring, "x^2*y + y + 3", zeebra.groebner_basis(*ring, ideal))
# [(1, (0, 1)), (3, (0, 0))], which is y + 3
```

Each takes the variables and the field as the solving tasks do. Everything is under grevlex.

| Function | Returns |
|---|---|
| `saturate(variables, field, system, by)` | The reduced basis of `I : by^∞`, every `f` with `by^k * f` in `I` for some `k`. It removes the components on which `by` vanishes |
| `ideal_quotient(variables, field, system, by)` | The reduced basis of `I : by`, every `f` with `by * f` in `I` |
| `intersect(variables, field, first, second)` | The reduced basis of the intersection of the two ideals |
| `krull_dimension(variables, field, system)` | The Krull dimension of the quotient ring: `0` for finitely many points over the algebraic closure, the number of variables for the zero ideal, `None` for the unit ideal |
| `classify_ideal(variables, field, system)` | `"unit"`, `"zero_dimensional"` or `"positive_dimensional"` |
| `hilbert_series(variables, field, system, affine=False)` | A `HilbertSeries` |
| `normal_form(variables, field, polynomial, divisors)` | The remainder of `polynomial` on division by `divisors` |
| `is_groebner_basis(variables, field, polynomials)` | Whether the polynomials are a Gröbner basis of the ideal they generate, by Buchberger's criterion |
| `eliminate(variables, field, system, eliminated)` | `(remaining, basis)`: the variables not named in `eliminated`, and the reduced basis of the elimination ideal in the ring of those variables |
| `ideal_contains(variables, field, system, polynomial)` | Whether `polynomial` is in `I` |
| `radical_contains(variables, field, system, polynomial)` | Whether a power of `polynomial` is in `I`: whether it vanishes on the variety over the algebraic closure |
| `is_subideal(variables, field, first, second)` | Whether the first ideal is inside the second |
| `ideals_equal(variables, field, first, second)` | Whether the two lists generate the same ideal |
| `is_proper(variables, field, system)` | Whether `I` is not the whole ring: whether the system has a solution over the algebraic closure |
| `ideal_sum(variables, field, first, second)` | The reduced basis of `I + J` |
| `ideal_product(variables, field, first, second)` | The reduced basis of `I * J` |
| `ideal_power(variables, field, system, exponent)` | The reduced basis of `I^exponent`. `I^0` is the unit ideal |
| `radical(variables, field, system)` | The reduced basis of the radical of a zero-dimensional ideal |
| `is_radical(variables, field, system)` | Whether a zero-dimensional ideal is its own radical |
| `primary_decomposition(variables, field, system)` | The primary components of a zero-dimensional ideal, a list of `PrimaryComponent` |
| `minimal_primes(variables, field, system)` | The minimal primes of a zero-dimensional ideal, each as its reduced basis |

`by` is one polynomial. All but `normal_form` and `is_groebner_basis` compute a Gröbner basis and
take the [budgets](#budgets). Those two use the polynomials as given and take no
budget. Against a Gröbner basis the normal form is the unique representative modulo the ideal, and
empty exactly for a member; against any other divisors it depends on their order.
`is_groebner_basis` reduces every S-polynomial, which costs more than computing the basis.

These are the Rust functions of the same names ([grobner-bases.md](grobner-bases.md)), with a Gröbner basis
computed first where the Rust function takes one. `radical` and `is_radical` are
`radical_zero_dimensional` and `is_radical_zero_dimensional`, and `primary_decomposition` and
`minimal_primes` are `primary_decomposition_zero_dimensional` and
`minimal_primes_zero_dimensional`. `saturate_by_variable` has no Python name: `saturate` by that
variable is the same ideal.

### Elimination

```python
ring = ["t", "x", "y"], 32003
remaining, basis = zeebra.eliminate(*ring, ["x - t^2", "y - t^3"], ["t"])
# (['x', 'y'], [[(1, (3, 0)), (32002, (0, 2))]]): the cusp x^3 - y^2, in the ring of x and y
zeebra.krull_dimension(remaining, 32003, basis)
# 1
```

`eliminated` is a list of variable names, in any order. The variables that remain keep their order,
and each exponent tuple of the basis has one entry for each of them, so the pair is the ring and
the system of a further call. Eliminating every variable leaves `[]` and a basis that is the
constant 1 for the unit ideal and empty for any other. The basis of the zero ideal is empty.

### Membership and arithmetic

```python
ring = ["x", "y"], 32003
zeebra.ideal_contains(*ring, ["x*y - 1", "y^2 - 1"], "x - y")    # True
zeebra.radical_contains(*ring, ["x^2", "y^3"], "x + y")          # True: (x + y)^4 is in it
zeebra.ideal_contains(*ring, ["x^2", "y^3"], "x + y")            # False
zeebra.ideal_product(*ring, ["x", "y"], ["x"])                   # <x*y, x^2>
zeebra.intersect(*ring, ["x", "y"], ["x"])                       # <x>, which is larger
```

`ideal_contains` computes the basis on every call. To test many polynomials against one ideal,
pass them together as the first argument of `is_subideal`. `radical_contains` does not compute the
radical, and serves an ideal of any dimension.

### The radical

```python
ring = ["x", "y"], 2
fat = ["x^2 + 1", "y^2 + x"]         # the point (1, 1), four times over
zeebra.radical(*ring, fat)           # [y + 1, x + 1]
zeebra.is_radical(*ring, fat)        # False
```

The radical is the ideal of the points of the variety over the algebraic closure, each counted
once. It is computed for a **zero-dimensional** ideal only; any other, the zero ideal included,
raises `PositiveDimensionalError`. The unit ideal is its own radical. The answer is exact in every
characteristic, 2 included.

Both functions take the [budgets](#budgets) and three limits of their own:

| Keyword | Bounds |
|---|---|
| `max_quotient_dimension` | The number of points with multiplicity, which is `hilbert_series(...).degree()`. Default 128 |
| `max_workspace_bytes` | The memory of one variable's minimal polynomial. Default 256 MiB |
| `max_work_units` | The field operations of one variable's minimal polynomial. Default 10^8 |

The cost grows as the square of that dimension in memory and its cube in time, for each variable.
Each minimal polynomial also has the `time_limit`, or 30 seconds where none is given. A limit that
runs out raises `BudgetExceeded` with `limit` set to its keyword.

### Primary decomposition and minimal primes

```python
ring = ["x", "y"], 32003
ideal = ["x^3 - x^2", "y^2 - x"]     # the origin four times over, and the points (1, 1), (1, -1)
for c in zeebra.primary_decomposition(*ring, ideal):
    print(c.prime, c.multiplicity, c.residue_degree)
# [[(1, (0, 1))], [(1, (1, 0))]] 4 1                                       <y, x>
# [[(1, (0, 1)), (1, (0, 0))], [(1, (1, 0)), (32002, (0, 0))]] 1 1         <y + 1, x - 1>
# [[(1, (0, 1)), (32002, (0, 0))], [(1, (1, 0)), (32002, (0, 0))]] 1 1     <y - 1, x - 1>
zeebra.minimal_primes(*ring, ideal)  # those three primes, in that order
```

`primary_decomposition` writes a **zero-dimensional** ideal as the intersection of primary ideals,
one for each of its associated primes. It returns a list of `PrimaryComponent`, a named tuple:

| Field | |
|---|---|
| `primary` | The reduced basis of the primary ideal `Q` |
| `prime` | The reduced basis of its prime `P`, the radical of `Q`, which is a maximal ideal |
| `multiplicity` | The dimension of the quotient by `Q`: the points of `V(Q)` over the algebraic closure, counted with multiplicity. Over the components these sum to `hilbert_series(...).degree()` |
| `residue_degree` | The degree of the residue field over `GF(p)`, the dimension of the quotient by `P`: the number of points of `V(Q)` over the algebraic closure, which are conjugate. It divides `multiplicity` |

`minimal_primes` returns the primes alone, computed from the radical. For a zero-dimensional ideal
they are the associated primes: there is no embedded one, and the decomposition is unique. Both
answers are sorted by residue degree and then by the primes, and `minimal_primes` lists the primes
of the components in the components' order. The unit ideal has no component. Any other ideal that
is not zero-dimensional, the zero ideal included, raises `PositiveDimensionalError`.

**The answer does not depend on chance, and no seed is taken.** The ideal is split on elements
drawn at random, from the operating system's source: first linear forms, in search of one whose
minimal polynomial has one irreducible factor for each prime, and then, over a small field where
no form need separate the points, variables and random elements of the quotient ring. Every
component is certified primary before it is returned, so the draws change the route and the time
and never the components. The route itself (`PrimaryRoute` in Rust) is not returned: it is the one
part of the Rust answer that differs from call to call. The field is never extended.

Both functions take the [budgets](#budgets), [the radical's three limits](#the-radical), which
apply to each piece's minimal polynomials, and two of their own:

| Keyword | Bounds |
|---|---|
| `max_form_draws` | The linear forms tried before the ideal is split recursively. Default 4. `0` splits recursively at once |
| `max_element_draws` | The random elements tried on one piece that no variable splits. Default 64. `0` refuses such a piece at once |

Each element draw splits such a piece at least half the time, so running out of
`max_element_draws` means the limit was set low. It raises `BudgetExceeded` with `limit` set to
`"max_element_draws"`, and no partial decomposition is returned. `max_form_draws` never raises.

### Hilbert series

```python
cubic = ["x*z - y^2", "y*w - z^2", "x*w - y*z"]      # the twisted cubic
series = zeebra.hilbert_series(["x", "y", "z", "w"], 32003, cubic)
str(series)                    # '(1 + 2*t) / (1 - t)^2'
series.dimension()             # 2: a curve in projective space
series.degree()                # 3
series.hilbert_polynomial()    # [Fraction(1, 1), Fraction(3, 1)], which is 3*d + 1
series.values(3)               # [1, 4, 7, 10]
```

`hilbert_series` is the series of the quotient by the ideal's leading terms under grevlex. For a
homogeneous ideal that is the Hilbert series of the quotient ring. For any other ideal it counts
the standard monomials degree by degree, and `dimension()` is still the Krull dimension.

`affine=True` gives the affine Hilbert series, for an ideal that need not be homogeneous:

```python
points = ["x^2 - y", "y^3 - 1"]                     # six points
affine = zeebra.hilbert_series(["x", "y"], 32003, points, affine=True)
affine.values(4)               # [1, 3, 5, 6, 6]
affine.hilbert_polynomial()    # [Fraction(6, 1)]
affine.degree()                # 6
affine.dimension()             # 1: the affine dimension, 0, plus one
```

Its `function(d)` counts the standard monomials of degree **at most** `d`. It is the series of the
ideal's homogenization, in one more variable, so `variables` is one more than the ring's,
`degree()` is the degree of the projective closure of the variety, the Hilbert polynomial has the
degree of the Krull dimension, and `dimension()` is the Krull dimension **plus one**.

| `HilbertSeries` | |
|---|---|
| `numerator`, `variables` | The series as stored: `numerator(t) / (1 - t)^variables`, coefficients lowest degree first |
| `function(d)`, `values(up_to)` | The Hilbert function at `d`, and at `0, ..., up_to` |
| `ideal_dimension(d)` | The dimension of the ideal's own piece of degree `d` |
| `reduced()` | `(numerator, pole_order)` with the common powers of `1 - t` cancelled |
| `dimension()` | The Krull dimension of the quotient ring, `None` for the unit ideal |
| `degree()` | The reduced numerator at 1. For a zero-dimensional ideal, the number of points over the algebraic closure with multiplicity |
| `hilbert_polynomial()` | Its coefficients as `fractions.Fraction`, lowest degree first; empty for zero |
| `index_of_regularity()` | The least degree from which the function is the polynomial |

`str` gives the reduced form, and two series are equal when their stored forms are. The values are
Python integers, counted in 128 bits: one that does not fit raises `UnsupportedError`, and a
request for more than a million values raises `BudgetExceeded`.

## Rings as objects

The functions above take the variables, the field and the generators as strings on every call.
`PolynomialRing` names them once, and gives elements with Python's operators and ideals with the
operations as methods.

```python
from zeebra import GF, PolynomialRing

R = PolynomialRing(GF(101), ["x", "y"], order="lex")     # or PolynomialRing(101, "x, y", "lex")
x, y = R.gens
f = x**2 + y**2 - 2
str(f), str(f * (x - y)), int(f(1, 1))
# ('x^2+y^2+99', 'x^3+100*x^2*y+x*y^2+99*x+100*y^3+2*y', 0)
f.terms()
# [(1, (2, 0)), (1, (0, 2)), (99, (0, 0))]

I = R.ideal(f, x - y)
I.groebner_basis(), I.dimension(), x - y in I
# ([y^2+100, x+100*y], 0, True)
[tuple(map(int, point)) for point in I.solutions()]
# [(1, 1), (100, 100)]
I.saturate(x - 1).gens, I.eliminate(x).gens, I == R.ideal(x - y, y**2 - 1)
# ((x+1, y+1), (y^2+100,), True)
[P.gens for P in I.minimal_primes()]
# [(y+1, x+1), (y+100, x+100)]
```

- **A ring** is `PolynomialRing(field, names, order="grevlex")`. The field is a [`GF`](#fields)
  or what `GF` takes; the names are a sequence, or one string with commas; the order is
  `"grevlex"`, `"lex"` or `"deglex"`. Two rings are equal when their field, names and order are.
  `R.gens` are the variables, `R.zero` and `R.one` the constants.
- **An element** is made by `R(...)` from a string in the grammar of the functions above (with
  `**` or `^`, and parentheses), an integer, the `(coefficient, exponents)` terms that
  `f.terms()` gives, or an element of a ring over a subfield. Elements take `+`, `-`, `*`, `**`,
  `==` and `hash`, and mix with integers. `f(1, 2)` is the value at a point, a constant of the
  ring, and `int` reads a constant of the prime field. `f.degree()` is the total degree (`-1` for
  zero), `f.leading_term()` is under the ring's order, and `f.substitute("y", g)` puts `g` in
  place of a variable. `str(f)` is the text the Rust API prints, which `R(...)` reads back.
- **An ideal** is `R.ideal(f, g, ...)` or `R.ideal([f, g, ...])`, and is its generators
  (`I.gens`): nothing is computed until a method asks. A method that answers with an ideal
  answers with generators, a Gröbner basis under the ring's order where the library computes one.

| Method | Answer |
|---|---|
| `I.groebner_basis()`, `I.lex_basis()` | The reduced basis under the ring's order, and under lex in the ring with that order; by increasing leading monomial |
| `I.solutions()`, `I.one_solution()` | The points with coordinates in the ring's field, as tuples of constants of the ring; the ideal must be zero-dimensional |
| `I.eliminant()` | The monic polynomial in the last variable that generates the elimination ideal |
| `I.saturate(g)`, `I.quotient(g)`, `I.intersect(J)`, `I.radical()` | An ideal |
| `I.eliminate(variables)` | The elements that hold none of the variables, as an ideal of the same ring |
| `I + J`, `I * J`, `I ** n` | The sum, the product and the power, as generators and not yet a basis |
| `I.reduce(f)` | The remainder of `f` on division by the reduced basis: the canonical form modulo `I` |
| `f in I`, `I.contains(f)`, `I.radical_contains(f)` | Membership in `I` and in `√I` |
| `I == J`, `I.equals(J)`, `I.is_subideal(J)`, `I.is_proper()`, `I.is_radical()`, `I.is_groebner_basis()` | A flag |
| `I.dimension()`, `I.classify()`, `I.hilbert_series(affine=False)` | As [`krull_dimension`, `classify_ideal`](#ideal-operations) and [`hilbert_series`](#hilbert-series); the series is of the leading terms under grevlex whatever the ring's order |
| `I.primary_decomposition()`, `I.minimal_primes()` | `IdealComponent(primary, prime, multiplicity, residue_degree)` tuples and ideals; over prime fields |

Every method that computes takes the [budgets](#budgets) as keyword arguments, and raises the
[exceptions](#exceptions) of the functions. The functions stay as they are, and the two are the
same library calls: `I.groebner_basis()` in a grevlex ring is `groebner_basis(...)` as elements.
Where they differ:

- **`I.reduce(f)` is not `normal_form`**, which divides by a list as it stands.
- **`I.eliminate` stays in the ring**; the function answers in the ring of the variables that
  remain.
- **The questions the library's ring does not answer in one call are built from those it does.**
  `I.is_subideal(J)` computes one basis of `J` and then reduces each generator of `I`, each a
  call; `I.radical_contains(f)` saturates; `I.is_radical()` compares with the radical. On a large
  ideal the function of the same name is one call.
- **`I.one_solution()` finds every point first.**

An object holds plain data and its ring, never a field element of the library, so rings over
different fields are used side by side, from one thread or several ([Fields](#fields)). Each
operation is one call that converts on the way in and out; a loop over many element operations
pays that every time, so arithmetic at scale belongs in the Rust API.

### Extension fields

`GF(p, k)` is the field of `p^k` elements for a prime `p` up to `2^31 - 1` and `k` up to 8, as
`GF(p)[a] / (m)`. The modulus `m` is the library's default, the Conway polynomial where its table
has one (the field Sage's `GF(p^k)` is, for those), or the one given: `GF(2, 8, modulus=[1, 1, 0,
1, 1, 0, 0, 0, 1])` is the AES field, the coefficients from the constant term up. `name="b"`
writes the generator as `b`.

```python
K = GF(2, 2)                                  # GF(2)[a] / (a^2 + a + 1)
S = PolynomialRing(K, ["x", "y"])
a, (x, y) = S.generator, S.gens
g = (a + 1) * x * y + a * x + 3
str(g), g.terms(), str((x + a) ** 2)
# ('(a+1)*x*y+a*x+1', [((1, 1), (1, 1)), ((0, 1), (1, 0)), ((1, 0), (0, 0))], 'x^2+a+1')

S.ideal(x + a * y, y**2 + y + 1).solutions()  # y^2 + y + 1 has no root in GF(2)
# [(1, a+1), (a+1, a)]

h = PolynomialRing(2, ["x", "y"])("x*y + 1")  # over the prime field
str(S(h) + a), str(h + a)
# ('x*y+a+1', 'x*y+a+1')
```

- **A coefficient** is a polynomial in the generator. It prints highest power first, in
  parentheses where a sum multiplies a monomial; in `terms()` it is its `k` coordinates, the
  constant term first. An integer is its image in the field: `3` is `1` over `GF(4)`.
- **Every ideal method is served** but the primary decomposition and the minimal primes, which
  raise `UnsupportedError`. `solutions()` gives the points over `GF(p^k)`, so a system with
  coefficients in `GF(p)` is solved over an extension by moving it there: `S.ideal([S(g) for g in
  I.gens])`.
- **Subfields.** `S(f)` and the operators carry an element of a ring over the prime field, in the
  same variables and order, into `S`. A ring over `GF(p^d)` embeds in one over `GF(p^k)` when `d`
  divides `k` and both moduli are Conway polynomials: the smaller generator goes to the power
  `(p^k - 1) / (p^d - 1)` of the larger. Any other pair is an `InputError`.
- **`GF(p, k)` remains the ring coefficient field.** Scalar `FieldElement` and `Matrix` objects
  are prime-field only; extension arrays provide exact matrices and univariate polynomials.
  A constant of a ring is its scalar element.
- **The string functions take prime fields only.**

Sage 10.10 agrees with the ring objects on the recorded cases under each of the three orders, on
seeded random systems over GF(2^8), GF(3^5) and GF(65521^2), on element arithmetic over eight
fields and on the embeddings (`bindings/python/tests/sage_agreement.py`, class `Rings`).

## SymPy

`pip install 'zeebra[sympy]'` adds SymPy 1.12 or later, and `zeebra.sympy.groebner` computes a basis
of SymPy polynomials over a prime field. `import zeebra` neither needs nor loads SymPy.

```python
from sympy import Poly, symbols
from zeebra.sympy import groebner

x, y = symbols("x y")
basis = groebner([x**2 + y**2 - 2, x - y], x, y, modulus=101, order="lex")
# [Poly(x - y, x, y, modulus=101), Poly(y**2 - 1, x, y, modulus=101)]
assert all(isinstance(g, Poly) for g in basis)
```

- **The system** is a sequence of expressions with integer coefficients, integers, and `Poly`
  objects over `ZZ` or `GF(modulus)`, mixed as you like. A fraction, a float, a `Poly` over
  another domain, a string, an undeclared symbol or a non-polynomial expression is an
  `InputError`; for a `Poly` over `QQ` with integer coefficients, call `f.set_domain("ZZ")`.
- **The generators** are SymPy symbols, greatest first, and all have to be given. They are
  matched by position, never by name, so their assumptions survive.
- **`modulus`** is required: a prime up to `2^31 - 1`, or the characteristic of a
  [named field](#fields), with the numbers of variables given there. Characteristic 0 and
  extension fields are not served.
- **`order`** is `"grevlex"`, the default, or `"lex"`. SymPy's own default is lex.
- **The answer** is a list of `Poly` in the generators given, by decreasing leading monomial, the
  order of `sympy.groebner(...).polys`. The zero ideal's basis is empty.

The [budgets](#budgets) are keyword arguments and the [exceptions](#exceptions) are the package's.
Nothing falls back to SymPy's own engine.

## Elements, polynomials and matrices

For work that does not go through an ideal: an element of `GF(p)`, a univariate polynomial to
factor, a matrix to take the kernel of.

```python
from zeebra import GF, Poly, Matrix

F = GF(13)                      # or GF("BN254")
a = F(5)
a * a + 1, a ** -1, a.sqrt()
# (GF(13)(0), GF(13)(8), None)

x = F.x()
f = x**4 - 1
f.factor()                      # (x + 1)(x + 5)(x + 8)(x + 12)
# [(Poly(GF(13), [1, 1]), 1), (Poly(GF(13), [5, 1]), 1), (Poly(GF(13), [8, 1]), 1), (Poly(GF(13), [12, 1]), 1)]
f.roots(), f(2), str(f.gcd(x**2 + 1))
# ([GF(13)(1), GF(13)(5), GF(13)(8), GF(13)(12)], GF(13)(2), 'x^2 + 1')
Poly.interpolate(F, [(1, 1), (2, 4), (3, 9)]) == x**2
# True

M = Matrix(F, [[1, 2, 3], [4, 5, 6], [7, 8, 9]])
M.rank(), M.det(), M.kernel()
# (2, GF(13)(0), Matrix(GF(13), [[1, 11, 1]]))
M.solve([6, 2, 11])             # one x with M * x == [6, 2, 11], or None
# [GF(13)(0), GF(13)(3), GF(13)(0)]
str(M.charpoly())
# 'x^3 + 11*x^2 + 8*x'
```

**These are convenience objects, not a NumPy replacement.** Every operation, a single addition
included, is one call into the Rust library with its operands written out in decimal and read
back. That is right for a notebook and for checking a computation, and wrong for a loop over a
million elements: do bulk arithmetic in Rust, or with Python integers and `%`.

The field is a prime up to `2^31 - 1` or one of the [named fields](#fields), by name or by its
modulus; any other field raises `UnsupportedError`, and a modulus that is not prime `InputError`.
An integer is accepted wherever an element is and is reduced modulo `p`. Objects of different
fields do not mix (`InputError`). Everything is immutable and hashable, and every answer is exact.

### Field elements

`F(value)` makes an element; `int(a)` is its residue in `[0, p)`, and `a == 5` compares residues.
`+`, `-`, `*`, `/` and `**` (any integer exponent) are the field's. Dividing by zero raises
`ZeroDivisionError`.

| Call | Returns |
|---|---|
| `a.inverse()` | `1 / a` |
| `a.is_square()`, `a.sqrt()` | Whether `a` is a square, and one square root or `None` |
| `a.multiplicative_order()` | The least `e >= 1` with `a^e = 1` |
| `a.is_primitive()`, `F.primitive_element()` | Whether `a` generates the multiplicative group, and a generator of it |
| `a.log(base)` | The least `x >= 0` with `base^x = a`, or `None` if there is none |
| `a.nth_root(n)`, `a.nth_roots(n, max_roots=65536)` | One `n`-th root or `None`, and all of them in increasing order |
| `F.characteristic`, `F.order` | `p`, twice: the fields are prime fields |

Orders, generators, logarithms and roots factor `p - 1` or solve a discrete logarithm, under the
library's default budgets ([finite fields](finite-fields.md)): they raise `BudgetExceeded`, with
`limit` `None`, past them. The default factors `p - 1` for each named field. A logarithm is by a
generic-group method, practical while the largest prime factor of the order of the base is under
about `2^50`, so `a.log(g)` for a generator `g` of BN254 is refused at once and one in a subgroup
of smooth order is answered. Trace, norm and minimal polynomial over the prime field are the
element itself and `x - a` here, and are not bound.

### Univariate polynomials

`Poly(F, coefficients)` takes the coefficients lowest degree first; `F.x()` is `x`, and arithmetic
builds the rest: `2*x**3 - x + 1`. `f.coefficients()` gives them back as elements, `f[i]` is the
coefficient of `x^i`, and `f.degree()` is -1 for zero. `str(f)` is `2*x^3 + 12*x + 1`.
`+`, `-`, `*`, `**`, `//`, `%` and `divmod` are the ring's; a scalar on either side is a constant.

For galois-style descending coefficients, use
`Poly.from_coefficients([2, 0, 1], field=F)`. Specify `order="asc"` for the legacy convention;
`f.coefficients(order="desc")` reads them back in descending order. `f.as_array()` returns a
field array in descending order, or `f.as_array(order="asc")` in ascending order. A zero
polynomial exports as the one-entry array `[0]`; `f.coefficients()` retains its legacy empty-list
representation for zero. `Poly.Zero(F)`, `Poly.One(F)`, `Poly.Identity(F)`,
`Poly.Degrees(degrees, coefficients, field=F)`, `Poly.Roots(roots, field=F)`, and
`Poly.Random(degree, field=F, seed=...)` provide explicit constructors. These work over prime
fields; the random seed reproduces Zeebra's draws and does not promise galois's sequence.

`f.coeffs` is the descending field-array form. Calling `f(points)` with a field array evaluates
every entry in one native batch and returns a field array of the same shape, including scalar and
empty shapes. A zero polynomial returns zeros. The existing scalar call returns a `FieldElement`,
and the existing list call returns a list of elements. Points from another field are rejected.

`f.derivative(k=1)` computes formal derivatives. `f.factors()` returns parallel lists of monic
irreducible factors and multiplicities; the existing `factor()` retains its list of pairs.
`f.roots()` retains its list of distinct elements, while `f.roots(multiplicity=True)` also returns
their multiplicities, so repeated roots are visible. `Poly.interpolate_arrays(x, y, field=F)`
accepts matching one-dimensional field arrays and rejects duplicate abscissae. Arithmetic,
division, gcd, irreducibility checks and the original interpolation API retain their existing
spellings and exact native implementations.

| Call | Returns |
|---|---|
| `f(a)`, `f([a, b, ...])` | The value at a point, and the values at each point of a list |
| `Poly.interpolate(F, points)` | The polynomial of least degree through pairs `(x, y)` with distinct `x` |
| `f.gcd(g)`, `f.lcm(g)` | Monic |
| `f.xgcd(g)` | `(d, u, v)` with `d` the monic gcd and `d = u*f + v*g` |
| `f.factor()` | `(factor, multiplicity)` pairs, the factors monic and irreducible, by increasing degree. With `f.leading_coefficient()` they multiply back to `f` |
| `f.roots()` | The distinct roots in the field, in increasing order |
| `f.is_irreducible()`, `f.is_squarefree()` | |
| `f.resultant(g)`, `f.discriminant()` | Elements |
| `f.inverse_mod(m)`, `f.pow_mod(e, m)` | The inverse and a power modulo `m`. `ZeroDivisionError` when `f` and `m` share a factor |
| `Poly.irreducible(F, n)` | The lexicographically least monic irreducible polynomial of degree `n` |
| `Poly.cyclotomic(F, n)` | The `n`-th cyclotomic polynomial, reduced into the field |

`factor` and `roots` raise `InputError` on the zero polynomial. The factorization is Cantor–
Zassenhaus and takes no budget: its cost grows with the degree and with `log p`, and like a solve
it is not interrupted by Ctrl-C. The random choices are seeded, so a call returns the same value
each time.

### Matrices

`Matrix(F, rows)` takes a list of rows; `Matrix.identity(F, n)` is the identity. `M.shape` is
`(rows, columns)`, `M[i, j]` an entry, `M.rows()` the rows as lists of elements. `+`, `-`, `*` and
`**` (a nonnegative power) are the ring's; `*` also takes a scalar, or a list as a column vector
and returns a list. `M.transpose()` is the transpose.

| Call | Returns |
|---|---|
| `M.rank()`, `M.det()` | An integer, and an element |
| `M.inverse()` | `ZeroDivisionError` if `M` is singular |
| `M.kernel()` | A basis of the right kernel, every `v` with `M * v = 0`, as the rows of a matrix in reduced row echelon form. No rows for a trivial kernel |
| `M.left_kernel()` | The same for every `w` with `w * M = 0` |
| `M.row_space()`, `M.column_space()` | Bases in reduced row echelon form, as rows. The column space is the image of `v -> M * v` |
| `M.solve(b)` | One `x` with `M * x = b`, or `None` if there is none. `b` is a list and so is `x`; or a matrix of right-hand sides, one a column, and `x` is a matrix. Of several solutions it is the one that is zero at the non-pivot columns; the others are it plus the row span of `M.kernel()` |
| `M.charpoly()`, `M.minpoly()` | The characteristic and the minimal polynomial, as `Poly` |
| `M.eigenvalues()` | The distinct eigenvalues in the field, in increasing order |

An operation that needs a square matrix, or shapes that agree, raises `InputError` otherwise.
Sage's `M.kernel()` is the left kernel; here it is the right one, the solutions of `M * v = 0`.

These are the Rust functions of [finite fields](finite-fields.md), [polynomials](polynomials.md)
and [linear algebra](linear-algebra.md), called over `RuntimePrimeField` or the named field's own
type.

## Fields

| Field | Variables |
|---|---|
| Any prime up to `2^31 - 1` | 1 to 14 |
| `"Goldilocks"`, `"BN254"`, `"BLS12-381"` (the scalar fields), or the modulus as an integer | 1 to 10 |
| The other 64-bit primes the library compiles ([cli.md](cli.md)) | Their fixed widths. Solving tasks only |
| `GF(p, k)`: `p` a prime up to `2^31 - 1`, `k` up to 8 | 1 to 10. [Ring objects](#extension-fields) only |

[Elements, polynomials and matrices](#elements-polynomials-and-matrices) serve the first two rows,
where the number of variables does not enter.

Characteristic 0 is not served. The [ideal operations](#ideal-operations) and the
[ring objects](#rings-as-objects) serve the first two rows, and raise `UnsupportedError` on the third: those primes are compiled for
the solver at a few widths each, and the operations that add a variable would need each of them at
one width more.

A process can use as many primes as it likes. The modulus of a prime up to `2^31 - 1` is process
state, though, so solves over different ones of those primes do not overlap: one waits for the
other, while solves over the same prime run side by side. The wide fields never wait.

An extension field is process state in the same way, with a count of its own: calls over one
`GF(p^k)` and modulus run side by side, a call over another extension field waits for them, and
neither waits for a call over a prime. No object keeps the state: a ring, an element and an
ideal hold plain data, so objects over any number of fields exist at once.

The package picks the compiled width and field through the library's one dispatch, which the
command line shares and which holds that lock ([A ring chosen at run time](runtime-ring.md)).

## Budgets

| Keyword | Bounds |
|---|---|
| `time_limit` | Seconds, checked while the Gröbner basis is computed |
| `threads` | Worker threads. Default: every available core |
| `max_live_bytes`, `max_live_nonzeros` | Live matrix and basis entries, not the process's memory |
| `max_matrix_rows`, `max_matrix_columns` | One F4 matrix |

The defaults are `F4Limits::default()` ([f4.md](f4.md)). `time_limit` does not bound the order
conversion or root finding that follow the basis. An ideal operation that computes two bases gives
each the whole `time_limit`. `radical` and `is_radical` take [three more](#the-radical), and
`primary_decomposition` and `minimal_primes` those and
[two of their own](#primary-decomposition-and-minimal-primes).

The GIL is released during a solve. **Ctrl-C does not interrupt one**: the engine has no
cancellation point, so `KeyboardInterrupt` is raised when the solve returns. Set `time_limit` on
anything that might run long.

## Exceptions

| Exception | Meaning |
|---|---|
| `InputError` (a `ValueError`) | A malformed system, or a characteristic that is not prime |
| `UnsupportedError` | The field is not served at this number of variables, or a Hilbert value does not fit 128 bits |
| `PositiveDimensionalError` (an `UnsupportedError`) | The task, the radical or the primary decomposition needs finitely many points |
| `BudgetExceeded` | A budget ran out. `limit` is its keyword, or `None` for a limit that no keyword raises, such as one of the order conversion. Says nothing about the ideal |
| `InternalError` | The engine failed. Please report it with the system |

All derive from `ZeebraError`. Division by zero, of an element, by the zero polynomial, or the
inverse of a singular matrix, raises Python's own `ZeroDivisionError`.
