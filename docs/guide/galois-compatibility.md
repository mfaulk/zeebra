# galois compatibility contract for Python

This is the tested operation inventory for migration from [galois 0.4.12](https://mhostetter.github.io/galois/v0.4.12/),
not a claim of drop-in compatibility. The machine-readable source is
[`bindings/python/galois-compatibility.json`](../../bindings/python/galois-compatibility.json).
Each supported row links a passing installed-wheel test, verified from CI's JUnit result.
The [versioned migration guide](galois-migration-0.4.12.md) gives runnable examples.
Every row has a stable test ID for differential tests and future coverage updates. The `supported`
status means the operation exists today, possibly with a different spelling; `partial` marks a
usable subset; `different` protects an existing Zeebra meaning; `missing` marks absent behavior.
The table is generated with `python3 bindings/python/generate_galois_coverage.py` and checked with
the same command plus `--check`.

## API and migration decisions

`zeebra.GF` stays an object constructor. `GF(13)(5)` returns an immutable `FieldElement` and
reduces integers modulo 13. `GF(2, 8)` remains an extension coefficient field for
`PolynomialRing`. `GF(256)` continues to reject 256 as a nonprime characteristic. A separate
array class factory, `zeebra.field_array_class`, will accept either `256` (field
order) or `(2, 8)` (characteristic and degree) and return a field-specific NumPy array class.
This allows qLDPC's `resolve_field()` shape with a one-name migration and without changing
existing callers. `field_array_class(256) is field_array_class(2, 8)` must hold for the default
modulus; repeated calls with identical parameters return the same class. An optional `modulus=`
argument takes ascending coefficients, matching `zeebra.GF`. #2672 implements this factory.

For the array class, calling it with a scalar produces a zero-dimensional field array. Integer
indexing of an array also produces a zero-dimensional field array; slices and views retain the
field-specific class. `Matrix[i, j]` continues returning a `FieldElement`, while `Matrix.rows()`
returns lists. Array equality and arithmetic require compatible field identity. An explicit conversion
is required between fields even when their orders match but their extension moduli differ.

The array constructor accepts integer residues in `[0, order)`; it must reject out-of-range
entries before a narrowing cast. Fixed-width integer storage dtypes must hold every residue;
wide fields use object storage of Python integers. Unsupported or noninteger dtypes raise
`TypeError`. `dtype=None` selects a safe integer or object dtype.
The buffer bridge must honor NumPy copy and view rules. Noninteger values raise `TypeError`,
out-of-range values `ValueError`, invalid field specifications and mixed-field operations
`InputError`. Division by zero raises `ZeroDivisionError`. The exact NumPy exception subclass
behavior is deferred to #2668 and #2672; these are the minimum user-facing categories.

Extension elements use base-`p` polynomial digits with constant coefficient first in integer
encoding. `GF(2, 8)` and the array factory's `256` select the same default modulus. The
default must be compared with galois for the pinned reference release before claiming byte-for-byte
compatibility; callers can supply an explicit irreducible modulus to resolve a mismatch.
`zeebra.GF(..., modulus=[...])` keeps ascending coefficient order. `zeebra.Poly(F, coeffs)` and
`.coefficients()` keep ascending degree order. The galois-style polynomial constructor in #2678
will take descending coefficients by default, with an explicit `order="asc"` option. No implicit
coefficient reversal is permitted when crossing APIs.

## Existing calls that retain their meaning

```python
from zeebra import GF, Matrix, Poly, PolynomialRing

F = GF(13)
assert int(F(14)) == 1
assert int(F(5) + F(9)) == 1
assert Poly(F, [1, 0, 2]).coefficients() == [1, 0, 2]  # 2*x^2 + 1
assert int(Matrix(F, [[1, 2], [3, 4]])[0, 1]) == 2
K = GF(2, 2)
assert K.order == 4
assert PolynomialRing(K, ["x", "y"]).field == K
```

These examples are exercised in `bindings/python/tests/test_galois_contract.py`. The future array
factory does not reinterpret `GF` calls or return `FieldElement` from array indexing.

## qLDPC sample

The sample is two files in [qLDPC's repository](https://github.com/qLDPCOrg/qLDPC):
`src/qldpc/math.py` (blob `682302a89e145e858b34dc5fdf8173b53438076d`) and
`src/qldpc/codes/classical.py` (blob `906e257ea516d7dadd894bc6406a3265d37aff93`).
The sample includes `resolve_field()` returning `galois.GF2` or `galois.GF(order)`;
`field.Zeros((rows, columns))`; scalar construction `field(1)`; indexed assignment;
`row_reduce()` and `row_space()`; slicing, `view(type(matrix))`, `@`, `.T`, and
`np.linalg.matrix_rank()`/`np.linalg.inv()`. qLDPC's `ReedSolomonCode` and `BCHCode` also
consume the `H` matrix of galois code classes. The relevant inventory rows are GF-001–007,
AR-001–006, OP-001–004, LA-001–003, and CO-001. Passing these calls requires the later array,
linear algebra, and code issues; the current scalar `GF` object cannot replace that class.

## Coverage table

<!-- coverage-table:start -->
Reference: `galois==0.4.12`. Total: 34 operations.

| ID | Area | galois operation | Status | Current Zeebra behavior | Migration | Passing test |
|---|---|---|---|---|---|---|
| GF-001 | field | GF(13) returns a FieldArray class; GF(13)([1, 2]) makes an array | different | GF(13) returns a GF object; GF(13)(2) makes a FieldElement | Add a separate array class factory; retain GF and its scalar call. | [test_existing_gf_order_and_degree_meanings](../../bindings/python/tests/test_galois_contract.py) |
| GF-002 | field | GF(256) selects GF(2^8) | different | GF(256) rejects a nonprime characteristic; GF(2, 8) is the extension field object | The new class factory accepts both order and (characteristic, degree); GF keeps its signature. | [test_factory_identity_and_existing_apis](../../bindings/python/tests/test_field_array_construction.py) |
| GF-003 | field | GF(2, 8) selects GF(2^8) | supported | field_array_class(2, 8) returns the GF(256) array class | Use the array factory for NumPy values; GF(2, 8) remains the scalar field descriptor. | [test_factory_identity_and_existing_apis](../../bindings/python/tests/test_field_array_construction.py) |
| GF-004 | field | GF(order, irreducible_poly=...) selects an extension modulus | partial | GF(p, k, modulus=[...]) accepts ascending coefficients | Require explicit coefficient conversion and verify the modulus before comparing elements. | [test_explicit_modulus_and_serialization](../../bindings/python/tests/test_field_array_construction.py) |
| GF-005 | field | GF.characteristic, GF.degree, GF.order are class properties | supported | Array classes expose characteristic, degree and order; GF objects keep the same properties | Read properties from the class returned by field_array_class. | [test_factory_identity_and_existing_apis](../../bindings/python/tests/test_field_array_construction.py) |
| GF-006 | field | GF.primitive_element is a field scalar | partial | GF(p).primitive_element() is a method; extension GF lacks this method | Keep the method; add a class property on the array class. | — |
| GF-007 | field | GF2 is the canonical binary field class | missing | GF(2) is an object, with no GF2 export | Export a canonical array class when array classes land. | — |
| AR-001 | array | GF([1, 2, 3]) constructs a finite-field ndarray | supported | field_array_class(p)(values) constructs a field-preserving ndarray | Replace the galois field factory call with field_array_class(p). | [test_constructors_and_raw_view](../../bindings/python/tests/test_field_array_construction.py) |
| AR-002 | array | GF(value, dtype=..., copy=...) controls storage | partial | FieldArray accepts integer dtype and copy controls with validation before storage | Check dtype width and copy semantics explicitly at the boundary. | [test_validation_before_narrowing_and_field_identity](../../bindings/python/tests/test_field_array_construction.py) |
| AR-003 | array | GF.Zeros(shape), GF.Ones(shape), GF.Identity(n) | supported | FieldArray classes expose Zeros, Ones and Identity | Use the class returned by field_array_class. | [test_constructors_and_raw_view](../../bindings/python/tests/test_field_array_construction.py) |
| AR-004 | array | a[i] is a 0-D field array and a[:, j] preserves field type | supported | FieldArray indexing returns 0-D field arrays and preserves fields on slices | Use FieldArray indexing; scalar Matrix indexing keeps its original behavior. | [test_indexing_views_and_advanced_copies](../../bindings/python/tests/test_field_array_views.py) |
| AR-005 | array | a[i] = value and a[...] += value mutate a field array | supported | FieldArray assignment and in-place arithmetic validate field identity | Wrap scalar operands in the field class. | [test_assignment_validates_before_writing](../../bindings/python/tests/test_field_array_views.py), [test_strides_in_place_out_where_and_overlap](../../bindings/python/tests/test_field_array_arithmetic.py) |
| AR-006 | array | reshape, transpose, view, concatenate preserve field identity | partial | Slices, reshape, transpose, copy, concatenate and stack preserve field identity | Raw ndarray views bypass validation; reconstruct with F(raw) before field arithmetic. | [test_reshape_transpose_copy_stack_and_concatenate](../../bindings/python/tests/test_field_array_views.py) |
| AR-007 | array | np.asarray(a) exposes integer residues | supported | np.asarray(a) exposes integer residues without changing the source array | Raw ndarray arithmetic is ordinary integer arithmetic. | [test_raw_export_and_reimport](../../bindings/python/tests/test_field_array_views.py) |
| AR-008 | array | GF.Random(shape, seed=...) creates random field arrays | supported | FieldArray.Random(shape, seed=...) creates reproducible field arrays | Use the class returned by field_array_class. | [test_constructors_and_raw_view](../../bindings/python/tests/test_field_array_construction.py) |
| AR-009 | array | GF(p) arrays can represent primes wider than 64 bits | partial | Named Goldilocks, BN254 and BLS12-381 fields have lossless arrays; arbitrary unnamed primes above 2^31 - 1 are unsupported | Pass a named GF object to field_array_class. Goldilocks uses uint64; larger named fields use Python-integer object storage. | [test_wide_field_roundtrip_and_serialization](../../bindings/python/tests/test_field_array_wide.py) |
| OP-001 | arithmetic | array +, -, *, /, ** use field arithmetic and broadcasting | supported | FieldArray arithmetic and broadcasting use exact field operations | Wrap scalar operands as field values; mixed fields raise InputError. | [test_broadcast_arithmetic_and_powers](../../bindings/python/tests/test_field_array_arithmetic.py) |
| OP-002 | arithmetic | np.add, np.multiply, np.negative on field arrays | supported | NumPy arithmetic ufuncs dispatch to exact field operations | Use supported ufuncs on FieldArray inputs. | [test_broadcast_arithmetic_and_powers](../../bindings/python/tests/test_field_array_arithmetic.py) |
| OP-003 | arithmetic | np.sum, np.prod, np.any, np.count_nonzero | partial | Prime-field arrays support np.sum, np.prod, np.cumsum and np.cumprod as finite-field operations; np.any and np.count_nonzero return ordinary logical and integer results | Use explicit field reductions for arithmetic. Logical reductions and counts follow NumPy semantics; unsupported reduce forms raise TypeError rather than falling back to integer arithmetic. | [test_sum_product_axes_and_initial](../../bindings/python/tests/test_field_array_reductions.py), [test_out_validation_and_guarded_functions](../../bindings/python/tests/test_field_array_reductions.py) |
| OP-004 | arithmetic | a @ b is a finite-field matrix product | partial | @ and np.dot support exact field vectors and matrices with one or two dimensions | Three-dimensional matrix batches are not yet supported. | [test_products_vectors_rectangles_and_views](../../bindings/python/tests/test_field_array_linalg.py) |
| LA-001 | linear algebra | np.linalg.matrix_rank(a) | partial | np.linalg.matrix_rank() supports prime and extension field arrays | Use FieldArray inputs; scalar Matrix remains prime-field only. | [test_rank_det_inverse_solve_and_power](../../bindings/python/tests/test_field_array_linalg.py), [test_extension_matrix_products_rank_kernel_and_solve](../../bindings/python/tests/test_field_array_extension_linalg_poly.py) |
| LA-002 | linear algebra | np.linalg.det(a), np.linalg.inv(a), np.linalg.solve(a, b) | partial | Exact det, inverse and solve support prime and extension field arrays | Use same-field FieldArray inputs; scalar Matrix remains prime-field only. | [test_rank_det_inverse_solve_and_power](../../bindings/python/tests/test_field_array_linalg.py), [test_extension_matrix_products_rank_kernel_and_solve](../../bindings/python/tests/test_field_array_extension_linalg_poly.py) |
| LA-003 | linear algebra | a.row_reduce(), a.row_space(), a.null_space() | supported | Array row_reduce, row_space, column_space and kernels support prime and extension fields | Basis vectors are rows; null_space is the right kernel. | [test_rectangular_rank_deficient_and_rank_nullity](../../bindings/python/tests/test_field_array_subspaces.py), [test_extension_matrix_products_rank_kernel_and_solve](../../bindings/python/tests/test_field_array_extension_linalg_poly.py) |
| PO-001 | polynomial | Poly([2, 0, 1], field=GF) uses descending coefficients | different | Poly(GF(13), [1, 0, 2]) uses ascending coefficients | Retain Poly constructor and coefficients(); add explicit galois-style constructor/conversion. | [test_legacy_and_descending_construction](../../bindings/python/tests/test_poly_construction.py) |
| PO-002 | polynomial | Poly.coeffs and coefficients(order='asc'\|'desc') | supported | Poly.coeffs is a descending field array; coefficients(order) chooses direction | Use order="desc" when exchanging with galois. | [test_array_roundtrip_and_mismatch](../../bindings/python/tests/test_poly_construction.py) |
| PO-003 | polynomial | Poly arithmetic, division, gcd, roots, evaluation | partial | Prime Poly has full scalar operations; extension Poly has arithmetic, array evaluation, bounded roots and factor search | Match descending coefficient order explicitly; extension factor search has a 100000-candidate limit. | [test_derivative_factor_roots_and_interpolation](../../bindings/python/tests/test_poly_arrays.py), [test_extension_polynomial_interpolation_roots_and_factorization](../../bindings/python/tests/test_field_array_extension_linalg_poly.py) |
| PO-004 | polynomial | Poly.Degrees, Poly.Str and other alternate constructors | partial | Poly.Degrees, Roots and Random are available; Poly.Str is not | Use the available constructors and explicit coefficient order. | [test_sparse_roots_and_random](../../bindings/python/tests/test_poly_construction.py) |
| CO-001 | codes | ReedSolomon(n, k).H and BCH(n, k).H | partial | LinearCode, ReedSolomon and BCHCode accept prime-field arrays for encoding, syndromes and bounded correction; code H properties are not bound | Match root, point order and coefficient order before comparing; construct H from the generator when needed. | [test_reed_solomon_errors_erasures_and_scalar_oracle](../../bindings/python/tests/test_field_array_codes.py), [test_binary_15_7_generator_word_and_two_error_correction](../../bindings/python/tests/test_field_array_bch.py) |
| CO-002 | codes | BCH(n, k, systematic=True) with descending word order | different | BCHCode(F, n, designed_distance) encodes ascending coefficients without systematic layout and returns root-field syndromes | Use galois.BCH(..., systematic=False), reverse message and word order, and supply matching root and offset. | [test_binary_15_7_generator_word_and_two_error_correction](../../bindings/python/tests/test_field_array_bch.py) |
| TR-001 | transforms | np.fft.fft(field_array), ntt(), intt() | partial | Explicit ntt, intt and finite_convolve serve selected prime fields | Use explicit finite-field transforms and align the root and normalization; np.fft is not dispatched. | [test_ntt_matches_direct_finite_sum_and_inverse](../../bindings/python/tests/test_field_array_transforms.py) |
| ER-001 | errors | Invalid field order, entries, dtype and mixed-field operations raise errors | partial | Array construction checks field, dtype width and integer entries; mixed fields raise InputError | Catch InputError, TypeError or ValueError for malformed arrays. | [test_validation_before_narrowing_and_field_identity](../../bindings/python/tests/test_field_array_construction.py) |
| ZE-001 | existing Zeebra | No direct counterpart for GF(p)(n) as FieldElement | supported | GF(13)(5) constructs an immutable FieldElement and reduces integers modulo 13 | Preserve exactly. | [test_existing_gf_scalar_matrix_polynomial_and_ring_calls](../../bindings/python/tests/test_galois_contract.py) |
| ZE-002 | existing Zeebra | No direct counterpart for Matrix(GF(p), rows) | supported | Matrix(GF(13), [[1, 2], [3, 4]]) and Matrix[i, j] return scalar elements | Preserve exactly. | [test_existing_gf_scalar_matrix_polynomial_and_ring_calls](../../bindings/python/tests/test_galois_contract.py) |
| ZE-003 | existing Zeebra | No direct counterpart for PolynomialRing(GF(p,k), names) | supported | PolynomialRing(GF(2, 2), ['x', 'y']) uses the existing coefficient field object | Preserve exactly. | [test_existing_gf_scalar_matrix_polynomial_and_ring_calls](../../bindings/python/tests/test_galois_contract.py) |

Status counts: supported 15, partial 14, different 4, missing 1.
<!-- coverage-table:end -->
