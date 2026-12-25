# Python

The `zeebra` Python package computes Gröbner bases, solves polynomial systems and operates on ideals
over prime fields, in process and without writing Rust. It lives in `bindings/python`, a separate crate built with
PyO3, so the core crate gains no dependency.

## Installing

```sh
pip install zeebra
```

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
| `hilbert_series(variables, field, system)` | A `HilbertSeries` |
| `normal_form(variables, field, polynomial, divisors)` | The remainder of `polynomial` on division by `divisors` |
| `is_groebner_basis(variables, field, polynomials)` | Whether the polynomials are a Gröbner basis of the ideal they generate, by Buchberger's criterion |

`by` is one polynomial. All but the last two compute a Gröbner basis and take the
[budgets](#budgets). `normal_form` and `is_groebner_basis` use the polynomials as given and take no
budget. Against a Gröbner basis the normal form is the unique representative modulo the ideal, and
empty exactly for a member; against any other divisors it depends on their order.
`is_groebner_basis` reduces every S-polynomial, which costs more than computing the basis.

These are the Rust functions of the same names ([grobner-bases.md](grobner-bases.md)), with a Gröbner basis
computed first where the Rust function takes one.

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

## Fields

| Field | Variables |
|---|---|
| Any prime up to `2^31 - 1` | 1 to 14 |
| `"Goldilocks"`, `"BN254"`, `"BLS12-381"` (the scalar fields), or the modulus as an integer | 1 to 10 |
| The other 64-bit primes the library compiles ([cli.md](cli.md)) | Their fixed widths. Solving tasks only |

Extension fields and characteristic 0 are not served. The [ideal operations](#ideal-operations)
serve the first two rows.

A process can use as many primes as it likes. The modulus of a prime up to `2^31 - 1` is process
state, though, so solves over different ones of those primes do not overlap: one waits for the
other, while solves over the same prime run side by side. The wide fields never wait.

## Budgets

| Keyword | Bounds |
|---|---|
| `time_limit` | Seconds, checked while the Gröbner basis is computed |
| `threads` | Worker threads. Default: every available core |
| `max_live_bytes`, `max_live_nonzeros` | Live matrix and basis entries, not the process's memory |
| `max_matrix_rows`, `max_matrix_columns` | One F4 matrix |

The defaults are `F4Limits::default()` ([f4.md](f4.md)). `time_limit` does not bound the order
conversion or root finding that follow the basis. An ideal operation that computes two bases gives
each the whole `time_limit`.

The GIL is released during a solve. **Ctrl-C does not interrupt one**: the engine has no
cancellation point, so `KeyboardInterrupt` is raised when the solve returns. Set `time_limit` on
anything that might run long.

## Exceptions

| Exception | Meaning |
|---|---|
| `InputError` (a `ValueError`) | A malformed system, or a characteristic that is not prime |
| `UnsupportedError` | The field is not served at this number of variables, or a Hilbert value does not fit 128 bits |
| `PositiveDimensionalError` (an `UnsupportedError`) | The task needs finitely many points |
| `BudgetExceeded` | A budget ran out. `limit` is its keyword, or `None` for a limit that no keyword raises, such as one of the order conversion. Says nothing about the ideal |
| `InternalError` | The engine failed. Please report it with the system |

All derive from `ZeebraError`.
