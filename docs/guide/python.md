# Python

The `zeebra` Python package computes Gröbner bases and solves polynomial systems over prime fields,
in process and without writing Rust. It lives in `bindings/python`, a separate crate built with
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
tuple. Coefficients and coordinates are plain integers in `[0, p)`. A basis is sorted by increasing
leading monomial. Every answer is exact.

Generators use the [command line](cli.md)'s grammar: integer coefficients of any size, `*` and `^`,
no parentheses. `**` is accepted for `^`. `parse_msolve` reads an msolve-format file into the
arguments of any task:

```python
zeebra.groebner_basis(*zeebra.parse_msolve(open("system.ms").read()))
```

## Fields

| Field | Variables |
|---|---|
| Any prime up to `2^31 - 1` | 1 to 14 |
| `"Goldilocks"`, `"BN254"`, `"BLS12-381"` (the scalar fields), or the modulus as an integer | 1 to 10 |
| The other 64-bit primes the library compiles ([cli.md](cli.md)) | Their fixed widths |

Extension fields and characteristic 0 are not served.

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
conversion or root finding that follow the basis.

The GIL is released during a solve. **Ctrl-C does not interrupt one**: the engine has no
cancellation point, so `KeyboardInterrupt` is raised when the solve returns. Set `time_limit` on
anything that might run long.

## Exceptions

| Exception | Meaning |
|---|---|
| `InputError` (a `ValueError`) | A malformed system, or a characteristic that is not prime |
| `UnsupportedError` | The field is not served at this number of variables |
| `PositiveDimensionalError` (an `UnsupportedError`) | The task needs finitely many points |
| `BudgetExceeded` | A budget ran out. `limit` is its keyword, or `None` for a limit that no keyword raises, such as one of the order conversion. Says nothing about the ideal |
| `InternalError` | The engine failed. Please report it with the system |

All derive from `ZeebraError`.
