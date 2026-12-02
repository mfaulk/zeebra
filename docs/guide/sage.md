# Sage

`sage-zeebra` runs Zeebra on an ideal you already have in Sage and returns Sage objects. It is a
pure-Python package in `bindings/sage` that drives the `zeebra` [command line](cli.md).

```sh
cargo install zeebra          # or set ZEEBRA=/path/to/zeebra
sage -pip install ./bindings/sage
```

The wide fields need a `zeebra` newer than 0.3.0; until that release, build the binary from a clone
with `cargo build --release --bin zeebra`.

## A worked example

Three quadrics over the BN254 scalar field:

```python
from sage.all import GF, PolynomialRing
import sage_zeebra as zeebra

p = 21888242871839275222246405745257275088548364400416034343698204186575808495617
R = PolynomialRing(GF(p), "x, y, z", order="degrevlex")
x, y, z = R.gens()
I = R.ideal([x**2 + y*z - 3, y**2 - x*z + 1, z**2 + x*y - 2*x + 5])

G = zeebra.groebner_basis(I, time_limit=60)
assert all(f.reduce(list(G)) == 0 for f in I.gens())

zeebra.eliminant(I)   # the generator of the elimination ideal in z, degree 5
zeebra.variety(I)     # every point over GF(p), as [{x: ..., y: ..., z: ...}, ...]
```

## Functions

| Function | Returns |
|---|---|
| `groebner_basis(I)` | The reduced basis under the ring's order, as a Sage `PolynomialSequence`. `lex` converts by FGLM and needs a zero-dimensional ideal |
| `variety(I)` | Every point over the base field, a list of dictionaries keyed by the ring's generators |
| `eliminant(I)` | The monic polynomial in the last variable that generates the elimination ideal |

Each takes `time_limit` (seconds), `threads` and `binary` (the path of the `zeebra` to run). Every
answer is exact. Interrupting Sage stops the computation.

## What is refused

| Exception | Meaning |
|---|---|
| `ZeebraUnsupported` | The ring, field, term order or variable count is not served, or the ideal is positive-dimensional where a finite quotient is needed |
| `ZeebraBudgetExceeded` | The time limit or a computation budget stopped the run. It says nothing about the ideal |
| `ZeebraBadInput` | The binary rejected the input |
| `ZeebraInternalError` | The engine failed. Please report it with the ideal |
| `ZeebraNotFound` | No `zeebra` binary |

All derive from `ZeebraError`. Extension fields, the rationals, term orders other than `degrevlex`
and `lex`, and univariate rings raise `ZeebraUnsupported`; there is no silent fallback to another
engine. *Fields and variable counts* in [cli.md](cli.md) lists what the binary serves.
