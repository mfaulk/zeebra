# Julia and Oscar

`Zeebra.jl` runs Zeebra on an ideal you already have in Oscar, Nemo or AbstractAlgebra and returns
Julia objects in the same ring. It is a Julia package in `bindings/julia` that drives the `zeebra`
[command line](cli.md) as a subprocess.

```sh
cargo install zeebra          # or set ZEEBRA=/path/to/zeebra
julia -e 'using Pkg; Pkg.develop(path="bindings/julia")'
```

The package is not in Julia's General registry. The wide fields need a `zeebra` newer than 0.3.0;
until that release, build the binary from a clone with `cargo build --release --bin zeebra`.

## A worked example

Three quadrics over the BN254 scalar field:

```julia
using Oscar
import Zeebra

p = ZZ(21888242871839275222246405745257275088548364400416034343698204186575808495617)
R, (x, y, z) = polynomial_ring(GF(p), ["x", "y", "z"])
I = ideal(R, [x^2 + y*z - 3, y^2 - x*z + 1, z^2 + x*y - 2*x + 5])

G = Zeebra.groebner_basis(I; time_limit = 60)
@assert ideal(R, G) == I

Zeebra.eliminant(I)   # the generator of the elimination ideal in z
Zeebra.solutions(I)   # every point over GF(p), as [[x, y, z], ...]
```

Nothing is exported, because Oscar has a `groebner_basis` too.

## Functions

| Function | Returns |
|---|---|
| `groebner_basis(I; ordering = :degrevlex)` | The reduced basis, a vector of ring elements by increasing leading monomial. `ordering` is `:degrevlex` or `:lex`. `:lex` converts by FGLM and needs a zero-dimensional ideal |
| `solutions(I)` | Every point over the base field, a vector of coordinate vectors |
| `eliminant(I)` | The monic polynomial in the last variable that generates the elimination ideal |

`I` is an ideal or a nonempty vector of polynomials. Each function takes `time_limit` (seconds),
`threads` and `binary` (the path of the `zeebra` to run). Every answer is exact. Interrupting Julia
stops the computation.

The ring's internal ordering decides only how Julia stores and prints a polynomial. It does not
choose the basis's ordering.

## What is refused

| Exception | Meaning |
|---|---|
| `ZeebraUnsupported` | The ring, field, ordering or variable count is not served, or the ideal is positive-dimensional where a finite quotient is needed |
| `ZeebraBudgetExceeded` | The time limit or a computation budget stopped the run. It says nothing about the ideal |
| `ZeebraBadInput` | Zeebra rejected the input |
| `ZeebraInternalError` | The engine failed. Please report it with the ideal |
| `ZeebraNotFound` | No `zeebra` binary |

All are subtypes of `Zeebra.ZeebraError`. Extension fields, the rationals and univariate rings raise
`ZeebraUnsupported`; there is no silent fallback to another engine. *Fields and variable counts* in
[cli.md](cli.md) lists what the binary serves.
