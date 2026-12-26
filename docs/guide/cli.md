# The `zeebra` command line

`zeebra` solves a polynomial system given in a file, the way msolve and Singular are used from a
shell: no Rust to write. It reads msolve's input format and writes msolve's `-g 2` output layout,
so a script or benchmark that drives msolve can drive Zeebra by changing the command.

```sh
cargo install zeebra
zeebra -f system.ms                        # reduced grevlex basis to standard output
zeebra -f system.ms --task lex -o lex.txt  # lex basis, by FGLM, to a file
zeebra -f - --task solutions < system.ms   # every point over GF(p), from standard input
```

## Input

msolve's three-part format:

```text
x1,x2,x3
2147483647
x1+2*x2+2*x3-1,
x1^2+2*x2^2+2*x3^2-x1,
2*x1*x2+2*x2*x3-x2
```

- **Line 1**: the variables, comma-separated. The order is the monomial order's variable order,
  greatest first, as it is for msolve.
- **Line 2**: the characteristic, a prime `p`, in decimal and of any size. Characteristic `0` is not served: Zeebra computes
  over finite fields only. `p^k/m` names `GF(p^k)` modulo the polynomial whose base-`p` digits are
  `m`, the differential tool's syntax: `2^8/283` is `GF(2)[a]/(a^8+a^4+a^3+a+1)`, the AES field
  ([extension fields](#extension-fields)).
- **The rest**: the generators, separated by commas, laid out over lines however you like.
  Coefficients are integers and are reduced modulo `p`. A variable is letters, optionally `_`, then
  optionally digits (`x`, `x1`, `x_10`); an identifier that is not on line 1 is an input error, not
  a dropped factor.

`msolve::input_file` writes this format from an `Instance`, so a corpus system can be exported
with one call.

### Reproduce a small comparison

From a Zeebra checkout, run `python3 tools/solver_exchange.py export sparse example`
to create a new directory with a public GF(7) system, its corpus record, a hand-checked
basis and digest, and an optional grobx request. Use `dense` for the second system.
Only these two redistributable examples can be exported.

Run `zeebra -f example/input.ms` and compare the two polynomials with `example/expected.json`.
The included guide explains the reduction. For an automated check, run
`python3 tools/solver_exchange.py check example` with Zeebra on PATH. This checks the
export against the generator revision in the checkout and hashes the exact grevlex reply
using `m33-basis-v1`. Neither route needs the measurement archive or grobx.

## Tasks

| `--task` | Output |
|---|---|
| `gb` (default) | The reduced Gröbner basis under grevlex |
| `lex` | The reduced lex basis, converted from grevlex by FGLM. Needs a zero-dimensional ideal |
| `eliminant` | The univariate polynomial in the last variable that generates the elimination ideal |
| `solutions` | Every point over `GF(p)`, sorted |
| `one-solution` | One point over `GF(p)`, or an empty list if there is none |
| `eliminate` | With `--eliminate <k>`: the reduced grevlex basis of `I ∩ k[x_{k+1}, …]`, the elimination ideal of the first `k` variables |
| `dimension` | The Krull dimension, the degree and the Hilbert series of `R/I` |
| `saturate` | With `--by <g>`: the reduced grevlex basis of the saturation `I : g^∞` |

`eliminate` and `dimension` (#1357) are computed from a basis, as `eliminant` is. `eliminate`
computes the basis under the two-block order that eliminates the first `k` variables, with grevlex
in each block (*Two-block elimination orders* in [grobner-bases.md](grobner-bases.md)). Its
elements that involve none of those `k` variables form the reduced grevlex basis of the
elimination ideal. `k` runs from 1 to one fewer than the variable count, and anything else exits
with status 1. `dimension` reads the Hilbert series of the grevlex leading-term ideal
(`HilbertSeries::of_monomial_ideal`). The order of its pole at `t = 1` is the Krull dimension `d`,
and writing it as `h(t)/(1 − t)^d` gives the degree `h(1)`. For an inhomogeneous system this is the
series of the leading-term ideal, which has the same dimension and the same degree as the affine
variety. It is not the graded structure of the ideal itself. The unit ideal has dimension `-1`.
A positive-dimensional ideal is an answer here, not an error. The zero-dimensional tasks (`lex`,
`eliminant`, the solution tasks) still exit 2 on one.

`saturate` computes `I : g^∞`, which removes the components of `V(I)` on which `g` vanishes. It
uses the Rabinowitsch construction that `grobner::saturate` uses
([grobner-bases.md](grobner-bases.md), *Operations on ideals*). The
command line adds a variable `t` that the input does not use, adds the generator `1 − t·g`, and
eliminates `t` exactly as `eliminate` does. So `saturate` serves one variable fewer than the other
tasks: up to 13 at a prime outside the built-in pairs. `--by` takes `g` in the input's grammar, such
as `--by "x^2 - 3*y + 5"`. Parentheses are not part of that grammar, and a `--by` the grammar does
not accept exits with status 1.

## Output

A `gb` answer is byte-for-byte what `msolve -g 2` writes for the same file (the ignored test
`tests/cli.rs::test_the_basis_output_is_msolves_byte_for_byte` checks it against a local msolve):

```text
#Reduced Groebner basis data
#---
#field characteristic: 7
#variable order:       x, y
#monomial order:       graded reverse lexicographical
#length of basis:      3 elements sorted by increasing leading monomials
#---
[1*x^1*y^1+2*y^1,
1*x^2+6*y^1+1,
1*y^3+6]:
```

Every coefficient and exponent is written out, coefficients are residues in `[0, p)`, and elements
are sorted by increasing leading monomial. msolve has no lex-basis, eliminant or point output over a
prime field, so those tasks use the same layout with their own header:
`#Reduced lexicographical Groebner basis data` with `#monomial order: lexicographical`,
`#Univariate eliminant data` with `#variable` and `#degree`, and `#Solutions over the base field`
with `#number of solutions` and a list of points such as `[[1, 2, 3],\n[4, 5, 6]]:`. An empty list
is `[]:`.

`eliminate` writes the `gb` layout over the retained variables, with an
`#eliminated variables` line after the monomial order. `saturate` writes the same layout over the
input's variables, with a `#saturated by` line. `dimension` writes `#Dimension data`:

```text
#Dimension data
#---
#field characteristic: 32003
#variable order:       x, y, z
#monomial order:       graded reverse lexicographical
#krull dimension:      1
#degree:               3
#hilbert numerator:    [1, 2]
#hilbert denominator:  (1-t)^1
#---
[1, 3]:
```

The data list is `[dimension, degree]`. A zero-dimensional ideal adds `#quotient dimension`, which
is its degree, the number of points over the algebraic closure counted with multiplicity.

## Options

| Flag | Meaning |
|---|---|
| `-f`, `--file <path>` | Input file, or `-` for standard input. Required |
| `-o`, `--output <path>` | Write the answer here instead of standard output |
| `--task <task>` | One of the tasks above |
| `-t`, `--threads <n>` | Worker threads, for the engine and for writing the basis. Default: every available core |
| `--time-limit <s>` | Stop after this many seconds, with exit status 3 |
| `--memory-ceiling <size>` | The resident memory the run may reach: bytes, or a number with `K`, `M`, `G` or `T` (binary), such as `64G`. Every memory limit is derived from it. Default: the library's fixed limits |
| `--conversion <s>` | FGLM route: `adaptive` (default), `classical` or `wiedemann` |
| `--engine <e>` | How a graded basis is computed: `adaptive` (default), the dispatcher, which takes the signature engine where it expects it to win and conventional F4 elsewhere, or `f4`, conventional F4 always. Both are exact; not with `--probabilistic` |
| `--probabilistic` | Compute the basis by Monte Carlo F4, for `gb`, `lex`, `eliminant` and `one-solution` |
| `--error-bound <p>` | With `--probabilistic`: the whole-call bound, a probability such as `1e-12` or `2^-k`. Default `2^-32` |
| `--seed <n>` | With `--probabilistic`: a fixed seed, so the run can be reproduced. Default: drawn from the operating system |
| `-v`, `--verbose` | Stage timings on standard error: the solver's stages (`[zeebra] basis: …`, `[zeebra] total: …`), then the command's own clocks (`[zeebra] cli …`, see below) |
| `-V`, `--version` | Print the version |
| `-h`, `--help` | Print help, including the fields this build serves |

Every answer is exact unless `--probabilistic` is given. F4 is deterministic, and the Wiedemann
conversion certifies every basis it returns and falls back to the classical walk when it cannot, so
`--conversion` chooses speed only.

**`--memory-ceiling` (#1730)** replaces the fixed limits (3 GB of live matrix entries, 200,000
matrix rows and columns, a quotient dimension of 4,096, 320 MB of operators) with limits derived
from the size given, so a large machine is not stopped by constants sized for a small one. A run
that would pass the ceiling stops with exit status 3, and the message names the limit:
`memory_ceiling` when the process's resident size is what ran out, `max_matrix_rows` and the
others when a derived cap is. The check reads the resident size before each batch, in final
interreduction and at a conversion's safe points, on Linux; it is not a hard bound, which is the
operating system's to give. The derivation is in
[f4.md](f4.md#limits-from-a-memory-ceiling).

**`--probabilistic` (#1336)** computes the grevlex basis with `f4_monte_carlo`, which screens rows
by random combinations instead of reducing each one. The answer is then wrong with probability at
most the error bound, for every input when the seed is drawn and for inputs not chosen against it
when `--seed` fixes it. A `p` that is not a power of two is rounded down to the next one: `1e-12`
gives `2^-40`. The `lex` and `eliminant` tasks convert that basis exactly, so they carry the same
bound. The header states it, after the msolve fields:

```text
#answer:               probabilistic
#error bound:          2^-40
#seed:                 7 (given)
```

An exact answer has none of these lines, so its output stays msolve's. The exit status is 0 either
way. A probabilistic answer is still an answer, and a nonzero status would read as a failure to
every caller that checks it. For `one-solution` the point found from the screened basis is
substituted into the generators before it is written, and the exact pipeline runs if no point
checks, so the answer is exact and has no such header. `solutions` with `--probabilistic` exits
with status 1: it has no screened route.

**`-v` (#1800)** prints the command's own clocks after the solver's stages, as consecutive laps
from the parsed command line to the written answer: `cli read`, `cli parse input`, `cli set up`,
`cli call` (with the solver's stages under it as `cli call/<stage>`, and `cli call/unstaged` for the
rest of the call), `cli render`, `cli write`, `cli release`, then `cli process`, their sum. Inside
the call, `parse` builds the polynomials and `text` writes the basis in msolve's layout, on the
`--threads` workers (#1824); neither is part of `basis`, the engine clock that `[zeebra] total`
reports. `cli render` is then the header and the joining of the elements, and under `--eliminate`
or `--saturate` the reading of which elements to keep. The lines are named apart from the
solver's, so scripts that read `[zeebra] total` or `[zeebra] basis` see the same lines as before.
The count and what it found are in
[`1800-cli-outside-engine.md`](../research/1800-cli-outside-engine.md) and
[`1824-cli-adapter-text.md`](../research/1824-cli-adapter-text.md).

## Fields and variable counts

**Any prime up to `2^31 - 1`, at 1 to 14 variables, and three larger fields at 1 to 10.** The engine
is generic over the field and the variable count at compile time, so the binary serves three kinds
of pair:

- **Built in.** The pairs the competitive harness compiles (`ZeebraSolver::built_in_instantiations`):
  `GF(2)`, `GF(32003)`, `GF(1073741827)`, KoalaBear `GF(2130706433)`, `GF(2^31-1)` and two 64-bit
  primes, each at a fixed set of widths.
- **Every other prime up to `2^31 - 1`.** Served through `fields::RuntimePrimeField`, whose modulus
  is read from the input file and fixed for the run. The binary compiles that one field at each
  width from 1 to 14.

- **Wide fields (#1345).** Goldilocks `GF(2^64 - 2^32 + 1)`, the BN254 scalar field and the
  BLS12-381 scalar field, each at 1 to 10 variables. Give the modulus in decimal on line 2:

  | Field | Line 2 |
  |---|---|
  | Goldilocks | `18446744069414584321` |
  | BN254 scalar | `21888242871839275222246405745257275088548364400416034343698204186575808495617` |
  | BLS12-381 scalar | `52435875175126190479447740508185965837690552500527637822603658699938581184513` |

- **Extension fields (#2395).** `GF(p^k)` for a prime `p` up to `2^31 - 1` and `k` up to 8, at 1
  to 10 variables, through `fields::RuntimeExtensionField`. See [below](#extension-fields).

`zeebra --help` prints all of them. A characteristic below `2^31` that is not prime exits with status 1.
A prime above `2^31 - 1` outside the built-in and wide pairs, or too many variables for the field,
exits with status 2. `saturate` adds a variable, so it serves one fewer.
A Rust caller who needs another pair registers it with `ZeebraSolver::with_instantiation`, or names
the field by its type with `ZeebraSolver::run_over`, which has no 64-bit limit on the characteristic.

Why a runtime modulus and not a wider compiled grid: each compiled (prime, width) pair is another
copy of F4 and FGLM, which measured about 10 s of release-build CPU and 0.6 MB of binary per pair
on an M4 Pro (#1315). No grid of compiled primes reaches an arbitrary one.

The widths are picked by the library's one dispatch, which the Python package shares
([A ring chosen at run time](runtime-ring.md)).

### Extension fields

Line 2 is `p^k/m`, and `m` is the modulus read in base `p`: its digits are the coefficients, the
constant term lowest. `3^2/17` is `GF(3)[a]/(a^2+2a+2)`, since `17 = 1*9 + 2*3 + 2`. The modulus
must be monic of degree `k` and irreducible, and `m` must be below `2^64`.

**A coefficient is an element's index**: the integer whose base-`p` digits are the element's
coordinates over `a`, the constant term lowest. Over `GF(2^8)` that is the byte. Every task
writes its answer the same way, so an answer reads back as input.

```text
x,y,z
2^8/283
x+87,
y+131,
z+x*y
```

`zeebra -f aes.ms --task solutions` prints the one point `[87, 131, 193]`: `{57}*{83} = {c1}` in
the AES field (FIPS 197, section 4.2).

- **An integer is not reduced modulo `p`.** `5` over `GF(3^2)` is `a + 2`, not `2`. An index at or
  above `p^k` is an input error.
- **Every task is served**, by the same code as over a prime: the solver is generic over its
  field. `--task solutions` gives the points with coordinates in `GF(p^k)`, so a system with
  coefficients in `GF(p)` can be solved over an extension by declaring it there.
- **Exit status.** A modulus that is reducible, not monic or of another degree than the line says
  is status 1. A degree above 8, a characteristic above `2^31 - 1` or more than 10 variables is
  status 2.
- **A library caller** who wants coefficients written in the generator, `(a^2+1)*x`, uses
  `runtime_ring::PolynomialRing` ([A ring chosen at run time](runtime-ring.md#over-an-extension-field)).

The ten widths over the extension field added 9.0 MB to the release binary, 92.8 MB to 101.8 MB
on macOS arm64 at `2f0f51a8`: 0.9 MB a width, each a copy of the solver over one more field.

## Exit status

| Status | Meaning |
|---|---|
| 0 | The answer was written |
| 1 | Bad input or command line: unreadable file, malformed format, unparsable generator, a characteristic below `2^31` that is not prime |
| 2 | Unsupported: the field or variable count is not served, or the ideal is positive-dimensional for a task that needs a finite quotient |
| 3 | Stopped by `--time-limit` or by a computation budget before there was an answer |
| 4 | Internal failure. Please report it with the input file |

The message on standard error says which case it is. A limit stop (3) is never reported as an
unsupported input (2), and neither prints a partial answer.

## The differential tool

`zeebra-differential`, the maintainer's sweep against a local Singular, is no longer installed by
`cargo install zeebra`. It is behind the `differential-tool` feature; see
[External engines](external-engines.md).
