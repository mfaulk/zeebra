# Zeebra guides

User guides to Zeebra's public API, one per area. Each guide explains what a module does, what it
costs, and where its limits are, with examples. Every Rust example in these files is compiled and
run by `cargo test --doc`, so the code shown matches the current API.

New to Zeebra? Start with [finite fields](finite-fields.md), then
[solving polynomial systems](solving-systems.md). Together they cover what the root
[README](../../README.md) quickstart does, in more depth.

Coming from Sage, Magma or Singular? [The Rosetta page](rosetta.md) maps their calls to Zeebra's,
one table per area, and says what Zeebra does not do yet.

## Arithmetic

| Guide | Covers |
|---|---|
| [Finite fields](finite-fields.md) | Prime fields from 31 to 255 bits, binary and extension fields, and what their arithmetic costs |
| [Extension-field encoding](extension-field-encoding.md) | Python field identity, integer and coefficient order, compatible defaults, and provenance |
| [Polynomials](polynomials.md) | Multivariate arithmetic, GCD and squarefree decomposition, composition, univariate factorization, permutation polynomials, multilinear polynomials and sumcheck |
| [Number-theoretic transform](ntt.md) | The NTT and the univariate operations built on it: multiplication, division, evaluation, interpolation, root finding |
| [Linear algebra](linear-algebra.md) | Dense and sparse matrices over a finite field, and the echelon backends F4 selects between |
| [Integers and factoring](number-theory.md) | Integer roots, perfect powers, Lenstra's elliptic curve method |
| [Error-correcting codes](reed-solomon.md) | Reed–Solomon encoding, erasure recovery, and a decoder that verifies its own correction; linear codes from a matrix, with distance, weights and syndrome decoding under a budget; BCH codes |

## Gröbner bases and solving

| Guide | Covers |
|---|---|
| [Gröbner bases](grobner-bases.md) | Buchberger's algorithm, monomial orders, reduction against a given basis, zero-dimensional classification, FGLM order conversion |
| [F4 and Hilbert functions](f4.md) | Faugère's F4, its resource budgets, the opt-in signature F4, and the Hilbert functions that predict its cost |
| [Solving polynomial systems](solving-systems.md) | Zero-dimensional solving end to end: routes, resultants, solution verification, and how the solver chooses |
| [Command line](cli.md) | The `zeebra` binary: msolve's input format and output layout, tasks, flags and exit codes |
| [Python](python.md) | The `zeebra` package: bases, points and eliminants in process, with budgets and typed exceptions |
| [galois 0.4.12 migration](galois-migration-0.4.12.md) | Installation, array and polynomial conversion, field encodings, coding, transforms and tested compatibility |
| [galois compatibility](galois-compatibility.md) | Pinned API inventory and tested operation coverage for Python arrays |
| [A ring chosen at run time](runtime-ring.md) | `runtime_ring`: one dispatch from a field and a variable count held as values onto the const-generic types, for a front end |
| [Sage](sage.md) | Running Zeebra on a Sage ideal: bases, points and eliminants, as Sage objects |
| [Julia and Oscar](julia.md) | Running Zeebra on an Oscar, Nemo or AbstractAlgebra ideal: bases, points and eliminants, in the same ring |
| [F4 matrix files](f4-matrix-files.md) | Capturing an F4 matrix once and replaying its elimination offline |

## Constraint systems

| Guide | Covers |
|---|---|
| [Checked R1CS import](r1cs.md) | Importing R1CS constraint systems under explicit limits, checking assignments, and expanding constraints into polynomials; CCS, Noir circuits from their printed ACIR, Plonky3 AIRs, halo2 circuits, and whether a circuit's inputs force its outputs |

## Working on Zeebra

| Guide | Covers |
|---|---|
| [Building, testing and CI](development.md) | Toolchain, test suites, what CI enforces, and what to run before opening a PR |
| [Benchmarking and measurement](benchmarking.md) | Benchmark suites, instrumented examples, and the rules for publishing a measurement |
| [External engines](external-engines.md) | Differential testing against Singular, and driving msolve, Groebner.jl and other engines as comparands |
| [Status](status.md) | A running record of what Zeebra implements |

## Citing Zeebra

If you use Zeebra in a paper, cite the software. [`CITATION.cff`](../../CITATION.cff) at the
repository root carries the metadata, and GitHub's "Cite this repository" button exports it as
BibTeX or APA. For the current release:

```bibtex
@software{zeebra,
  author  = {Faulkner, Matthew},
  title   = {Zeebra: high-performance computational algebra over finite fields},
  version = {0.11.0},
  year    = {2026},
  url     = {https://github.com/mfaulk/zeebra},
  license = {MIT}
}
```

Name the version you used and, if you built from a clone rather than a crates.io release, the
commit (`git rev-parse --short HEAD`). 
