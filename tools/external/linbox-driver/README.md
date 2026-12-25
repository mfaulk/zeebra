# LinBox block-Krylov driver

A standalone C++ program (#2003) that loads one of Zeebra's FGLM multiplication operators and
runs LinBox's scalar and block Krylov pieces on it, each stage on its own clock and each result
checked against Zeebra's direct evaluation of the same thing. It is Zeebra's own code, written
against LinBox's public headers; no LinBox, Givaro or FFLAS-FFPACK source is copied. LinBox and
FFLAS-FFPACK are LGPL-2.1-or-later ("linking only" in
[`external-provenance-policy.md`](../../../docs/research/external-provenance-policy.md) §2) and
Givaro's headers state CeCILL-B; all three are reached only from this separate executable, which
is never linked into Zeebra and is **not built by cargo or by CI**.

The findings are in
[`docs/research/2003-linbox-block-krylov.md`](../../../docs/research/2003-linbox-block-krylov.md).

## The pin

| | Version | Source |
|---|---|---|
| LinBox | 1.7.1 | conda-forge `linbox-1.7.1-h911ad88_7` (osx-arm64), sha256 `50d3522a…d051e07c` |
| Givaro | 4.2.2 | conda-forge `givaro-4.2.2-he0feaea_0` |
| FFLAS-FFPACK | 2.5.0 | conda-forge `fflas-ffpack-2.5.0-h0923912_3` |
| BLAS | OpenBLAS 0.3.34 | conda-forge `libopenblas-0.3.34-openmp_h5e6e99c_1` |
| GMP, NTL, FLINT | 6.3.0, 11.6.0, 3.6.0 | the same prefix; LinBox's link line names them |
| Compiler | Apple clang 17.0.0 (clang-1700.6.3.2), arm64 | the system's `c++`; the prefix holds no compiler |
| Flags | `-std=c++17 -O3 -DNDEBUG` and `pkg-config --cflags linbox` (`-DDISABLE_COMMENTATOR -pthread -DFFLAS_COMPILED -DFFPACK_COMPILED`) | `Makefile`; printed by `linbox-driver --version` |

The upstream is <https://github.com/linbox-team/linbox>; the conda package builds the v1.7.1
release tarball, and the citations below are to the headers that package installs, as
`linbox/<path>:<line>` (read 2026-12-24). conda-forge's metadata labels its Givaro package
`GPL-2.0-or-later`, while every Givaro header in it states CeCILL-B
(`givaro/modular-integral.h:4`); either permits what is done here.

**Threads.** The conda-forge build is not OpenMP-enabled: `__FFLASFFPACK_USE_OPENMP` is undefined
in `fflas-ffpack/config.h`, so `linbox/linbox-config.h:34-36` leaves `__LINBOX_USE_OPENMP`
undefined (the prefix's OpenBLAS is an OpenMP build, and none of the stages below calls it on a
hot path). With OpenMP, the pieces used here would gain two parallel loops inside the Coppersmith
generator (`linbox/algorithms/block-coppersmith-domain.h:575-602`) and nothing in the sequence:
`BlackboxBlockContainer` applies the operator to a block one column after another. Every figure
from this driver is one thread.

## Building

```sh
make -C tools/external/linbox-driver PREFIX=$HOME/.local/opt/linbox OUT=<a directory outside the checkout>
make -C tools/external/linbox-driver PREFIX=... OUT=... smoke     # about 30 s
```

`PREFIX` is the install prefix of the three libraries (their pkg-config files are read from
`$PREFIX/lib/pkgconfig`), `CXX` the compiler and `OPT` the optimisation flags; the binary is linked
with an rpath to the prefix. A prefix that fits is
`micromamba create -p <prefix> -c conda-forge linbox=1.7.1`.

## Fields

LinBox runs in whichever Givaro field the caller names, and which of them it computes **exactly**
in was measured, not assumed. `smoke.py` holds the table below: it builds a matrix with a known
minimal polynomial, computes every product, sequence and polynomial with Python's integers, and
fails if a field does better or worse than this.

| `--field` | Givaro field | p < 2³² | p between 2³² and 2⁶⁴ |
|---|---|---|---|
| `int64` | `Modular<int64_t>` | exact at every stage | not run: past Givaro's maximum cardinality for the type, 2³² |
| `uint64` | `Modular<uint64_t>` | products, sequences, scalar Massey and Coppersmith exact; **`PM_Basis` wrong at every block width above 1** | not run, as above |
| `uint128` | `Modular<uint64_t, __uint128_t>` | as `uint64` | **the sparse product itself is wrong** |
| `recint` | `Modular<RecInt::ruint128, RecInt::ruint256>` | exact at every stage | exact at every stage |
| `integer` | `Modular<Givaro::Integer>` | exact at every stage | exact at every stage; the faster of the two |
| `auto` | | `int64` | `integer` |

Three defects of LinBox 1.7.1 and FFLAS-FFPACK 2.5.0 are behind the bold cells, and each is
reproduced by `make smoke`:

1. **A 64-bit product in a 64-bit word.** Givaro's own scalar arithmetic in
   `Modular<uint64_t, __uint128_t>` is exact up to 2⁶⁴ − 1 (2 million random operations of each
   kind at three 64-bit primes, no error). LinBox does not use it for a sparse product or a dot
   product: `FieldAXPY` and `DotProductDomain` are specialised for
   `Givaro::Modular<uint64_t, Compute_t>` with every `Compute_t`
   (`linbox/ring/modular/modular-unsigned.h:1165` and `:1247`), and
   the specialisation accumulates `(uint64_t) a * (uint64_t) x` in one 64-bit word with a
   correction for the carry of the sum only. Above 2³² the product itself overflows, and nothing
   reports it. A scalar Krylov sequence in that field is wrong from its second term, and the
   Massey loop that reads it need not stop.
2. **A wrong order basis.** `OrderBasis::PM_Basis` (`linbox/algorithms/polynomial-matrix/order-basis.h`),
   which `BlockMasseyDomain::left_minpoly_rec` calls, returns a matrix that is not an approximant
   basis when the element type is `uint64_t` and the block is wider than one, already at p = 101.
   FFLAS-FFPACK routes `Modular<uint64_t, Compute>` through its delayed-reduction mode
   (`fflas-ffpack/field/field-traits.h:171`), and the same call is exact in `Modular<int64_t>`,
   in `Modular<double>` below 2²⁶, and in the two multiprecision fields, which go through a
   residue number system (`:182-183`). `Modular<uint32_t, uint64_t>` and
   `Modular<int32_t, int64_t>` are exact at 101 and wrong at KoalaBear.
3. **Two pieces that do not compile.** `BlockMasseyDomain::left_minpoly`, the iterative
   generator, uses `TriangularBlasMatrix<Field>` and `getPointer` as they were before 1.7
   (`linbox/algorithms/block-massey-domain.h:382-399`); the driver keeps the call behind
   `-DDRIVER_ITERATIVE_MASSEY` so the failure can be seen. `BlockCoppersmithDomain`'s
   two-argument constructor does not compile either, because its copy constructor is declared
   with two template arguments (`linbox/algorithms/block-coppersmith-domain.h:88`); passing the
   third argument, the early-termination threshold, avoids it.

`ModularExtended<double>` (up to 2⁵⁰) does not compile with FFLAS's matrix product. Givaro's
`Montgomery<RecInt::ruint128>` was not tried.

## What it runs

```text
linbox-driver run --operator FILE [--reference FILE] [--field F] [--widths 1,2,4,8]
                  [--methods massey-rec,coppersmith] [--lengths hnrs,linbox,even,short]
                  [--slack 32] [--apply-repeats 200] [--independent 8] [--no-scalar]
linbox-driver planted --sequence FILE [--field F] [--methods ...]
linbox-driver --version
```

`run` prints one JSON object. Its stages, each on its own clock:

| Stage | LinBox piece | Reply |
|---|---|---|
| Load | the driver's reader | `load_s` |
| Format conversion | `SparseMatrix<Field, SparseMatrixFormat::CSR>` of `T`, and of `Tᵗ`, by `setEntry` in row order | `convert_s`, `convert_transpose_s` |
| One application | `apply` and `applyTranspose`, the mean of `--apply-repeats` | `apply_s`, `apply_transpose_s`, `apply_stored_transpose_s` |
| Scalar sequence | `BlackboxContainer`: `uᵗ Tᵏ v` | `scalar_sequence_s`, `scalar_applications` |
| Scalar recurrence | `MasseyDomain::minpoly` on the recorded terms (Berlekamp–Massey, quadratic) | `scalar_massey_s`, `scalar_minpoly_degree` |
| Independent projections | the same two stages with column `i` of each block, `--independent` times | `independent_sequence_s`, `independent_massey_s` |
| Block sequence | `BlackboxBlockContainer`: `Uᵗ Tᵏ V`, `w × w`, with the cumulative time after each term | `blocks[].sequence_s`, `applications` |
| Left generator | `BlockMasseyDomain::left_minpoly_rec`, which is `OrderBasis::PM_Basis` at shift `(0,…,0,1,…,1)` | `results[]` with `method: massey-rec` |
| Right generator | `BlockCoppersmithDomain::right_minpoly` (Coppersmith's block Berlekamp–Massey, quadratic) | `results[]` with `method: coppersmith` |
| Determinant | the driver's own: the generator evaluated at `D + 1` points, eliminated, interpolated | `determinant_s`, `determinant_degree` |

`linbox/algorithms/block-wiedemann.h` and `coppersmith.h` are solvers of a linear system. A
solve is not a generator of the sequence and is not run: it cannot stand in for a conversion.

**How many terms.** The block sequence is `S_k = Uᵗ Tᵏ V` with `w` columns each side, and a
generator of determinant degree `D` has row degrees about `D / w` on both sides.

| `--lengths` | Terms | Source |
|---|---|---|
| `hnrs` | `2 ⌈D / w⌉ + 1` | Hyun, Neiger, Rahkooy and Schost, *Block-Krylov techniques in the context of sparse-FGLM algorithms* (arXiv:1712.04177), Theorem 2.6 with §5: `d_l + d_r + 1` terms determine a minimal generator, for degree bounds `d_l`, `d_r` on a left and a right generator |
| `linbox` | `2 max(⌊D / w⌋, 1) + 10` | what `BlackboxBlockContainerBase` sets as its own size (`linbox/algorithms/blackbox-block-container-base.h:52`, `:111`) |
| `even` | `2 ⌈D / w⌉` | the length #1964's planted sequences used |
| `short` | `2 ⌈D / w⌉ − 1` | one fewer, to see the generator stop being determined |
| scalar | `2D + 2` terms, `2D + 1` applications | `BlackboxContainerBase` sizes itself `2D` (`linbox/algorithms/blackbox-container-base.h:65-69`) and `MasseyDomain` reads `DEFAULT_ADDITIONAL_ITERATION = 2` more (`linbox/algorithms/massey-domain.h:65`, `:205`) |
| Coppersmith | its own: `terms_read` | it pulls terms until its discrepancy has been zero for 10 in a row (`DEFAULT_BLOCK_EARLY_TERM_THRESHOLD`, `block-coppersmith-domain.h:51`); measured at `2 ⌈D / w⌉ + 10` |

A term costs `w` applications, so a width costs `w (L − 1)` of them for `L` terms, and the reply
gives the count and the cumulative time for each rule.

**What is checked in the reply.** With `--reference`, each of these is compared with Zeebra's
value, term for term: `forward_product_matches`, `transpose_product_matches`,
`scalar_sequence_matches`, `blocks[].sequence_matches`, `scalar_minpoly_is_zeebra_minpoly`, and
for every generator `determinant_is_zeebra_minpoly` (after dividing by the leading coefficient)
and `annihilates_recorded` (the generator applied to every recorded term, the ones it was not
computed from included). The exit status is 1 if a product or a sequence differs; a generator's
verdict is in its own entry, since a rule such as `short` is run to see it fail.

## Formats

Both files are ASCII, one record a line, written by `examples/fglm_operator_export.rs`; a digest
of a file is the SHA-256 of its bytes.

```text
zeebra-fglm-operator v1
row <id>                               the frozen record's id
input_digest <hex>                     its normalized_input_digest
modulus <p>
variables <N> <name> ...               in the record's order
variable <N-1> <name>                  the operator is multiplication by the last variable
dimension <D>
orientation column                     column j is the normal form of x * b_j
order grevlex ascending                b_0 < b_1 < ... is the staircase below
block 8
seed_scalar 57210394 ...               left column 0: the scalar route's own first projection
seed_block 2003 ...                    the other block columns
staircase <D>
<D lines: the N exponents of b_i>
entries <nnz>
<nnz lines: i j c, sorted by j then i: T[i][j] = c>
left <D> 8
<D lines: row i of the left block U, 8 residues>
right <D> 8
<D lines: row i of the right block V; column 0 is the class of 1>
end
```

Residues are decimal, in `[0, p)`. Width `w` uses the first `w` columns of each block. Left
column 0 is the projection `try_conversion` draws first (`src/grobner/fglm/wiedemann.rs`,
`StdRng::seed_from_u64(0x368_f61a)`, `D` draws), so the scalar sequence `uᵗ Tᵏ e₁` is the
sequence Zeebra's own scalar route computes on the row. The operator is rebuilt from the frozen
basis by `fglm_operator_export --catalog <frozen.json> --id <id> --out <dir>`, and the file is the
same bytes at any worker count.

```text
zeebra-fglm-reference v1
operator_sha256 <hex>                  the operator file these were computed from
modulus <p>
dimension <D>
forward <D>                            T x, for x = left column 1, one residue a line
transpose <D>                          Tᵗ x
scalar <2D+2>                          u_0ᵗ Tᵏ v_0
block <n>                              lines "k w values...": S_k at the widest w that still
                                       needs term k, row-major; narrower widths are its corner
minpoly <D+1>                          Zeebra's berlekamp_massey of the first 2D scalar terms,
                                       monic, low to high
conversion agrees|differs|not-shape|skipped
                                       whether fglm_to_lex's last-variable polynomial is it
end
```

A width's reference runs to `2 ⌈D / w⌉ + 32` terms. `examples/matrix_generator.rs --dump FILE`
writes the third format, a planted sequence with Zeebra's generator's row degrees and the
determinants of that generator and of the planted matrix at three points, which
`linbox-driver planted` reads:

```text
zeebra-matrix-sequence v1
modulus <p>
width <w>
dimension <D>
length <L>                             terms the generators are computed from
slack <s>                              held-out terms after them
terms
<L+s lines: one w x w term, row-major>
degrees
<w row degrees of Zeebra's generator>
determinants 3
<3 lines: x  det(Zeebra's generator)(x)  det(planted matrix)(x)>
end
```
