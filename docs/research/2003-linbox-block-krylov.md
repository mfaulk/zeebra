# LinBox's block Krylov pieces on Zeebra's FGLM operators: exported, verified and timed on a laptop (#2003)

**Verdict:** pending. On a laptop LinBox 1.7.1 reproduces Zeebra's sequences and minimal polynomials bit for bit on three exported operators, but it is exact above 2³² only in multiprecision fields where one application costs 13 to 28 times Zeebra's, it applies a block one column after another on one thread, and its generators are 2 to 260 times slower than Zeebra's own, so the laptop stage recommends rejecting it as a route; the bench host's read at D = 2,187, 2,401 and 16,807 remains.

**Measured at:** Zeebra `8f3466667953628dd40bb756962a10621bebc650` (tag
`measured/2003-linbox-block-krylov`), 2026-12-24. LinBox 1.7.1, Givaro 4.2.2 and FFLAS-FFPACK
2.5.0 from conda-forge (`linbox-1.7.1-h911ad88_7`, osx-arm64; not OpenMP-enabled), linked from
`tools/external/linbox-driver`, built with Apple clang 17.0.0 and `-std=c++17 -O3 -DNDEBUG`.
Apple M4 Pro (10 performance and 4 efficiency cores, 48 GB), macOS 15.7.3 arm64; Zeebra under
rustc 1.95.0, `--release` (thin LTO, 16 codegen units).
**Development figures, unpinned, laptop:** direct invocation on a shared machine while two other
sessions were timing, at a one-minute load of 4.1–9.8 before a cell.
[Records, tables and reproduction](../../research/2003-linbox-block-krylov/README.md).

Figures quoted in §7 from [#1964's note](1964-block-wiedemann.md) are that note's own, at its
commits, on the bench host; they are marked where they appear.

This is the laptop stage of #2003: the first two items of its checklist (the export, and LinBox
checked against Zeebra's direct evaluation) and a development comparison on the rows a laptop
holds. Nothing under `src/` changed and no default moved.

## 1. Three different things, kept apart

| | What it is | Who supplies it here |
|---|---|---|
| **A sequence** | `uᵗ Tᵏ v`, or `Uᵗ Tᵏ V` for blocks of `w` columns: operator applications and projections | Zeebra (its scalar route), LinBox (`BlackboxContainer`, `BlackboxBlockContainer`) |
| **A generator** | the minimal polynomial of the scalar sequence, or a `w × w` matrix generator whose determinant is that polynomial | Zeebra (`berlekamp_massey`; `examples/matrix_generator` for a matrix), LinBox (`MasseyDomain`, `BlockMasseyDomain::left_minpoly_rec`, `BlockCoppersmithDomain`) |
| **A conversion** | the lex basis: the last variable's polynomial, every other variable's parametrisation, and a certificate that they generate the ideal | Zeebra only |

LinBox's `block-wiedemann.h` and `coppersmith.h` solve a linear system. A solve yields neither a
generator nor a basis and was not run: it cannot stand in for FGLM. No LinBox row below is a
conversion, and no figure of this note is a conversion-to-conversion ratio.

## 2. Provenance

| | |
|---|---|
| Upstream | <https://github.com/linbox-team/linbox>, release 1.7.1, as conda-forge packages it: `linbox-1.7.1-h911ad88_7` (sha256 `50d3522a6ae5d9c21336ee86b3d283b060dc52bd45fcff1e2792de56d051e07c`), `givaro-4.2.2-he0feaea_0`, `fflas-ffpack-2.5.0-h0923912_3`, `libopenblas-0.3.34-openmp_h5e6e99c_1` |
| Terms | LinBox and FFLAS-FFPACK: LGPL-2.1-or-later, "linking only" ([`external-provenance-policy.md`](external-provenance-policy.md) §2). Givaro: CeCILL-B in every header (`givaro/modular-integral.h:4`); conda-forge's metadata says `GPL-2.0-or-later`. The driver is Zeebra's own C++ in a separate executable; no source of the three is in the repository and none is linked into the crate (§2.1 of the policy stands) |
| Build | `make -C tools/external/linbox-driver`: the system's `c++`, `-std=c++17 -O3 -DNDEBUG`, and `pkg-config --cflags --libs linbox`. Not built by cargo or CI. Nothing was installed into the prefix: it holds no compiler |
| ISA | arm64 on both sides, no `-mcpu` and no `target-cpu`; the conda libraries are the generic osx-arm64 builds |
| Inputs | #1963's frozen grevlex bases, regenerated with `manifest.py freeze` and equal to their pins in `research/1963-conversion-ladder/bases.json`; the exported operators' SHA-256 are in §3 |
| Field representation | residues in `[0, p)` as decimal text; in LinBox `Givaro::Modular<int64_t>` at KoalaBear and `Givaro::Modular<Givaro::Integer>` at the two 64-bit primes (§4) |
| Variable order | the record's; the operator is multiplication by the last variable in the quotient's grevlex-ascending staircase, column-oriented |
| Output contract | products, sequence terms and polynomial coefficients as residues, compared term for term with Zeebra's; a generator by its row degrees and its determinant |
| Workers | LinBox: one thread, the only count this build supports. Zeebra: 1 and 8 |

Citations to LinBox are to the headers that package installs, `linbox/<path>:<line>`, read
2026-12-24.

## 3. The export

`examples/fglm_operator_export.rs` reads a frozen record, builds the quotient algebra and writes
two files: the operator of multiplication by the last variable with two blocks of eight projection
columns (`zeebra-fglm-operator v1`), and Zeebra's own evaluation of what another engine is to
reproduce (`zeebra-fglm-reference v1`): `T x`, `Tᵗ x`, the scalar sequence to `2D + 2` terms, the
block sequences at widths 1, 2, 4 and 8 to `2⌈D/w⌉ + 32` terms, and the minimal polynomial. Both
formats are specified in the [driver's README](../../tools/external/linbox-driver/README.md). Left
column 0 is the projection the scalar route draws first and right column 0 is the class of 1, so
the scalar sequence is the one Zeebra's own conversion computes on the row.

It uses the public API only: `QuotientAlgebra::new`, `operator`, `column_entries`, `apply`,
`quotient_basis`, `one`, and `berlekamp_massey`. **One accessor is missing:**
`MultiplicationOperator::apply_transpose` is `pub(super)`, so the transpose product in the
reference is computed from the exported entries and not by the library's own kernel.
`QuotientAlgebra::new` also builds all `N` operators where the conversion builds one, which is why
the export of the 21-variable row takes 9.9 s on one worker against the conversion's 0.06 s of
operator construction.

| Row | D | p | Variables | Entries | Density | Operator SHA-256 | Reference SHA-256 |
|---|--:|---|--:|--:|--:|---|---|
| `pt-poseidon2-rf2-rp3-s0@koalabear` | 2,187 | 2³¹ − 2²⁴ + 1 | 21 | 919,935 | 19.23% | `d942199388aced4f62d36de59ef625747998eba0069b0d45a8e5029088b21b32` | `d60ff012cb18230c1c1be750ae6306cbec67cc95fdf5c8a0719c13c7a58eb48e` |
| `pt-feistel-mimc-r7@w59` | 2,187 | 2⁶⁴ − 59 | 7 | 5,465 | 0.11% | `ccf6ac1477a298b14f87af58dae438dc1a88964c6896c924bd7c70f326665715` | `05fa895e10e26fd032ec6dc926293aea0de1ac23fdc2410c146d1f5a9e730b7f` |
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | 2,401 | 2⁶⁴ − 2³² + 1 | 11 | 568,579 | 9.86% | `70ff3cf3531f2214164932b3defabed971e191612646d57549491fba3136ecac` | `47f0a443b89c2bf62b67cf588da2537c2daa94a7b75c436dfe5452d2e429c1e6` |

Each file is the same bytes written at one worker and at eight, each frozen record's digest is
#1963's pin, and on each row the reference's minimal polynomial is the last-variable polynomial
`fglm_to_lex_with_options` returns under the Wiedemann route. The example's tests (written first,
and seen to fail on stubs) hold the export of a two-variable ideal to a matrix and a sequence
worked by hand, the exported products to the library's `apply` and to the adjoint identity, the
digest across runs and worker counts, and a damaged file to a refusal.

## 4. What LinBox 1.7.1 offers, and what works

| Piece | Header | Result |
|---|---|---|
| Sparse black box | `SparseMatrix<Field, SparseMatrixFormat::CSR>` | works; filled row by row (in the export's column order `setEntry` took 49 s for 919,935 entries, in row order 0.3 s) |
| Scalar sequence | `BlackboxContainer` | works |
| Scalar recurrence | `MasseyDomain::minpoly` | works; reads `2D + 2` terms |
| Block sequence | `BlackboxBlockContainer` | works; **applies the block one column after another**, so a width costs the applications of a scalar sequence and no fewer seconds |
| Left generator, divide and conquer | `BlockMasseyDomain::left_minpoly_rec` (`OrderBasis::PM_Basis`) | works in three of the five fields tried (below) |
| Left generator, iterative | `BlockMasseyDomain::left_minpoly` | **does not compile** (`block-massey-domain.h:382-399` uses 1.6's `TriangularBlasMatrix`) |
| Right generator | `BlockCoppersmithDomain::right_minpoly` | works, once given its third constructor argument (the two-argument form does not compile, `block-coppersmith-domain.h:88`) |
| Older σ-basis | `sigma-basis.h` | not tried |
| Block Wiedemann, Coppersmith solvers | `block-wiedemann.h`, `coppersmith.h` | linear solves; not run (§1) |
| Parallelism | | none in this build: `__LINBOX_USE_OPENMP` is undefined. With it, two loops inside the Coppersmith generator would be parallel (`block-coppersmith-domain.h:575-602`) and the sequence still serial |

**Fields.** LinBox computes in whichever Givaro field it is given, and which of them it is exact
in had to be measured. `tools/external/linbox-driver/smoke.py` holds this table against values
computed with Python's integers and fails if a field does better or worse:

| Givaro field | p < 2³² | p between 2³² and 2⁶⁴ |
|---|---|---|
| `Modular<int64_t>` | exact at every stage | not run: past the type's maximum cardinality |
| `Modular<uint64_t>` | **the order basis is wrong at every width above 1**; the rest exact | not run, as above |
| `Modular<uint64_t, __uint128_t>` | as `Modular<uint64_t>` | **the sparse product is wrong** |
| `Modular<RecInt::ruint128, RecInt::ruint256>` | exact | exact |
| `Modular<Givaro::Integer>` | exact | exact, and 2.4 times faster than RecInt on the Goldilocks operator |

Two of these are silent wrong answers, and they are the most important thing this stage found
about LinBox:

1. **Above 2³², LinBox's sparse product in `Givaro::Modular<uint64_t, __uint128_t>` is wrong.**
   Givaro's own scalar arithmetic in that field is exact (2 million random operations of each
   kind at three 64-bit primes), but `FieldAXPY` and `DotProductDomain` are specialised for
   `Givaro::Modular<uint64_t, Compute_t>` at every `Compute_t`
   (`linbox/ring/modular/modular-unsigned.h:1165`, `:1247`) and accumulate
   `(uint64_t) a * (uint64_t) x` in one 64-bit word. On the Goldilocks and the 2⁶⁴ − 59 operator
   both `T x` and `Tᵗ x` differ from Zeebra's, at 0.7 ns an entry, which is the speed the exact
   fields do not have. Reproduce: `linbox-driver run --operator <operator.zfo> --reference
   <reference.zfr> --field uint128 --no-scalar --independent 0 --widths ""` prints
   `"forward_product_matches":false` and exits 1.
2. **`PM_Basis` returns a matrix that is not an approximant basis** when the element type is
   `uint64_t` and the block is wider than one, already at p = 101, and also in
   `Modular<uint32_t, uint64_t>` at KoalaBear. FFLAS-FFPACK sends those types through its
   delayed-reduction matrix product (`fflas-ffpack/field/field-traits.h:171`); the same call is
   exact in `Modular<int64_t>` and in the multiprecision fields. Reproduce: `make -C
   tools/external/linbox-driver OUT=<dir> smoke` prints `massey-rec w>1: WRONG` on the two
   `uint64_t` lines of each 31-bit prime.

So the timed cells run KoalaBear in `Modular<int64_t>` and the 64-bit rows in
`Modular<Givaro::Integer>`. `Montgomery<RecInt::ruint128>` was not tried; `ModularExtended<double>`
does not compile with FFLAS's matrix product.

## 5. Verification

Every timed LinBox process carries the reference and compares before it reports
([tables §3](../../research/2003-linbox-block-krylov/tables.md)):

| Row | `T x` and `Tᵗ x` | Scalar sequence, `2D + 2` terms | Block sequences, w = 1, 2, 4, 8 | Scalar minimal polynomial | Independent projections of degree D | Generators with determinant Zeebra's polynomial |
|---|---|---|---|---|---|---|
| KoalaBear, D = 2,187 | 15 of 15 processes | 3 of 3 | 12 of 12 (24,996 terms) | 3 of 3 | 24 of 24 | 36 of 36 |
| 2⁶⁴ − 59, D = 2,187 | 15 of 15 | 3 of 3 | 12 of 12 (24,996 terms) | 3 of 3 | 24 of 24 | 36 of 36 |
| Goldilocks, D = 2,401 | 15 of 15 | 3 of 3 | 12 of 12 (27,408 terms) | 3 of 3 | 6 of 6 | 36 of 36 |

"Bit for bit" is residue for residue. A generator counts when the determinant of the `w × w`
matrix has degree D, equals Zeebra's `berlekamp_massey` polynomial after dividing by its leading
coefficient, and the generator annihilates every recorded term, those it was not computed from
included (the reference runs 32 terms past `2⌈D/w⌉`). The determinant is the driver's own (evaluation at `D + 1` points and interpolation),
not a LinBox routine. All three rows are in shape position: every projection's polynomial has
degree D.

**The planted generator.** `examples/matrix_generator.rs --dump` (new) writes a planted sequence
with Zeebra's generator's row degrees and the determinants of that generator and of the planted
matrix at three points. On six cases (2³¹ − 1 at `w, D` = 1, 40; 4, 67; 8, 200; Goldilocks at
4, 67 and 8, 200; 2⁶⁴ − 353 at 2, 51), and on the 84 larger cells of §6, both LinBox generators
have Zeebra's row degrees and a determinant proportional to Zeebra's and to the planted matrix's.

**How many terms.** `left_minpoly_rec` on the two D = 2,187 rows, at each width:

| Terms | KoalaBear | 2⁶⁴ − 59 | |
|---|---|---|---|
| `2⌈D/w⌉ − 1` | not determined at any width (degree 2,184 or 2,186) | the same | one too few |
| `2⌈D/w⌉` | determined at every width | determined | what #1964's planted sequences use |
| `2⌈D/w⌉ + 1` | determined | determined | Hyun, Neiger, Rahkooy and Schost (arXiv:1712.04177), Theorem 2.6 with §5: `d_l + d_r + 1` terms for degree bounds `d_l`, `d_r` on a left and a right generator |
| `2⌊D/w⌋ + 10` | determined | determined | what `BlackboxBlockContainerBase` sizes itself to (`blackbox-block-container-base.h:52`, `:111`) |
| `2⌈D/w⌉ + 10` | determined | determined | what `BlockCoppersmithDomain` reads before its own stopping rule fires |

The timed block cells use `2⌈D/w⌉ + 1` for `PM_Basis` and Coppersmith's own count for
Coppersmith; a term costs `w` applications, so every width costs `2D` applications to within 2%.
The scalar route reads `2D + 2` terms (`MasseyDomain` reads two past the container's `2D`,
`massey-domain.h:65`, `:205`).

## 6. Measurements

Medians of three fresh processes; the tables give minimum and maximum.

**One application** (µs; [tables §4](../../research/2003-linbox-block-krylov/tables.md)):

| Row | Entries | Zeebra `T x` | Zeebra sequence step, 1 worker | 8 workers | LinBox `T x` | LinBox `Tᵗ x` | LinBox ÷ Zeebra's step, one thread |
|---|--:|--:|--:|--:|--:|--:|--:|
| KoalaBear, `Modular<int64_t>` | 919,935 | 464 | 795 | 147 | 680 | 698 | **0.86** |
| 2⁶⁴ − 59, `Modular<Integer>` | 5,465 | 7.25 | 7.07 | 7.05 | 195 | 194 | **27.5** |
| Goldilocks, `Modular<Integer>` | 568,579 | 423 | 791 | 212 | 9,950 | 9,968 | **12.6** |

Zeebra's step is its sequence clock over its products: a transpose product, with the other
variables' moments inside the clock. Two things stand out. At 64 bits LinBox pays 17 to 36 ns an
entry for multiprecision arithmetic against Zeebra's 1.3 to 1.4. At 31 bits LinBox's plain CSR
loop is **faster than Zeebra's sequence step on one thread** (0.74 ns an entry against 0.86), and
Zeebra's step costs 1.7 to 1.9 times its own forward product on both dense rows (§8).

**Stages** (seconds; [tables §5](../../research/2003-linbox-block-krylov/tables.md)). The rows are
not the same work: Zeebra's is a certified conversion, LinBox's stops at a generator of one
sequence. "Build" is the operator from the frozen basis for Zeebra and load plus CSR fill for
LinBox.

| Row | Arm | Threads | Build | Applications | Sequence | Recurrence or generator | Certificate | Sum | Peak RSS (MiB) |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|
| KoalaBear | Zeebra, scalar conversion | 1 | 0.058 | 4,373 | 3.48 | 0.028 (with the lex basis) | 0.003 | 3.60 | 2,008 |
| | Zeebra, scalar conversion | 8 | 0.055 | 4,373 | 0.643 | 0.028 | 0.003 | 0.764 | 2,008 |
| | LinBox, scalar | 1 | 0.407 | 4,375 | 2.95 | 0.006 | none | 3.37 | 131 |
| | LinBox, block w = 1 / 2 / 4 / 8, `PM_Basis` | 1 | 0.41 | 4,374–4,384 | 3.27 / 3.20 / 3.21 / 3.34 | 0.477 / 0.630 / 0.953 / 1.79 | none | 4.16 / 4.25 / 4.57 / 5.53 | 135–201 |
| | LinBox, block, Coppersmith | 1 | 0.41 | 4,383–4,456 | 3.28 / 3.22 / 3.24 / 3.39 | 0.412 / 0.178 / 0.116 / 0.132 | none | 4.10 / 3.81 / 3.76 / 3.94 | 135–201 |
| 2⁶⁴ − 59 | Zeebra, scalar conversion | 1 | 0.001 | 4,373 | 0.031 | 0.044 | 0.007 | 0.084 | 12 |
| | Zeebra, scalar conversion | 8 | 0.001 | 4,373 | 0.031 | 0.044 | 0.007 | 0.083 | 12 |
| | LinBox, scalar | 1 | 0.006 | 4,375 | 0.670 | 0.191 | none | 0.865 | 12 |
| | LinBox, block w = 1 / 2 / 4 / 8, `PM_Basis` | 1 | 0.006 | 4,374–4,384 | 5.28 / 4.60 / 4.52 / 4.60 | 12.2 / 8.08 / 6.43 / 6.48 | none | 17.5 / 12.7 / 11.0 / 11.1 | 34–159 |
| | LinBox, block, Coppersmith | 1 | 0.006 | 4,383–4,456 | 5.29 / 4.62 / 4.56 / 4.68 | 2.29 / 2.48 / 3.41 / 5.32 | none | 7.58 / 7.11 / 7.97 / 10.0 | 34–159 |
| Goldilocks | Zeebra, scalar conversion | 1 | 0.020 | 4,801 | 3.80 | 0.048 | 0.004 | 3.88 | 748 |
| | Zeebra, scalar conversion | 8 | 0.022 | 4,801 | 1.02 | 0.048 | 0.003 | 1.10 | 748 |
| | LinBox, scalar | 1 | 0.353 | 4,803 | 47.6 | 0.230 | none | 48.2 | 136 |
| | LinBox, block w = 1 / 2 / 4 / 8, `PM_Basis` | 1 | 0.35 | 4,802–4,816 | 53.8 / 53.5 / 53.9 / 54.1 | 14.1 / 9.20 / 7.16 / 6.97 | none | 68.2 / 63.0 / 61.4 / 61.4 | 146–265 |
| | LinBox, block, Coppersmith | 1 | 0.35 | 4,811–4,888 | 53.9 / 53.7 / 54.3 / 54.9 | 2.73 / 2.98 / 4.17 / 6.31 | none | 57.0 / 57.1 / 58.9 / 61.5 | 146–265 |

- **Zeebra's peak RSS is not the conversion's.** `m34_matrix` reads the frozen basis (129 MB of
  JSON on the KoalaBear row) and holds it; LinBox's process reads the operator only. The two
  columns are whole processes and are not compared.
- **Equal workers.** At one thread on KoalaBear LinBox's scalar sequence and recurrence take 2.96
  s against Zeebra's 3.48 s of sequence; with Zeebra's operator, lex basis and certificate the
  whole conversion is 3.60 s, and LinBox's sum of 3.37 s contains none of the three. At eight,
  LinBox has no arm and Zeebra's conversion is 0.764 s.
- **A block buys LinBox nothing.** At every width the sequence is the scalar one's applications
  plus `w²` dense dot products a term, taken serially: 8 to 15% over the scalar sequence at
  KoalaBear and Goldilocks, and 7 to 8 times on the sparse 2⁶⁴ − 59 operator, where the dense
  projections outweigh a 5,465-entry product.
- **Independent projections** ([tables §6](../../research/2003-linbox-block-krylov/tables.md)):
  each is one more scalar sequence (2.96 s, 0.75 s and 47.6 s on the three rows), so eight on one
  thread cost 23.7 s, 6.0 s and 381 s against 3.34 s, 4.60 s and 54.1 s for the width-8 block
  sequence.

**The generator alone**, both engines on the same planted sequence, one thread, seconds
([tables §7](../../research/2003-linbox-block-krylov/tables.md), 84 cells):

| Field | D | w | Zeebra quadratic | Zeebra divided | LinBox `PM_Basis` | LinBox Coppersmith |
|---|--:|--:|--:|--:|--:|--:|
| 2³¹ − 1, `Modular<int64_t>` | 9,604 | 1 | 0.389 | 0.0853 | 2.84 | 8.11 |
| | 9,604 | 4 | 0.663 | 0.636 | 6.43 | 2.12 |
| | 9,604 | 8 | 1.13 | 1.64 | 12.0 | 2.34 |
| Goldilocks, `Modular<Integer>` | 2,401 | 1 | 0.0310 | 0.0105 | 14.1 | 2.72 |
| | 2,401 | 4 | 0.0538 | 0.0763 | 7.07 | 4.13 |
| | 2,401 | 8 | 0.102 | 0.192 | 6.94 | 6.38 |

Zeebra's faster arm is ahead of LinBox's faster one in all 28 cells: by 2.1 to 3.4 times at 31
bits and widths 4 and 8, by 6 to 14 at width 2, by 31 to 44 at width 1, and by 62 to 260 times at
Goldilocks. The local
exponent in D between the two largest sizes is 1.93–2.03 for both quadratic methods (Zeebra's
and Coppersmith's), 1.27–1.62 for Zeebra's divided arm, and **1.01–1.33 for `PM_Basis`**, which
has the best slope of the four and the largest constant.

## 7. D = 16,807: an estimate, with what is measured and what is not

Nothing at D = 16,807 ran here ([tables §8](../../research/2003-linbox-block-krylov/tables.md)).

| | Value | Kind |
|---|--:|---|
| LinBox's product over Zeebra's sequence step, Goldilocks, D = 2,401, one thread | 12.6 | **measured**, laptop |
| LinBox's product, ns an entry, `Modular<Integer>` | 17.5 | **measured**, laptop |
| Zeebra's sequence at D = 16,807, one member (s) | 1,545.4 | quoted, bench host, [#1964](1964-block-wiedemann.md) §2 |
| Zeebra's certificate, one member (s); reconstruction (s) | 542.3; 0.9 | quoted, the same |
| Zeebra's conversion, one member; 32 workers (s) | 2,090.8; 196.75 | quoted, the same |
| #1964's modelled block conversion, 32 workers (s) | 120.9–123.0 | quoted, a model |
| Applications, scalar or any block width | 33,615 | counted, `2D + 1` |
| LinBox sequence, one thread (s) | 19,430 | **extrapolated**: 12.6 × 1,545.4 |
| the same from the per-entry cost (s) | 14,610 | **extrapolated**: 17.5 ns × 27,059,270 cells × 0.918 entries a cell × 33,615 |
| LinBox generator (s) | 59–101 (`PM_Basis`), 129–271 (Coppersmith) | **extrapolated** from D = 2,401 by each cell's own exponent |
| Lex basis and certificate, which LinBox does not supply (s) | 543 | charged from Zeebra's quoted figures |
| **Conversion through LinBox, one thread (s)** | **about 20,000** | **extrapolated** |

The quoted baseline predates #2330, as #1964's note says of itself: the moment certificate is now
the default, and on the two dense laptop rows it is under 0.1% of the sequence (§6), so
the 542.3 s charged to both sides is an overcharge that flatters LinBox. Without it the comparison
is the sequences alone, 12.6 to one.

With it, that is 9.6 times Zeebra's one-member conversion and about 100 times its conversion at 32 workers,
before any parallelism LinBox would need and does not have. The generator is the small term on
both sides: #1964 measured Zeebra's own at 1.31 to 4.83 s on one thread at widths 4 and 8, against
59 to 271 s extrapolated here. The two sequence estimates differ by a third because they scale
different things (a ratio taken on a cache-resident operator, and a laptop's cost per entry); the
bench host's read replaces both.

## 8. Recommendation

**Reject LinBox as the route, and recommend no block size from it.** As a laptop-stage
recommendation, for these reasons, in order of weight:

1. **At 64 bits it is exact only in multiprecision fields**, where an application costs 12.6 to
   27.5 times Zeebra's, and the fast word-size field gives wrong products without an error. All
   of the ladder's large rungs are 64-bit.
2. **It has no parallel sequence.** A block of any width is the scalar sequence's applications on
   one thread, so the one thing a block route is for (independent columns on separate members,
   which is #1964's model) is not there to measure.
3. **Its generators are slower than Zeebra's own** at every dimension and width measured, by 2.1
   to 260 times.
4. It supplies neither the lex basis nor a certificate, and by the repository's convention an LGPL
   library is not linked into the crate in any case.

Nothing here moves #1964's choice of width or its model: that model's block sequence is Zeebra's
own team on Zeebra's own kernel, which LinBox does not bear on. What LinBox did supply is a second
implementation that agrees with Zeebra on 77,400 block-sequence terms and 108 generators, and the
sequence-length table of §5.

**One mechanism worth testing, in Zeebra and not from LinBox: the transpose product of the
sequence.** On the two dense rows Zeebra's sequence step on one worker costs 795 and 791 µs
against 464 and 423 µs for its own forward product on the same operator, and LinBox's unremarkable
CSR loop in `Modular<int64_t>` beats the step by 14% at KoalaBear. `transpose_range`
(`src/grobner/fglm/multiplication.rs`) folds each column's dot product with a field
multiplication and a field addition an entry, where LinBox's accumulator delays the reduction to
once a row. Whether a delayed-reduction dot product closes the gap was not tried here, and the
figure is a laptop's: it is a lead, not a finding.

A second, weaker lead is `PM_Basis`'s slope (1.0–1.3 in D against 1.3–1.6 for Zeebra's divided
arm). Its constant puts the crossover with Zeebra's generator far beyond D = 16,807, and #1964
already names the missing piece (a polynomial-matrix product); nothing is proposed.

**What the bench host must confirm before this is a verdict:**

- the 31-bit ratio under pinning, since 0.86 is the one place LinBox is ahead and a laptop's
  one-thread figure does not transfer;
- the 64-bit ratio on the D = 16,807 operator, whose 27 million cells do not fit a cache as the
  D = 2,401 operator does, so that Zeebra's step and LinBox's may move differently;
- the generator at D = 16,807, measured and not extrapolated;
- that the export and the bit-for-bit agreement hold there.

## 9. #2000's rules

| Rule | How it was met |
|---|---|
| Record upstream URL, revision, terms, build, ISA, input digest, field representation, variable order, output contract, effective workers | §2 and §3; the driver's README holds the pin, `linbox-driver --version` prints versions and flags into every record's header |
| Follow the provenance policy and the comparison protocol | LinBox is "linking only": reached from a separate executable, cited by `path:line`, nothing copied. A measurement names its commit (header) |
| Third-party code outside the MIT crate | the driver is Zeebra's own source under `tools/external/`; it is not built by cargo or CI, and the CI lines for this study (`run.py --self-test`, `tables.py --self-test`, the `tables.md` diff) need no LinBox |
| Separate exact bases, probabilistic candidates, verified points, complete solution sets, kernel measurements | §1: every LinBox figure is a kernel measurement (a sequence or a generator); only Zeebra's rows are exact, certified bases; no points or solution sets are involved |
| Compare only like outputs | products with products, sequences with sequences, generators with generators (§6); the stage table says in its heading and its columns that the two sides' sums are different work, and no conversion ratio is formed |
| Independently check results; report unsupported cases, invalid answers, timeouts, memory limits | §5. Invalid answers: the two silent defects of §4. Unsupported: `left_minpoly`, the two-argument Coppersmith constructor, `ModularExtended<double>`, any worker count above one. Timeouts and memory limits: none of 63 timed attempts reached 3,600 s or 16 GiB; during development a sequence in the inexact field did not terminate and was killed by pid |
| Current release builds | Zeebra `--release` at the measured commit; the driver `-O3 -DNDEBUG` against release libraries |
| Equal workers first (one and eight where supported), each engine's best count separately | one thread against one thread in §6; eight is Zeebra only, LinBox having no arm; LinBox's best count is one |
| Wall time, peak RSS, repetition counts and dispersion | three fresh processes a cell, order rotated; median, minimum and maximum in the tables; process wall and `ru_maxrss` in every record |
| Include conversion and verification in end-to-end figures | load and CSR conversion are the "build" column and are in every LinBox sum; the driver's verification is outside the stage clocks and inside the process wall, which the tables give beside the sum |
| Identify one mechanism worth testing, or explain why none | §8: the transpose product of the sequence |
| Held-out inputs | none read. The three rows are #1963's development rungs; its held-out seeds (`s2`, `s3`, `s1`) were not touched and are the bench host's to use |
| Keep laptop and P620 separate | every figure here is a laptop's, labelled; the bench host's figures in §7 are quoted and marked |
| No change to production defaults | nothing under `src/` changed |

## 10. Limits

- Three rows, one family for two of them, and all in shape position. A row that falls back from
  the scalar route was not exported.
- One LinBox build: conda-forge's, on arm64, without OpenMP. A source build with OpenMP, or an
  x86 build with FFLAS's SIMD paths, may differ at 31 bits and was not measured.
- `Montgomery<RecInt::ruint128>` and a field wrapper that bypasses LinBox's inexact
  specialisation were not tried; either could narrow the 64-bit gap, though each product would
  still be a 128-bit reduction.
- The reference's `Tᵗ x` is the example's own gather over exported entries (§3), so the transpose
  check is against the export and not against the library's kernel; the scalar sequence, which
  the library's conversion computes by transposes, agrees through the minimal polynomial.
- Zeebra's one-worker step and its forward product were timed differently (a stage clock over a
  whole sequence, and the median of 21 warm calls), which bears on the 1.7 to 1.9 of §8.

## What remains

The third item of #2003: the pinned read on the bench host at D = 2,187, 2,401 and 16,807.

**A stated gap: how LinBox gets onto the bench host is not settled.** Nothing under
`tools/external/` provisions it. Two candidates, neither tried there: a conda-forge prefix
(`micromamba create -p <prefix> -c conda-forge linbox=1.7.1`, with the system's `g++`), which is
what this stage used and keeps the versions equal; or the 1.7.1 release built from source. The
linux-64 build must be checked for OpenMP and its `--version` line recorded, and `make smoke`
must pass before any timing, since the field table of §4 is a property of the build.

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-2003 RUSTC_WRAPPER=""
BIN=$CARGO_TARGET_DIR/release/examples; S=/buildcache/zeebra-2003
tools/bench-job quiet-needed                                   # wait if it lists a job
cargo build --release --features research-sigf4 --example m34_matrix --example lex_pipeline --example sig_f4_study
cargo build --release --example fglm_operator_export --example matrix_generator
make -C tools/external/linbox-driver PREFIX=<the prefix> OUT=$S/bin smoke

python3 research/1963-conversion-ladder/manifest.py freeze --job short \
    --row pt-poseidon2-rf2-rp3-s0@koalabear --row pt-feistel-mimc-r7@w59 \
    --row pt-poseidon2-rf2-rp2-s0@goldilocks \
    --matrix $BIN/m34_matrix --bin $BIN --out $S/frozen --commit "$(git rev-parse HEAD)"
python3 research/1963-conversion-ladder/manifest.py freeze --job top \
    --row pt-poseidon2-rf2-rp3-s0@goldilocks \
    --matrix $BIN/m34_matrix --bin $BIN --out $S/frozen --commit "$(git rev-parse HEAD)"

tools/bench-reserve.sh reserve                                 # one CCD; release when done
taskset -c <the reserved CPUs> python3 research/2003-linbox-block-krylov/run.py --bench \
    --bin $BIN --driver $S/bin/linbox-driver --frozen $S/frozen --out $S/run \
    --commit "$(git rev-parse HEAD)" --wall-s 43200 --rss-gib 64
tools/bench-reserve.sh release
```

The job names and the reservation are to be checked against `manifest.py show` and
`docs/guide/benchmarking.md` on the host: they were not run from here. `--bench` adds the
D = 16,807 row with one repetition of its scalar and width-8 cells, and the generators at
D = 4,802 and 16,807. The new records go beside these (`records-p620.jsonl.gz`), not over them.

**Hours.** About 17, most of it one core, from this stage's figures and not from a bench-host
measurement: the three laptop rows, 45 minutes here, taken as 1.5 hours; the D = 16,807 export at
one and at eight workers, about 3 (89,000 forward products for the reference and a whole
conversion for the check, twice); two LinBox sequences of 33,615 applications at 0.43 s each on
the laptop, taken as 5 to 6 hours each with their generators; Zeebra's own two cells, under an
hour; and the generators, about 1.5. `--top-repetitions 0` drops the two long sequences and
leaves the export, the per-application cost and the generators, for about 6 hours; whether the
full sequences are worth 11 more is the owner's call, since §7's extrapolation is
count times cost and the read would measure both factors without them.

## Reproducing

[`research/2003-linbox-block-krylov/README.md`](../../research/2003-linbox-block-krylov/README.md).
The instruments are `examples/fglm_operator_export.rs`, `examples/matrix_generator.rs --dump` and
`tools/external/linbox-driver/`; all three stay for the bench host's read.
