# The reduced basis as rows over shared columns, and the library's peak (#1342)

**Verdict:** adopted. ColumnBasis ships as an additive output type.

**Status:** M37 package D. **The output type is added. Alone it moves no peak; with id-backed
terms (#1240) it meets D's rule on three of three rows.**
**Measured at:** `ced92a57` (tag `measured/1342-output-type`): `origin/main` at `c8e2e125` plus
this change. `examples/m34_matrix.rs` built with `--release` (thin LTO, 16 codegen units), once
plain (sha256 `44d3241cfb558dcd…`) for the `adaptive` arms and once with
`--features research-sigf4` (`183f776a63bd77e4…`) for the `sig` arms. Each pair compared is two
flags of one binary.
**Mode.** Development: one process pinned to CPU 50 of the bench host on 2026-12-02, no
reservation, other agents free to build beside it (load average about 1). Three runs per row and
arm, the arm order rotated by repetition. The peak is `call_peak_rss_bytes`, the process
high-water mark when the library call returns. This is the read that decides the design, not the
milestone's final read.
**Rows.** Eco-13, Chandrasekhar-H 13 and Katsura-12 at 2⁶⁴ − 59 (`w59`) and 2³¹ − 1 (`m31`), one
worker, the inputs of [`m37-z0-scores.md`](m37-z0-scores.md). Every row is routed to the signature
engine. All 18 attempts on a row return one `reduced-basis-v1` digest.
**Evidence:** [`research/1342-output-type/`](../../research/1342-output-type/README.md).
**Plan:** [`MILESTONE-PRIME-FIELD-THROUGHPUT.md`](../MILESTONE-PRIME-FIELD-THROUGHPUT.md) §4 and §6.

## Summary

1. **`ColumnBasis`** is the reduced basis as sparse rows over one descending monomial list: 16
   bytes a term at a 64-bit field and 8 at a 32-bit one. `f4_columns_reported` returns it. The
   polynomial entry points and `MultivariatePolynomial` are unchanged.
2. **On the default route the peak does not move** (0.0–0.5% on six rows). The signature phase
   holds it, as [`m37-row-coefficient-count.md`](m37-row-coefficient-count.md) §5 counted.
3. **Under `--id-terms` the column basis cuts the peak by 40% and 45% on Chandrasekhar-H 13 and
   by 27% and 30% on Katsura-12.** Eco-13 moves by 0.4% and 2.9%: its signature phase still holds
   the peak.
4. **Against Z0, id-backed terms with the column basis are 39–52% under the library column on all
   six rows.** Id-backed terms with polynomials reach 20% on Eco-13 only.
5. **The call is not slower.** Column basis ÷ polynomials, paired by repetition, is 0.937–1.010
   over 18 pairs of arms.
6. **The matrix is no longer held beside the output**, on either route. Under `--id-terms` with
   polynomials, Chandrasekhar-H 13 is at 1,130 MiB where the count note sampled 1,306.

## 1. Design

The issue names three options. The one taken is the last: the reduced rows and the column list.

| Option | Bytes per term, 64-bit field | Work to build | Taken |
|---|--:|---|---|
| `Vec` of `(Monomial, F)`, sorted | 64 (13 variables) | one copy of each monomial per term | no |
| `(u32, F)` rows over a shared column list | 16 | none: it is what the sweep produces | yes |
| Hash maps built lazily | 99–122 once built | deferred, not removed | no |

- **It is the simplest.** `interreduce_in_columns` already ends with each reduced row as
  `Vec<(u32, F)>` over the matrix's descending columns. The polynomial route turns each row into a
  hash map; the column route keeps the row and shrinks it to its length. No new representation is
  computed.
- **It is the smallest.** Chandrasekhar-H 13's 10.7 M returned terms are 164 MiB as rows at a
  64-bit field, 654 MiB as a vector of terms and 1,101 MiB as hash maps (the count note's §2).
- **No such type existed.** The crate's only multivariate polynomial is the hash map
  (`SparseMultiPoly`). The sorted `(u32, F)` row is the engines' own internal form.
- **It is not a polynomial type.** `ColumnBasis` reads in place (`columns`, `row`, `terms`) and
  converts (`polynomial`, `into_polynomials`, `from_polynomials`). It has no arithmetic. A caller
  that needs polynomials converts, and pays the hash maps then, one row freed per map built.
- **Routes that never held rows convert.** Conventional F4, a non-graded order, the size-limit
  fallback, a carry or hand-off and an inconsistent input build polynomials first. The entry point
  is uniform, and saves memory only on the signature route's column-space interreduction.
  Certification reads a copy as polynomials.

**The matrix.** The sweep reduces seeds in descending lead order, and a row reduces only columns
right of its own lead. So when the sweep reaches a lead, every row whose lead is left of it is
dead, seed or reducer multiple. Those rows are now freed as the sweep passes them, on both
routes. Before, the whole matrix (178 MiB on Chandrasekhar-H 13) was held until the last
polynomial was built.

## 2. The peak

Medians of three, MiB. `sig` is the forced signature engine, `ids` is `--id-terms`, `columns` is
`--column-basis`. The largest spread within a cell is 1.7 MiB.

| Row | Z0 library | `adaptive` | `adaptive+columns` | `sig` | `sig+columns` | `sig+ids` | `sig+ids+columns` |
|---|--:|--:|--:|--:|--:|--:|--:|
| `eco-13@w59` | 411 MiB | 415 MiB | 415 MiB | 415 MiB | 415 MiB | 229 MiB | 228 MiB |
| `gen-chandrasekhar-h-13@w59` | 1303 MiB | 1301 MiB | 1301 MiB | 1301 MiB | 1301 MiB | 1130 MiB | 675 MiB |
| `katsura-12@w59` | 185 MiB | 185 MiB | 185 MiB | 185 MiB | 185 MiB | 155 MiB | 114 MiB |
| `eco-13@m31` | 393 MiB | 394 MiB | 394 MiB | 394 MiB | 394 MiB | 221 MiB | 215 MiB |
| `gen-chandrasekhar-h-13@m31` | 1303 MiB | 1265 MiB | 1264 MiB | 1264 MiB | 1264 MiB | 1139 MiB | 629 MiB |
| `katsura-12@m31` | 181 MiB | 181 MiB | 180 MiB | 180 MiB | 180 MiB | 160 MiB | 112 MiB |

- **`adaptive` and `sig` agree** to 1 MiB on every row, so the `sig` arms stand for the default
  route with one option changed.
- **Default terms.** The column basis changes nothing: the signature phase's largest batch is
  the peak (1,302 MiB sampled on Chandrasekhar-H 13 in the count note), and the output is built
  after it.
- **Id-backed terms.** The signature phase falls to about 676 MiB on Chandrasekhar-H 13, and the
  end of the sweep then holds the peak. With polynomials that is the hash maps, 1,130 MiB. With
  the column basis it is the signature phase again, 675 MiB.
- **Eco-13** keeps 1,465 of 3,720 elements, so its output is small beside its signature phase
  under either term layout.
- **At 2³¹ − 1** the column basis is 8 bytes a term, and Chandrasekhar-H 13 ends 46 MiB lower
  than at 2⁶⁴ − 59. The default route's 1,265 MiB there is 38 MiB under Z0's 1,303. This read
  does not say whether that is the matrix release or another commit since Z0.

## 3. Against D's rule

D's rule (plan §6, fixed in `m37-z0-scores.md` §4): a cut of at least 20% in the library's peak
on two of three rows, against the Zeebra library column, with the call no slower than 1.02×.

| Row | Arm | Polynomials | Column basis | Cut | Cut against Z0 | Call (s) | Column ÷ polynomials, paired |
|---|---|--:|--:|--:|--:|--:|--:|
| `eco-13@w59` | `adaptive` | 415 MiB | 415 MiB | 0.0% | -0.9% | 9.45 s | 0.999 |
| `eco-13@w59` | `sig+ids` | 229 MiB | 228 MiB | 0.4% | 44.6% | 9.50 s | 0.990 |
| `gen-chandrasekhar-h-13@w59` | `adaptive` | 1301 MiB | 1301 MiB | -0.0% | 0.1% | 21.26 s | 0.988 |
| `gen-chandrasekhar-h-13@w59` | `sig+ids` | 1130 MiB | 675 MiB | 40.3% | 48.2% | 21.17 s | 0.980 |
| `katsura-12@w59` | `adaptive` | 185 MiB | 185 MiB | 0.0% | -0.1% | 2.63 s | 0.979 |
| `katsura-12@w59` | `sig+ids` | 155 MiB | 114 MiB | 27.0% | 38.6% | 2.56 s | 0.981 |
| `eco-13@m31` | `adaptive` | 394 MiB | 394 MiB | -0.0% | -0.2% | 6.54 s | 0.990 |
| `eco-13@m31` | `sig+ids` | 221 MiB | 215 MiB | 2.9% | 45.3% | 6.20 s | 0.999 |
| `gen-chandrasekhar-h-13@m31` | `adaptive` | 1265 MiB | 1264 MiB | 0.1% | 3.0% | 16.59 s | 0.981 |
| `gen-chandrasekhar-h-13@m31` | `sig+ids` | 1139 MiB | 629 MiB | 44.8% | 51.7% | 16.10 s | 0.972 |
| `katsura-12@m31` | `adaptive` | 181 MiB | 180 MiB | 0.5% | 0.4% | 1.55 s | 0.974 |
| `katsura-12@m31` | `sig+ids` | 160 MiB | 112 MiB | 30.3% | 38.3% | 1.57 s | 0.937 |

The `sig` rows without ids read as the `adaptive` rows and are in
[`tables.md`](../../research/1342-output-type/tables.md).

| Arm | Rows at 20% or more against Z0, `w59` | `m31` | D's rule |
|---|--:|--:|---|
| Column basis, default terms | 0 of 3 | 0 of 3 | not met |
| Id-backed terms, polynomials | 1 of 3 (Eco-13 44%; 13%, 16%) | 1 of 3 (Eco-13 44%; 13%, 12%) | not met |
| Id-backed terms and column basis | 3 of 3 (45%, 48%, 39%) | 3 of 3 (45%, 52%, 38%) | **met** |

- **The two changes are complements**, as the count note said. Id-backed terms lower the
  signature phase and the column basis lowers the end of the sweep. Each row's peak is the larger.
- **Time.** No pair is slower than 1.010, and 17 of 18 are faster. The column route skips the
  hash-map build, which the issue priced at about 40% of the stage on Chandrasekhar-H 13. This is
  a development-mode ratio from interleaved runs on one CPU, not a publication read.
- **Against M** (`m37-z0-scores.md` §4, library peak at M = 1.5). Chandrasekhar-H 13 at
  2⁶⁴ − 59 is at 675 MiB against 760: met on that row. Katsura-12 there is 114 against 109.
  Eco-13 is 228 against 120, and Chandrasekhar-H 13 at 2³¹ − 1 is 629 against 549.

## 4. What this decides

- **#1342 is done as an additive entry point.** It costs nothing on the polynomial route and
  nothing in time.
- **It pays only with #1240.** The memory rows gain nothing until id-backed terms are the default
  or the caller sets them, and the dispatcher has no option for them today: `--id-terms` here is
  the forced `sig` arm. The default decision is #1240's.
- **#1415 is then worth its prototype.** With both changes the signature phase holds the peak on
  all three rows, which is the moment #1415's steps cut by 23–37% in the count.

## 5. Not measured, and uncertain

- **Development mode.** No reservation, three runs, one CPU. The peaks agree to 1.7 MiB within a
  cell, so the memory verdict does not rest on the mode. The time ratios do, and the milestone's
  read is package I's.
- **Z0 is another commit and another mode.** The `adaptive` arm reproduces Z0's column to 4 MiB
  on five rows and is 38 MiB under it on Chandrasekhar-H 13 at 2³¹ − 1.
- **The matrix release is not isolated.** No arm holds the matrix through the sweep, so its share
  is read against the count note's sample (1,306 MiB under `--id-terms`, at 2⁶⁴ − 353 and an
  older commit), not against a control in this binary.
- **A caller that converts** every element to a polynomial holds the hash maps after all. That
  peak is not read here; it is at most the polynomial route's.
- **Resident memory after the call.** A harness that digests the basis holds its text. This read
  stops at the call's return.
- **Other rows.** No 14-variable row, no parallel run and no row on conventional F4's route was
  read for memory. Tests cover 1 and 4 workers for equality only.
