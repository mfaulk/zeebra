# Block Wiedemann with a matrix generator, re-gated: the count, the generator measured in isolation, and the theory (#1964)

**Verdict:** pending, and weaker than the laptop stage predicted. Step 3 is built (§10): at w = 4 the block route returns the scalar route's lex basis, and on a synthetic D = 2,401 stand-in it is 0.75–0.79 times as fast as the scalar route at 1, 4 and 8 workers, because the block route pays the forward certificate (0.21 s at 8 workers) where the scalar route's moment certificate, a default since #2330, costs 1 ms. Re-derived against those defaults, the D = 16,807 prediction at 32 workers falls from 1.51–1.63 to at most 1.00–1.07 against a gate of 1.5; a block certificate as cheap as the moment certificate would make it 2.1–2.4. The bench host's D = 16,807 read remains.

**Status:** laptop stage of #1964, steps 1, 2 and 4, done 2026-12-24. Step 3, the block route
behind `FglmOptions::wiedemann_block_width` (default 0), built and read on a synthetic stand-in
2026-12-30 (§10). No default moved.

**LinBox on the same sequences:** [#2003's laptop stage](2003-linbox-block-krylov.md) ran LinBox
1.7.1's two matrix generators on this note's planted sequences and its block sequence on three
exported operators; the generators agree with `matrix_generator`'s and are slower in every cell.

**The baseline has moved since.** Every figure of today's conversion below is quoted from notes
pinned before #2330, which made the moment certificate, parked products and the dependence team
defaults. The certificate is 29–34% of the baseline quoted here and the ceiling of the model
(§5), so the prediction is to be re-derived against a split read at the new defaults. §10 does so
from a laptop split of a synthetic stand-in; the bench host's split remains.

**Measured at:** Zeebra `33ca34bba0c1616b3f1ffc728a4aef49221e4def` (tag
`measured/1964-block-wiedemann`), 2026-12-24, for §§2–9; Zeebra
`721d978ad464319613d022dab02fb3951f8383c2`, 2026-12-30, for §10; both Apple M4 Pro (10 performance and 4 efficiency
cores, 48 GB), macOS 15.7.3 arm64, rustc 1.95.0, `--release` (thin LTO, 16 codegen units).
**Development figures, unpinned, laptop:** direct invocation on a shared machine while another
session was timing, at a one-minute load of 4.7–13.2 (§10: 4.0–5.6). Every figure of today's conversion is
quoted from a pinned note at that note's commit on the bench host, and is named where it is used.
[Records, tables and reproduction](../../research/1964-block-wiedemann/README.md).

Three kinds of figure are kept apart below. **Quoted**: the bench host's, from other notes.
**Measured**: `examples/matrix_generator` on this laptop (§10: `examples/fglm_block_wiedemann`). **Modelled**: the two combined by the
rules in §5, which mix machines and are a prediction, not a result.

## 1. What was asked, and what was done

#731 rejected a block Wiedemann prototype where the sequence was 21% of the conversion, and
modelled the matrix generator at about `w` times the scalar reconstruction without measuring it
([`block-krylov-conversion.md`](block-krylov-conversion.md) §4). #1964 re-gates it on rows where
the sequence is most of the conversion. Its steps 1, 2 and 4 are here:

1. the count: today's stage shares on the issue's rows, the operation count of a quadratic matrix
   Berlekamp–Massey and of an approximant basis, and the predicted conversion (§2, §3, §5);
2. the generator measured in isolation, at the rows' dimensions and fields (§4);
3. the theory the block route would stand on (§7).

## 2. Today's stage split (quoted)

| Row | D | Workers | Team | Conversion (s) | Sequence (s) | share | Certificate (s) | share | Source |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| `pt-poseidon2-rf2-rp3-s0@goldilocks` | 16,807 | 8 | 8 | 296.51 | 206.37 | 69.6% | 87.23 | 29.4% | [V's tables](../../research/1845-v-adoption/tables.md) §1, `9b61b171` |
| same | 16,807 | 16 | 16 | 206.06 | 129.83 | 63.0% | 70.18 | 34.1% | the same |
| same | 16,807 | 32 | 16 | 196.75 | 127.17 | 64.6% | 66.58 | 33.8% | the same |
| same | 16,807 | 32 | 16 | 210.7 | 135.5 | 64.3% | – | – | [M42 report](../MILESTONE-SOLVING-AT-SCALE.md) §13.3, one read, `73c40399` |
| `pt-poseidon2-rf2-rp3-s1@goldilocks` (held out) | 16,807 | 8 | 1 | 2,090.8 | 1,545.4 | 73.9% | 542.3 | 25.9% | [M42 S](m42-s-adoption.md) §1, one pair, `49757a2a` |
| `conv-katsura-13@wide64` | 4,096 | 8 | 8 | 17.21 | 9.86 | 57.3% | 6.33 | 36.8% | V's tables §1 |
| same | 4,096 | 16 | 16 | 12.42 | 6.91 | 55.6% | 4.57 | 36.8% | the same |
| same | 4,096 | 32 | 16 | 13.15 | 7.33 | 55.7% | 4.87 | 37.0% | the same |
| `conv-katsura-14@wide64` | 8,192 | 16 | 16 | 87.68 | 55.79 | 63.6% | 28.47 | 32.5% | the same |
| `wd-6-6` at GF(65537), the control | 46,656 | 1 | 1 | 11.07 | 5.11 | 46.1% | 1.70 | 15.3% | [#1039's tables](../../research/1039-wiedemann-lex/tables.md), `5cce19f0` |

- **Reconstruction** is 0.9 s at D = 16,807 ([M43 V](m43-v-adoption.md) §2.1), under half a
  percent, and 4.15 s of 11.07 s (37.4%) on the control. V's tables publish no reconstruction
  clock for the Katsura rows; what the conversion holds beyond its sequence, certificate and
  operators there is 0.7 s on Katsura-13 and 2.5 s on Katsura-14.
- **No pinned split exists** for Katsura-13 at one worker (conversion 100.1 s,
  [M42 W](m42-w-adoption.md) §4), for Katsura-14 at 8 workers (122.9 s) or at 32, or for
  `pquad-12-1` at all: its one figure is a development attempt before #1233 (212.6 s for the
  pipeline, [`polymatrix-change-of-order.md`](polymatrix-change-of-order.md) §6.2).
- **The laptop's own split** at the small rungs is #1963's, at 8 members: sequence 0.847 s and
  certificate 0.381 s of 1.305 s at D = 2,401 (65% and 29%;
  [`1963-conversion-ladder.md`](1963-conversion-ladder.md) §5, `0ba50df0`, development figures).
- So the sequence is 56–70% of the conversion on every dense row with a split, which is #731's
  second reopening condition, and the certificate is the other third. Nothing here shortens the
  certificate.

## 3. The count

`w` is the block width, `L = 2 ceil(D / w)` the number of terms.

**Quadratic matrix Berlekamp–Massey, as `matrix_generator` implements it.** An approximant basis
of `[S(x); −I]` at shift `(0, …, 0, 1, …, 1)`, one order at a time, on `2w` rows. At order `k` a
row of degree `d` costs `(min(d, k) + 1) w²` products for its residual. The `w` rows of least
degree are the pivots; each of the other `w` rows takes each pivot once, at `w` products a
coefficient. The degrees sum to `w (k + 1)`, so:

- residuals `Σ_k w³ k ≈ w³ L² / 2 = 2 w D²`, updates `w³ L² / 4 = w D²`, **`3 w D²` in all**;
- the run tallies its own products, and `count.py` reproduces the tally exactly where `w` divides
  `D` and from above within 0.9% elsewhere ([tables](../../research/1964-block-wiedemann/tables.md) §2);
- for scale: the issue estimated `4 w D²`, #731 modelled `8 w D²`, and Thomé reports
  Coppersmith's own algorithm at `((m + n) / 2) N²`, which is `w D²` here (a secondary source, §7.7).

**Scalar reconstruction as implemented** (#806, #815) is quasi-linear: Berlekamp–Massey as a
half-GCD on `(x^{2D}, S)`, one product a numerator, one `xgcd` and two or three products a
variable, `O(M(D) log D)` in all. It has no closed count in the crate; it is priced by its clock:
0.9 s of the bench host's conversion at D = 16,807, and 0.131 s here for `berlekamp_massey` alone
on 33,614 Goldilocks terms (§4).

**An approximant basis by divide and conquer** (PM-Basis) needs polynomial-matrix products. The
crate has univariate multiplication only (Karatsuba, the NTT where the field has the roots, a
multi-modular product elsewhere) and no polynomial-matrix product, so two forms are counted:

- *entrywise*, which is what the crate can do today and what the measured `divided` arm does:
  every entry of a product is a sum of univariate products, three transforms each;
- *substrate*, which #689 would add: each entry of both operands is transformed once, the
  matrices are multiplied pointwise, and the result is transformed back.

| D | w | L | Quadratic (counted) | Entrywise (model) | Substrate (model) | Quadratic ÷ substrate |
|--:|--:|--:|--:|--:|--:|--:|
| 4,096 | 4 / 32 | 2,048 / 256 | 2.02e8 / 1.64e9 | 1.71e8 / 4.57e9 | 4.13e7 / 8.56e8 | 4.9 / 1.9 |
| 8,192 | 4 / 32 | 4,096 / 512 | 8.06e8 / 6.50e9 | 4.22e8 / 1.30e10 | 9.78e7 / 2.04e9 | 8.2 / 3.2 |
| 16,807 | 4 | 8,404 | 3.39e9 | 1.07e9 | 2.34e8 | 14.5 |
| 16,807 | 8 | 4,202 | 6.79e9 | 3.59e9 | 5.61e8 | 12.1 |
| 16,807 | 16 | 2,102 | 1.36e10 | 1.18e10 | 1.53e9 | 8.9 |
| 16,807 | 32 | 1,052 | 2.73e10 | 3.81e10 | 4.64e9 | 5.9 |
| 46,656 | 4 / 32 | 23,328 / 2,916 | 2.61e10 / 2.09e11 | 2.56e9 / 9.77e10 | 5.65e8 / 1.23e10 | 46.3 / 17.0 |

The model counts transforms as over a field with the roots and takes generic degrees; it has no
constant fitted to anything. Every width of every row is in the tables.

**The block sequence itself** is `L w` operator products, the scalar route's `2 D` to within
rounding: the same work in `L` dependent steps of `w` independent products, where the scalar
route has `2 D` dependent steps. At D = 16,807 that is 9.1e11 products over an operator of
27,059,270 cells (quoted). **Dense projections** `Uᵀ(Mˢ V)` add `L w² D ≈ 2 w D²` products, two
thirds of the generator's count: 2.3e9 to 1.8e10 at D = 16,807, which is 0.25–2% of the sequence.
On the control they are 1.7e10 to 1.4e11 against a sequence of about 5e9, so a chain row cannot
afford a dense block; #731's block arms used a sparse one, which the theory does not cover (§7.3).

## 4. The generator, measured in isolation

`examples/matrix_generator` plants a `w x w` left generator in Popov form with row degrees
`ceil(D / w)` and `floor(D / w)`, draws `L + 4` terms of a sequence obeying it, and computes the
minimal generator of the first `L`. An attempt passes only if the determinant degree is `D` and
the recurrences hold on the four held-out terms; all 296 attempts did. The sequences are random,
not Krylov sequences: this is the generator's cost at the right dimensions and nothing more.

**Tests came first** (red with the kernels unimplemented, then green; nine tests):

- over GF(13), 60 planted cases at widths 1–4, where the oracle is the rank of the block Hankel
  matrix, computed with no approximant in it;
- over Goldilocks, 2⁶⁴ − 353 and 2³¹ − 1, the planted determinant up to a constant at two random
  points, with unequal row degrees, at widths 1, 2, 3, 4 and 8;
- at width one, equality with the crate's `berlekamp_massey`;
- degenerate sequences: two zero leading terms, rank-one leading terms, the zero sequence, a
  repeated column, a nilpotent recurrence;
- a sequence one to six terms short of `L`, which must be rejected (by its determinant degree, a
  singular leading matrix, or a held-out term);
- the divided arm equal to the quadratic arm row for row at base orders 1, 2, 5 and above `L`;
  a team of three equal to one thread; the tally equal to the count of §3.

Median seconds, three fresh processes a cell (one where the first passed 30 s):

| D, field | w | Quadratic, 1 thread | 8 threads | Divided, 1 thread | 8 threads | Quadratic ÷ divided, 1 thread | Scalar BM, `2 D` terms |
|---|--:|--:|--:|--:|--:|--:|--:|
| 16,807, Goldilocks | 4 | 2.57 | 1.90 | 1.31 | 0.43 | 1.96 | 0.131 |
| | 8 | 4.83 | 1.34 | 4.08 | 0.66 | 1.18 | |
| | 16 | 9.81 | 1.82 | 11.74 | 2.13 | 0.84 | |
| | 32 | 19.27 | 3.02 | 32.31 | 5.76 | 0.60 | |
| 8,192, 2⁶⁴ − 353 | 4 | 0.87 | 0.81 | 0.73 | 0.21 | 1.19 | 0.087 |
| | 8 | 1.61 | 0.57 | 1.90 | 0.60 | 0.84 | |
| | 16 | 3.28 | 0.87 | 5.01 | 1.22 | 0.65 | |
| | 32 | 6.46 | 1.01 | 12.21 | 2.69 | 0.53 | |
| 4,096, 2⁶⁴ − 353 | 4 / 8 | 0.22 / 0.41 | 0.22 / 0.26 | 0.24 / 0.60 | 0.05 / 0.12 | 0.92 / 0.68 | 0.033 |
| | 16 / 32 | 0.81 / 1.59 | 0.19 / 0.27 | 1.51 / 3.79 | 0.30 / 0.90 | 0.54 / 0.42 | |
| 46,656, 2³¹ − 1 | 4 | 16.29 | 6.26 | 6.20 | 1.14 | 2.63 | 0.638 |
| | 8 | 27.69 | 8.15 | 18.58 | 3.42 | 1.49 | |
| | 16 | 54.81 | 10.92 | 53.04 | 9.53 | 1.03 | |
| | 32 | 104.42 | 18.12 | 132.39 | 23.01 | 0.79 | |

- **No cell is extrapolated.** All 102 cells ran, the longest attempt in 132 s against a bound of
  20 minutes. D = 2,401 at Goldilocks and 4,096 at GF(65537) are in the tables.
- **The fitted constant** of the quadratic arm on one thread is 0.70–0.91 ns a product at
  Goldilocks (median 0.72), 0.97–1.10 at 2⁶⁴ − 353 (1.00), 0.68–0.79 at GF(65537) (0.72) and
  0.50–0.62 at 2³¹ − 1 (0.53). It is flat across D and w, so `3 w D²` times it predicts a cell
  that was not run.
- **The quadratic generator is 20 to 147 times the scalar Berlekamp–Massey** at D = 16,807 on
  one thread (2.57 s and 19.27 s against 0.131 s), and 26 to 164 times at D = 46,656. #731's "about `w`
  times" was low by an order of magnitude; what it could not know is that on the dense rows this
  is still small beside the sequence (§5).
- **Quadratic against divided: the crossover is measured.** With entrywise products the divided
  arm wins on one thread where the sequence is long and the block narrow: from `L` between 2,000
  and 4,100 at w = 4, between 2,000 and 4,200 at w = 8, about 5,800 at w = 16, and not by
  `L` = 2,916 at w = 32. On 8 threads it wins at w = 4 in every row and at w = 8 in every row
  but D = 8,192 (0.60 s against 0.57 s), because its products split over the rows while the
  quadratic arm starts a team at every order.
- **The substrate is modelled, not measured.** Entrywise, the model's count is 0.32 to 1.40 of
  the quadratic count at D = 16,807 and the clock 0.51 to 1.68, so the model is optimistic by
  1.2–1.6 times. With a transform-once product it gives 5.9–14.5 times fewer products than the
  quadratic arm at D = 16,807 and 17–46 at D = 46,656. No such product exists in the crate, and
  none was built.
- **Threads.** The quadratic arm on 8 threads is 1.4 to 6.4 times faster than on one at
  D = 16,807, best at w = 32. Its team is spawned at every order, and at w = 4 an order has four
  rows to update.

## 5. The predicted conversion (modelled)

`block conversion = (today's conversion − today's sequence) + block sequence + generator`, with:

- **today** the bench host's `z0` cells of §2, whose team is 16 members, spawned a product;
- **the block sequence**: each of the `w` columns is a scalar sequence of `1 / w` the length on
  its own team of `workers / w` members, with no barrier between columns. A team's time is the
  pinned scalar sequence at that size: 1,545.4 s on one member (the held-out seed, `49757a2a`),
  206.37 s on 8 and 129.83 s on 16 (seed 0, `9b61b171`); teams of 2 and 4 are taken at the
  8-member team's efficiency, 0.936;
- **contention between columns** at two settings: none (*ideal*), and 1.144, which is what
  `block-threads 8` measured over its ideal on a small operator (#731, `2c005d63`);
- **the generator**: the laptop's faster arm on 8 threads, as measured, not rescaled;
- reconstruction, operators and the certificate unchanged.

D = 16,807, `pt-poseidon2-rf2-rp3-s0@goldilocks`:

| Workers | Today (s) | w | Members a column | Block sequence (s) | Generator (s) | Block conversion (s) | Speedup, ideal | with #731's overhead | Generator ÷ sequence saving |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 8 | 296.5 | 4 | 2 | 206.4 | 0.43 | 296.9 | 1.00 | 0.91 | no saving |
| 8 | 296.5 | 8 | 1 | 193.2 | 0.66 | 284.0 | 1.04 | 0.95 | 0.050 |
| 8 | 296.5 | 32 | 1 | 193.2 | 3.02 | 286.3 | 1.04 | 0.94 | 0.229 |
| 16 | 206.1 | 4 | 4 | 103.2 | 0.43 | 179.8 | 1.15 | 1.06 | 0.016 |
| 16 | 206.1 | 16 | 1 | 96.6 | 1.82 | 174.6 | 1.18 | 1.09 | 0.055 |
| 32 | 196.8 | 4 | 8 | 51.6 | 0.43 | 121.6 | **1.62** | 1.52 | 0.006 |
| 32 | 196.8 | 8 | 4 | 51.6 | 0.66 | 121.8 | **1.61** | 1.52 | 0.009 |
| 32 | 196.8 | 16 | 2 | 51.6 | 1.82 | 123.0 | **1.60** | 1.51 | 0.024 |
| 32 | 196.8 | 32 | 1 | 48.3 | 3.02 | 120.9 | **1.63** | 1.54 | 0.038 |

- **At 32 workers: 1.60–1.63 ideal, 1.51–1.54 with #731's overhead**, at every width. Against the
  M42 report's single read (210.7 s) the same model gives 1.64–1.67 and 1.55–1.58.
- **At 8 workers there is nothing to gain** (0.91–1.04): the scalar team of 8 already runs the
  sequence at 0.936 of ideal. At 16 it is 1.06–1.18. The block pays only where the scalar team
  has stopped scaling, which on this row is above 16 members.
- **The width hardly matters, so the narrowest is the one to build.** The block sequence is
  48–52 s at every width, and the generator grows with `w`: w = 4 with eight members a column
  uses only pinned team figures, costs 0.43 s of generator and 2.3e9 dense projection products.
- **The certificate is the ceiling.** With a free sequence and a free generator the conversion
  at 32 workers would be 2.83 times faster. The issue's hypothesis, "at most half of today's", is
  not predicted: 0.61–0.66 of today's is.
- **Katsura-13** has pinned team figures at 8 and 16 members only, so one cell can be modelled:
  32 workers at w = 4. Today 13.15 s; block sequence 2.46 s; generator 0.05 s; 8.34 s, 1.58 ideal
  and 1.51 with the overhead. Katsura-14 and `pquad-12-1` have no cell that pinned figures reach.

**Assumptions, all of them:**

1. The columns do not slow one another. 32 threads would each scan a 27-million-cell operator at
   once; the scalar team at 16 members runs at 0.74 of ideal on the same operator, and whether
   that is the per-product spawn, the barrier or memory traffic is not known. If 32 columns do no
   better than that, the block sequence is 64.9 s and the speedup 1.46 before the generator is
   charged. This is the assumption the bench host has to read before step 3 is worth building.
2. #731's 1.144 was measured at w = 8 on a chain operator that fits a cache, not on this one.
3. The one-member sequence is the held-out seed's at another commit than the team figures.
4. The laptop's generator seconds stand in for the bench host's. At twice the time the 32-worker
   speedups fall by at most 0.04.
5. Not charged: the determinant, the adjugate row and the matrix numerators that recover the lex
   basis (§7.5). Over Goldilocks they are transforms and `D` solves of a `w x w` system, well
   under the generator; over a field without the roots a Horner evaluation costs `w D²`
   products, a third of the quadratic generator. Not charged either: the dense projections,
   which run on the columns' own threads (under 2% of the sequence).
6. **Today's scalar team is the baseline, and #1969 may move it.** #1964 names #1969 as its
   dependency so that the baseline is the scalar route's best form. #1969's bench-host read at
   D = 16,807 has not run. If its hypothesis holds (conversion at 32 workers at most 0.75 of the
   16-worker time, 154.5 s), the block conversion modelled here is 1.26–1.28 times faster than
   that, under the gate.

## 6. The control, `wd-6-6`

Today on one worker the sequence is 5.11 s of 11.07 s and reconstruction 4.15 s. The largest
possible saving is the sequence less `1 / w` of it, and it needs `w` threads.

| w | Largest saving (s) | Generator, faster arm, 1 thread (s) | 8 threads (s) | Generator less scalar BM ÷ saving, 1 thread | 8 threads |
|--:|--:|--:|--:|--:|--:|
| 4 | 3.83 | 6.20 | 1.14 | 1.45 | 0.13 |
| 8 | 4.47 | 18.58 | 3.42 | 4.01 | 0.62 |
| 16 | 4.79 | 53.04 | 9.53 | 10.94 | 1.86 |
| 32 | 4.95 | 104.42 | 18.12 | 20.97 | 3.53 |

- **On one thread the control loses at every width**, as it should: the generator alone costs
  1.5 to 21 times the most the sequence could give back.
- **On 8 threads it does not lose at w = 4 and 8 by this measure**, which the issue did not
  expect. That is the divided arm on a long narrow block (`L` = 23,328), with a sparse block the
  theory does not cover, since a dense one costs 3.4 to 27 times the sequence (§3), and with
  laptop generator seconds beside a bench-host split at another prime. It is a reason to price
  the control and not to exclude it by family; it is not a prediction that the control gains.

## 7. The theory

Papers read in full: Hyun, Neiger, Rahkooy and Schost (HNRS, arXiv:1712.04177v2); Kaltofen and
Villard 2004 (K–V); Kaltofen 1995; Giorgi, Jeannerod and Villard 2003 (GJV); Faugère and Mou
(arXiv:1304.1238); Villard's ISSAC 1997 abstract; Thomé's ISSAC 2001 paper. What was not
obtained is in §7.7. `M` is the multiplication matrix of `x_n`, `U`, `V` are `D x w` blocks,
`F_s = Uᵀ Mˢ V`.

### 7.1 The generator and the length of the sequence

A minimal left generator is a row-reduced basis of the module of left relations (HNRS
Definition 2.4). HNRS Theorem 2.6: with left and right generator degrees at most `d_ℓ` and `d_r`,
the first `d_ℓ + d_r + 1` terms give a minimal left generator in `O(m^ω M(d) log d)`. Its proof
(Theorem 5.5) is the construction `matrix_generator` uses: a row-reduced basis of the
approximants of `[Σ F_s T^{d−s−1}; −I]` at order `d_ℓ + d_r + 1` "has exactly m rows of degree
≤ d_ℓ, and they form a submatrix [P R] … such that P is a minimal matrix generator". K–V count
the terms as `ceil(ν / l) + ceil(ν / m) < n/l + n/m + 2` (p. 100). HNRS's Algorithm 3 takes `2 d`
terms with `d = ceil(D / m)` while its text after Theorem 2.7 says `2 ceil(D / m) + 1`; the
planted sequences here were all determined by `2 ceil(D / w)`.

GJV give M-Basis (Lemma 2.2, `O(m^ω d²)`) and PM-Basis (Theorem 2.4, `O~(m^ω d)`). They do not
apply them to matrix sequences beyond one sentence; the construction is HNRS's Theorem 5.5.

### 7.2 What must hold of the operator

Let `s_1, …, s_φ` be the invariant factors of `T·I − M`, `s_i | s_{i−1}`, and
`ν = deg s_1 + … + deg s_{min(w, φ)}`.

- K–V Theorem 2.12, for **every** `X`, `Y`: "The i-th invariant factor of `F_X^{A,Y}` divides
  `s_i`", and the largest determinant degree over all blocks is `ν`.
- HNRS Theorem 2.7, for **generic** `U`, `V`: the generator has degree `ceil(ν / m)` and its
  invariant factors are `s_1, …, s_m`; "the largest invariant factor σ_1 of P_{U,V} is the
  minimal polynomial P = s_1 of M".

The ideal is in shape position for `x_n` exactly when `M` has one invariant factor, of degree
`D` (the class of 1 is then cyclic, since the image of `K[x_n]` already has dimension `D`). Then
`φ = 1`, `ν = D`, and the generator's determinant is the minimal polynomial up to a constant,
with every other invariant factor 1. So the block route needs of the operator exactly what the
scalar route needs, and a determinant of degree `D` is its sign.

### 7.3 What must hold of the blocks, and with what probability

The blocks must make the block Hankel matrix of `ceil(D / w)` block rows and columns have rank
`D`. K–V bound the failure for entries drawn uniformly from `S` (§4, case ii, p. 113):
"Prob(det Γ(X, Y) = 0 | X, Y ∈ S^{n×m}) ≤ deg(det Γ)/|S| ≤ 2n/|S|". Villard's and Kaltofen's
bounds for the block solver are the same size, `(2N − 1) / |K|`.

| Row | D | Field | `2 D / p` |
|---|--:|---|--:|
| `pt-poseidon2-rf2-rp3-s0` | 16,807 | Goldilocks | 1.8e-15 |
| Katsura-14 | 8,192 | 2⁶⁴ − 353 | 8.9e-16 |
| Katsura-13 | 4,096 | 2⁶⁴ − 353 | 4.4e-16 |
| `wd-6-6` | 46,656 | 2³¹ − 1 | 4.3e-5 |
| `pquad-12-1` | 4,096 | GF(65537) | 0.125 |
| `wd-6-6` | 46,656 | GF(65537) | vacuous (1.42) |

- The bound is for both blocks dense and uniform. Thomé (Remark 5.2) on unit-vector blocks: "x
  is no longer truly random, and the correctness analyses … do not necessarily apply". The scalar
  route's right side is already structured (the classes of 1 and of the variables), and #731's
  block arms used a sparse left block; a block route with a structured block rests on the
  certificate, not on this bound.
- An approximant basis needs no more than the rank. K–V's matrix half-Euclidean generator also
  needs every leading block minor nonsingular, at `m d (d + 1) / |S|` (p. 108), which at 2³¹ − 1
  is 0.13 for D = 46,656 and w = 8. `matrix_generator`'s tests cover zero and rank-deficient
  leading terms for that reason.
- HNRS state no bound, only "for a generic choice of U and V". None of the papers states one for
  "the generator's largest invariant factor is the minimal polynomial" in the FGLM setting.
- At GF(65537) the bound says little, as the scalar route's does. That is a property of the
  field, and the certificate is what stands there.

### 7.4 What the certificate must check

The same thing as today, by the same code. `certify` checks that the output has the shape's
leading monomials (`x_n^D` and each `x_i`) and that every relation vanishes in the quotient; with
a staircase of `D` monomials that proves the reduced lex basis. Neither check asks where the
relations came from, so a block route's output is certified unchanged, at today's cost: 66.6 s of
196.8 s at D = 16,807 (quoted).

Two things a block route may not conclude without it:

- **A determinant of degree `D` does not prove the generator.** By K–V's Theorem 2.12 the true
  generator's determinant divides the characteristic polynomial, so a *true* generator of degree
  `D` is right. But a candidate from too few terms can have degree `D` and be wrong, as a scalar
  sequence of `2 D − 1` terms can; K–V give an example where unlucky blocks need more than twice
  the degree (p. 99). `matrix_generator` holds terms out for this.
- **The moment certificate does not carry over as written.** `certify_moments` argues from the
  independence of the rows `u Mᵏ`, `k < D`. The block form of that argument was not worked out.

### 7.5 From the generator to the lex basis

HNRS §2.4. With `Ω(L, P) = P · Σ ℓ_s / T^{s+1}` (Definition 2.1) and
`a_i = [0 ⋯ 0 P 0 ⋯ 0] (P_{U,V})^{−1}`:

- Lemma 2.8: for generic blocks `a_i` is a polynomial row of degree at most `deg P`.
- Lemma 2.9: for any vector `w`, with `e_s = Uᵀ Mˢ w`,
  `Ω((u_i Mˢ w)_s, P) = a_i · Ω(E, P_{U,V})`.
- Algorithm 1 uses only `Uᵀ Mˢ` for `s < ceil(D / m)`, in `O(D² + m M(D))`.

In shape position `det P_{U,V} = c P`, so `a_1` is the first row of the adjugate over `c`. Taking
`w` to be the class of 1 and of each `x_j` gives the scalar numerators `N_1` and `N_j` of the
projection `u_1`: exactly what `reconstruct` computes today from one projection. Then
`x_j = N_j N_1^{−1} mod P`, by today's `xgcd` and `PreparedDivisor`. What is new is the
determinant, one adjugate row, and `w x 1` matrix numerators from the first `ceil(D / w)` moments
of each class. HNRS use high-order lifting for `a_i`; evaluation and interpolation at `D + 1`
points would do.

HNRS's output is a zero-dimensional parametrization for a generic linear form (their Lemma 3.3).
Reading it as the lex basis when `deg P = D` and the form is `x_n` is this note's step, not
theirs. It is the scalar route's identity, and the certificate checks its result.

### 7.6 Off shape position

- **What the generator gives.** The determinant has degree `ν`. If `M` has more than `w`
  invariant factors, `ν < D` and the route knows it has failed. If it has at most `w`, the
  determinant is the characteristic polynomial and the invariant factors are `s_1, …, s_w`: more
  than the scalar route sees, and still no shape basis, because none exists. HNRS: "Our algorithm
  only computes the first invariant factor of P_{U,V}" (Remark 4.2); using the rest is left open.
- **What the papers recover.** HNRS §4–5 make "no assumption on I (radicality, shape position,
  …)" but need a characteristic above `D` and return a parametrization of `V(I)` with a
  squarefree polynomial: "our output is somewhat weaker than a Gröbner basis, since
  multiplicities are not computed". Faugère and Mou fall from the shape algorithm to a
  deterministic one that returns the basis of the radical (Theorem 3.6), then to a BMS-based
  method of which "the probability … to return the correct Gröbner basis is still unknown"
  (p. 28),
  then to FGLM. None returns the lex basis of a non-shape ideal from a block sequence.
- **What Zeebra does today**, and would still do: up to three scalar projections, a closure test
  that stops retrying when a projection proves the class of 1 is not cyclic, then the classical
  walk, which above D = 4,096 is refused. A block route would learn the same from one block
  sequence. The route for these ideals is #1967's question, not this one's.

### 7.7 Not obtained

- Coppersmith 1994 (the publisher refused the fetch): its sequence length and cost are quoted
  from Villard, Kaltofen and Thomé.
- Thomé's 2002 journal article: the ISSAC 2001 paper was read in its place.
- Villard's 1997 report: only pp. 5–7, 18–24 and 32–34 of a scan, so its small-field theorems
  are from the ISSAC abstract.
- Turner's thesis, and Bostan, Salvy and Schost 2003 (the source of HNRS's Lemma 3.3).

## 8. The decision

| Rule | Result | Figure |
|---|---|---|
| Reject if the measured generator cost exceeds the sequence saving at every `w` | **not met** | D = 16,807, 32 workers: generator 0.43–3.02 s on 8 threads (1.31–19.27 s on one) against a saving of 75.6–78.9 s, at every width |
| Go to step 3 only at a predicted 1.5 on the conversion at 32 workers, D = 16,807 | **met, narrowly** | 1.60–1.63 ideal, 1.51–1.54 with #731's overhead; 1.46 before the generator if 32 columns scale as the 16-member team does |

**Go, as a laptop prediction, and not by much.** The generator, which #731 could only model, is
not what decides: at D = 16,807 it is under 4% of what the sequence gives back. What decides is
whether 32 columns run without slowing one another, which no figure here reads, and what #1969
does to the baseline.

What should be read on the bench host before step 3 is built, in this order:

1. `w` independent sequences on the D = 16,807 operator with no barrier, at 4 teams of 8 and at
   32 single threads: the one assumption the prediction stands on. It needs no generator.
2. #1969's parked team at 16 and 32 members on the same row: the baseline.
3. Only then step 3, at w = 4.

## 9. Limits

- Development figures on a shared laptop; three attempts a cell at most, and no interval.
- The generator ran on random planted sequences, never on a Krylov sequence of an operator.
- The prediction mixes machines, seeds and commits (§5), and charges nothing for recovery.
- The quadratic arm's team is spawned at every order; a parked team would do better at w = 4.
- The substrate's count is a model with no fitted constant; the entrywise model is optimistic by
  1.2–1.6 times against its own clock.
- Katsura-14 and `pquad-12-1` are not predicted; Katsura-13 in one cell.
- Nothing at 16 or 32 threads was measured here, and no memory figure was taken.

## 10. Step 3: the block route, read on a synthetic stand-in (2026-12-30)

**What was built.** `FglmOptions::wiedemann_block_width` (0, the scalar route alone, in every
preset; `with_wiedemann_block_width(w)`) puts a block attempt before the scalar attempts wherever
those would run, except in a checkpointed conversion. Design as in §7: a fixed-seed dense left
block `U` and right block `V`; each column's `u_i M^s` for `2 ceil(D / w) + 4` terms on its own
share of `wiedemann_workers` (`w` columns on `min(w, workers)` threads, `workers / w` product
members a column), with no barrier between columns; the quadratic generator of §3, moved from the
example into `src/grobner/fglm/matrix_generator.rs`, rejected unless it is row reduced, of
determinant degree `D` and right on the four held-out terms; `det P` and the first adjugate row
interpolated from `D + 1` points, numerators `a_1 · N_c` (§7.5), then the scalar route's `xgcd`
and `PreparedDivisor`; the forward certificate. Any rejection is recorded as
`FglmStatistics::block_wiedemann_fallback` and hands the conversion to the scalar attempts. The
tests (`src/grobner/fglm/block_wiedemann.rs`) assert the scalar route's lex basis at widths 1–4 on
1, 3 and 8 workers on dense systems of D = 27, 64 and 125 and on Katsura-5, a fallback on a
corrupted held-out term, on two operators off shape position and over GF(13), and unchanged
defaults.

**The stand-in.** `benchmark_systems::dense_random::<4, Goldilocks>(7, 1964)`: four dense
equations of degree 7, D = 2,401 in shape position, last operator 554,631 cells (231 a column).
It shares a dimension and a field with §2 and nothing else; nothing below says how any row of §2
would read. Forced `ConversionStrategy::Wiedemann`, the default control,
three runs a cell, medians. Of the 45 runs, 39 were within 3% of their cell's median and six
were 1.06–1.55 times slower, five of them in the forward set.
[Records](../../research/1964-block-wiedemann/step3/README.md).

| Workers | Scalar (s) | Block w = 4 (s) | Block w = 8 (s) | Scalar ÷ block w = 4 | Both on the forward certificate: scalar / block w = 4 (s) | Ratio |
|--:|--:|--:|--:|--:|--:|--:|
| 1 | 3.420 | 4.526 | 4.730 | 0.76 | 4.394 / 4.523 | 0.97 |
| 4 | 0.985 | 1.306 | 1.462 | 0.75 | 1.281 / 1.317 | 0.97 |
| 8 | 0.638 | 0.812 | 0.938 | 0.79 | 0.838 / 0.815 | 1.03 |

The conversion's split at 8 workers (s; operators and the quotient basis are 0.015 on both):

| Route | Sequence | Recurrence or generator | Recovery | Certificate |
|---|--:|--:|--:|--:|
| Scalar, moment certificate | 0.597 | 0.024 (with recovery) | | 0.001 |
| Scalar, forward certificate | 0.596 | 0.025 (with recovery) | | 0.202 |
| Block, w = 4 | 0.469 | 0.060 | 0.061 | 0.207 |
| Block, w = 8 | 0.454 | 0.114 | 0.145 | 0.203 |

- **The certificate decides it, not the sequence or the generator.** The block sequence is 1.27
  times faster than the scalar team's at 8 workers and 1.08 times at 4, and the generator and the
  recovery together cost 0.12 s. But the moment certificate does not carry over (§7.4), so the
  block route pays the forward certificate, 0.21 s, where the scalar route pays 1 ms. Put both on
  the forward certificate and the block route is 1.03 times faster at 8 workers: the §5 model's
  comparison, and within its 1.00–1.04 for 8 workers.
- **Columns did not slow one another here.** Four single-thread columns ran at 0.98 of four times
  one column's speed, and four columns of two members at 0.92 of eight times; the scalar team ran
  at 0.89 on 4 and 0.71 on 8. That is §5's assumption 1 on a 0.55-million-cell operator on a
  laptop, not on 27 million cells and 32 threads.
- **w = 8 is worse than w = 4** at every count: its sequence is no faster and its generator and
  recovery double, as §5 expected.
- At one worker the block route pays for the `w² D` dense projections a term and the slightly
  longer sequence (4,820 products against 4,801): 3.45 s against 3.38 s.

**The prediction, re-derived (modelled).** §5 charged both sides the forward certificate, 66.6 s of
the quoted 196.8 s at D = 16,807 and 32 workers. At the post-#2330 defaults the scalar route
certifies from its moments instead; on the stand-in that costs 0.5% of the forward certificate.
Taking that share, and nothing else from the new defaults, today's conversion is at most
196.8 − 66.6 × 0.995 = 130.5 s: parked products and #1969 can only lower it. The block route keeps
§5's figure, 121.6 s ideal and 129.5 s with #731's overhead at w = 4, plus a recovery §5 did not
charge (0.06 s here; at most about 1 s at seven times the dimension, since it is quasi-linear).
So the block route is **at most 1.07 times faster ideal and 1.00 with the overhead**, against a
gate of 1.5. With a block certificate as cheap as the moment certificate it would be 2.35 ideal
and 2.06 with the overhead, since the certificate would leave both sides. The open question has
moved from the columns (§8, step 1) to the certificate: a block form of §7.4's argument. The
obvious one, checking each relation against `u_i M^s` for `s < ceil(D / w)`, needs the class of
1's moments to `ceil(D / w) + D` in every column, which is `w D + D` products: more than the
scalar sequence saves.

**What remains.** The bench host's read at D = 16,807 (the §8 order, with the certificate split
read at today's defaults), and a decision on whether a block certificate is worth working out
before it. The route stays opt-in and off.

## Reproducing

```sh
export CARGO_TARGET_DIR=<a scratch directory outside the worktree> RUSTC_WRAPPER=""
cargo test --release --example matrix_generator
cargo build --release --example matrix_generator
python3 research/1964-block-wiedemann/run.py --bin $CARGO_TARGET_DIR/release/examples/matrix_generator \
    --commit "$(git rev-parse HEAD)" --out records.jsonl
python3 research/1964-block-wiedemann/count.py --self-test
python3 research/1964-block-wiedemann/count.py tables research/1964-block-wiedemann/records.jsonl.gz
```
