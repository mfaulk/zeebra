# The bivariate resultant route re-costed per stage on today's kernels, beside the default route's counters (#2480)

**Verdict:** reference. The `16 · 3^(5·rounds)` model of `resultant-elimination-findings.md` §3 describes only the dense kernel, and even there its constant is 3× pessimistic: the counted dense sampling cost is `(16/3) · d^5` products to within 1% at every ladder step (`d = 3^rounds`). The shipped Euclidean kernel makes the eliminant `2 d^4` products (`≈ N²/4` per sample at order `N = 2d`, `2d² + 1` samples), which predicted the `d = 243` count to 5% from the `d ≤ 81` ladder; the dense default costs 59× that at `d = 27` and 201× at `d = 81`, so the kernel default is still the first thing to fix (a bench read, not re-decided here). The 2× degree bound is the second, but not as a sampling saving alone: early termination halves the determinants and, with the Euclidean kernel, spends the saving on its own `S²/2` Newton-tail subtractions, which equal the determinant work at every step and make the terminated run *slower* at `d = 243` (12.7 s against 12.1 s). After those two, the first stage that is not the eliminant is root finding: at `d = 81` on `m31` and Goldilocks it costs more wall than the whole eliminant. Against the default route on the same pairs, the resultant's counted products are 2 000× fewer than direct-lex F4 at `d = 9` (which does not finish `d = 27`), 23× fewer than grevlex-then-FGLM at `d = 27`, 101× at `d = 81` and 364× at `d = 243`, a ratio that grows linearly in `d` because the FGLM operator's entries do.

**Measured at:** `75501094`, 2026-12-26, on a macOS 15.7 arm64 laptop (Apple M4 Pro, 14 cores,
48 GB) shared with other agents' builds; `--release --features research-work` with
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, one worker. **Counts are the
result.** Every wall in this note is a development figure from that laptop, given so a reader can
see which stage a count did not explain; the bench host owes the pinned read.

M47 package R, first step (`docs/MILESTONE-RESULTANT-ROUTES.md` (moved out in #2534) §3). Records, the runner and the
table script are in [`research/2480-resultant-recost/`](../../research/2480-resultant-recost/);
every table below is cut from its `tables.md`, which `tools/ci-research.sh research-work`
regenerates from the records and diffs.

## 0. The deviation: synthetic rows, not the corpus slices

The issue asks for the re-cost on the two-round corpus slice rows of #2478. Those rows did not
exist when this ran, so the re-cost is on **synthetic pairs shaped like them**: two dense random
bivariate polynomials of total degree `d` (`random_bivariate_of_total_degree`, made public for
this), so degree `d` in both variables, Sylvester order `N = 2d`, degree bound `2d²`, and a
resultant of degree `d²`, half the bound, as on the slice rows. One common point is planted so
that both routes have a verified point to reach. The ladder is `d = 3, 9, 27, 81`, standing for
one to four rounds of the `3^rounds` model, with `d = 243` run for the Euclidean kernel as the
check on the predictions. Three fields: `m31` (`2^31 − 1`, 64-bit element), Goldilocks
(`2^64 − 2^32 + 1`, which has the transform tree) and `p32003` (32-bit element, a small prime).
The per-stage table is owed on the #2478 rows when they exist; #2496 carries that line. The
permutation-model corpus is out of scope and was not read.

## 1. The instrument and what is counted

`examples/resultant_recost` (feature `research-work`) runs, per row, `bivariate_resultant_reference_with`
for each `DeterminantKernel` with early termination off and on, then `resultant_points` once, then
`solve_zero_dimensional_with_options` under `linalg::work::measure` for both strategies, one
process per arm. Per stage of `ResultantStages`:

| stage | what is counted | how |
|---|---|---|
| sampling, dense | products, inversions, additions of `crout_lu_pivoting` at order `N`, plus the `2N` determinant products | the kernel's loop, replayed by hand; the loop count equals the closed form `N(N−1)(2N−1)/6 + N(N−1)/2 + 2N` (tested) |
| sampling, Euclidean | the same for `exact_resultant`'s remainder sequence | a replica of the kernel with counters, asserted equal to `resultant_from_coefficients` on every sample; mean over 16 abscissae (the spread was zero on every row) |
| sampling, half-GCD | as Euclidean | the half-GCD kernel *is* the Euclidean one below its crossover (1 536 for 8-byte elements, 2 048 for 4-byte); no row reaches it |
| specialization | forward-difference table builds and the additions per sample | from the coefficient degrees, as the `Specializer` does them (#598) |
| early termination | the Newton tail's subtractions, `S(S−1)/2` for `S` samples | by hand; the tail keeps one forward difference per level |
| validation | 8 off-domain dense determinants plus the Horner specialization | `agrees_off_domain` always uses the dense kernel, whichever kernel sampled |
| interpolation | **not counted** | the route is recorded: quadratic Lagrange to 64 points (128 for 8-byte elements), then the Karatsuba subproduct tree, or the transform tree where the field has a root of unity (Goldilocks); its wall is beside the sampling wall |
| root finding, back-substitution, verification | **no field-operation counter**; object counts (roots, fibres, candidates) and walls | `poly::roots` is `gcd(f, x^q − x)` by `pow_mod` and equal-degree splitting; a counter inside it is deferred |
| F4 | `linalg::work` forward and backward coefficient products over every matrix, plus the candidate contract's | existing counters; the report says what it does not see (DenseRows arithmetic, the signature engine) |
| FGLM | `span_row_operations · 2D` on the classical walk, `wiedemann_products · operator_entries` on Wiedemann | existing counters, converted to entry operations as their docs define them |

## 2. The eliminant, per stage and kernel

`m31`, early termination off; the `p32003` and Goldilocks counts are identical (the count does
not depend on the field) and their walls are in `tables.md`.

| d | N | bound | samples | eliminant degree | kernel | products | per sample | inversions | additions | sampling wall | interpolation wall (route) |
|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---|
| 3 | 6 | 18 | 19 | 9 | dense | 1 598 | 82 | 114 | 2 017 | 28 µs | 16 µs (quadratic) |
| 3 | 6 | 18 | 19 | 9 | Euclidean | 515 | 25 | 57 | 554 | 7 µs | 2 µs (quadratic) |
| 9 | 18 | 162 | 163 | 81 | dense | 322 422 | 1 974 | 2 934 | 359 427 | 0.67 ms | 0.13 ms (Karatsuba tree) |
| 9 | 18 | 162 | 163 | 81 | Euclidean | 22 339 | 133 | 1 467 | 31 634 | 0.14 ms | 0.10 ms (Karatsuba tree) |
| 27 | 54 | 1 458 | 1 459 | 729 | dense | 7.67e7 | 52 578 | 78 786 | 7.98e7 | 94.7 ms | 2.5 ms (Karatsuba tree) |
| 27 | 54 | 1 458 | 1 459 | 729 | Euclidean | 1.31e6 | 889 | 39 393 | 2.27e6 | 4.4 ms | 2.4 ms (Karatsuba tree) |
| 81 | 162 | 13 122 | 13 123 | 6 561 | dense | 1.86e10 | 1.42e6 | 2.13e6 | 1.89e10 | 21.6 s | 72 ms (Karatsuba tree) |
| 81 | 162 | 13 122 | 13 123 | 6 561 | Euclidean | 9.28e7 | 7 045 | 1.06e6 | 1.76e8 | 205 ms | 72 ms (Karatsuba tree) |
| 243 | 486 | 118 098 | 118 099 | 59 049 | Euclidean | 7.16e9 | 60 505 | 2.87e7 | 1.40e10 | 12.1 s | 1.21 s (Karatsuba tree) |

Three things the table settles:

- **The dense count is `(16/3) · d^5`.** `1.86e10` at `d = 81` is `5.333 · 81^5` to three
  digits, so §3's model has the exponent right and the constant 3× high for the product count:
  its 16 is `2d² · (2d)³`, a determinant costed at `N³` where Crout's loop is `N³/3`.
- **The Euclidean count is `≈ N²/4` per sample**, `κ = 0.268 N²` at `N = 162` and `0.256 N²` at
  `N = 486`, so `≈ d²` per sample and `≈ 2 d^4` for the eliminant. The dense-to-Euclidean ratio
  is `N/3 · 4 ≈ 1.3 N`: 59× at `d = 27`, 201× at `d = 81`, on the line to the 1 692× that
  `structured-sylvester.md` §5.5 timed at order 1 458.
- **Interpolation is a quarter of the Euclidean wall at `d = 81` and a tenth at `d = 243`**,
  uncounted: 72 ms against 205 ms, 1.21 s against 12.1 s. On Goldilocks the transform tree is
  42 ms and 0.60 s. It is nowhere near the dense determinant's shadow, which is why no earlier
  note saw it; with the Euclidean kernel it is the second stage.

Additions: the Euclidean sampling stage carries `1.9×` as many additions as products at `d ≥ 81`
(`1.76e8` against `9.28e7`), because the specialization's forward differences add `deg c_j` per
coefficient polynomial per sample (`Σ deg c_j = d(d+1)/2` for each of the two inputs, so
`d(d+1)` additions per sample, the term §5.6.2 of `structured-sylvester.md` named as twice the
remainder sequence) and the remainder sequence itself subtracts once per product. They are
cheaper than products but not free; the sampling wall at `d = 243` is 1.7 ns per product with
them included.

### 2.1 The 2× bound, early termination on

Euclidean kernel, `m31`; samples with early termination are the stable-after-2 rule in batches
of 16 plus the 8 off-domain checks.

| d | bound | eliminant degree | samples off → on | sampling products off → on | Newton-tail subtractions | validation products (8 dense) | sampling wall off → on | validation wall |
|---:|---:|---:|---|---|---:|---:|---|---:|
| 3 | 18 | 9 | 19 → 16 | 515 → 440 | 120 | 752 | 7 → 5 µs | 7 µs |
| 9 | 162 | 81 | 163 → 96 | 22 339 → 13 428 | 4 560 | 16 512 | 138 → 87 µs | 37 µs |
| 27 | 1 458 | 729 | 1 459 → 736 | 1.31e6 → 6.69e5 | 2.70e5 | 4.27e5 | 4.4 → 3.1 ms | 0.54 ms |
| 81 | 13 122 | 6 561 | 13 123 → 6 576 | 9.28e7 → 4.67e7 | 2.16e7 | 1.14e7 | 205 → 177 ms | 13.8 ms |
| 243 | 118 098 | 59 049 | 118 099 → 59 056 | 7.16e9 → 3.58e9 | 1.74e9 | 3.07e8 | 12.1 → 12.7 s | 0.38 s |

The bound is exactly 2× loose on every row (`2d²` against `d²`), early termination stops within
15 samples of the true degree every time (`EarlyStopHeld`, the off-domain check never
falsified), and the determinant work halves. The wall does not: with the Euclidean kernel the
saving is 14% at `d = 81` and negative at `d = 243`. The Newton tail costs one subtraction per
existing sample per new sample, `S²/2 ≈ d^4/2`, the same order as the `d^4` Euclidean
determinants it is saving, and at `d = 243` the subtractions are half the products' count and
over half their wall. With the dense kernel the tail is invisible (`d^4` under `d^5`) and the
wall halves as the count does (21.6 → 11.0 s at `d = 81`), which is the kernel the default
sampled with when #2481 landed. Validation is the other hidden dense cost: the 8 off-domain
determinants are dense whatever
kernel sampled, so they are `8 · 1.3 N ≈ 1 600` Euclidean determinants' worth at `d = 81` and
8.6% of the terminated sampling products at `d = 243`.

### 2.2 The refit and the predictions

Fit on the `d ≤ 81` ladder, checked at `d = 243` where it was run (`tables.md`, *The refit* and
*The structural model*):

| model | kernel | ET | law (products) | predicted d = 243 | measured | predicted d = 729 |
|---|---|---|---|---:|---:|---:|
| §3 as written | dense | off | `16 · d^5` | 1.36e13 | — | 3.3e15 |
| power-law fit | dense | off | `6.65 · d^4.941` (worst residual 7%) | 4.08e12 | — | 9.3e14 |
| structural | dense | off | `(2d² + 1) · Crout(2d)` = `(16/3) d^5 + …` | 4.52e12 | — | 1.1e15 |
| structural | dense | on | `(d² + 16) · Crout(2d)` | 2.26e12 | — | 5.5e14 |
| power-law fit | Euclidean | off | `7.99 · d^3.675` (15%) | 4.68e9 | 7.16e9 | 2.7e11 |
| structural | Euclidean | off | `(2d² + 1) · 0.268 (2d)²` ≈ `2.1 d^4` | 7.49e9 | 7.16e9 | 6.1e11 |
| structural | Euclidean | on | `(d² + 16) · 0.268 (2d)²` ≈ `1.1 d^4`, plus `d^4/2` tail subtractions | 3.75e9 | 3.58e9 | 3.0e11 |

The power law fitted on four small steps under-predicts the Euclidean count by 35% at `d = 243`:
the lower-order terms of the remainder sequence pull the fitted exponent to 3.68 while the
asymptote is 4. The structural model, the §3 shape with its constant read off the kernel's own
count, is within 5% at `d = 243` on both arms, and is the model this note hands package R:

> eliminant products ≈ `2 d^4` (Euclidean, proven bound), `d^4` plus `d^4/2` subtractions
> (Euclidean, early termination), `(16/3) d^5` (dense). Laptop wall at 1.7 ns per Euclidean
> product: `d = 729` sampling ≈ 17 min; the dense kernel at `d = 729` is `1.1e15` products,
> about two weeks at its 1.2 ns a product.

The resultant has the degree the structure says it has: `d²` on every row, the Bézout count of
the planted-point system; the bound is the formal `2d²` and never the degree.

## 3. The route to a point: the later stages

`resultant_points`, Euclidean kernel, early termination on (the point route's defaults in
`ResultantPointOptions` are what shipped with #2482 and are not changed here). Roots were found
on every row, the planted point was always among the verified ones, no fibre was empty and no
candidate was rejected.

| field | d | eliminant degree | roots | verified | eliminant wall | root finding | back-substitution | verification |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| m31 | 27 | 729 | 2 | 2 | 4.4 ms | 17.5 ms | 17 µs | 29 µs |
| Goldilocks | 27 | 729 | 4 | 4 | 8.0 ms | 36.0 ms | 57 µs | 49 µs |
| p32003 | 27 | 729 | 4 | 4 | 4.1 ms | 3.2 ms | 23 µs | 62 µs |
| m31 | 81 | 6 561 | 1 | 1 | 226 ms | 327 ms | 48 µs | 177 µs |
| Goldilocks | 81 | 6 561 | 2 | 2 | 344 ms | 329 ms | 112 µs | 479 µs |
| p32003 | 81 | 6 561 | 2 | 2 | 235 ms | 60 ms | 76 µs | 604 µs |
| m31 | 243 | 59 049 | 2 | 2 | 13.6 s | 3.2 s | 0.5 ms | 3.6 ms |
| Goldilocks | 243 | 59 049 | 1 | 1 | 20.7 s | 3.7 s | 0.4 ms | 3.3 ms |

Root finding has no field-operation counter (deferred, see §6) but its wall says where it stands:
on `m31` and Goldilocks at `d = 81` it is the largest stage of the whole route, 1.4× and 1.0× the
eliminant, and at `d = 243` a quarter of it. Its cost is `x^q mod f` for a degree-`d²`
eliminant, `log₂ q` squarings of a polynomial of degree `d²`, which is why `p32003`
(`log₂ q = 15`) is 5× cheaper than `m31` (31) at the same degree, and why it scales as
`d² log d²` per squaring where the eliminant scales as `d^4`: it is the dominant stage at the
rounds the corpus rows live at and falls behind the eliminant only from `d ≈ 100`. Back-
substitution and verification are noise at every step (microseconds to milliseconds): a handful
of roots and one fibre each.

## 4. The default route on the same pairs

`solve_zero_dimensional_with_options`, the default `DirectLexF4` and `GrevlexF4ThenFglm`, with a
600 s F4 wall limit, under `linalg::work::measure`. The resultant column is the Euclidean kernel
with early termination on, sampling plus validation products, the point route's configuration.
Counts on `m31`; the other fields' counts are identical and their walls are in `tables.md`.

| d | strategy | points | F4 batches | pairs | largest matrix | F4 products | FGLM D | FGLM entry operations | basis wall | FGLM wall | extraction wall | route wall | resultant products | resultant wall | products ratio | wall ratio |
|---:|---|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | direct lex | 3 | 7 | 11 | 12×20 | 563 | — | — | 0.19 ms | — | 60 µs | 0.26 ms | 1 192 | 13 µs | 0.5× | 20× |
| 3 | grevlex + FGLM | 3 | 4 | 4 | 9×17 | 249 | 9 | 702 | 0.14 ms | 45 µs | 55 µs | 0.27 ms | 1 192 | 13 µs | 0.8× | 20× |
| 9 | direct lex | 1 | 915 | 1 089 | 500×995 | 6.25e7 | — | — | 331 ms | — | 0.29 ms | 332 ms | 29 940 | 0.17 ms | 2 088× | 1 922× |
| 9 | grevlex + FGLM | 1 | 10 | 10 | 21×101 | 12 031 | 81 | 5.26e5 | 0.32 ms | 0.26 ms | 0.27 ms | 0.88 ms | 29 940 | 0.17 ms | 18× | 5.1× |
| 27 | direct lex | — | 2 368 | — | — | > 8.1e10 (unfinished at 300 s, pair degree 570) | — | — | > 300 s | — | — | > 300 s | 1.10e6 | 4.4 ms | > 74 000× | > 68 000× |
| 27 | grevlex + FGLM | 2 | 28 | 28 | 57×785 | 8.47e5 | 729 | 2.44e7 (Wiedemann) | 16.9 ms | 37.1 ms | 17.7 ms | 71.7 ms | 1.10e6 | 4.4 ms | 23× | 16× |
| 81 | grevlex + FGLM | 1 | 81 | 0 | 163×6 724 | *unobserved* | 6 561 | 5.85e9 (Wiedemann) | 160 ms | 1.79 s | 326 ms | 2.28 s | 5.81e7 | 217 ms | 101× | 10.5× |
| 243 | grevlex + FGLM | 2 | 243 | 0 | 487×59 536 | *unobserved* | 59 049 | 1.42e12 (Wiedemann) | 8.0 s | 254 s | 3.4 s | 265 s | 3.89e9 | 13.6 s | 364× | 19.5× |

What the counters say and do not say:

- **Direct lex F4 is not a route at these degrees.** At `d = 9` it is 915 batches, pairs to
  degree 496, `6.25e7` coefficient products for a lex basis of two polynomials: 2 088× the
  resultant's count and 1 900× its wall. At `d = 27` it did not finish in 300 s (2 368
  matrices, `8.1e10` observed products, pair degree 570 reached, already 74 000× the
  resultant's whole count), and the 600 s run was stopped by hand at 224 s when its RSS passed
  30 GB, above this session's 16 GB budget; both are in the records. The default strategy on a
  bivariate pair is the wrong default, and this is the first number that says so with counters
  rather than walls.
- **Grevlex then FGLM is the comparable route**, and the resultant beats it by 18× in counted
  products at `d = 9`, 23× at `d = 27`, 101× at `d = 81` and 364× at `d = 243`, with wall
  ratios of 5–20× in the same direction. The FGLM term is `2D` Wiedemann products of a `D × D`
  operator with `operator_entries` nonzeros, and the operator is not sparse at a fixed rate:
  `68 D` entries at `D = 6 561`, `203 D` at `D = 59 049` (`≈ 0.84 d` on both rows, a row of
  the operator per monomial of the staircase, whose border is `O(d)` wide), so the term is
  `≈ 1.7 d · D² = 1.7 d^5`, against the resultant's `≈ 1.1 D² = 1.1 d^4`.
  The ratio grows linearly in `d`, which the three measured ratios (23, 101, 364 at
  `d = 27, 81, 243`) show at a factor 3.6–4.4 a step. On Goldilocks the same `d = 243` row is
  284 s against the resultant's 20.7 s.
- **The F4 count at `d = 81` and `d = 243` is unobserved.** The adaptive graded engine took the
  signature route (81 and 243 batches, no conventional pairs), whose elimination `linalg::work`
  does not instrument; the basis wall (160 ms, 8.0 s) is the only figure, 7% and 3% of the
  route. Adding the counter is inside `sigf4/` and deferred (§6).
- **Root extraction has no counter on either route**: the default eager extraction reports no
  `RootStreamCounters`, and the resultant's `poly::roots` reports nothing. Its wall is the same
  object on both routes (a degree-`D` univariate over the same field) and is 326 ms on both at
  `d = 81`, so it does not move the comparison, but it is the stage that will dominate both once
  the eliminant is cheap.

## 5. What dominates now, and the order for package R

With the kernels as shipped (dense default, early termination off) the sampling stage is the
route: 99% of the eliminant wall at `d = 81`, `(16/3) d^5`. With the Euclidean kernel it is
still the largest stage of the eliminant (74%, `2 d^4`) but the route to a point has a new
largest stage, root finding, at the corpus rounds. The order:

1. **The kernel default** (bench read; `structured-sylvester.md` §5.5 and this note's 201× at
   `d = 81` agree on the direction; the bench host decides the crossover and whether the
   64-bit Crout stays for small orders). Nothing else in the list matters until this lands,
   because every other stage is under `d^4`.
2. **A degree stop that is not quadratic in the samples.** The 2× bound is real and early
   termination removes it, but the Newton tail costs `S²/2` subtractions, which with the
   Euclidean kernel is the saving spent. The replacement should be `O(S)` or `O(S log² S)` in
   total: check the interpolant's degree at batch boundaries by a tree re-interpolation of the
   batch against the running interpolant, or drive the stop from the Bézout count the point
   route already knows (`d²` on every row here) with one off-domain check. The 8 validation
   determinants should use the sampling kernel, not the dense one.
3. **Interpolation on the counted sheet.** It is the second stage of the Euclidean eliminant
   (26% of its wall at `d = 81`, 9% at `d = 243`) and uncounted; the tree routes
   (`subproduct_tree`, `transform_tree`) need a product counter before the model can carry them.
   The transform tree on Goldilocks is 1.7× cheaper than the Karatsuba tree on `m31` at the same
   degree, which is the known structured-field advantage, not a finding.
4. **Root finding.** The largest stage of the point route at `d = 81` on 31- and 64-bit fields,
   `log₂ q` squarings of a degree-`d²` polynomial. A counter first (`pow_mod` products, gcd
   steps, splits, the `RootStreamCounters` shape the lazy extraction already has), then the
   known reductions: a Frobenius by the baby-step giant-step modular composition, or taking only
   the roots the fibre needs. This is also the default route's extraction stage, so a gain here
   is a gain on both sides of §4's table.
5. **The slice re-run.** This note's rows are synthetic; the corpus slices (#2478, #2496) will
   have `deg_x ≠ deg_y` and coefficient polynomials whose degrees are not `d`, which moves the
   specialization and interpolation terms. The instrument takes the row as a pair of
   polynomials, so the re-run is a second `row()` and no new counting.

Not changed here: the default kernel, the early-termination default, any engine counter.

## 6. Deferred counters

Named so the next note does not re-derive them: a product counter inside `poly::roots`
(`pow_mod`, gcd, equal-degree splitting) and inside the interpolation trees; the signature
engine's elimination under `linalg::work`; an inversion count in the FGLM statistics (the
Wiedemann count is products only). Each is inside `src/poly/`, `src/grobner/sigf4/` or
`src/grobner/fglm/` and outside this issue's write scope.

## 7. Provenance

Rows are the seeded pairs of `examples/resultant_recost` (`--seed 0`, field, degree); one
process per arm; `research/2480-resultant-recost/records.jsonl` holds every record with its
`argv`, exit status and process wall, `tables.md` is regenerated from it and diffed by the
`research-work` set, and the README names the binary. The dense kernel was run to `d = 81`
(21.6 s a row), the Euclidean kernel to `d = 243`, direct lex to `d = 9` plus the `d = 27`
timeout, grevlex-then-FGLM to `d = 243`. Earlier notes this one re-reads:
[`resultant-elimination-findings.md`](resultant-elimination-findings.md) §3 and §6,
[`structured-sylvester.md`](structured-sylvester.md) §5.5–5.6,
[`univariate-primitives-comparison.md`](univariate-primitives-comparison.md) §4.
