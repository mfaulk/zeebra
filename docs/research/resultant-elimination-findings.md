# The resultant route's kernel history: what the determinant stage costs, and how it was fixed

**Verdict:** reference — historical resultant experiments and their corrections

**Measured at:** publication bound `2b8aa354`…`43ff9fa4` — the commits that published these figures,
recovered from git rather than recorded at the time ([§10](external-comparison-protocol.md#10-the-commit-and-what-a-publication-bound-is)).
§6.13.1 alone is measured at `a0ddb56d`.

**This note is what stayed of `resultant-elimination.md` when it moved out (#2534).** The complete
original — the slice formulation (§1), the per-row results (§2) and the decision tables (§5), plus
the scoreboard and budget-guard sections — lives in the repository that owns the models; zeebra's
history preserves it at the commit the removal PR names. What the engine cites is kept here, under
the same section numbers, with the measurements the doc comments pin.

Reference for M23-E (#141), which consumes #82 and #85, continued by M24-B (#179, #211). §1–§5 are
M23-E, with the figures it took; §6 supersedes §4 and amends §2 and §5; §6.7 supersedes §6.4's
ranked list. Each says so inline. Nothing is overwritten.

```sh
cargo test --lib grobner::resultant
cargo run --release --example determinant_sweep       # §6.9's five-order sweep
```

## 3. Why this is not a general answer

The resultant route costs about `16 · 3^{5·rounds}` field operations before any polynomial
arithmetic: `2d²` interpolation samples of an order-`2d` Sylvester determinant, with `d = 3^rounds`.
That is 1.0 × 10⁶ at two rounds, 2.3 × 10⁸ at three, 5.6 × 10¹⁰ at four, and 10¹⁸ at six — and the
*evaluation* itself has to cube a polynomial with `d²/2` terms, which is 266 000 terms at six
rounds.

Two constants are visibly loose and would be the first things to fix in an implementation
milestone, not in a spike:

- **The sample count.** The degree bound `n·deg_x(f) + m·deg_x(g)` is `2d²`, and the observed degree
  is `d²` — exactly 2x loose on the row that finished. An early-terminating interpolation would
  halve the work and need no bound at all.
- **The determinant.** This takes an order-`2d` determinant per sample through the generic dense
  path. A Sylvester matrix is structured, and a subresultant or Euclidean algorithm is
  asymptotically better; the module docs record why the spike did not use one — the specialization
  trap it would have to handle is exactly what the determinant construction avoids.
- **The interpolation**, which §4.1 measures at `O(n³)` and which turns out to dominate both of the
  above. Ranked there rather than here, because it took attempting a row that does not finish to
  see it.

## 4. The four-round row, attempted

> **Superseded by §6.** This section records the state of the four-round row under *cubic* Lagrange
> interpolation: it did not finish. With #162's quadratic interpolation it finishes in about 40 s,
> and with the subgroup route of §6 in about 49 s. The figures below are kept because they are the
> measurement that chose what to fix.

### 4.1 Where the time actually goes, measured

The first draft of this section blamed the determinants. That was wrong, and the measurement is
easy: `lagrange_interpolate` is **cubic** in the number of points.

| points | time | factor for 2x the points |
|---:|---:|---:|
| 250 | 28.6 ms | — |
| 500 | 219.4 ms | 7.7x |
| 1 000 | 1 632 ms | 7.4x |
| 2 000 | 12 880 ms | 7.9x |

`7.4x`–`7.9x` per doubling is `2³`: the implementation builds each of the `n` Lagrange basis
polynomials by multiplying `n − 1` linear factors into a growing polynomial and then dividing, which
is `O(n²)` apiece and `O(n³)` in total. Extrapolating 12.9 s at 2 000 points to the 13 123 the
four-round row needs gives **about an hour for the interpolation alone** — against roughly
`3 × 10^10` field multiplications, or a few minutes, for all 13 123 determinants together.

So the ranked list of what to fix is not what §3 guessed. **The ranking below is the pre-#162 one
and is superseded**: it is kept because it is the measurement that chose what to fix, and each entry
carries what later measurement did to it. The current ranking is §6.6's.

1. **The interpolation.** `O(n³)` where Newton's divided differences are `O(n²)` and a product-tree
   or NTT evaluation is `O(n log² n)`. KoalaBear has the two-adic roots of unity for the NTT route —
   #147 landed them — and 13 123 points pad to 16 384.
   **Fixed, in part: #162 stage 1 made `lagrange_interpolate` `O(n²)`, and the 13 123-point
   interpolation above now takes 1.37 s measured rather than the extrapolated hour. The table in
   this section is the pre-#162 measurement and is kept as such; see
   [`fast-univariate.md`](fast-univariate.md) §4.3.2 for the same point counts after.**
   **Fixed again: the NTT subgroup route of §6 recovers 16 384 points in 2.1 ms. §6.4 argued that
   ended the direction; §6.6 measures it back in contention once the determinants are parallel —
   at 32 workers the reference route is 55% Lagrange solve.**
2. **The sample count**, 2x loose: the degree bound is `2d²` and the observed degree is `d²`.
   **Now the largest remaining *algorithmic* win, and larger than 2x — §6.3 measures a resultant
   whose degree is 9x below the bound, not 2x. Not implemented.**
3. **The determinant**, which is a few minutes of the hour and therefore last. **Now first, and
   done in part.** With the interpolation at milliseconds it was 99% of the four-round row (§6.4);
   #180 spread the independent determinants over workers and measured **29–31x at 32 of this box's
   128 cores**, at 92–95% parallel efficiency, taking the four-round row from 49.7 s to 2.16 s with
   byte-identical coefficients. §6.6. What remains unexploited is the Sylvester *structure* — the
   path is still a generic dense LU per sample — which is an asymptotic improvement rather than a
   constant factor and composes with the parallelism.

## 6. The four-round row completing, and a subgroup interpolation that does not help

Reference for #82, #85 and #180. Four results, in order of what they are worth:

1. **The four-round rows complete with verified witnesses**, where M23-E reached two rounds. §6.1.
   The enabling change is #162's quadratic `lagrange_interpolate`, not anything in this milestone.
2. **The published `d^{2R_F+R_P}` resultant degree is confirmed** on three registered slices, one
   of which discriminates it from both the Bézout bound and the other form the source gives. §6.3.
3. **The determinants parallelize at 92–95% efficiency** out to 32 of this box's 128 cores, taking
   the four-round row from 49.7 s to 2.16 s with byte-identical coefficients — and in doing so
   **falsify §6.4's claim** that no interpolation improvement could help this route again. §6.6.
4. **The NTT-subgroup interpolation is slower than the reference** single-threaded, by 1.23x–1.40x.
   §6.5. A negative result at the time; §6.6 measures the sign flipping at eight workers and the
   subgroup route winning by 1.7–1.8x at 32, which is why both routes were worth retaining.

`bivariate_resultant_ntt` is `bivariate_resultant` with the samples moved: the *same* Sylvester
determinant of the *same* two polynomials, eliminating the *same* variable, evaluated on a
power-of-two multiplicative subgroup rather than at `0, 1, 2, ...`, and recovered with
`fft::interpolate` instead of `lagrange_interpolate`. Nothing about the resultant's definition, the
instance parameters or the verification condition changes; the abscissae do.
`bivariate_resultant_reference` is the retained reference with its two stages timed apart, which is
what makes §6.5 a comparison rather than two readings.

### 6.2 The domain, and the degree bound

The resultant's degree is at most `n·deg_x(f) + m·deg_x(g)` with `m = deg_y(f)`, `n = deg_y(g)`.
At four rounds every one of those is 81, so the bound is **13 122** and 13 123 samples determine the
answer. `interpolation_route` takes the smallest power-of-two subgroup with more than 13 122
elements — `2^14 = 16 384` — provided the field's two-adicity admits it. KoalaBear's is 24, so it
does; Mersenne-31's is 1, so there the route falls back to `bivariate_resultant_reference` rather
than building a domain that does not exist. `test_a_field_without_a_large_enough_subgroup_dispatches_to_lagrange`
pins that, and `test_the_domain_covers_the_degree_bound` pins the choice of 2^14.

§3 noted the sample count is 2x loose — the bound is `2d²` and the observed degree is `d²` — and
§4.1 ranked tightening it second. **It is deliberately not taken here.** The proven bound is what a
correct resultant must cover; the tighter count rests on the experimental formula of §6.3, which the
source leaves unproven. §6.4 records how to take it safely, and why it is now the largest remaining
win.

Padding to a power of two is not free, and that turns out to be the whole story of this milestone:
16 384 samples where 13 123 suffice is **3 261 extra order-162 determinants**, about 10 s. §6.5
measures what they buy.

### 6.3 The published `d^{2R_F+R_P}` resultant degree, confirmed

An experimental formula in the published literature predicts a resultant degree of `d^{2R_F+R_P}`,
a saving of `d^{R_P}` under the Bézout bound `d^{2R_F+2R_P}`, and leaves it **unproven**. This
milestone measured it, on three registered pairs with `d = 3`:

| row | `R_F` | `R_P` | Bézout `d^{2R_F+2R_P}` | the other published form | the published `d^{2R_F+R_P}` | **measured** |
|---|---:|---:|---:|---:|---:|---:|
| `t16 R_F=2 R_P=0` | 2 | 0 | 81 | 9 | **81** | **81** |
| `t16 R_F=2 R_P=2` | 2 | 2 | 6 561 | 81 | **729** | **729** |
| `t16 R_F=4 R_P=0` | 4 | 0 | 6 561 | 729 | **6 561** | **6 561** |

**Three rows, three agreements with `d^{2R_F+R_P}`.** The two `R_P = 0` rows are degenerate, since
the Bézout bound and the experimental degree coincide there; `R_F=2 R_P=2` is the row that separates
them, and its factor of nine is exactly the predicted `d^{R_P} = 3²`.

The measurement is checked three ways, which is what makes it a confirmation rather than an
observation:

1. The recovered polynomial is the **unique** one of degree below 16 384 agreeing with the
   determinant on the whole domain, and the true resultant's degree is at most the proven 13 122,
   so the recovered polynomial *is* the resultant and 729 is its actual degree.
2. It agrees with a direct Sylvester determinant at 8 random points **outside** the interpolation
   domain — a different code path, and points the interpolation never saw.
3. Its root lifts to a pair that the verification path accepts.

**Why the degree collapses is still open**, as it is in the source. The plausible mechanism visible
in this construction is that partial rounds cube only word 0, so the degree-27 piece entering the
last full round is the same polynomial in every word up to a scalar; that makes the leading forms
of `f` and `g` proportional and drops the resultant's degree. **That is a hypothesis, not a
measurement**, and checking it is follow-up work.

The collapse is not cosmetic. It shows up in the shared tail both elimination routes pay: root
finding on the degree-729 polynomial is **59.5 ms** against **4 156.5 ms** on the degree-6 561 one,
a 70x difference. And it makes the sample count *predictable* rather than merely loose — §6.4.

These three degrees are the ones [`modular-composition.md`](modular-composition.md) (#271) measures
Brent–Kung composition against `pow_mod` at; its §4 explains why root finding on these eliminants is
unaffected by it.

### 6.4 Where the time goes now, and why the interpolation can never matter again

The ranking inverted twice. §3 guessed the determinant; §4.1 measured the cubic interpolation and
ranked it first; with the interpolation at 1.9 ms the determinant is **98.9%** of the four-round
subgroup row and **96.1%** of the reference one. One order-162 determinant is 2.9 ms through the
generic dense LU path, and there are 16 384 or 13 123 of them.

**That is not a one-row accident, and it is the structural claim worth keeping from this
milestone.** For a degree-`d` bivariate pair, the sample count goes as `2d²` and each sample is an
order-`2d` determinant at `(2d)³/3` operations, so the determinant work goes as `d^5`. Lagrange
interpolation at `n = 2d²` points is `O(n²) = O(d^4)` after #162. So:

> The determinant stage grows one whole power of `d` faster than the interpolation stage. Once the
> interpolation is quadratic, **no further interpolation improvement can change the end-to-end cost
> of this route at any round count.** An `O(n log n)` recovery removes a term that is already
> asymptotically negligible.

> **Superseded by §6.6, and this is the interesting correction.** The argument above holds for a
> **serial** route and silently assumes one. Spread the determinants over `p` workers and they cost
> `d^5/p` against the recovery's `d^4`, so the recovery returns to contention once `p` reaches the
> order of `d` — measured, at `d = 81` and `p = 32`, as the reference route spending 55% of its
> elimination inside `lagrange_interpolate`. The claim as stated above is wrong; the narrower one
> that survives is in §6.6.

The ranked list as of this section — see §6.6 for the current one — was:

1. **The sample count** — the largest remaining win, and larger than §3's 2x. §6.3's confirmation of
   `d^{2R_F+R_P}` makes the needed count **predictable a priori**, not merely adaptively
   discoverable: 730 points instead of 16 384 on `R_F=2 R_P=2` (22.4x) and 6 562 instead of 16 384
   on `R_F=4 R_P=0` (2.5x). Because the formula is experimental, the guard is the off-domain check
   this milestone already built — predict, sample, verify against a direct determinant at fresh
   points, and fall back to the proven `2d²` bound if the check fails. Not implemented here.
2. **The determinant** — 99% of the row today. A Sylvester matrix is structured and the generic
   dense LU path exploits none of it; the 16 384 determinants are also embarrassingly parallel, and
   this run used one core of 128. Either is a large constant factor and neither is algorithmically
   deep. **The parallel half is done and measured in §6.6: 29–31x at 32 cores. The structured half
   is not.**
3. **The interpolation** — done, twice, and provably not where the cost is. **The "provably" is
   retracted: see the note above and §6.6.**

### 6.5 The A/B: the subgroup route loses, at every size measured — single-threaded

> **Scoped by §6.6.** Everything in this section is at one worker, and the sign of the result
> depends on that: §6.6 measures the subgroup route winning by 1.7–1.8x at 32 workers, because its
> extra determinants parallelize and the reference route's Lagrange solve does not.
>
> **Dated by §6.13.** The *absolute* determinant figures below belong to one measurement session and
> are about 1.2x faster than this binary delivers today — re-run at its own commit, 37 634.3 ms
> became 47 944.4 ms. The **ratios** in the last column reproduce to 0.02 and are what this section
> is for; do not divide a figure below by one taken later.

Every row runs **both** routes on the same two polynomials in the same process and asserts the two
answers are equal, so the comparison is free of build, machine and contention differences:

| row | subgroup determinants | subgroup interpolate | **subgroup** | reference determinants | reference `lagrange_interpolate` | **reference** | subgroup / reference |
|---|---:|---:|---:|---:|---:|---:|---:|
| `t16 R_F=2 R_P=0` | 256 → 2.9 ms | 0.0 ms | **2.9 ms** | 163 → 1.8 ms | 0.3 ms | **2.1 ms** | **1.40x** |
| `t16 R_F=2 R_P=2` | 16 384 → 48 054.4 ms | 1.9 ms | **48 056.3 ms** | 13 123 → 37 634.3 ms | 1 529.4 ms | **39 163.6 ms** | **1.23x** |
| `t16 R_F=4 R_P=0` | 16 384 → 49 175.7 ms | 2.1 ms | **49 177.8 ms** | 13 123 → 37 959.3 ms | 1 512.8 ms | **39 472.1 ms** | **1.25x** |

**The subgroup route is 1.23x–1.40x slower than the reference, on every row.** This is the
milestone's main measured result and it is a negative one. The arithmetic is plain in the table: on
the four-round row the subgroup route removes 1.53 s of interpolation and adds 3 261 determinants —
10.4 s — for a net loss of about 8.9 s. The per-sample determinant cost is the same on both routes
(2.93 ms against 2.87 ms), so the difference is entirely the power-of-two padding.

Taking the better route at every stage, the four-round row is therefore **about 39.7 s**
(419.3 build + 39 163.6 reference elimination + 22.5 + 52.7 + 1.0 + 0.0), not the 48.6 s the
subgroup column totals.

**Repeated.** A second run of the same binary under the same lock gave 1.40x, **1.19x** and
**1.19x**, against 1.40x, 1.23x and 1.25x above — so the sign and the rough size of the loss
reproduce, and the ~5% drift between runs is this workstation's noise with five other agents
active. Both runs agree exactly on every sample count, every resultant degree and every witness.

### 6.6 The determinants in parallel, and the recovery stage mattering again

Reference for #180. §6.4 ranked the determinant second and called it "a large constant factor,
neither algorithmically deep". That is now measured, and it also **falsifies §6.4's own asymptotic
claim about the interpolation** — which is the more interesting half.

`ResultantOptions::concurrency` spreads the independent determinants over worker threads. It
defaults to 1, so every figure above reproduces unchanged. The samples are written into their own
index rather than collected as they finish, so the recovered polynomial is a function of the
abscissa sequence alone: the resultant's coefficients and the witness set are **byte-identical at
1, 8 and 32 workers**, asserted by the run itself and pinned by
`test_the_registered_slice_gives_the_same_witnesses_at_every_concurrency` and
`test_the_resultant_does_not_depend_on_the_concurrency`.

Measured under `flock /tmp/zeebra-bench.lock` and `taskset -c 0-31`, on the development workstation
(128 logical cores, 256 MB L3, 500 GB), with the worker set **pinned to a 32-core subset** rather
than left to contend with the eight-core set the rest of the scoreboard uses. Two independent runs
of the same binary:

| row | workers | subgroup determinants | speedup | efficiency | reference determinants | speedup | efficiency |
|---|---:|---:|---:|---:|---:|---:|---:|
| `t16 R_F=2 R_P=2` | 1 | 49 261 ms | — | — | 39 632 ms | — | — |
| | 8 | 6 428 ms | 7.66x | 96% | 5 143 ms | 7.71x | 96% |
| | 32 | 1 674 ms | 29.4x | 92% | 1 301 ms | 30.5x | 95% |
| `t16 R_F=4 R_P=0` | 1 | 49 821 ms | — | — | 41 091 ms | — | — |
| | 8 | 6 482 ms | 7.69x | 96% | 5 189 ms | 7.92x | 99% |
| | 32 | 1 632 ms | 30.5x | 95% | 1 351 ms | 30.4x | 95% |

End to end on the subgroup route, including the shared 0.4 s bivariate build and the single-threaded
tail: `R_F=2 R_P=2` goes from **49.7 s to 2.16 s** and `R_F=4 R_P=0` from **54.5 s to 6.12 s**. The
second row's larger residual is its own degree-6 561 root finding — 4.0 s of it, untouched here and
tracked separately.

**Repeated.** The first run gave 7.40x/29.2x and 7.91x/30.6x against the 7.66x/29.4x and
7.69x/30.5x tabulated; the two agree on every sample count, every resultant degree and every
witness.

#### What the 5–8% shortfall at 32 workers is, by evidence

Not the core count: 32 workers on a 32-core pinned set returned 29.4–30.5x, and the box has 128.
The limit is the **all-core clock**, and the discriminating measurement is core-time per
determinant — wall clock times workers, divided by 16 384:

| workers | `R_F=2 R_P=2` | `R_F=4 R_P=0` |
|---:|---:|---:|
| 1 | 3.007 ms | 3.041 ms |
| 8 | 3.139 ms | 3.165 ms |
| 32 | 3.270 ms | 3.188 ms |

Per-determinant cost steps up 4% as soon as eight cores are busy and then moves 1–4% more out to
32. **A memory-bandwidth limit would widen monotonically with the number of concurrent streams, and
this does not** — it saturates at the point where the clock does. Two independent bounds agree:

> **§6.13 confirms this table and corrects the argument under it.** The 4–9% **reproduces**:
> re-measured on this section's own binary with the box otherwise idle, the same configuration gives
> 1.058x at 8 workers and 1.063x at 32. §6.9's 31–44% was the same measurement taken while other
> agents were building, and #319 is resolved as ambient load rather than as a disagreement about the
> kernel.
>
> The two bounds below do not survive, though the conclusion they were offered for does. **The limit
> is not the all-core clock**: §6.13 finds the effect monotone in the working set — nil at ~10 kB,
> 4–6% at 105 kB, 15–21% at ~840 kB — and a clock moves everything at once. And the L3 figure is
> wrong by 8x: this part has **8 CCDs of 32 MB each, shared by the 8 cores of a CCD**, so 256 MB is
> a sum over eight caches no single worker can reach and the comparison has to be made per CCD.

- **Working set.** One determinant holds an order-162 matrix of eight-byte elements, 210 KB, and
  `crout_lu_pivoting` returns `L`, `U` and `P` beside it: about 840 KB live per worker. At 32
  workers that is 27 MB against this box's 256 MB L3, and measured peak RSS tracks it — 16.2 MB at
  one worker, 24.5 MB at eight, 54.9 MB at 32. Bandwidth has no way to bind here.
- **The matrix build.** Building the Sylvester matrix is 26 244 element writes and 326 polynomial
  evaluations against the LU's roughly `162³/3 ≈ 1.4 × 10⁶` multiply-and-subtract steps — under 2%
  by operation count, and *per worker*, so it is not a serial bottleneck at any width.

#### Where the granularity argument stops

The two-round row is the counter-example that bounds the claim. Its 256 determinants are order 18,
about 8.6 µs each, and it gets 2.2–2.5x at eight workers and **gets slower** at 32 — 1.2–1.3 ms
against 2.2 ms serial. Dividing out the work gives about 35 µs of spawn and join per thread, which
is four times a whole determinant. `MILESTONE-SIMD-PARALLELISM.md` §6.4's aggregating-granularity
rule is what this is: the four-round rows clear it by a factor of 350, the two-round row does not
clear it at all, and the default of 1 worker is what keeps the small row honest.

#### §6.4's asymptotic claim does not survive concurrency

§6.4 argued that because determinant work grows as `d^5` and quadratic Lagrange interpolation as
`d^4`, no further interpolation improvement could ever change this route's cost. That argument
assumed **both stages serial**. Spread the determinants over `p` workers and they cost `d^5/p`
while the Lagrange solve stays `d^4`, so the recovery is back in contention as soon as `p` reaches
the order of `d` — and at `d = 81`, `p = 32` is already close enough to see it:

| row | workers | subgroup elimination | reference elimination | of which `lagrange_interpolate` | subgroup / reference |
|---|---:|---:|---:|---:|---:|
| `t16 R_F=2 R_P=2` | 1 | 49 262 ms | 41 272 ms | 1 640 ms (4%) | **1.19x** |
| | 8 | 6 429 ms | 6 773 ms | 1 630 ms (24%) | **0.95x** |
| | 32 | 1 675 ms | 2 884 ms | 1 583 ms (55%) | **0.58x** |
| `t16 R_F=4 R_P=0` | 1 | 49 822 ms | 42 736 ms | 1 645 ms (4%) | **1.17x** |
| | 8 | 6 482 ms | 6 832 ms | 1 643 ms (24%) | **0.95x** |
| | 32 | 1 633 ms | 2 957 ms | 1 606 ms (54%) | **0.55x** |

**§6.5's negative result inverts.** The subgroup route loses by 1.17–1.19x single-threaded and wins
by 1.7–1.8x at 32 workers, and the arithmetic is plain: its extra 3 261 determinants parallelize and
the reference route's 1.6 s Lagrange solve does not. At 32 workers the reference route is *more than
half* serial interpolation.

So the two routes are not redundant after all, and retaining the one §6.5 measured as a loss turns
out to have been the right call for a reason §6.5 could not see. The honest form of §6.4's claim is
narrower: **a serial route cannot be helped by a faster interpolation; a parallel one can, and the
NTT recovery is the one that keeps up.**

### 6.7 The predicted sample count, measured — and §6.4's ranked list closed out

§6.3 confirmed the experimental degree `d^{2R_F+R_P}` on three registered rows and §6.4 ranked
acting on it first. #179 does, and this is what it measures. **§6.4's ranked list is superseded by
the one at the end of this section**; it is kept where it is, because it chose the order the work
was done in and was right about it.

| count | where it comes from | `rf2-rp2` | `rf4-rp0` |
|---|---|---:|---:|
| NTT domain | the proven bound padded to a power of two — §6.2 | 16 384 | 16 384 |
| proven `2d²` | `n·deg_x(f) + m·deg_x(g)` + 1, the reference route — §6.5 | 13 123 | 13 123 |
| **predicted** | `3^{2R_F+R_P}` + 1, from the row's own `alpha`, `R_F` and `R_P` | **730** | **6 562** |

So the sample-count reduction is **22.44x** and **2.50x** against what the route did by default
before #179, and **17.98x** and **2.00x** against the proven reference route. The second pair is
the one the measurements below use, because the reference is what runs beside the prediction in the
same process at the same concurrency. Both pairs are exact — they are ratios of integer sample
counts, not timings.

The measured cells: `rf2-rp2` 39 764 ms → **2 214 ms** at 1 worker (17.96x), 5 239 ms → **333 ms**
at 8 (15.7x); `rf4-rp0` 39 175 ms → **19 714 ms** at 1 (1.99x), 5 087 ms → **2 547 ms** at 8
(2.00x). **The two reductions multiply, and #179 delivers its sample-count ratio exactly**: the
per-determinant cost is unchanged by the sample count. Row wall clock, build through verification:
`rf2-rp2` **0.88 s** at 8 workers (2.74 s at 1), and `rf4-rp0` **7.58 s** at 8 workers (24.66 s at
1). On both rows **the prediction held** — eight points outside the sample set agreed with a direct
Sylvester determinant.

**#179 closes §6.6's reopening of the interpolation question.** At the proven count on 8 workers
the Lagrange solve is **23.5%** of `rf2-rp2`'s elimination; with the predicted count it is **1.7%**.
The reason is the exponents, and it is general rather than a fact about this row: determinant work
is **linear** in the sample count and the Lagrange recovery is **quadratic** in it, so cutting
samples 18x cuts the determinants 18x and the recovery 323x. 730 is also not a power of two, so an
NTT domain would round it to 1 024 and hand back a third of the saving to buy the stage that just
became negligible twice over. **The right pairing is the predicted count with arbitrary-point
Lagrange.**

The ranked list, superseding §6.4's:

1. **The determinant's per-sample cost.** Still the row, and now the only axis left with an
   asymptotic improvement in it: 3.0 ms at order 162 through a generic dense LU, against a
   Sylvester matrix that is block-banded with each block a shifted copy of one coefficient vector,
   and matrices that differ across samples only in the evaluation point. Measured against an
   already-parallel baseline, which is why #227 came first.
2. **The symbolic build, on memory rather than time** — §6.8.
3. **The sample count** — done, predicted from the row's parameters and validated per row.
4. **Concurrency** — done, 95–97% efficient to 8 workers at the counts where a worker gets enough
   determinants to amortize its setup.
5. **The interpolation** — done twice, and now negligible on both axes at once.

The exponent is unchanged, which bounds all of it: the route still costs about `16 · 3^{5·rounds}`
field operations before the build. What has moved is the constant, by about 119x on the row where
both reductions apply.

### 6.8 The six-round build, measured — and it is memory, not time

The six-round attempt (#211) costed the symbolic build as the one stage whose cost law nothing had
checked: it has been under 1% of every row measured here, and at six rounds the outputs grow from
~3 400 terms to ~266 000. The build was timed **alone** before any determinants were authorized,
single-threaded on one pinned core under `tools/benchlock.sh`:

| | the plan's estimate | **measured** | |
|---|---:|---:|---|
| elapsed | ~36 min | **48.37 min** | 1.34x — the same order, so the time estimate holds |
| peak RSS | ~68 MB | **57.0 GB** | **838x** |

The outputs are two bivariate polynomials of degree 729 with **266 815 terms** each, which is
exactly `(729+1)(729+2)/2`: the dense bivariate triangle, with no cancellation anywhere in six
rounds. So the term-count extrapolation was right and the memory estimate was not.

**The mechanism, read rather than guessed.** `SparseMultiPoly`'s multiply materialises every
pairwise term-product in one `Vec` and collects like terms afterwards, so its transient is
`O(|a|·|b|)` entries however few distinct monomials the product has. Cubing sixteen degree-243
words as `p * p` then `(p²) * p`:

| step | term-products | at 16 bytes an entry |
|---|---:|---:|
| `p * p` | 29 768² = 8.86 × 10⁸ | 14.2 GB |
| `(p²) * p` | 118 827 × 29 768 = 3.54 × 10⁹ | **56.6 GB** |
| the product's actual size | 266 815 terms | 4.3 MB |

56.6 GB predicted against 57.0 GB measured, and the RSS trace is a **sawtooth** with one peak per
state word rather than a monotonic climb — each word's transient is freed before the next
allocates. It is a transient four orders of magnitude larger than the result it builds, not a leak.

Two consequences:

1. **The build is now a binding stage, and binds on memory first.** 48.4 minutes is about half of
   the plan's whole ~1–1.5 h estimate for the row, where the build has been 0.8% of every row before
   it. A collecting or chunked multiply would bound the live set by the output size instead of the
   product count — tracked in #243, with the caveat that a map insert per product may cost more
   time than `push` plus one sort, so it is a memory win that has to be measured for time.
2. **The plan's "peak memory is not a concern" is wrong by 838x**, in the direction that matters:
   57 GB is 11% of this workstation's RAM for one single-threaded build, and two concurrent
   six-round builds would be noticed by every other process on the box.

### 6.9 The determinant cost law, calibrated at five orders

Everything above extrapolated the determinant cost from **one** point — 2.868 ms at order 162,
§6.5 — by a cubic law nothing had checked above that order. #289 asked for the law to be measured.
`examples/determinant_sweep` does it: random bivariate pairs of named degree, three independent
draws per order, the same `sample_determinants` loop every resultant route uses, under
`tools/benchlock.sh` on one pinned core.

Random pairs rather than a registered row **on purpose**. A row's matrix order is tied to its round
count, so a sweep over rows would vary the order and the row's internal structure together and
could not separate them. The pairs are degree 1 in the surviving variable and `order / 2` in the
eliminated one, so the matrix order is the only thing that changes. Building the matrix is then
`O(order)` polynomial evaluations and `O(order²)` writes against the LU's `O(order³)`, under 2% by
operation count at order 162 and falling, which is what makes this a measurement of the determinant
kernel rather than of the setup around it.

| order | matrix | live set/worker | determinants × draws | wall = core-time per determinant | spread |
|---:|---:|---:|---:|---:|---:|
| 18 | 3 kB | 10 kB | 20 000 × 3 | **7.88 µs** | 7.0% |
| 162 | 210 kB | 840 kB | 500 × 3 | **3.624 ms** | 2.8% |
| 486 | 1.9 MB | 7.6 MB | 100 × 3 | **94.494 ms** | 4.6% |
| 1 458 | 17.0 MB | 68.0 MB | 8 × 3 | **2.404 s** | 1.3% |
| 4 374 | 153.1 MB | 612.2 MB | 3 × 3 | **68.182 s** | 5.2% |

All five at one worker, so wall clock and core-time coincide. The live set is four times the matrix:
`crout_lu_pivoting` returns `L`, `U` and `P` beside a clone of `A`. The spread is
`(max − min) / median` over the draws, and the reported figure is the **median** — a draw that
collided with another agent's work on a shared L3 is slow and never fast, so the contamination is
one-sided and a mean would carry it.

#### A single power law does not describe it; above L2 it is cubic

Ordinary least squares on `(ln order, ln core-time)` over all five orders:

**single law, every order: `1.5710e-9 · order^2.9071`, exponent ±0.0318, worst residual +14.9%**

**Reject it.** The residual signs run −, +, +, +, − : the fit sits above the middle of the range and
below both ends, which is curvature and not noise — the draws' own spread is 1.3–7.0%, five to ten
times smaller than the 14.9% miss. Splitting at the order whose matrix stops fitting this machine's
512 kB L2 gives:

**above L2 — orders 486, 1 458, 4 374: `8.3216e-10 · order^2.9953`, exponent ±0.0285, worst residual 3.7%**

**below L2 — orders 18 and 162: `2.4783e-9 · order^2.7902`**, exact through two points.

So the law is **piecewise, and the upper piece is cubic to within the measurement**: 2.9953 ± 0.0285
brackets 3.0, and 3.7% is inside the run-to-run spread at the top of the range. The lower piece is
genuinely sub-cubic at 2.79 — fixed per-determinant cost that an order-18 determinant's 2 000
multiply-subtract steps cannot amortize and an order-162 determinant's 1.4 million already can.

#### The cache hierarchy is not the mechanism, which was the surprise

#289 was opened on the reading that the law is **super**-cubic above order 162 — 3.116 — with a
cache transition at the top as the mechanism, and order 4 374 was swept precisely because its
153 MB matrix is the point that separates L3 from main memory. It is not what the data say:

- order 4 374's local exponent is **3.045**, no different from 486 → 1 458's 2.946 and
  1 458 → 4 374 being the pair that crosses out of L3 entirely. There is no cliff there to model.
- the reason is arithmetic rather than lucky: Crout LU does `O(n³)` work on `O(n²)` data, so its
  compute-to-traffic ratio *grows* with the order. At 4 374 that is 2.8 × 10¹⁰ multiply-subtracts
  against 153 MB of matrix — about 180 operations per byte touched. A kernel at that ratio is
  compute-bound at every level of the hierarchy, and the inner loop walks rows contiguously.
- the 3.116 that looked super-cubic came of dividing a **32-worker** core-time at order 1 458
  (2.70 s, from the six-round run records) by a **single-worker** one at order 162 (2.868 ms, §6.5).
  Those are two different widths and two different sessions. The width is what the excess was.
  Measured at one width throughout, the same interval gives 2.96.

#### Core-time per determinant rises with the worker count, by more than §6.6 recorded

The same sweep at three widths, orders 162, 486 and 1 458:

| order | 1 worker | 8 workers | 32 workers | 32 workers, 4 determinants a worker |
|---:|---:|---:|---:|---:|
| 162 | 3.624 ms | 4.037 ms (1.11x) | 5.236 ms (1.44x) | — |
| 486 | 94.494 ms | 106.982 ms (1.13x) | 135.865 ms (1.44x) | — |
| 1 458 | 2.404 s | 2.821 s (1.17x) | 3.643 s (1.52x) | **3.148 s (1.31x)** |

At order 1 458 and 32 workers the default sweep gives each worker a single determinant, so each one
first-touches its own 68 MB live set and pays the page faults alone; raising the count to four a
worker amortizes them and the penalty falls from 1.52x to **1.31x**. The 1.31x is the figure to use,
and the 1.52x is what a *row* would see only in its last, ragged block.

**§6.6 measured this penalty as 4–9% out to 32 workers and it reproduces here as 31–44%.**
§6.6's own argument — that the limit is the all-core clock rather than memory bandwidth — is if
anything strengthened by the larger number, and the shape still supports it: the penalty is the
same 1.44x at order 162 and at order 486, whose matrices differ by 9x, which a bandwidth limit would
not do. But the size of it disagrees with what is on record and this milestone did not resolve why.
Treated as a finding, not repaired — #319.

> **Resolved in §6.13, against this reading.** The 31–44% is **ambient load**: §6.6's own
> configuration, re-run on both §6.6's binary (`93bb1c2`) and `1985504` with the box idle, gives
> 1.058x–1.072x — §6.6's figure — and reproduces 1.343x/1.478x hours later with three other agents'
> `cargo test --release` runs resident. `tools/benchlock.sh` serializes benchmarks and not builds,
> so that load went straight through the lock and nothing in the log recorded it. The width penalty
> is 6%; the contention is a separate factor of up to 1.4x on top.

#### The figures on record are ~1.2x faster than the same measurements today

Worth stating plainly, because every ratio in §6 is quoted against one of them:

| measurement | on record | re-measured in M25 | ratio |
|---|---:|---:|---:|
| order-162 determinant, 1 worker, 13 123-sample reference route on `rf2-rp2` | 37 634.3 ms / 13 123 = **2.868 ms** (§6.5) | 45 131.0 ms / 13 123 = **3.439 ms** | 1.199x |
| order-162 determinant, 1 worker, synthetic pair | — | **3.624 ms** | 1.264x vs §6.5 |
| order-18 determinant, 1 worker | 8.45–8.6 µs | **7.88 µs** | 0.92x |
| order-1 458 determinant, 32 workers, core-time | **2.70 s** (six-round records) | 3.148 s | 1.166x |

The first row is the same measurement, on the same registered row, through the same code path, under
the same lock — only months and a commit range apart. Three of the four point the same way by about
1.2x and the smallest order points the other way. **This is unexplained**, and until it is, a factor
computed between a figure from §6.5 and a figure taken now carries a ~20% systematic that is not a
property of either implementation. Filed as #318 rather than guessed at here.

> **Resolved in §6.13.** §6.5's own binary, re-run at its own commit, gives 45 159.7–47 944.4 ms and
> not 37 634.3 ms, so no commit in the range can be responsible and the bisection this table's issue
> proposed would land on nothing. The fourth row stops being anomalous once the effect is seen to be
> monotone in the working set: §6.5's 256 order-18 determinants reproduce at **2.9 ms exactly**,
> because 10 kB fits L1 and does not participate. The residual 1.15–1.21x on an idle box is bounded
> to the CCD-local candidates and not explained further.

### 6.10 The off-domain validation, on the parallel path

`agrees_off_domain` was a serial `while` loop of Sylvester determinants while the interpolation's
samples went over the worker pool, so the guard's cost did not fall with the worker count at all:
22–25 ms on a four-round row, **17.4 s at six rounds — about 3% of the row** — and the eight-round
projection scales that by `(13 122/1 458)³ = 729`, which is three and a half hours of serial work
hung off a parallel run.

The fix is that the points do not depend on the thing being checked. `off_domain_abscissae(points,
checks)` is pure in its arguments and the fixed seed — not in the candidate, not in the concurrency
— so the draws can happen *before* any determinant is evaluated, and the checks then go through the
same indexed `sample_determinants` loop as the samples, partitioned over the same workers. 8
off-domain checks at order 1 458: **19.97 s** serial against **2.82 s** on the parallel path, and
the validation's share of the six-round elimination goes from **3.12% to 0.51%**.

Two properties the rewrite had to keep, and now keeps by construction rather than by accident:

- **the verdict is order-independent.** All `checks` determinants are evaluated before any is
  compared, so a falsifying case cannot depend on which worker reached it first.
- **the draws are distinct, not merely outside the sample set.** The probability bound below is an
  argument about `checks` *independent* points, and a silently repeated point would weaken the
  bound without changing the count that is reported.

`with_off_domain_checks(0)` still panics, the count still defaults to 8, and `validation` is still
its own reported stage — which is why the checks are a second call to `sample_determinants` rather
than being fused into the samples' batch.

#### What the check establishes, and what it does not

**It is a probabilistic consistency check, not a proof of a polynomial identity**, and the two
routes through this module differ exactly there:

- the **proven**-bound routes need no argument of this kind. A polynomial of degree at most
  `n·deg_x(f) + m·deg_x(g)` agreeing with the determinant at `bound + 1` points *is* the resultant,
  by uniqueness of interpolation — §6.3's first bullet, and it is a certificate.
- the **predicted** route interpolates through `alpha^(2R_F+R_P) + 1` points, far fewer than the
  bound, so uniqueness says nothing. If the prediction is wrong, the recovered `C` and the true
  resultant `R` differ, `C − R` is a nonzero polynomial of degree at most the proven bound `D`, and
  a point drawn uniformly is a root of it with probability at most `D/p`. Eight independent
  agreements therefore bound the failure probability by `(D/p)^8`: at four rounds
  `(13 122/2 130 706 433)^8 ≈ 2 × 10⁻⁴²`, at six rounds `(1 062 882/2 130 706 433)^8 ≈ 4 × 10⁻²⁷`.

Overwhelming, and still evidence rather than a certificate. One caveat is worth stating because the
reproducibility requirement creates it: the seed is **fixed**, so the bound is over the choice of
seed and not over a fresh draw each run. Re-running the same row reuses the same eight points and
accumulates no new evidence. For a measurement that is the right trade — a figure that cannot be
reproduced is not a figure — but it does mean the guard is strong against a *generic* failure of
the experimental formula and not against an input built to pass these eight points.

### 6.11 The off-domain validation was counted twice, and the six-round totals carry it

The runner charged the validation to `Stage::Elimination` and again to `Stage::Verification`, and
`RunRecord::elapsed` is the sum of the stages, so **the recorded row total was inflated by the cost
of the check** — the same 17.4 s in two places. Validation now belongs to the elimination and to
nothing else: `Stage::Verification` is the independent check of a *candidate*, whereas the
off-domain check decides **which polynomial the elimination returns at all**. Its *count* stays on
the verification stage as description; its duration moves, with a `validation_us` detail on the
elimination stage. `ResultantStages::elapsed` is now the single definition of what one elimination
cost, and `record` **asserts** that the recorded stage durations sum to the total — a unit test pins
both halves of the invariant against an outer timer. **The records already written are not edited**:
they continue to carry the double-counted validation, and a total compared across the boundary
should subtract the verification stage from the older one.

### 6.12 The collecting multiply (#243): the memory, and the time with it

§6.8 left the mechanism named and the fix unmeasured, with an explicit caveat — "a map insert per
product may cost more time than `push` plus one sort, so it is a memory win that has to be measured
for time". It was measured for time. **The caveat does not hold: the collecting routes are faster
as well as smaller, at every size measured.**

`src/poly/multivariate/sparse_multivariate_multiply.rs` now holds four routes:

| route | inner loop | live set |
|---|---|---|
| `Materialize` | `push` into one `Vec`, then `SparseMultiPoly::new` | `O(\|a\|·\|b\|)` |
| `Accumulate` | merge into one `HashMap<Monomial<N>, F>` | `O(output)` |
| `Chunked { rows }` | `push` into a reused block buffer, fold each block in | `O(rows·\|b\|)` |
| `DenseTriangle` | `slots[triangle_index(x, y)] += a·b`, no hashing | `O(triangle)` |

The operands are dense bivariate total-degree triangles, because that is the shape §6.8 found: 266
815 terms at degree 729, exactly `(729+1)(729+2)/2`, with no cancellation anywhere in six rounds.
Sparsity is not the lever here, so a sparse operand would measure a different problem. Read the
memory column at the bottom of the sweep: materialising holds **24 484 bytes per output term** at
4 186 terms, where every collecting route holds **23 to 33**. That ratio is the whole of §6.8's 838x.
At the six-round size (`29 890`-term operands) the materialising arm is skipped above 2^28 products
rather than run: its cost there is 56.6 GB in closed form.

#### What the dispatch became, and why it has no size threshold

`route` (`sparse_multivariate_multiply.rs`) is two tiers, not the three the first cut guessed:

```text
dense_triangle_profitable(a, b)  ->  DenseTriangle
otherwise                        ->  Accumulate
```

**There is no small-operand tier, because there is no small-operand regime.** `Accumulate` is
0.38x–0.66x `Materialize`'s time at every size down to 36 term-products, and holds 3x–1000x less.
The reason is structural rather than empirical — `SparseMultiPoly::new` *is* a monomial-keyed hash
accumulate, so materialising is accumulating with a `Vec` of every product in front of it. There is
no size at which the extra `Vec` pays for itself.

**The predicate.** `DenseTriangle` is selected on a *dense-output* test, not on `N == 2`:

* `N == 2`, because the index is bivariate — `triangle_index(i, j) = t(t+1)/2 + j` for `t = i + j`;
* the triangle of the summed degree must fit in 64 MiB of coefficients;
* **and the triangle must be within 4x the output's upper bound**, `|a|·|b|`. The product has at
  most `|a|·|b|` distinct monomials, so a triangle within a constant factor of `|a|·|b|` is within
  that factor of being exactly the output.

The third clause is what keeps a sparse bivariate pair out. `(x^20000 + 1) · (y^20000 + 1)` is
bivariate, dense in nothing, and would want 800 million slots for four output terms; the ratio
rejects it on **four products**, and the pair goes to `Accumulate`. That clause replaced a first cut
that tested *each operand* for being dense in its own triangle — sufficient but not necessary, and
it rejected the case Gröbner reduction runs most, **one term against many**, measured at 26.8 µs on
the triangle against 39.0 µs accumulating: the operand test was giving away 1.5x on the inner
operation of every reduction step. A regression test
(`test_route_selects_by_density_not_by_arity`) pins the sparse pair out, the one-term case in, two
lone terms out, and that arity alone selects nothing.

**What happens when the estimate is wrong, in each direction.**

* *Too pessimistic* — a pair whose product really is dense goes to `Accumulate` anyway. It costs
  **time**: the triangle is 3x to 6x faster at every bivariate size in the table. Memory is
  unaffected, because both routes are output-bounded, which is the property §6.8 was about.
* *Too optimistic* — a pair that passes the ratio but whose product cancels nearly everything
  allocates a triangle far larger than its output. It costs **memory**, capped at 64 MiB however
  wrong the estimate was. Over a field this takes engineered coefficients rather than bad luck.

So the pessimistic direction costs unbounded time and the optimistic one costs bounded memory.
After 57 GB, that is the right way round — and it is the same lesson #237 drew from F4's symbolic
preprocessing, where 88.4% of a 14 GB peak was one `VecDeque<Monomial<20>>` grown to `2^28` slots
with ~60% never written. A growable buffer sized by the *work* rather than by the *output* is the
shared failure mode; what differs is only which structure wears it.

#### The chunked route is a negative result

#243 named chunking as the smaller change, and it is: a block buffer bounds the transient without
touching the combine. It is also the wrong trade. Across block sizes from 1 to 4 096 rows at 4 186
terms, **time is flat and memory is linear** — so the optimum is one row, which is direct
accumulation with a redundant `Vec` round-trip, measuring 371.6 ms against `Accumulate`'s 265.4 ms
on the same operands: **1.40x for nothing**. The route is kept reachable
(`MultiplyRoute::Chunked`) so the negative result stays reproducible, and is never selected.

**The Criterion control.** Every `mul/{arity}` arm is 1.5x to 3.8x faster after the change, and no
arm regressed; the `mul_by_term` arms — the inner operation of every reduction step — land at
0.26x–0.68x of materialising, the same band as the sweep.

#### End to end: the number that decides the issue

Single-threaded on one pinned core, the six-round build against §6.8's recorded before:

| | §6.8, recorded | after #243 | |
|---|---:|---:|---|
| peak RSS | 57.0 GB | **0.32 GB** | **179x smaller** |
| elapsed | 48.37 min | **5.4 min** | **9.0x faster** |
| output | deg 729 / 729, 266 815 / 266 815 terms | **identical** | the same two polynomials |

Read 57.0 GB → 0.32 GB as the ratio, not the absolute: **179x**, for a build whose output is 4.3 MB.
§6.8's "wrong by 838x" is now wrong by 4.7x, and in the same direction. The remaining 0.32 GB is the
*output*, three times over — the MDS layer's `Add` still materialises a `Vec` and rebuilds a fresh
map, so two to three copies of the whole state are live across the linear layer; collecting `Add`
and `scale` the same way is worth its own issue. A note on which memory number is which: per-route
**live heap** is allocator-tracked; the 0.32 GB here is **`VmHWM`**, resident. They are not
interchangeable and the gap is not small (#237 measured a 55% spread); a figure labelled only
"peak memory" tells a reader nothing.

#### #164 is left unmeasured, deliberately

`Monomial<N>`'s `Hash` is derived, so it is SipHash-1-3 over `N` `write_u32` calls, and #164 wants
a monomial-keyed hasher instead. **#164 and #243 compound, and the order they land in changes what
the second one measures.** A collecting multiply does a hash lookup per *product* rather than per
output term — 3.54 × 10⁹ of them on the `(p²) · p` step — so #243 has made the `Accumulate` route
hash-bound in a way the materialising route was not. Measured: the `Accumulate` row at 29 890 terms
is **84.85 s for 3.55 × 10⁹ hash lookups**, about 24 ns a product on a 4-byte field, against
`DenseTriangle`'s 11.25 s for the same products with no hashing at all. That 7.5x gap is an upper
bound on what a faster hasher could recover on the bivariate path — and on the bivariate path the
triangle route already takes it, so #164's value is in the arities the triangle does not cover.

### 6.13 #318 and #319 resolved, and they are two different things

§6.9 left two findings open: the figures on record are ~1.2x faster than the same measurements
re-taken (#318), and core-time per determinant rises 31–44% at 32 workers where §6.6 recorded 4–9%
(#319). They are not one question. One is a session effect that survives an idle machine and one is
ambient load that disappears with it.

**#318 does not reproduce, and the shape of what does not reproduce is the answer.** §6.5's own
binary, its own rows, its own code path, re-run at its own commit on a quiet box: the two
`lagrange_interpolate` rows land at **1.039x / 1.055x**, the four determinant rows at **1.146x to
1.207x**, and the 256 order-18 determinants at **2.9 ms exactly** — because 10 kB fits L1 and does
not participate. So no commit in the range is responsible, and the effect is **monotone in the
working set**: nil at ~10 kB, 4–6% at 105 kB, 15–21% at ~840 kB. The working-set boundary is the
box's cache hierarchy — with §6.6's L3 argument corrected: the Threadripper PRO has **8 CCDs of
32 MB L3 each, shared by the 8 cores of a CCD**, not one 256 MB cache, so a worker's 840 kB live
set is L3-resident and shared, and the comparison has to be made per CCD. That bounds the residual
to the CCD-local mechanisms and **excludes** the all-core clock, the field arithmetic and the
implementation.

**#319 is not an era at all. It is the load the lock does not exclude.** §6.6's own configuration on
§6.6's own library, twice the same day: on a quiet box it reproduces §6.6's **1.058x / 1.063x**;
hours earlier with three other agents' `cargo test --release` runs resident it reproduces §6.9's
**1.343x / 1.478x**. `tools/benchlock.sh` serializes benchmarks and it does not serialize builds —
which was always written down in the script's own header; what was not appreciated is how large the
effect is on this measurement. The width penalty is 6%; the contention on top of it is up to 1.4x.
Which also disposes of the batch-length hypothesis: batch length moves the penalty 10% and the load
moves it 40%.

**What follows for the guard.** `CORE_TIME_PER_DOUBLING` stays at the uncontended **6.5%**, now
confirmed rather than merely inherited; the 1.4x of contention is deliberately **not** folded in —
a law that predicted a figure no quiet machine produces would be the same category error as #289's
3.116 — and is stated as an operator's obligation instead: a 32-worker row on a loaded box costs up
to 1.4x what the model says. `tools/benchlock.sh` therefore now records `load=` on its START and
END lines, so that a figure can be checked after the fact against the load it was taken under.

**The reproducibility bound, which is the usable output.** Even inside the current era the figure
moves: `1985504` on the same row, route, core and lock measures 3.758 ms and 3.840 ms a
determinant in two sessions hours apart, against the **3.439 ms** M25 recorded for exactly that
measurement one day earlier:

> *An order-162 determinant figure on this box reproduces to about ±10% within a session, to about
> ±20% across sessions on an idle machine, and not at all better than ~1.5x once other agents are
> building. Ratios taken inside one session reproduce to about 0.03. Do not divide a figure from one
> session by a figure from another, and do not quote an absolute determinant time without the
> session it came from.*

Nothing is retracted: §6.5, §6.6 and §6.9's figures are all correct, and belong to three sessions.
Every factor quoted *within* one of those sections stands. The cost model's constants are not
changed; `DETERMINANT_MS_AT_162 = 3.624` stays, and re-anchoring it honestly needs §6.9's whole
five-order sweep re-run in one session on a quiet box.

#### 6.13.1 The per-call extraction no longer costs 0.37 ms (#509)

#509 recorded that the two `coefficients_in` extractions inside `sylvester_determinant_at` cost
about **0.37 ms** a call against ~0.01 ms at `93bb1c2`, with byte-identical source, pointing at the
SipHash-keyed monomial maps #493 replaced. Measured directly at `a0ddb56d`, after #493: at Sylvester
order 162 both extractions cost **0.064 ms** against 3.28–3.35 ms for `sylvester_determinant` —
about 5 ns a term, 2% of `sylvester_determinant_at` even on a pair four times denser. The slowdown
does not reproduce after #493, consistent with #509's own hypothesis, and the measurement shows the
cost is gone rather than attributing the earlier 0.37 ms to the hasher alone.

### 6.14 The budget guard costed one term of five, and #350 made that the wrong one (#410)

*The budget guard's five-term cost model was moved out with the cryptanalysis research in #668; it
is preserved at commit 9532a9a2.*

## 7. The deeper consequence

*The consequence for the cryptanalysis formulation was moved out with the cryptanalysis research in
#668; it is preserved at commit 9532a9a2.*
