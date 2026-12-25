# The dispatcher on Kipnis-Shamir MinRank: bilinear is not the separator, the share a generator holds is (#1850)

**Verdict:** adopted: `SignatureTuning::bilinear_conventional` is the default since #2334, after the pinned read ([`m45-s-dispatch.md`](m45-s-dispatch.md) §3), and M45's combined read confirms it ([`m45-s-combined.md`](m45-s-combined.md) §3): 0.005–0.175 of Z0 on nine Kipnis–Shamir rows at 1, 8 and 32 workers, and the four rows Z0 does not finish in 120 s complete. When written: A rule behind `SignatureTuning::bilinear_conventional`, off by default, sends a bilinear input whose generators hold under two thirds of the variables to conventional F4; on laptop reads it removes the 5–370× loss on every overdetermined Kipnis-Shamir and support-minors row and was right on 13 of 16 held-out cells; it needs the bench host's pinned read before it can be a default.

**Status:** laptop stage done, 2026-12-10. Development figures only. #1846's three row-sized rules
do not touch these rows (they read degree ≥ 5 or fewer than six variables), so they do not fix
them.
**Measured at:** Zeebra `9f8ad2046d726e91ca6def6030a9d0baa8eab40c` (the fitted and first
held-out rows, tag `measured/1850-bilinear`), `f55be5b0acc77b188cab886612e163e748eb601a` (probes
and controls, `measured/1850-probes`) and `48e433b8c60bdb855de4718fdaa97725ca71d3c8` (the second
held-out set and every decision in the tables, `measured/1850-partial`), all on `main`
`b0ee9d31`. The three differ only in the switch's condition and the instrument's row names; no
timed arm reads the switch, so the timings compare across them. Apple M4 Pro laptop (10
performance and 4 efficiency cores, 48 GiB, macOS arm64), rustc 1.95.0, release build with thin
LTO and 16 codegen units. Unpinned, with other agents building on the machine. Records, scripts
and the generated tables: [`research/1850-minrank-dispatch/`](../../research/1850-minrank-dispatch/).

## 1. What was read

Three arms per row, interleaved in one process (repetition `i` rotates the arm order by `i`),
three or five repetitions, medians, at one and eight workers:

- **F4**: `F4Options::default()` with `GradedEngine::Conventional`, which is what the shipping
  route runs.
- **Adaptive**: `F4Options::default()`, the dispatcher as shipped. It took the signature route
  on every row here.
- **Signature**: `sig_f4_reported`, the engine forced on the count.

Every completed attempt returned the first arm's basis, and every generated row's basis vanishes
at its planted point. The decisions with the switch on are read with `signature_route`, without
solving: on a row it moves, it runs exactly the F4 arm.

Rows: the issue's Kipnis-Shamir rows from #1791's generator (GF(31), GF(16), GF(256)); #1789's
pencils in the Kipnis-Shamir, support-minors and minors modellings (`tools/minrank_corpus.py`,
GF(31) and GF(32003)); the seeded bilinear family of the M41 panel (`benchmark_systems::bilinear`,
BabyBear), also overdetermined, sparse and perturbed; dense MQ with m = 2n, Katsura-10, Eco-11
and gamba's MinRank d = 3, q = 7.

## 2. Bilinear alone sends the seeded family the wrong way

`DispatchFeatures::bilinear` holds when every nonlinear generator is quadratic and the variables
split into two blocks with every degree-two term a product across them. It holds on every
Kipnis-Shamir and support-minors row and on the seeded family, and on no control.

The first rule, *bilinear goes to conventional F4*, was fitted to the issue's rows and held out
on #1789's pencils and the seeded family. It was right on every MinRank row and wrong on the
seeded family, where the signature engine wins:

| Row | Vars × eqs | W | F4 s | Signature s | Signature ÷ F4 |
|---|---|--:|--:|--:|--:|
| `ks-m6-n6-k5-r3-s1` @ GF(31), fitted | 14 × 18 | 1 | 0.016 | 0.140 | 8.8 |
| `ks-m6-n6-k5-r3-s1` @ GF(256), fitted | 14 × 18 | 8 | 0.053 | 2.968 | 56.0 |
| `ks-m8-n8-k5-r4-s1` @ GF(31), held out | 21 × 32 | 1 | 0.148 | 54.3 | 368 |
| `minrank-sm-m6-n6-k4-r3` @ GF(32003), held out | 23 × 90 | 1 | 0.003 | 0.014 | 4.6 |
| `bilinear-5x5-s1` @ BabyBear, held out | 10 × 10 | 1 | 0.359 | 0.059 | 0.16 |
| `bilinear-6x6-s1` @ BabyBear, held out | 12 × 12 | 1 | 21.8 | 1.93 | 0.09 |
| `bilinear-6x6-s1` @ BabyBear, held out | 12 × 12 | 8 | 4.50 | 1.06 | 0.24 |

`bilinear-7x7-s1` was abandoned: conventional F4 at one worker had not finished one attempt
after 38 minutes (7.5 GB resident), so no record of it is kept.

**What does not separate them.** Probes after the held-out read:

- *Overdetermination.* The seeded family at m = 14, 15, 18 and 21 equations is still won by the
  signature engine (0.2–0.9×), while the Kipnis-Shamir rows hold 1.2–1.5 equations a variable.
- *Sparsity of the bilinear part.* The family at 30% support is won by the signature engine
  square (0.1×) and tied overdetermined (1.0–1.4×).
- *Square Kipnis-Shamir* (K at the codimension): `ks-m4-n4-k4-r2` and `ks-m5-n5-k4-r3` are won
  by the signature engine at one worker (0.6–0.7×), the second lost at eight (1.3×). Both are
  under 25 ms.

## 3. The share of the variables a generator holds

In a Kipnis-Shamir system M(x) [I; Y] = 0 the equation for row i and kernel column l holds the
pencil's K variables and the r unknowns of column l, K + r of K + r(n − r). In the support-minors
modelling an equation holds K + r + 1 of K + C(n, r) − 1. A seeded bilinear generator holds every
variable: its affine part alone does. `DispatchFeatures::generator_variables` sums the variables
each generator holds, and `partial_bilinear()` is `bilinear` with that sum under
`SIGNATURE_BILINEAR_SHARE` = 2/3 of `generators × variables`.

The threshold was set between the rows read before it: the overdetermined Kipnis-Shamir rows hold
0.43–0.60, the support-minors rows 0.34–0.52, the square rungs 0.70–0.75 and the seeded family
1.00. Under the narrowed switch the issue's rows, the first held-out MinRank rows and #1789's
rows all go to conventional F4 at regret 1.00, and the seeded family, the square rungs and every
control keep the signature route ([tables](../../research/1850-minrank-dispatch/tables.md)).

## 4. Held out from the narrowed rule

Eight rows chosen before they were read, 16 cells. *Regret* is the route's median over the faster
forced arm.

| Row | Vars × eqs | Share | W | F4 s | Signature s | Regret off | Regret on |
|---|---|--:|--:|--:|--:|--:|--:|
| `ks-m7-n7-k4-r5-s1` (square) | 14 × 14 | 0.64 | 1 | 1.418 | 2.384 | 1.68 | 1.00 |
| | | | 8 | 0.438 | 1.483 | 3.39 | 1.00 |
| `ks-m8-n8-k4-r6-s1` (square) | 16 × 16 | 0.62 | 1 | 26.9 | 19.5 | 1.00 | **1.38** |
| | | | 8 | 5.69 | 11.3 | 1.99 | 1.00 |
| `ks-m8-n6-k5-r3-s1` | 14 × 24 | 0.57 | 1 | 0.007 | 0.051 | 7.42 | 1.00 |
| | | | 8 | 0.007 | 0.053 | 7.68 | 1.00 |
| `ks-m6-n8-k5-r3-s2` | 20 × 30 | 0.40 | 1 | 0.069 | 3.364 | 49.1 | 1.00 |
| | | | 8 | 0.049 | 2.070 | 42.2 | 1.00 |
| `minrank-sm-m5-n5-k3-r2-s2` @ GF(32003) | 12 × 50 | 0.47 | 1 | 0.0003 | 0.0004 | 1.20 | 1.00 |
| | | | 8 | 0.0007 | 0.0013 | 1.97 | 1.00 |
| `minrank-ks-m7-n7-k3-r4-s2` @ GF(32003) | 15 × 21 | 0.47 | 1 | 0.008 | 0.035 | 4.37 | 1.00 |
| | | | 8 | 0.007 | 0.036 | 4.84 | 1.00 |
| `bilinear-6x6-s2-d100` | 12 × 12 | 1.00 | 1 | 19.1 | 3.46 | 1.00 | 1.00 |
| | | | 8 | 3.19 | 2.93 | 1.00 | 1.00 |
| `bilinear-6x6-s2-m18-d100` | 12 × 18 | 1.00 | 1 | 0.046 | 0.418 | **9.09** | **9.09** |
| | | | 8 | 0.019 | 0.358 | **18.9** | **18.9** |

- **On, regret within 1.10 on 13 of 16 cells; off, on 3.** The rule never chose worse than the
  shipped dispatcher except on `ks-m8-n8-k4-r6` at one worker (1.38), a square rung the signature
  engine wins serially and loses at eight workers.
- **A miss outside the rule.** The seeded family at 10% support, overdetermined, is won 9–19× by
  conventional F4 and keeps the signature route: its dense affine part holds every variable, so
  the share does not see the sparse bilinear part. Counting only the degree-two terms would catch
  it, and would also move the square sparse row the signature engine wins 5.5× at one worker. Not
  fitted here; filed as a follow-up.
- **Controls unchanged.** Dense MQ (m = 2n), Katsura-10, Eco-11, the minors modelling, the
  perturbed family and gamba's MinRank q = 7 are not bilinear, and their decision is the same with
  the switch on (`test_the_bilinear_rule_leaves_other_shapes_alone` pins it, with the seeded family
  and a square rung).

## 5. What the pinned read needs

- The same arms at 1, 8, 16 and 32 workers on the bench host, from the instrument's rows: the
  fitted, both held-out sets and the controls, plus the M41 panel's `bilinear-4x12-s1@babybear`,
  which the narrowed rule leaves on the signature engine (share 1.00) and the first rule would
  have moved.
- Square Kipnis-Shamir at 14–21 variables, where the two engines cross with the worker count.
- The forced arm is `sig_f4_reported` on the count, not the engine the dispatcher configures;
  #1803's forced-route arms replace it.
