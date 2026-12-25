# The dispatcher on sparse overdetermined bilinear systems: the equation ratio carries it, the degree-two share only marks full support (#1858)

**Verdict:** rejected as a default: `sparse_bilinear_conventional` stays opt-in after M45's pinned read ([`m45-s-dispatch.md`](m45-s-dispatch.md) §3; final table in [`m45-s-combined.md`](m45-s-combined.md) §5). Blocking row: `bilinear-7x7-s3-m17-d50@babybear` at one worker, 2.10× the signature route. When written: A rule behind `SignatureTuning::sparse_bilinear_conventional`, off by default, sends a bilinear input whose degree-two parts hold under 9/10 of the variables and which has at least 5/4 generators a variable to conventional F4; on held-out laptop reads it put the route within 1.10 of the faster engine on 24 of 30 cells at one worker and 25 of 31 at eight (14 and 7 as shipped) and removed losses of up to 220×, but it does not separate the family cleanly: it loses 1.15–2.24× on four sub-0.13 s one-worker cells and misses a 3.6–5.6× loss at 1.21 generators a variable; it needs the bench host's pinned read.

**Status:** laptop stage done, 2026-12-10. Development figures only, unpinned, with two other
agents building on the machine (load average 11–15 on 14 cores); the eight-worker signature times
are the noisiest.
**Measured at:** Zeebra `4bcf62e7fefbd02bbbca3d943f00c799694cb64e` (the fitted set, tag
`measured/1858-grid`) and `22865608c62543095c0d5615088208ae0669bb01` (the held-out set and every
decision in the tables, tag `measured/1858-fitted`), both on `main` `f9061ebb`. They differ only in
the switch's two constants, which no timed arm reads. Apple M4 Pro laptop (10 performance and 4
efficiency cores, 48 GiB, macOS arm64), rustc 1.95.0, release build with thin LTO and 16 codegen
units. Records, scripts and the generated tables:
[`research/1858-sparse-bilinear/`](../../research/1858-sparse-bilinear/).

## 1. The question

#1850's partial-bilinear rule (`SignatureTuning::bilinear_conventional`,
[`1850-minrank-dispatch.md`](1850-minrank-dispatch.md)) reads the share of the variables a
generator holds. The seeded bilinear family (`benchmark_systems::bilinear`, affine, planted,
BabyBear) holds every variable in every generator through its dense affine part, so the share is
1.00 at any support, and the rule leaves it alone. #1850 found one row of it, sparse and
overdetermined, where that is wrong: `bilinear-6x6-s2-m18-d100`, conventional F4 9–19× faster.
Counting only the variables in a generator's degree-two part would see the sparsity, but would also
move the square sparse row, which the signature engine wins. The question: does that share,
together with the generators per variable, separate the rows each engine wins?

## 2. What was read

#1850's instrument with two features added: `DispatchFeatures::top_variables`, the variables each
generator's top-degree form holds, summed (on a bilinear input, its degree-two part), and the
decision under the new switch. Three arms per row, interleaved in one process (repetition `i`
rotates the arm order by `i`), three repetitions, medians, at one and eight workers:
conventional F4 (`f4`), the dispatcher as shipped (`adaptive`) and the forced signature engine
(`sig`). Every completed attempt returned the first arm's basis and every basis vanishes at the
planted point. *Regret* is the route's median over the faster of `f4` and `sig`; on the signature
route the route is the `adaptive` arm, its size fallback included.

Both sets were written down in `run.py` before any time was read; the held-out set was run only
after the constants were committed at `22865608`.

- **Fitted** (32 rows): 6x6 (12 variables), seeds 1 and 2, support 5, 10, 20 and 30%, 12, 15,
  18 and 24 equations (m/n 1, 1.25, 1.5, 2). #1850's square `-s2-d100` and its miss
  `-s2-m18-d100` are in it.
- **Held out** (32 rows): 5x5 at 5, 15 and 30% and m/n 1, 1.2, 1.5, 2; 7x7 at 5 and 15% and m/n
  1, 1.21, 1.5, 2; the unbalanced 4x8 at 10 and 20% and m/n 1, 1.25, 1.5, 2; 6x6 seed 3 at 15% and
  m/n 1, 1.17, 1.42, 1.75. Seed 3 throughout; 15% support and the ratios 1.17–1.21, 1.42 and 1.75
  were not fitted.

**Abandoned.** The two 7x7 squares: at 5% conventional F4 at one worker ran past the 300 s wall
budget on all three attempts (308–339 s, the forced signature engine took 82 s), and the row was
stopped before its eight-worker attempts finished their third repetition; at 15% conventional F4
at one worker ran 819 s on one attempt, past the budget, before the row was stopped by hand. Both
are square, which no candidate moves.

## 3. The fitted set

Sig ÷ F4 at one worker (over 1: conventional F4 wins), with the degree-two share:

| Support | Share | m/n 1.00 | 1.25 | 1.50 | 2.00 |
|---|--:|--:|--:|--:|--:|
| 5%, s1 / s2 | 0.25–0.32 | 0.34 / 0.31 | 8.22 / 2.11 | 8.18 / 5.35 | 3.55 / 4.64 |
| 10%, s1 / s2 | 0.45–0.51 | 0.50 / 0.19 | 0.69 / 13.8 | 0.92 / 10.3 | 1.57 / 4.02 |
| 20%, s1 / s2 | 0.74–0.77 | 0.09 / 0.10 | 0.33 / 0.37 | 2.91 / 1.46 | 33.3 / 3.57 |
| 30%, s1 / s2 | 0.85–0.92 | 0.09 / 0.15 | 0.24 / 0.69 | 1.00 / 3.85 | 1.44 / 11.1 |

- **Square rows go to the signature engine at every support** (0.09–0.50 at one worker). The
  rule has to leave m/n = 1 alone, and it does.
- **From m/n 1.5 conventional F4 wins at every sparse support**, up to 33×, with two ties
  (0.92, 1.00). #1850's probes put the full-support family (share 1.00) on the other side: at m/n
  1.17–1.5 the signature engine won it, 0.2–0.9×.
- **At m/n 1.25 it depends on the support and the seed**: conventional F4 at 5% and on seed 2 at
  10%, the signature engine at 20–30% (0.24–0.69) and on seed 1 at 10%.

So the equation ratio carries the separation, and the share's part is to tell sparse support
(0.25–0.90 here) from full support (1.00). `fit.py` scored a grid of thresholds, share 1/2 to 19/20
against m/n 6/5 to 7/4 ([scores](../../research/1858-sparse-bilinear/README.md#scores)); the best
were share under 9/10 or 19/20 with m/n at least 5/4. The constants are **share under 9/10, m/n at
least 5/4**: 5/4 is the least overdetermined ratio fitted, and 9/10 sits between the fitted sparse
rows and full support. One fitted row, `-s1-m15-d300`, holds exactly 0.90 and stays on the
signature engine (which won it 4×). On the fitted set:

| | W | Cells within 1.10 | Geomean regret | Worst |
|---|--:|--:|--:|--:|
| As shipped | 1 | 15/32 | 2.29 | 31.6 |
| | 8 | 6/32 | 4.06 | 43.1 |
| Rule on | 1 | 28/32 | 1.09 | 3.06 |
| | 8 | 27/32 | 1.13 | 9.48 |

The rule is worse than the shipped dispatcher on four fitted cells at one worker, all at m/n 1.25
(`-s1-m15-d100` 1.42×, `-s1-m15-d200` 2.83×, `-s2-m15-d200` 2.68×, `-s2-m15-d300` 1.46×, each under
0.7 s) and on one at eight (`-s2-m15-d200`, 1.21×). The issue's row goes from regret 10.6 and 19.5
to 1.00; the square `-s2-d100` keeps the signature route.

## 4. Held out

| | W | Cells within 1.10 | Geomean regret | Worst | Route total |
|---|--:|--:|--:|--:|--:|
| As shipped | 1 | 14/30 | 2.38 | 222 | 82.5 s |
| | 8 | 7/31 | 2.63 | 195 | 126.4 s |
| Rule on | 1 | 24/30 | 1.13 | 3.63 | 28.0 s |
| | 8 | 25/31 | 1.13 | 5.55 | 89.0 s |

The 7x7 rows at 15% carry the largest effects:

| Row | m/n | Share | W | F4 s | Signature s | Shipped route s | Regret off | Regret on |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| `bilinear-7x7-s3-m17-d150` | 1.21 | 0.66 | 1 | 5.40 | 19.4 | 19.6 | **3.63** | **3.63** |
| | | | 8 | 2.46 | 13.7 | 13.6 | **5.55** | **5.55** |
| `bilinear-7x7-s3-m21-d150` | 1.50 | 0.64 | 1 | 0.272 | stopped | 46.9 | 173 | 1.00 |
| | | | 8 | 0.161 | stopped | 31.4 | 195 | 1.00 |
| `bilinear-7x7-s3-m28-d150` | 2.00 | 0.62 | 1 | 0.035 | 7.74 | 7.73 | 222 | 1.00 |
| | | | 8 | 0.030 | 5.68 | 5.67 | 192 | 1.00 |

- **The signature engine can fail outright here.** On `-m21-d150` it passed the 3 GB live-byte
  budget (3.72 GB) on every attempt; the dispatcher fell back to conventional F4 after 31–47 s,
  where conventional F4 alone takes 0.16–0.27 s.
- **The rule never chose worse than the shipped dispatcher at eight workers.** At one worker it
  did on four cells of 18 it moved, by 1.15–2.24×, all under 0.13 s: `4x8-s3-m15-d100` (1.55),
  `4x8-s3-m18-d100` (2.24), `4x8-s3-m15-d200` (1.15) and `6x6-s3-m17-d150` (1.78). The unbalanced
  4x8 split is where the signature engine still wins serially at m/n 1.25–1.5.
- **A miss under the ratio.** `7x7-s3-m17-d150` at m/n 1.21 is lost 3.6–5.6× and stays on the
  signature engine; so is `5x5-s3-m12-d150` at 1.20 at eight workers (1.50). Lowering the ratio to
  6/5 would catch both but was not fitted: no fitted row sits between 1 and 1.25, and at 1.17 (6x6
  seed 3) the signature engine won 3.7× at one worker.

**Not a clean separation.** Of the 61 held-out cells the rule is within 1.10 on 49, and its
misses are of two kinds: rows near m/n 1.2–1.5 with a share over 0.4 where the winner depends on
the seed, the block balance and the worker count; and rows just under the ratio threshold. No
single share threshold removes them: the share barely varies with m/n inside one support, and the
fitted losses at m/n 1.25 hold 0.51–0.88 while the wins at m/n 1.5 hold up to 0.89.

## 5. A separate switch

The rule is `SignatureTuning::sparse_bilinear_conventional` with
`DispatchFeatures::sparse_bilinear()` and `ShippingReason::SparseBilinear`, not a wider condition
on `bilinear_conventional`:

- **Neither rule contains the other.** #1850's moves the square Kipnis-Shamir rung
  `ks-m7-n7-k4-r5` (share 0.64, m/n 1), which the ratio keeps out of this one, and this one moves
  the seeded family, which #1850's share (1.00) keeps out of that.
- **#1850's decisions stay #1850's.** With `bilinear_conventional` alone nothing changes. With both
  switches set, every row #1850's rule moves keeps `ShippingReason::Bilinear` (it is checked
  first). Read over #1850's own rows (gamba's degree-six fixture aside), the new switch alone moves
  every row #1850's moves, the issue's row, and `bilinear-6x6-s1-m18-d300`, which #1850 read as a
  tie (1.0× at one worker, 1.4× for conventional F4 at eight); it moves none #1850 kept
  ([records](../../research/1858-sparse-bilinear/rows1850-features.jsonl.gz)).
- **The two have separate pinned reads owed**, and a combined switch would make one depend on the
  other.

`test_the_sparse_bilinear_rule_leaves_other_shapes_alone` pins the square sparse rows, the
full-support family, the perturbed control, dense MQ, Katsura, Eco, Noon, Cyclic, MinRank's dense
sextics and #1850's reasons with both switches set.

## 6. What the pinned read needs

- The fitted and held-out rows at 1, 8, 16 and 32 workers on the bench host, pinned, without
  other builds: the eight-worker signature route here varied up to 6.5× between repetitions
  under load (`adaptive` on `-s1-m18-d300`: 0.13–0.85 s).
- The band the rule is unsure of: m/n 1.17–1.5 at 10–30% support, more seeds and block balances
  (4x8, 3x9), and at least one row per cell above a second, so a loss is not a 50 ms one.
- Larger rows: 7x7 and 8x8 at 5–15% and m/n 1.5–2, where the signature engine passed its live-byte
  budget, and the full-support family at m/n 2, which no read covers.
- The forced arm is `sig_f4_reported` on the count, not the engine the dispatcher configures;
  #1803's forced-route arms replace it.
