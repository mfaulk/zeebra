# `sparse_bilinear_conventional` refit on second-long rows: a call-size floor, a 2/3 share and 6/5 generators a variable (#1858)

**Verdict:** rejected as a default: `sparse_bilinear_conventional`, refitted, stays opt-in after M45's pinned read ([`m45-s-dispatch.md`](m45-s-dispatch.md) §3; final table in [`m45-s-combined.md`](m45-s-combined.md) §5). Blocking row: `bilinear-7x7-s3-m17-d50@babybear` at one worker, 2.10× the signature route. When written: pending the bench host's pinned read. The refit (at least 14 variables, a degree-two share under 2/3, at least 6/5 generators a variable) keeps the rule within 1.10 of the faster route on every cell it fires on at eight workers and on all but one at one worker, on fitted and held-out rows (fitted: 17 of 17 cells at eight workers, 16 of 17 at one; held out: 1 of 1 at each count). As #1866 fitted it, the rule lost on 16 of 66 fired one-worker cells. It now takes `bilinear-7x7-s3-m17-d150`, the row #1999 found missing (3.6-10x for conventional F4). The cost is coverage. It no longer fires at 12 variables, and on the held-out set it leaves on the signature route three rows of share 0.68-0.71 that conventional F4 wins by 14x or more. The rule stays off; there is no flip.

**Status:** laptop stage, 2026-12-16. Development reads on the bench host, unpinned against other
sessions (load average 2-24), no CCD reservation.
**Measured at:** Zeebra `e8538294647264b6df1064677af3625a0ae491c4` (tag `measured/1858-band`, on
`main` `28090a83`) for every timing, and `c31b872b79f0` (the refit, tag `measured/1858-refit`)
for the route census.
`--release --locked --features research-sigf4`, `CARGO_INCREMENTAL=0`. AMD Threadripper PRO
5995WX. Records, scripts and the generated tables:
[`research/1858-sparse-bilinear-refit/`](../../research/1858-sparse-bilinear-refit/README.md).

## 1. What was open

#1866 ([`1858-sparse-bilinear-dispatch.md`](1858-sparse-bilinear-dispatch.md)) put
`SignatureTuning::sparse_bilinear_conventional` behind an off-by-default switch: a bilinear input
whose degree-two parts hold under 9/10 of the variables, with at least 5/4 generators a variable,
goes to conventional F4. #1999 ([`m43-r-frontier-routes.md`](m43-r-frontier-routes.md) §5) read
it against M42's regret rule (within 1.10 of the fastest forced route on every cell a rule fires
on). It lost at one worker on four rows under 1.1 s (1.14-3.35). It also missed
`bilinear-7x7-s3-m17-d150` (1.21 generators a variable), where conventional F4 was 4.2-10.2x
faster. #2067 did not read it. Every row it had been fitted on had 10-12 variables and finished
in about a second or less, apart from three 7x7 rows.

## 2. What was read

The seeded bilinear family (`benchmark_systems::bilinear`, affine, planted, BabyBear) at 14 and
16 variables and m/n 1.19-1.5. Rows are named as #1850 and #1866 named them,
`bilinear-<x>x<y>-s<seed>-m<m>-d<support per mille>`. Both sets were committed (`e8538294`)
before any row was timed:

- **Band fit** (24 rows): 7x7, seeds 4 and 5, m 17, 19, 21 (1.21, 1.36, 1.50), support 10, 20
  and 30%; 8x8 seed 4, m 19, 22, 24 (1.19, 1.375, 1.50), support 10 and 20%.
- **Band held out** (9 rows): 7x7 seed 6 at m 18 and 20 (1.29, 1.43), support 15 and 25%. Also
  the unbalanced 6x8 at m 17, 19 and 21, and 8x8 seed 6 at m 20 and 23 (1.25, 1.44), all at
  15%. This set was run only after the refit's constants were committed (`c31b872b`).

Two arms, interleaved in one process (repetition `i` rotates them), three repetitions, medians,
120 s wall budget, at one and eight workers. The arms are conventional F4 forced (`f4`) and the
signature route as the dispatcher runs it (`adaptive`: every row here takes the signature
route by default, so this is the forced signature route with its team, budgets and size
fallback). A stopped attempt counts as slower than any completed one. Every completed attempt of
a cell returned the same basis, and every basis vanishes at the planted point. *Regret* is the
chosen route's median over the faster arm's. The fit also uses #1866's fitted and held-out reads
and #1999's sparse rows (`cells.py`). The candidates are a share threshold, a ratio threshold and
a floor on the variable count, scored by `fit.py`.

## 3. The band

Signature ÷ F4 at one worker on the band-fit rows (over 1: conventional F4 wins), by share:

| Share | m/n 1.21 | 1.36 | 1.50 |
|---|---|---|---|
| 0.49-0.58 (10%) | 5.5, past 120 s | 17.5, past 120 s | 33, past 120 s |
| 0.77-0.79 (20%) | 1.18, 2.99 | 0.47, 1.13 | 3.7, 142 |
| 0.88-0.92 (30%) | 0.68, 0.79 | 0.28, 0.31 | 4.6, 1.95 |
| 8x8, 0.53-0.54 (10%) | | past 120 s (1.38) | past 120 s |
| 8x8, 0.82 (20%) | | 0.40 (1.38) | 0.48 |

- **Under a share of about 0.6, conventional F4 wins every band row at both counts**, by 5-430x
  or past the signature route's 120 s budget.
- **From 0.77 the winner at one worker changes with the seed and the size.** The signature route
  wins 7 of 14 cells, by up to 3.6x (`7x7-s4-m19-d300`), and loses the others by up to 142x
  (`7x7-s5-m21-d200`). At m/n 1.5, 7x7 goes to conventional F4 on every row and 8x8 at 20% to the
  signature route (2.1x). At eight workers conventional F4 wins or ties most of these cells.
- **At 12 variables the old rows disagree at one worker inside one shape.** 6x6 at m/n 1.25 and
  share 0.46-0.51 reads 14x for conventional F4 on seed 2 and 0.70 on seed 1. The 4x8 split goes
  to the signature route on three of its four rows at m/n 1.25 and 1.5 (0.45-0.87). Every such
  cell finishes in about a second or less.
- **8x8 at m/n 1.19** (`-m19`) took over 120 s on conventional F4 at both counts. At 20% the
  signature route finished in 71 s at eight workers; at 10% neither arm finished.

## 4. The refit

Two features change and one is added. The variable count (`DispatchFeatures::variables`, the
call size) has a floor of 14 (`SIGNATURE_SPARSE_BILINEAR_MIN_VARIABLES`, new). The share
threshold drops from 9/10 to 2/3 and the ratio threshold from 5/4 to 6/5. On the fitted pool
(#1866's two sets, #1999's rows and the band fit; 97 cells at one worker, 98 at eight):

| Rule | W | Cells it fires on | Over 1.10 | Worst fired | All cells within 1.10 |
|---|--:|--:|--:|---|--:|
| shipped (signature route) | 1 | 0 | | | 41/97 |
| | 8 | 0 | | | 19/98 |
| #1866: share < 9/10, m/n ≥ 5/4 | 1 | 66 | 16 | 3.61 `7x7-s4-m19-d300` | 73/97 |
| | 8 | 66 | 2 | 1.34 `7x7-s4-m19-d300` | 80/98 |
| refit: ≥ 14 variables, share < 2/3, m/n ≥ 6/5 | 1 | 17 | 1 | 1.83 `7x7-s3-m17-d50` | 56/97 |
| | 8 | 17 | 0 | 1.00 | 36/98 |

- **Each change answers a loss.** The floor removes the twelve fired one-worker cells over 1.10
  at 12 variables (up to 3.4x, all about a second or less). The share removes the 0.77-0.92 rows, where the
  signature route won seven one-worker cells. The ratio takes `7x7-s3-m17-d150` (1.21) and the
  two other band rows at 1.21 under the share: 5.5x, and past 120 s on the signature route. 8x8
  at m/n 1.19 stays out (19/16 is under 6/5), where conventional F4 did not finish.
- **The one fired loss** is `bilinear-7x7-s3-m17-d50` at one worker: 2.29 s against 4.20 s
  (1.83), a 5% row with share 0.34. At eight workers conventional F4 wins it 1.9x, and its m/n 1.5
  sibling goes to conventional F4 at both counts. A lower share bound would remove it but would
  rest on that one cell.
- **Thresholds the fit does not pin.** No fitted row of 14 or more variables has a share between
  0.66 and 0.77, so every share threshold from 2/3 to 3/4 scores the same. 2/3 is the lower edge,
  and it is also #1850's `SIGNATURE_BILINEAR_SHARE`. 13 and 14 variables score the same: no row
  of 13 variables was read.
- **What it gives up.** At eight workers, share under 2/3 and m/n at least 6/5 at any size
  fires on 47 fitted cells and every one is within 1.10. The floor costs those cells at 12
  variables, all of them calls under a second. That loss is the shipped dispatcher's regret, not
  the rule's, but the rule does not recover it.

## 5. Held out

Read after `c31b872b`. Of the nine rows, eight have a cell at each count. Both arms of
`8x8-s6-m20-d150` stopped at one worker.

| Rule | W | Cells it fires on | Over 1.10 | All cells within 1.10 |
|---|--:|--:|--:|--:|
| shipped | 1 | 0 | | 6/8 |
| | 8 | 0 | | 4/9 |
| #1866 | 1 | 7 | 4, worst 4.91 | 4/8 |
| | 8 | 8 | 2, worst 1.69 | 7/9 |
| refit | 1 | 1 | 0 | 6/8 |
| | 8 | 1 | 0 | 5/9 |

| Row | m/n | Share | W | F4 s | Signature s | Refit |
|---|--:|--:|--:|--:|--:|---|
| `6x8-s6-m21-d150` | 1.50 | 0.66 | 1 / 8 | 0.586 / 0.344 | 0.628 / 0.706 | F4, 1.00 / 1.00 |
| `6x8-s6-m17-d150` | 1.21 | 0.69 | 1 / 8 | 9.87 / 2.82 | 4.54 / 2.35 | sig, 1.00 / 1.00 |
| `6x8-s6-m19-d150` | 1.36 | 0.68 | 1 / 8 | 2.95 / 0.732 | 1.14 / 0.629 | sig, 1.00 / 1.00 |
| `7x7-s6-m18-d150` | 1.29 | 0.71 | 1 / 8 | 11.2 / 2.65 | 4.54 / 2.79 | sig, 1.00 / 1.05 |
| `7x7-s6-m20-d150` | 1.43 | 0.71 | 1 / 8 | 0.643 / 0.424 | 20.5 / 9.91 | sig, **31.8 / 23.4** |
| `8x8-s6-m20-d150` | 1.25 | 0.70 | 8 | 65.4 | past 120 s | sig, **unbounded** |
| `8x8-s6-m23-d150` | 1.44 | 0.68 | 1 / 8 | 19.7 / 3.97 | past 120 s / 58.8 | sig, **unbounded / 14.8** |

- **The refit fires on one held-out row and wins it at both counts.** #1866's rule fires on
  seven or eight and loses four one-worker cells (up to 4.9x, `7x7-s6-m18-d250`) and two
  eight-worker cells.
- **The held-out rows sit at the share threshold**, 0.66-0.71 at 15% support. There the winner
  changes from row to row: the signature route wins three rows at one worker (2.2-2.6x) and
  conventional F4 wins three by 14x or more. A threshold of 3/4, scored afterwards and not
  adopted, would take all six. It would win the three large ones, and lose three one-worker cells
  (up to 2.6x) and two eight-worker cells (up to 1.2x).
- **The refit therefore meets the regret rule on what it fires on, and leaves the uncertain band
  where the shipped dispatcher puts it.** The large wins it does not take are the shipped
  dispatcher's regret.

## 6. Which catalog rows the refit moves

`research/1878-frontier-routes/census.py`, the tool and command #1999 and #2206 used. It ran over
every cached catalog row at 1 and 8 workers with `m34_matrix --route-only` at `c31b872b`
(`routes.tsv`), and is compared with #2206's census (`research/1850-square-bilinear/routes.tsv`,
`3ea36976`).

The cache holds the same 510 rows (14 refused, the same 14). Of 5,100 cells, four change, all in
the `sparse_bilinear_conventional` arm and all overdetermined Kipnis–Shamir rows:

| Row | Variables | m/n | Share | Workers | Before → after | #1999's read, F4 ÷ signature route |
|---|--:|--:|--:|---|---|---|
| `minrank-ks-m6-n6-k6-r3-s1@gf31` | 15 | 1.20 | 0.60 | 1, 8 | `Signature` → `SparseBilinear` | 0.035, 0.084 (28x, 12x for F4) |
| `minrank-ks-m6-n6-k4-r3-s1@gf31` | 13 | 1.38 | 0.54 | 1, 8 | `SparseBilinear` → `Signature` | 0.14, 0.13 (7-8x for F4) |

- **One move is a gain and one a loss of coverage.** The ratio takes a row conventional F4 wins
  12-28x. The floor drops a 13-variable row it wins 7-8x, on calls of 14 ms or less. With
  `bilinear_conventional` also set, both keep `ShippingReason::Bilinear`, which is checked first,
  so neither move shows when the two switches are on together.
- **Nothing else moves.** The default and the three other arms route exactly as in #2206's census.
  Under the switch alone, 11 Kipnis–Shamir rows take `SparseBilinear` at each count, as 11 did
  before. No panel or guard row moves, and the library test
  `test_the_frontier_route_switches_move_no_guard_or_panel_shape` still passes.
- The seeded sparse family has no catalog row, so the census cannot show the band's moves. §4-§5
  show them.

## 7. What remains

- **The pinned read on the bench host** at 1, 8, 16 and 32 workers against Z0: the 17 fitted
  cells the refit fires on, the held-out row, and the Kipnis-Shamir rows in §6. Nothing here was
  pinned, and the 16- and 32-worker counts were not read.
- **The band at share 0.66-0.8.** Conventional F4 wins there by up to 142x and the signature
  route by up to 3.6x, and no feature read here separates them: not the share, not the ratio, not
  the size. A feature that does would let the rule take the three held-out rows it leaves.
- **13 variables, and the 4x8 and 3x9 splits at 14 and more,** were not read on this family; the
  floor sits between 12 and 14. The one catalog row of 13 variables under the share is a
  Kipnis–Shamir row that conventional F4 wins (§6).
- **The forced signature arm** here is the dispatcher's own route (`adaptive`), not #1803's forced
  arm. On these rows the two are the same configuration, because the default takes the signature
  route.
