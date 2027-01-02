# The four-row band on dense lane batches: MQ-14 at BabyBear against Z0 (#2772, M49 D)

**Verdict:** adopted. `band_min_sparse_percent` defaults to 0, so the band sweeps every 31-bit lane batch. On `mq-full-14-s0@babybear` the call reads **0.641 of Z0 at one worker (146.8 s) and 0.616 at eight (24.5 s)**, three pinned pairs each, one basis digest, peak 1.008 and 1.000. That puts both cells below grobx 0.202.2's 169.3 s and 28.9 s (0.87 and 0.85, not paired in one job). MinRank reads 0.997 at 1 and 8 workers and held-out bilinear 4×12 0.986 and 0.991 at 8 and 32. Bilinear 8×8 at BabyBear reads 0.961 at 32 workers (two pairs). The guard gate passes on all 72 cells and the three worker-count sets.

**Status:** done 2027-01-01.

**Measured at:** candidate `5e911b818d4034e98be2628b8055cc2fcba6af27` (`l0` SHA-256 `0e4d627c…caa6`) against Z0 = tag `v0.13.0`, `8e34a8d0542903af8c7d6d39fb2be3ebd24477b1` (`l0` `59cf4c56…e2f4`, package A's build). Both `m34_matrix --release --locked`, no feature (thin LTO, 16 codegen units), through `tools/guard_protocol.py build`. Bench host (Threadripper PRO 5995WX), publication mode, CPUs 8–39, 2027-01-01, jobs `40ebe55be1f3` (pairs), `5329bdb280ac` (8×8), `36c285c9ae96`, `06b55b8d3212` and `40a27ae686af` (guard screen and its re-reads), 1.90 P620 hours of attempts (D's ledger 2.34 of 3 with #2756's 0.44, `tools/bench-job hours D=2756,2772`). Records: [`research/2772-dense-band/`](../../research/2772-dense-band/README.md), tables in [`tables.md`](../../research/2772-dense-band/tables.md).

**Issue:** #2772, from #2756 ([`m49-d-mq14.md`](m49-d-mq14.md)), under the M49 tracker #2760. Plan: [`MILESTONE-EVERY-CELL.md`](../MILESTONE-EVERY-CELL.md) §3 D, adoption by §4.

## 1. The change

`SigF4Options::band_min_sparse_percent` (a `SignatureTuning` field, so the default route reads
it) set the share of a reducer block's entries that must sit in rows stored sparse before the
four-row band (#1607) sweeps a lane batch. At 50 it refused every dense MQ-14 batch: the band swept
127 of 96,535 rows at one worker ([`m49-d-mq14.md`](m49-d-mq14.md) §1). The rule rested on the
premise that a dense pivot read costs a band as many vector steps a product as one row. On this
host the one-row pass over dense pivots is bound by memory, and the band reads each pivot entry
once for four targets, so it cut elimination 1.65× and 1.78× in #2756's development pair.

The default is now 0, the simplest rule #2756 named. A batch that banded at 50 bands at 0, so the
31-bit families that already banded are untouched; only batches with dense reducer blocks change.
Every target still takes the row operations it takes alone, so each batch, counter and basis is
unchanged (`test_the_default_band_admits_dense_lane_batches`, which fails at 50: the serial pass
swept 14 rows of dense MQ-7 at BabyBear where the rule at 0 sweeps 148). A rule of its own for
dense batches was not tried: the read below leaves nothing for one to win back on this host.

## 2. The paired read

Three pairs a cell in one job, arms rotating, `cand ÷ z0` on the engine's call (#2277's
`tables.py`, bootstrap 95% interval), peak on the solver's resident size:

| Row | Workers | Z0 (s) | cand (s) | cand ÷ Z0 [95%] | Peak ratio (median / worst) | Digest |
|---|--:|--:|--:|--:|--:|---|
| `mq-full-14-s0@babybear` | 1 | 228.54 | 146.84 | **0.641** [0.634, 0.646] | 1.008 / 1.008 | one |
| `mq-full-14-s0@babybear` | 8 | 39.87 | 24.47 | **0.616** [0.612, 0.617] | 1.000 / 1.001 | one |
| `gamba-minrank_d_3_p_2_q_8_r_2-15` | 1 | 67.96 | 67.41 | 0.997 [0.986, 0.999] | 1.001 / 1.001 | one |
| `gamba-minrank_d_3_p_2_q_8_r_2-15` | 8 | 14.18 | 14.17 | 0.997 [0.997, 1.005] | 0.989 / 0.995 | one |
| `bilinear-4x12-s8014@babybear` (held out) | 8 | 15.19 | 14.97 | 0.986 [0.985, 0.988] | 1.038 / 1.056 | one |
| `bilinear-4x12-s8014@babybear` (held out) | 32 | 8.98 | 8.87 | 0.991 [0.988, 0.993] | 1.002 / 1.004 | one |
| `bilinear-8x8-s1@babybear` | 32 | 453.48 | 435.91 | 0.961 [0.960, 0.963] | 1.019 / 1.021 | one |

All attempts completed unflagged. Z0's MQ-14 cells agree with package A's and M48 I's panel
(228.3 s and 39.9 s), so the ratio is measured from the same baseline #2756 projected from.

**Against grobx.** #2756 projected 147.7 s and 24.7 s; the pinned read gives 146.8 s and 24.5 s.
grobx 0.202.2's cells are M48 I's kept panel attempts (169.3 s at one worker, 28.9 s at eight),
not run beside this build, so the ratios 0.87 and 0.85 are not a paired cell under §4. The pair
in one job is package I's. The margin is 22 s and 4.4 s, far outside the 1–2% this host's pairs
vary by, so the cell is expected to read *not behind* there.

**Elsewhere.** MinRank does not move; why was not examined (its batches may already band, or its
time may lie outside elimination). Held-out bilinear 4×12 gains 1.4% at 8 workers and 0.9% at
32, from its dense degrees. The 8-worker peak reads 1.038, inside the 1.10 median and 1.25 pair
bounds. Bilinear 8×8 at BabyBear, S's must-not-regress row, gains 3.9% at 32 workers on two pairs.

## 3. The guard gate

The screen reads Z0's and the candidate's default links on M40's 24 guard rows at 1, 8 and 32
workers, three pairs, decided by `tools/guard_protocol.py gate` against package A's Z0 floor.
Twelve flagged attempts (eleven for the bench clock 3% or more off the session median, one for
three compilers running) left nine cells at two clean pairs. A staged re-read of those cells, and
a second of the one cell it left short, completed them (`research/2772-dense-band/README.md`,
*Changed after staging*). No cell was due a layout read.

`gate` exits 0: all 72 cells pass on the default links, none is due, each has one basis digest,
and the worker-count sets read geometric means of 0.972 at one worker, 0.980 at eight and 0.992
at 32 against the 1.01 bar. The rows that move are the ones the change predicts. Dense MQ-11 and
MQ-12 at BabyBear, whose lane batches the old rule refused, read 0.884 and 0.703 at one worker,
0.971 and 0.782 at eight, and 0.989 and 0.926 at 32. Every other cell reads between 0.969 and
1.012, below the screen's 1.015. That includes the same MQ rows at 2^59 − 55 (`w59/`), outside the
31-bit lane. The highest is `babybear/katsura-13` at one worker, 1.012 [0.992, 1.117].

## 4. What is left and what is uncertain

- **Other targets.** #1972 read no gain on a dense MQ-14 batch on the M4 Pro laptop (0.996). The
  default now bands those batches on aarch64 too. The band keeps every basis and counter there,
  but its speed on dense batches off Zen 3 is unmeasured. If it is a loss on a laptop, the rule
  wants a target condition, not a return to 50.
- **grobx is not paired here.** The ranking against grobx belongs to package I's read of the
  final tree.
- **After the band** the MQ-14 gap to grobx that #2756 listed is reversed. Symbolic preprocessing
  (+1.2 s at eight workers, grobx keeps the previous round's rows) and final interreduction
  (+0.9 s) remain behind grobx's.
