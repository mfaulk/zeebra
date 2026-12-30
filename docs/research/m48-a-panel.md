# M48 A: the standing panel on 0.12.0, every 32-worker cell in two sessions (#2625)

**Verdict:** reference: VERDICT
**Status:** M48 package A, #2625. SESSIONS_STATUS
**Measured at:** Zeebra Z0 `8c8b6836a0e582c626f75b365193806cadbd0fe6` (tag `v0.12.0`), `m34_matrix` SHA-256 `a4b53f90…e387`, a `--release` build from an archive of the commit with no flag at run time ([`m48-a-baseline.md`](m48-a-baseline.md) §1); grobx 0.202.2 `4062aef6b7e226675071e2732f1f9d59ed50969d` through the scored driver of #2304 (`eba286ec…456d`); msolve 0.12.0 `ee8e27aa` (`dd49faeb…242f`); `comparand_arm` at `559a2b7f` (`7256d4c4…548e`). M45's column is [`m45-l-panel.md`](m45-l-panel.md)'s first session: Zeebra `1d0cf1e03a3961b9b8013c3313f8d113527fd61f`, the same comparand binaries. Bench host (Threadripper PRO 5995WX), `tools/bench-job` publication mode on CPUs 8–39 (CCDs 1–4, reserved by the drain), session 1 on 2026-12-30 (local, EST) and session 2 on SESSION2_DATE.
**Issue:** #2625; plan [`MILESTONE-PRODUCT-RATE.md`](../MILESTONE-PRODUCT-RATE.md) §3 A and §4; protocol §7.5. Records and manifests: [`research/2625-panel/`](../../research/2625-panel/README.md).

## 1. Declared before any attempt

`research/2625-panel/plan.py`, committed before any attempt, imports M45's panel
(`research/2279-panel/plan.py`) and changes only the Zeebra arm. The rows, records, command lines,
limits, clocks and pairing are M45's ([`m45-l-panel.md`](m45-l-panel.md) §1). The arms are
`zeebra` (Z0 with no flag), `grobx` (grevlex exact reduction), `msolve` (as it ships, with its
signature F4) and `msolve-f4` (`--signature-f4 0`). Both msolve arms run with `-g 2`.

- **Session 1** is M45's ten basis jobs. M45's two `air-point` jobs belonged to its package P and
  are not re-read. Its two conditional one-worker jobs (msolve on MQ-14, every arm on Poseidon2)
  are not in this plan either, so those three one-worker cells are empty here.
- **Session 2** is a `*-s2` job for every job with a 32-worker cell (`w32`, `w32-held`,
  `w32-long`, `air`, `air-tall`). Each reads only its 32-worker cells, from the same binaries, and
  runs on a later local calendar day than every session-1 32-worker attempt (protocol §7.5
  rule 4). The AIR rows are included, which M46 left at one session.
- **Budget.** The fifteen jobs were declared at 23,732 s (6.59 h), which are M43's walls. Package A
  has 8 hours in all.

## 2. The read

Zeebra ÷ comparand, the median paired ratio, session 1. Below 1, Zeebra is faster. `¹` marks one
pair and *r* a refusal (msolve's, on the two Goldilocks rows, whose characteristic is over its
bound of 2⁶²). M45's cell is in brackets. The intervals, the seconds and the outcome of every
attempt are in [`tables.md`](../../research/2625-panel/tables.md) §1–2.

| Row | grobx 1 | grobx 8 | grobx 32 | msolve 1 | msolve 8 | msolve 32 | msolve-f4 1 | msolve-f4 8 | msolve-f4 32 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| planted MQ-20, 2³¹ − 1 | 0.47¹ (1.27) | 0.46 (1.35) | 0.21 (0.56) | 0.96¹ (2.57) | 0.42 (1.22) | 0.27 (0.75) | 0.85¹ (2.28) | 0.87 (2.56) | 0.82 (2.49) |
| planted MQ-20, GF(31) | 0.87¹ (1.55) | 0.75 (1.43) | 0.24 (0.49) | 1.19¹ (2.12) | 0.47 (0.89) | 0.26 (0.51) | 2.28¹ (4.03) | 2.08 (3.97) | 1.28 (2.70) |
| planted MQ-20, GF(31), held-out seed | 0.88 (1.55) | 0.75 (1.34) | 0.25 (0.48) | 1.19 (2.11) | 0.47 (0.89) | 0.28 (0.50) | 2.28 (4.04) | 2.08 (3.95) | 1.39 (2.59) |
| MQ-14, BabyBear | 1.36¹ (1.55) | 1.42 (1.59) | 0.19 (0.19) | – (0.21) | 0.20¹ (0.22) | 0.22¹ (0.23) | – (0.24) | 0.24¹ (0.26) | 0.28¹ (0.29) |
| MQ-13, Goldilocks | 0.51¹ (0.51) | 0.41 (0.41) | 0.16 (0.15) | *r* | *r* | *r* | *r* | *r* | *r* |
| MinRank d=3 q=8, GF(32003) | 0.39¹ (1.26) | 0.99 (1.22) | 0.11 (0.12) | 0.34¹ (0.46) | 0.37¹ (0.45) | 0.26¹ (0.29) | 0.37¹ (0.50) | 0.42¹ (0.51) | 0.32¹ (0.35) |
| bilinear 4×12, BabyBear | 0.17¹ (0.16) | 0.08¹ (0.08) | 0.04¹ (0.05) | 0.84¹ (0.84) | 1.07 (1.10) | 1.29 (1.26) | 1.52¹ (1.51) | 2.26 (2.33) | 3.01 (3.31) |
| Poseidon2 R_P = 3, Goldilocks | – | 0.66¹ (0.66) | 0.30¹ (0.30) | – | *r* | *r* | – | *r* | *r* |
| AIR chain height 1, BabyBear | 3.17 (5.59) | 2.38 (5.55) | 1.95 (5.04) | 1.76 (3.16) | 1.44 (3.39) | 0.56 (3.09) | 3.34 (6.01) | 2.86 (6.77) | 0.80 (1.37) |
| AIR chain height 2, BabyBear | 4.41 (8.31) | 3.42 (8.69) | 2.89 (7.71) | 1.32 (2.49) | 1.02 (2.58) | 0.86 (2.00) | 4.01 (7.54) | 3.51 (8.90) | 1.86 (3.59) |
| AIR chain height 3, BabyBear | 3.49¹ (8.10) | 3.31¹ (8.83) | 2.95¹ (8.31) | 0.71¹ (1.64) | 0.63¹ (1.69) | 0.53¹ (1.54) | 2.85¹ (6.55) | 3.00¹ (8.06) | 1.37¹ (2.87) |
| AIR chain height 4, BabyBear | 4.74¹ (9.53) | 4.03¹ (10.86) | 3.46¹ (10.59) | 0.77¹ (1.53) | 0.59¹ (1.64) | 0.50¹ (1.50) | 3.68¹ (7.25) | 3.09¹ (8.44) | 1.80¹ (4.02) |

Session 1 made 340 attempts. 322 completed and are samples, and 18 are msolve's refusals of the
two Goldilocks rows. No attempt is flagged, none timed out, none stopped on memory and none
errored. Zeebra and grobx return one `reduced-basis-v1` digest on every row. msolve reports a
basis of the same size on every row it accepts (`tables.md` §5).

### 2.1 Geometric means against each arm, beside M45

Over M43's eight workstation rows, which is M45 §2.1's set. Each panel's mean is over the cells
it holds:

| Comparand | Workers | Cells | M48 on Z0 | M45 (§2.1) |
|---|--:|--:|--:|--:|
| grobx | 1 | 7 | 0.555 | 0.905 |
| grobx | 8 | 8 | 0.546 | 0.760 |
| grobx | 32 | 8 | 0.164 | 0.224 |
| msolve | 1 | 5 (M45: 6) | 0.829 | 0.986 |
| msolve | 8 | 6 | 0.437 | 0.688 |
| msolve | 32 | 6 | 0.338 | 0.502 |
| msolve-f4 | 1 | 5 (M45: 6) | 1.198 | 1.369 |
| msolve-f4 | 8 | 6 | 0.970 | 1.521 |
| msolve-f4 | 32 | 6 | 0.855 | 1.346 |

On the cells both panels hold, the same comparison has the same cells on both sides. *Change* is
M48 over M45; below 1, Zeebra stands better than it did. *Session 2* is the 32-worker mean of the
second session over the same cells.

| Rows | Comparand | Workers | Cells | M48 | M45 | Change | Session 2 |
|---|---|--:|--:|--:|--:|--:|--:|
MEANS_ROWS

The comparand binaries are the same in both panels, so the change is Zeebra's, from M45's final
tree to 0.12.0. That covers M46's packages (the second lane and the AIR chain's conventional
setup, among others) and M47's. The one-worker msolve cells differ by one cell (MQ-14), and that
row is the only cell where M45 has a ratio and M48 does not.

### 2.2 By row

- **Planted MQ-20.** Zeebra is ahead of grobx on all three rows at every count (0.21–0.88). At M45
  it was behind at 8 workers and at one (1.27–1.55). Against msolve as it ships it is ahead at 8
  and 32 workers (0.26–0.47). At one worker it reads 0.96 at 2³¹ − 1 and 1.19 at GF(31).
  msolve's conventional F4 arm is now behind Zeebra at 2³¹ − 1 at every count (0.82–0.87). At
  GF(31) that arm still leads, by 2.1–2.3× at 1 and 8 workers and by 1.28–1.39× at 32 (M45:
  2.6–4.0×). Zeebra's own times are 44.7, 6.81 and 2.98 s at 2³¹ − 1. The held-out seed agrees
  with the development seed in every column.
- **Dense MQ.** MQ-14 at BabyBear is 0.19 of grobx at 32 workers and 1.36–1.42 of it at 1 and 8,
  as at M45, and 0.20–0.28 of both msolve arms. MQ-13 at Goldilocks is 0.16–0.51 of grobx, as at
  M45, and msolve refuses the field.
- **MinRank and bilinear.** MinRank is 0.11 of grobx at 32 workers and 0.39 at one; at 8 it is
  level (0.988 [0.985, 1.003]). It is 0.26–0.42 of both msolve arms. Bilinear 4×12 at BabyBear has
  not moved: 0.04–0.17 of grobx, 0.84, 1.07 and 1.29 of msolve's default arm at 1, 8 and 32, and
  1.52, 2.26 and 3.01 of its conventional F4 arm. M45 read 0.84, 1.10, 1.26 and 1.51, 2.33, 3.31.
- **Poseidon2 R_P = 3.** 0.30 of grobx at 32 workers and 0.66 at 8, as at M45. msolve refuses the
  field, and the one-worker cell was M45's conditional job, which this plan does not repeat.
- **The AIR chain's basis.** Still behind grobx at every height and count, but by 1.95–4.74×
  where M45 was 5.0–10.9× behind. Zeebra takes 0.258, 1.018, 1.948 and 4.134 s at heights 1–4 at
  8 workers, and grobx takes 0.109–1.026 s. Against msolve as it ships, heights 3 and 4 are now
  ahead at every count (0.50–0.77). Height 2 reads 1.32, 1.02 and 0.86 at 1, 8 and 32 workers, and
  height 1 reads 1.76, 1.44 and 0.56. Against `--signature-f4 0` the chain is 2.9–4.0× behind at
  1 and 8 workers, and 0.80–1.86 at 32, where msolve's own times rise.

## 3. Every 32-worker cell in two sessions

SESSIONS_SECTION

## 4. Budget

BUDGET_SECTION

## 5. What this read does not say

- **Three one-worker cells are empty.** M45's conditional jobs (msolve on MQ-14 at one worker,
  and every arm on Poseidon2 R_P = 3 at one worker) were not part of this plan. The geometric means
  at one worker therefore hold one cell fewer against msolve than M45's.
- **Rows with one pair.** Cells marked `¹` hold one pair, so the median is one ratio, as at M45.
  The AIR heights 3 and 4 are among them.
- **The 32-worker standings stand on two sessions; the 1- and 8-worker cells on one.** Protocol
  §7.5 rule 4 requires two sessions only at 32 workers.
- **The change from M45 is Zeebra's,** because the comparand binaries are the same. It is not
  broken down by package here. The per-package attributions are in M46's and M47's notes.
- **No row is new.** The cells are M45's, re-read; the panel says nothing about rows outside it.
