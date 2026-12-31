# M48 A: the standing panel on 0.12.0, every 32-worker cell in two sessions (#2625)

**Verdict:** reference: on 0.12.0, Zeebra stands ahead of every comparand by more than at M45.
Over M43's workstation rows, the geometric mean of Zeebra ÷ comparand at 1, 8 and 32 workers is:
- against grobx, 0.555, 0.546 and 0.164 (M45: 0.905, 0.760, 0.224);
- against msolve as it ships, 0.829, 0.437 and 0.338 (M45: 0.986, 0.688, 0.502);
- against msolve `--signature-f4 0`, 1.198, 0.970 and 0.855 (M45: 1.369, 1.521, 1.346). Against
  this arm the 8- and 32-worker means fall below 1 for the first time.

On the cells both panels hold, the M48 mean is 0.49–0.73 of M45's in every arm and at every worker
count. Every 32-worker cell was read in two sessions on different local days. Against grobx, 8 are
ahead and 4 behind (the four AIR heights). Against msolve, 8 are ahead, 1 behind (bilinear 4×12)
and 1 unstable (AIR height 1). Against `--signature-f4 0`, 2 are ahead, 6 behind and 2 unstable:
planted MQ-20 at 2³¹ − 1 (0.815, then 1.000) and AIR height 1. The AIR chain's basis is still 2–5×
behind grobx at every count, but it was 5–11× behind at M45. Zeebra and grobx agree on every
digest. Package A used 6.17 of its 8 P620 hours, and the panel took 3.73 of them.
**Status:** M48 package A, #2625. Both sessions complete: session 1 on 2026-12-30 (32-worker jobs 03:30–08:05 local), session 2 on 2026-12-31 (03:27–04:42 local).
**Measured at:** Zeebra Z0 `8c8b6836a0e582c626f75b365193806cadbd0fe6` (tag `v0.12.0`), `m34_matrix` SHA-256 `a4b53f90…e387`, a `--release` build from an archive of the commit with no flag at run time ([`m48-a-baseline.md`](m48-a-baseline.md) §1); grobx 0.202.2 `4062aef6b7e226675071e2732f1f9d59ed50969d` through the scored driver of #2304 (`eba286ec…456d`); msolve 0.12.0 `ee8e27aa` (`dd49faeb…242f`); `comparand_arm` at `559a2b7f` (`7256d4c4…548e`). M45's column is [`m45-l-panel.md`](m45-l-panel.md)'s first session: Zeebra `1d0cf1e03a3961b9b8013c3313f8d113527fd61f`, the same comparand binaries. Bench host (Threadripper PRO 5995WX), `tools/bench-job` publication mode on CPUs 8–39 (CCDs 1–4, reserved by the drain), session 1 on 2026-12-30 (local, EST) and session 2 on 2026-12-31 (local).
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
| workstation | grobx | 1 | 7 | 0.555 | 0.905 | 0.61 | – |
| workstation | grobx | 8 | 8 | 0.546 | 0.760 | 0.72 | – |
| workstation | grobx | 32 | 8 | 0.164 | 0.224 | 0.73 | 0.165 |
| workstation | msolve | 1 | 5 | 0.829 | 1.348 | 0.62 | – |
| workstation | msolve | 8 | 6 | 0.437 | 0.688 | 0.64 | – |
| workstation | msolve | 32 | 6 | 0.338 | 0.502 | 0.67 | 0.345 |
| workstation | msolve-f4 | 1 | 5 | 1.198 | 1.948 | 0.61 | – |
| workstation | msolve-f4 | 8 | 6 | 0.970 | 1.521 | 0.64 | – |
| workstation | msolve-f4 | 32 | 6 | 0.855 | 1.346 | 0.64 | 0.915 |
| all | grobx | 1 | 11 | 1.128 | 1.975 | 0.57 | – |
| all | grobx | 8 | 12 | 0.987 | 1.682 | 0.59 | – |
| all | grobx | 32 | 12 | 0.419 | 0.727 | 0.58 | 0.424 |
| all | msolve | 1 | 9 | 0.926 | 1.644 | 0.56 | – |
| all | msolve | 8 | 10 | 0.573 | 1.099 | 0.52 | – |
| all | msolve | 32 | 10 | 0.424 | 0.863 | 0.49 | 0.452 |
| all | msolve-f4 | 1 | 9 | 1.915 | 3.397 | 0.56 | – |
| all | msolve-f4 | 8 | 10 | 1.545 | 2.955 | 0.52 | – |
| all | msolve-f4 | 32 | 10 | 1.037 | 1.789 | 0.58 | 1.155 |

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

Every 32-worker cell was read again on 2026-12-31, from the same binaries, after the last session-1
32-worker attempt on 2026-12-30 (local, EST). The session-2 jobs (`*-s2`) were staged and pushed
before local midnight and submitted at 00:00. They waited behind package I's jobs and ran from 03:27
to 04:42. Session 2 made 137 attempts. 129 are samples and 8 are msolve's refusals of the Goldilocks
rows. None is flagged. Each standing below is protocol §7.5 rule 3: each session's Zeebra median
divided by the comparand's fastest and slowest session medians. *Ahead* means every such ratio is
below 1, *behind* means every one is above 1, and *unstable* means they fall on both sides.

| Row | Comparand | Session 1 | Session 2 | Against fastest / slowest | Standing |
|---|---|--:|--:|--:|---|
| planted MQ-20, 2³¹ − 1 | grobx | 0.207 [0.206, 0.218] (3) | 0.234 [0.227, 0.251] (3) | 0.207 / 0.234 | ahead |
| planted MQ-20, 2³¹ − 1 | msolve | 0.274 [0.219, 0.279] (3) | 0.296 [0.293, 0.310] (3) | 0.276 / 0.293 | ahead |
| planted MQ-20, 2³¹ − 1 | msolve-f4 | 0.815 [0.782, 1.015] (3) | 1.000 [0.951, 1.104] (3) | 0.811 / 1.003 | **unstable** |
| planted MQ-20, GF(31) | grobx | 0.243 [0.233, 0.270] (3) | 0.233 [0.180, 0.258] (3) | 0.235 / 0.243 | ahead |
| planted MQ-20, GF(31) | msolve | 0.256 [0.247, 0.289] (3) | 0.271 [0.238, 0.278] (3) | 0.257 / 0.281 | ahead |
| planted MQ-20, GF(31) | msolve-f4 | 1.277 [1.185, 1.654] (3) | 1.207 [1.173, 1.393] (3) | 1.219 / 1.269 | behind |
| planted MQ-20, GF(31), held-out seed | grobx | 0.247 [0.234, 0.261] (9) | 0.254 [0.239, 0.271] (9) | 0.240 / 0.260 | ahead |
| planted MQ-20, GF(31), held-out seed | msolve | 0.282 [0.261, 0.305] (9) | 0.271 [0.250, 0.296] (9) | 0.267 / 0.291 | ahead |
| planted MQ-20, GF(31), held-out seed | msolve-f4 | 1.393 [1.178, 1.700] (9) | 1.786 [1.118, 1.933] (9) | 1.345 / 1.772 | behind |
| MQ-14, BabyBear | grobx | 0.194 [0.184, 0.199] (3) | 0.193 [0.190, 0.197] (3) | 0.191 / 0.196 | ahead |
| MQ-14, BabyBear | msolve | 0.222 (1) | 0.217 (1) | 0.217 / 0.222 | ahead |
| MQ-14, BabyBear | msolve-f4 | 0.280 (1) | 0.273 (1) | 0.273 / 0.280 | ahead |
| MQ-13, Goldilocks | grobx | 0.159 [0.154, 0.161] (3) | 0.158 [0.154, 0.163] (3) | 0.155 / 0.157 | ahead |
| MinRank d=3 q=8, GF(32003) | grobx | 0.109 [0.109, 0.110] (3) | 0.107 [0.106, 0.110] (3) | 0.107 / 0.109 | ahead |
| MinRank d=3 q=8, GF(32003) | msolve | 0.262 (1) | 0.269 (1) | 0.259 / 0.271 | ahead |
| MinRank d=3 q=8, GF(32003) | msolve-f4 | 0.319 (1) | 0.296 (1) | 0.296 / 0.319 | ahead |
| bilinear 4×12, BabyBear | grobx | 0.041 (1) | 0.040 (1) | 0.040 / 0.041 | ahead |
| bilinear 4×12, BabyBear | msolve | 1.289 [1.126, 1.323] (3) | 1.334 [1.146, 1.378] (3) | 1.290 / 1.334 | behind |
| bilinear 4×12, BabyBear | msolve-f4 | 3.010 [2.472, 3.255] (3) | 3.365 [2.892, 3.376] (3) | 3.010 / 3.361 | behind |
| Poseidon2 R_P = 3, Goldilocks | grobx | 0.299 (1) | 0.298 (1) | 0.295 / 0.302 | ahead |
| AIR chain height 1, BabyBear | grobx | 1.951 [1.925, 2.023] (3) | 2.005 [1.991, 2.074] (3) | 1.956 / 2.005 | behind |
| AIR chain height 1, BabyBear | msolve | 0.557 [0.534, 0.861] (3) | 1.225 [0.529, 1.304] (3) | 0.557 / 1.226 | **unstable** |
| AIR chain height 1, BabyBear | msolve-f4 | 0.804 [0.511, 0.944] (3) | 1.180 [0.427, 1.633] (3) | 0.816 / 1.167 | **unstable** |
| AIR chain height 2, BabyBear | grobx | 2.886 [2.863, 2.900] (3) | 2.889 [2.840, 2.982] (3) | 2.851 / 2.929 | behind |
| AIR chain height 2, BabyBear | msolve | 0.857 [0.714, 0.886] (3) | 0.674 [0.473, 0.851] (3) | 0.672 / 0.866 | ahead |
| AIR chain height 2, BabyBear | msolve-f4 | 1.861 [1.848, 3.015] (3) | 1.749 [1.155, 1.802] (3) | 1.731 / 1.889 | behind |
| AIR chain height 3, BabyBear | grobx | 2.954 (1) | 3.005 (1) | 2.954 / 3.005 | behind |
| AIR chain height 3, BabyBear | msolve | 0.531 (1) | 0.464 (1) | 0.459 / 0.537 | ahead |
| AIR chain height 3, BabyBear | msolve-f4 | 1.369 (1) | 1.755 (1) | 1.369 / 1.755 | behind |
| AIR chain height 4, BabyBear | grobx | 3.459 (1) | 3.586 (1) | 3.459 / 3.586 | behind |
| AIR chain height 4, BabyBear | msolve | 0.500 (1) | 0.549 (1) | 0.500 / 0.549 | ahead |
| AIR chain height 4, BabyBear | msolve-f4 | 1.796 (1) | 1.985 (1) | 1.796 / 1.985 | behind |

| Comparand | Ahead | Behind | Unstable |
|---|--:|--:|--:|
| grobx | 8 | 4 | 0 |
| msolve | 8 | 1 | 1 |
| msolve-f4 | 2 | 6 | 2 |

- **Three cells are unstable.** All three are against msolve, whose own medians moved between
  sessions while Zeebra's held:
  - planted MQ-20 at 2³¹ − 1 against `--signature-f4 0`: 0.815, then 1.000. msolve went from 3.67 s
    to 3.11 s, and Zeebra from 2.98 s to 3.12 s.
  - AIR height 1 against msolve as it ships: 0.557, then 1.225. msolve went from 0.44 s to 0.20 s,
    and Zeebra read 0.245 s both days.
  - AIR height 1 against `--signature-f4 0`: 0.804, then 1.180.
- **Every grobx standing held.** Zeebra is ahead of grobx on the eight workstation rows and behind
  it on the four AIR heights. The session-to-session change is at most 13% (MQ-20 at 2³¹ − 1,
  0.207 then 0.234).
- **The workstation means hardly move.** At 32 workers they are 0.164 / 0.165 against grobx,
  0.338 / 0.345 against msolve and 0.855 / 0.915 against `--signature-f4 0`, sessions 1 / 2.

## 4. Budget

Child wall on the P620, every solver, summed from the attempts' `process_wall_ns`:

| Part | Jobs | Attempts | Hours |
|---|--:|--:|--:|
| Panel, session 1 | 10 | 340 | 2.86 |
| Panel, session 2 | 5 | 137 | 0.87 |
| **Panel** | 15 | 477 | **3.73** (declared at 6.59) |
| #2624: floor, guards, `katsura-13`, baseline cells ([`m48-a-baseline.md`](m48-a-baseline.md)) | 14 | 1,295 | 2.44 |
| **Package A** | 29 | 1,772 | **6.17 of 8** |

The panel used 57% of its declared walls, which are M43's, and package A stays inside its 8 hours, so
nothing came from the reserve. The baseline note's hour model estimated session 2 at 0.87 hours,
and it took 0.868.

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
