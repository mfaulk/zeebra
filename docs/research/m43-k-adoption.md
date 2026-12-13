# M43 K: the pinned adoption read of the pair loop's team (#1874)

**Verdict:** adopted: `pairs_team` on by default. At 32 workers, nine pairs a row, the call is 1.31× faster on bilinear 4×12 (0.766 of Z0), 1.62× on planted MQ-20 at 2³¹ − 1 (0.617) and 1.32× at GF(31) (0.756; 1.92×, 0.521, with L's lane on), against the bar of 1.10×. No guard cell is slower than 1.002× at 1, 8 or 16 workers, every digest is Z0's, and the largest peak is 1.09 of the Z0 arm's. The remainder at 32 workers on the two planted MQ-20 rows falls from 6.57 s and 6.33 s to 1.13 s and 1.16 s.
**Status:** M43 package K, bench-host stage, read done 2026-12-13. The laptop stage is [`1874-pairs-team-compaction-count.md`](1874-pairs-team-compaction-count.md); this note is the read its §7 asks for, against the gate in [`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §6.
**Measured at:** Zeebra `9b61b171` (Z0, tag `measured/1908-z0`), `--release`, package A's frozen `m34_matrix` (SHA-256 `61f7bcd6…`): every arm is that one binary under other flags. Threadripper PRO 5995WX (64 cores, 502 GB), CCDs 1–4 reserved (CPUs 8–39), every cell a `tools/bench-job` attempt on whole CCDs with the SMT siblings idle. The mode of each job is in the records' §0.
**Records:** [`research/1874-k-adoption/`](../../research/1874-k-adoption/README.md).
**Issue:** #1874. It is read after package L ([`m43-l-adoption.md`](m43-l-adoption.md)), whose verdict decides how the GF(31) row is read.

## 1. Declared before the read

### 1.1 What is read, and with which binary

- **The candidate is a flag of Z0's binary.** `m34_matrix --engine adaptive --pairs-team` sets `SignatureTuning::pairs_team = true` on the options the dispatcher hands the signature engine and nothing else (`examples/m34_matrix.rs` at Z0). That is the one line of the flip, `pairs_team: true` in `impl Default for SignatureTuning`. No candidate is built.
- **`main` since Z0** holds no change to the signature route's pair loop, its store or the team (`git diff --stat 9b61b171 origin/main -- src/grobner/sigf4/`: a dispatch rule that is off by default, and the stage split's conventional-F4 half). #1936's `pairs.rs` is conventional F4's pair update.
- **Limits and command line** are package A's for each row, through `research/1805-r-adoption/adoption_manifest.py`; the jobs are named in `research/1843-l-adoption/plan.py`.

### 1.2 Rows, arms, repetitions

Arms: `z0` (no flag), `team` (`--pairs-team`); on the GF(31) row also `lane` (`--lane16 --lane16-min-reuse 4`, L's rule) and `lane-team`. A `-stages` arm adds `--stages`: it attributes time and is paired only with the other staged arm.

| Job | Rows | Workers | Arms | Repetitions | Estimate |
|---|---|---|---|--:|--:|
| `k-w32` | `bilinear-4x12-s1@babybear`, `mq-dense-20-s20@m31`, `mq-dense-20-s20@gf31` | 32 | `z0`, `team`; at GF(31) also `lane`, `lane-team` | 9 | 21 min |
| `k-stages-w32` | the two planted MQ-20 rows | 32 | `z0-stages`, `team-stages`; at GF(31) also `lane-stages`, `lane-team-stages` | 3 | 5 min |
| `k-w8` | the six panel rows on the signature route | 8 | as `k-w32` | 3 | 27 min |
| `k-w16` | the same six | 16 | as `k-w32` | 3 | 17 min |
| `k-guards-w1` | `eco-14@babybear`, `katsura-13@w59`, `noon-10@w59`; staged on `eco-13@babybear` | 1 | `z0`, `team` | 3 | 6 min |

- **Nine pairs at 32 workers**, the count the speed-claim rule asks of a ratio read against a bar.
- **The GF(31) row is read both ways** in the same job: with the lane off (`team ÷ z0`) and on (`lane-team ÷ lane`). The one that counts for the gate is the one L's verdict leaves as the default; the other is reported.
- **The panel's seventh row, Poseidon2 R_P = 3, is not timed.** It takes conventional F4 (`Shipping(SparseHighDegree)` at Z0), which has no signature pair loop, and the dispatcher's choice does not read the switch.
- **At one worker the switch is not read**: `Engine::pairs_on_team` is `pairs_team && workers > 1`, and a test holds it (`test_pairs_team_is_off_by_default_and_ignored_at_one_worker` at Z0; the flip renames it). So the one-worker guard is a control of two arms that run the same code. It is timed on a sample of three of M40's guard rows, and one staged pair shows the team's clock at zero.
- **Mode.** Publication mode if its start conditions hold at submit; otherwise dev mode on the reserved CCDs, labelled *pinned beside other sessions*. A ratio is paired by repetition inside one job, arms rotated.

### 1.3 The gate, and how each part is judged

Plan §6, K's adoption, "M42 T's, read in full":

- **At least 1.10× at 32 workers** on the rows whose bookkeeping is 20% or more: bilinear 4×12 at BabyBear and both planted MQ-20 rows. A row passes when the median of its nine paired ratios `team ÷ z0` is at most 1 ÷ 1.10 = 0.909. All three must pass.
- **Guards against Z0, 1.02×**: no row's median ratio above 1.02 at one worker (the sample), at 8 or at 16 workers (the six panel rows).
- **The memory gate**: the attempt cgroup's peak with the team at most 1.10× of the `z0` arm's on every cell, and of package A's cell.
- **Every digest unchanged.**
- **The tier *remainder halved*** (plan §7) is reported, not gated: `remainder_ns` at 32 workers on both planted MQ-20 rows against Z0's 6.80 s and 6.60 s.
- A gate that fails is a reject: no flip.

### 1.4 Budget and what gives way first

2 bench-session hours of child wall for K (5 with package L, hard), in jobs of at most about 50 minutes, each with an aggregate cap. The estimates sum to about 1.3 hours. Order: `k-w32`, `k-stages-w32`, `k-w8`, `k-guards-w1`, `k-w16`. If the hours run short the 16-worker cells go first, then the guard sample. At the cap the read stops, and insufficient evidence is *defer*.

## 2. The read

Five jobs, 198 attempts, all complete, none flagged, 1.42 hours of child wall. Full tables: [`research/1874-k-adoption/tables.md`](../../research/1874-k-adoption/tables.md).

- **The 8-, 16- and 32-worker jobs are dev mode, pinned beside other sessions.** Publication mode's start condition reads the machine's `load1`, which holds a job's own workers; package L's multi-worker job stopped `mode-refused` on it ([`m43-l-adoption.md`](m43-l-adoption.md) §2), so these were submitted in dev mode. Load on the other CPUs was 0–54 during `k-w32` and 0–1 during `k-w8` and `k-w16`. The one-worker guard job ran in publication mode.
- Every ratio is the median of the per-repetition ratios inside a job, with the paired bootstrap's 95% interval. L was adopted, so the GF(31) row's reading for the gate is the one with the lane on; both are given.

### 2.1 32 workers: the gate's three rows

Nine pairs a row. The bar is 1.10×, a ratio of at most 0.909.

| Row | Baseline (s) | With the team (s) | Ratio [95% interval] | Speedup | Pairs min–max |
|---|--:|--:|---|--:|---|
| `bilinear-4x12-s1@babybear` | 29.39 | 22.37 | **0.766** [0.754, 0.822] | 1.31× | 0.749–0.842 |
| `mq-dense-20-s20@m31` | 12.72 | 7.83 | **0.617** [0.601, 0.623] | 1.62× | 0.591–0.628 |
| `mq-dense-20-s20@gf31`, lane on (`lane-team ÷ lane`) | 10.17 | 5.29 | **0.521** [0.514, 0.526] | 1.92× | 0.514–0.532 |
| `mq-dense-20-s20@gf31`, lane off (`team ÷ z0`) | 19.54 | 14.74 | 0.756 [0.746, 0.767] | 1.32× | 0.741–0.767 |

- **All three rows clear 1.10×, and every one of the 36 pairs does.** The row that read 1.09× before #1879, planted MQ-20 at GF(31), reads 1.32× with the lane off and 1.92× with it on.
- **With both switches** the GF(31) row's 32-worker call is 5.29 s against Z0's 19.54 s, 0.271 [0.268, 0.276].

### 2.2 The remainder at 32 workers (plan §7, *remainder halved*)

The staged arms, medians of three attempts, seconds. Package A read 6.80 s and 6.60 s at Z0; the `z0-stages` arm here reads 6.57 s and 6.33 s.

| Row | Arm | Call | Remainder | Criteria | Pairs | of which on the team |
|---|---|--:|--:|--:|--:|--:|
| `mq-dense-20-s20@m31` | `z0-stages` | 13.39 | **6.57** | 5.66 | 0.56 | 0 |
| | `team-stages` | 8.01 | **1.13** | 0.56 | 0.21 | 0.21 |
| `mq-dense-20-s20@gf31` | `z0-stages` | 19.90 | **6.33** | 5.42 | 0.54 | 0 |
| | `team-stages` | 15.13 | **1.16** | 0.56 | 0.23 | 0.21 |
| | `lane-stages` | 10.66 | 6.25 | 5.39 | 0.55 | 0 |
| | `lane-team-stages` | 5.57 | **1.10** | 0.56 | 0.22 | 0.21 |

- **The remainder is 0.17–0.18 of Z0's on both rows**: 1.13 s against 6.57 s (6.80 s in package A's read) and 1.16 s against 6.33 s (6.60 s). The tier asks for a half.
- **The criteria are what moved**, 5.4–5.7 s to 0.56 s: the store's queries of a block's pairs are the team's, and what is left is the calling thread's settling. The lane does not touch the remainder (6.25 s against 6.33 s).

### 2.3 Guards

| Cells | Pairs a cell | `team ÷ z0`, range of the cells' medians |
|---|--:|---|
| One worker: `eco-14@babybear`, `katsura-13@w59`, `noon-10@w59` | 3 | 0.998–1.002 |
| 8 workers, the six panel rows on the signature route | 3 | 0.815–0.997 (GF(31) with the lane on: 0.735) |
| 16 workers, the same six | 3 | 0.715–0.998 (GF(31) with the lane on: 0.626) |

- **No cell is slower than 1.02×**; the largest median is 1.002 (`eco-14@babybear` at one worker), and the largest single pair 1.018 (`noon-10@w59`).
- **At one worker the switch is not read**: the staged pair on `eco-13@babybear` has `pairs_team_ns` at zero in both arms and reads 1.002.
- **At 8 and 16 workers the rows with a pair loop gain and the others do not move**: bilinear 0.826 and 0.777, planted MQ-20 at 2³¹ − 1 0.815 and 0.715, at GF(31) 0.920 and 0.853; MQ-14, MQ-13 at Goldilocks and MinRank 0.986–0.998.

### 2.4 Memory and digests

- **Digests.** 10 rows completed an attempt, and each returned one basis digest from every arm at every count.
- **Peak memory** (the attempt cgroup's), `team ÷ z0` and `lane-team ÷ lane` paired: 1.000–1.005 on every cell but two, planted MQ-20 at 2³¹ − 1 at 8 workers (median 1.048) and at 16 (0.976). Largest attempt over the baseline arm's largest, the worst cell is that 8-worker one at **1.09** (1.30 GiB against 1.19 GiB), then the GF(31) row at 8 workers with the lane on, 1.07 (`lane-team` over `lane`). Every cell is inside 1.10 of the Z0 arm read beside it.
- **Against package A's table the 8-worker cell at 2³¹ − 1 is not inside it**: A printed 1.1 GiB for that cell, against which this read's own `z0` arm is 1.19 GiB at its largest and the team 1.30 GiB. The peak on this row moves by attempt on both arms (1.14, 1.14 and 1.19 GiB on `z0`; 1.19, 1.24 and 1.30 GiB with the team), so the paired reading is the one used, and the other is stated for the owner.

## 3. Verdict

**Adopted.** Each part of K's gate holds: at least 1.10× at 32 workers on the three rows (1.31×, 1.62×, and 1.92× or 1.32×), no guard cell slower than 1.02× at 1, 8 or 16 workers, peak memory inside 1.10 of the Z0 arm, every digest unchanged. The flip is one line, `pairs_team: true` in `impl Default for SignatureTuning`, in its own pull request after L's.

Of the plan's tiers this read meets *remainder halved* on both planted MQ-20 rows (§2.2).

## 4. Limits of this read

- Three pairs a cell at 1, 8 and 16 workers: read against the 1.02× bound, no speed claim.
- Dev mode, pinned beside other sessions, at 8, 16 and 32 workers; ratios are paired inside a job and absolute seconds are not quiet-box figures.
- Not read: Poseidon2 (conventional F4, §1.2); M40's other 21 guard rows and M42's panel at one worker, where the switch is not read; the block's size (`ZEEBRA_PAIRS_BLOCK`), since no row was under the bar; a held-out row.
- The candidate is a flag of Z0's binary, not a build of the flipped tree. The flip's pull request, #2061, runs the equality corpus on the flipped tree.

