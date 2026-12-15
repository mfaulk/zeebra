# M43 I: the integration read on the final tree (#1911)

**Verdict:** pending. This is the declaration (§1), committed before any attempt; the read
follows in §2 onward.
**Status:** M43 package I, declared 2026-12-14.
**Measured at:** Zeebra `6c1e9ad320050b28d8c00c7682b6c6ad2376efe7` (`main` after the L, K and R
flips; tag `measured/1911-final`), `--release`, `m34_matrix` SHA-256 `55c3a0ab…`, beside Z0
`9b61b171` (tag `measured/1908-z0`, `m34_matrix` SHA-256 `61f7bcd6…`); grobx 0.202.1 `0ac297af`,
msolve 0.11.0. Threadripper PRO 5995WX (64 cores, 502 GB), CCDs 1–4 reserved (CPUs 8–39). The
mode of each job is in the records' job table.
**Records:** [`research/1911-integration/`](../../research/1911-integration/README.md).
**Issue:** #1911. Plan: [`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §1,
§5–§8, §12; the report is its §13. Z0, the rows and the bars are package A's
([`m43-a-z0.md`](m43-a-z0.md)); the owner's decisions of 2026-12-13 are on #1912.

## 1. Declared before any attempt

### 1.1 The tree, the binaries and the arms

- **The final tree** is `origin/main` at `6c1e9ad3`. It holds the three default flips of the
  milestone: L's small-prime lane (#2059), K's `pairs_team` (#2061) and R's
  `sparse_cubic_linear` (#2078). V, N and M changed no default. `examples/m34_matrix` is built
  from a `git archive` of that commit in an empty target directory with `RUSTC_WRAPPER=""
  CARGO_INCREMENTAL=0 cargo build --release --locked -j24`, as package A built Z0.
- **Z0** is package A's frozen `m34_matrix`, not rebuilt. It runs in the same jobs as the final
  binary with the arm order rotated, so every final ÷ Z0 figure is paired by repetition.
- **Arms.** `zeebra-f` and `zeebra-z0` are package A's `zeebra-gb` command line (`--task gb
  --engine adaptive`, the discovery tier's flags, `--memory-ceiling`) under the two binaries.
  `-stages` adds `--stages --heartbeat` and enters no timing ratio. `grobx-gb` and `msolve-gb`
  are package A's comparand arms unchanged: Z0's `comparand_arm`, the pinned grobx driver
  (`9d23bd71…`) with `exact_reduction`, msolve 0.11.0 with `-g 2 -l 2`, each keeping its
  directory.
- **Clocks.** Zeebra's `call_ns`; a comparand's own (grobx's `solve_ns`, msolve's F4
  `overall(elapsed)`) from the kept directory (#2027). Peak memory is the attempt cgroup's.
- **Rows and inputs** are package A's, from the records its Z0 jobs kept, checked by hash. The
  one row no Z0 job holds, the held-out seed `mq-dense-20-s1020@gf31`, is rebuilt by
  `research/1908-z0/manifest.py` and checked against its frozen identity.
- **Limits** are the discovery tier's, explicit, as at Z0. Worker counts are 1, 8, 16 and 32 on
  CPUs 8–39, an attempt on the first *w* with the SMT siblings idle. No job is whole-box, and
  **no cell is read above 32 workers**: package X did not qualify the 56-worker arm (#2130).
- **Mode.** Every job is submitted in publication mode with a ten-minute wait; a job refused its
  start conditions is resubmitted in dev mode and labelled *beside other sessions*.

### 1.2 Jobs, in order

The plan as code is [`research/1911-integration/plan.py`](../../research/1911-integration/plan.py).

| # | Job | Rows | Arms and counts | Repetitions | Estimate (min) |
|--:|---|---|---|--:|--:|
| 1 | `level` | planted MQ-20 at 2³¹ − 1 and GF(31) | `zeebra-f`, `zeebra-z0`, `grobx-gb` at 32 | 9 | 15 |
| 2 | `stages` | the same two | `zeebra-f-stages`, `zeebra-z0-stages` at 32 | 3 | 3 |
| 3 | `l-memory` | planted MQ-20 at GF(31) | `zeebra-f`, `zeebra-z0` at 8 | 9 | 11 |
| 4 | `level-heldout` | `mq-dense-20-s1020@gf31` | `zeebra-f`, `zeebra-z0`, `grobx-gb` at 32 | 9 | 7 |
| 5 | `panel-mq` | the two planted rows, MQ-14 at BabyBear, MQ-13 at Goldilocks | `zeebra-f`, `zeebra-z0` at 8, 16, 32; `grobx-gb` at 8, 32; `msolve-gb` at 8, 32 on the planted rows | 3 | 53 |
| 6 | `panel-structured` | MinRank d=3 q=8, bilinear 4×12 | `zeebra-f`, `zeebra-z0` at 8, 16, 32; `grobx-gb` at 8, 32 on MinRank; `msolve-gb` at 8, 32 on bilinear | 3 | 25 |
| 7 | `guard-e31` | M40's 13 BabyBear guard rows | `zeebra-guard-f`, `zeebra-guard-z0` at 1, 8 | 3 | 28 |
| 8 | `guard-e64` | M40's 11 guard rows at 2⁶⁴ − 59 | the same | 3 | 16 |
| 9 | `w1` | the six rows of jobs 5 and 6 | `zeebra-f` at 1; `zeebra-z0` at 1 on the four rows no lane reaches | 1 | 23 |
| 10 | `poseidon` | Poseidon2 R_P = 3 at Goldilocks | `zeebra-f`, `zeebra-z0` at 8, 16, 32; `grobx-gb` at 8, 32 | 1 | 34 |
| 11 | `long-comparands` | bilinear 4×12 (grobx), MinRank q=8 (msolve) | at 8, 32 | 1 | 14 |
| 12 | `poseidon-more` | Poseidon2 R_P = 3 at Goldilocks | `zeebra-f` at 8, 16, 32 | 2 | 20 |
| | **sum** | | | | **249** (4.15 h) |
| 13 | `conversion`, only if hours remain | `pt-poseidon2-rf2-rp3-s0@goldilocks` (D = 16,807) | the point task at 16, 32, final tree | 1 | 12 |

**Three repetitions a confirmation cell** (plan §8), with these declared exceptions:

- **The level tier is nine pairs** (the owner's decision of 2026-12-13), and so is L's memory
  cell, because the decision that rides on it is the owner's.
- **One worker is read once a cell**, as at Z0: three repetitions of the six one-worker cells
  on both binaries are 108 minutes. Z0 is read beside the final tree on the four rows where
  the one-worker call is not L's lane (the lane's two rows are L's gate, read by L on three
  pairs, and are quoted).
- **A comparand cell that takes minutes is read once** (job 11, and grobx on Poseidon2), as
  package A declared. msolve on MQ-14 at BabyBear (515–621 s a cell at Z0) is not read and is
  quoted from package A.
- **Poseidon2's Z0 arm is read once**; the final tree's cell is read three times across jobs
  10 and 12.

### 1.3 What each tier and gate is read from

A ratio is the median of the per-repetition ratios inside one job with `tools/bench_stats.py`'s
paired bootstrap. A sample is an attempt that completed and that the job's mode did not flag.

| Tier or gate (plan §6, §7) | Read | Rule |
|---|---|---|
| **Workers pay at 32** | `zeebra-f` at 32 over `zeebra-f` at 8, jobs 5, 6, 10 and 12 | the paired median at most 0.60 on each of the seven workstation rows |
| **S32 table** | the same, with `grobx-gb` and `msolve-gb` at 32 over 8 beside it | reported; a comparand cell not read here is quoted from package A and marked |
| **W at 32 against 32** | `zeebra-f` over each comparand at 32, paired inside a job | reported for every row; scored on the two planted rows only |
| **Level at 32** | job 1: `zeebra-f` ÷ `grobx-gb` at 32, nine pairs a row | the paired median at most 1.25 on both planted MQ-20 rows. The interval is published; if it holds 1.25 the tier is reported as *met on the median, not separated from the bar* |
| | "no panel row worse than at Z0" | `zeebra-f` ÷ `zeebra-z0` at 32 workers at most 1.02 (the guard's bound) on every panel row: the comparand is one binary on both sides, so the row's standing against it moves with this ratio |
| | the held-out seed (job 4) | reported beside the tier as its confirmation; the tier's wording names the two development rows, and they score it |
| **Remainder halved** | job 2: `remainder_ns` of `zeebra-f-stages` ÷ `zeebra-z0-stages` at 32 | the paired median at most 0.50 on both rows |
| **Guards** (1.02× of Z0) | jobs 7 and 8 at 1 and 8 workers; the four one-worker panel cells of job 9 | a cell's paired median at most 1.02. A cell over it on three pairs is reported as *not shown to hold*, and is not re-read |
| **Memory gate** (1.10× of Z0's peak) | every cell that holds both binaries | **the median of the paired peak ratios**, the owner's reading; the largest attempt's ratio is published beside it |
| **L's 8-worker cell** | job 3, nine pairs | by median against 1.10. Above it, the report says so at its head and an owner-action issue is filed; the flip is not reverted here |
| **Digests** | every row | the final tree's digest equals Z0's in the same job, and package A's record where Z0 is not run beside it |
| **Frontier tiers** | package F's table ([`m43-f-frontier.md`](m43-f-frontier.md) §2) against M42 §13.7 | counted, not re-run |

A cell that is not read is reported as *not read*. Nothing is estimated.

### 1.4 Budget and what gives way first

- **6 bench-session hours of child wall, hard** (plan §8), summed over every attempt whether it
  completes or not. Each job has its own aggregate cap (estimate plus one attempt's cap, which
  the journal charges ahead) and none is longer than two hours.
- **The milestone's 2-hour reserve is declared as a reserve and is not planned into**: it is
  drawn only to re-run a job lost to the harness and not to the solver (a refused start, a
  binary or input mismatch), once, with both runs kept and charged.
- **What gives way first**, if the hours run short: job 13, then job 12 (Poseidon2's cell stays
  a single read, as at Z0), then job 11 (those comparand cells are quoted from Z0), then job
  8's repetitions (three to one), then job 4. Jobs 1, 2, 3, 5, 6 and 7 are not cut.
- **Not read by this package, by declaration:**
  - M42's P rows against their frozen baseline and the conversion rows (Katsura-13 to -15,
    Feistel-MiMC 9 rounds). Issue #1911 lists them. No package of M43 changed a conversion or
    point-task default (V is rejected), the two need M42's pipeline arms and its comparand
    pipeline, and they do not fit beside a nine-pair level read in six hours. They are reported
    as not read, with M42's figures quoted as M42's.
  - The panel at 56 workers (X not qualified), bilinear 8×8 at BabyBear and MinRank d=3 q=9 as
    scaling rows (no 32 ÷ 8 fits a session; `m43-a-z0.md` §1.2), msolve on MQ-14, Poseidon2 at
    one worker, the regret table (R's read stands) and every frontier rung.
- **Builds and tests come first.** The suites of §1.5 finish before the first job is submitted;
  nothing is compiled by this session while a job runs.

### 1.6 Amendments

An amendment is committed before the job it governs.

- **A1, after job 1 (2026-12-14 20:40 UTC): grobx's 32-worker cell reads slower here than at
  Z0, so one diagnostic job is added and both readings of the level tier are published.** In
  job 1 (publication mode, the other CPUs idle) grobx's own clock at 32 workers is 13.4 s on
  planted MQ-20 at 2³¹ − 1 and 10.6 s at GF(31), nine attempts each inside 11.8–13.4 s and
  10.1–10.9 s. Package A read the same binary on the same inputs at 7.8 s and 5.6 s (three
  attempts, dev mode, load on the other CPUs between 5 and 37). `zeebra-z0` reads the same in
  both sessions (12.7 s and 19.5 s here, 13.1 s and 20.3 s there), so the difference is grobx's.
  - **The tier is scored on the reading less favourable to Zeebra.** §1.3's paired figure is
    published as declared. Beside it, `zeebra-f`'s median is divided by package A's grobx
    median at Z0, across sessions, and the tier is *met* only if both are at most 1.25.
  - **`grobx-mode`**: `grobx-gb` alone at 32 workers on the two rows, three repetitions, in
    **dev mode**, about two minutes of child wall. It says whether the mode moves grobx's cell.
    It is scored nowhere.
  - The same two readings are published for every W cell against grobx at 32 workers.

### 1.5 The merged tree's tests

Three flips landed in sequence with PR CI behind each. On the final tree, before any timing:
the coverage assertion of `docs/guide/development.md` (*Testing the merged result*) with
`ZEEBRA_REQUIRE_MSOLVE=1`, the ignored live comparand tests (`grobner::external::` and
`tests/external_comparands.rs`), `cargo test --release` on the runner's two examples, the
optimized suite and the equality corpus. The research feature sets are the nightly's; the last
nightly, on `077b4248`, holds all three flips and is green.

## 2. The read

Every figure is in [`research/1911-integration/tables.md`](../../research/1911-integration/tables.md),
generated from the records. All jobs ran in publication mode but the diagnostic of A1; no
attempt was flagged. Intervals are 95% paired-bootstrap intervals; one over three pairs
understates the spread.

### 2.1 Level at 32 workers

Zeebra's final tree over grobx, 32 workers against 32, paired by repetition inside one job.

| Row | Pairs | Final (s) | grobx here (s) | Final ÷ grobx, paired | Z0 ÷ grobx, paired | Final ÷ package A's grobx cell |
|---|--:|--:|--:|---|---|--:|
| planted MQ-20 at 2³¹ − 1 | 9 | 7.84 | 13.36 | 0.592 [0.577, 0.632] | 0.952 [0.939, 1.022] | 1.00 |
| planted MQ-20 at GF(31) | 9 | 5.26 | 10.59 | 0.491 [0.483, 0.526] | 1.832 [1.791, 1.935] | 0.93 |
| held-out seed 1020 at GF(31) | 9 | 5.29 | 10.57 | 0.497 [0.437, 0.520] | 1.846 [1.605, 1.869] | not read at Z0 |

- **The bar is 1.25 and both rows are under it on both readings** (A1): 0.59 and 0.49 paired in
  this session, 1.00 and 0.93 against the grobx medians package A read at Z0 (7.84 s and
  5.63 s, three attempts, dev mode). Neither interval holds 1.25. The last column divides
  medians across sessions and has no interval.
- **grobx's 32-worker cell is not stable across sessions.** Its 8-worker cells read within 1%
  of package A's on all four MQ rows (8.59 against 8.62 s, 14.61 against 14.66 s, 28.74
  against 28.66 s, 44.28 against 43.96 s). At 32 workers the two planted rows read 13.2–13.4 s
  and 10.4–10.6 s in three jobs here, publication and dev mode alike (A1's diagnostic: 13.17 s
  and 10.87 s), against 7.84 s and 5.63 s in package A's job, which ran with a load of 4 to 10
  on the other CPUs where this session's was under 1.5. The cause was not found. The paired
  figure therefore flatters Zeebra by up to 1.9× on these rows and is not quoted alone.
- **The held-out seed confirms the GF(31) row** against Z0: 0.273 [0.269, 0.278] of Z0's call,
  where the development seed reads 0.270.

### 2.2 The remainder at 32 workers

| Row | Pairs | Remainder, Z0 (s) | Remainder, final (s) | Final ÷ Z0 | Call, final ÷ Z0 (staged arms) |
|---|--:|--:|--:|---|---|
| planted MQ-20 at 2³¹ − 1 | 3 | 6.18 | 1.12 | 0.181 [0.178, 0.182] | 0.614 [0.595, 0.616] |
| planted MQ-20 at GF(31) | 3 | 6.18 | 1.10 | 0.179 [0.175, 0.183] | 0.274 [0.269, 0.276] |

The criteria stage holds the gain: 5.28–5.29 s at Z0 and 0.55–0.56 s here. At GF(31)
elimination falls from 13.36 s to 4.02 s as well, which is L's lane.

### 2.3 L's memory cell

Planted MQ-20 at GF(31), 8 workers, nine pairs (job 4). Peak of the attempt's cgroup.

| | Attempts, MiB | Median |
|---|---|--:|
| Z0 | 709, 711 × 8 | 711 |
| final tree | 689, 691, 691, 692, 715, 716, 743, 769, 794 | 715 |

- **By median the cell is inside the gate**: the median of the nine paired ratios is 1.006
  against 1.10. With the three pairs of the panel job it is 1.026 on twelve.
- **By the largest attempt it is not**: 794 MiB is 1.117 of Z0's cell. Three of nine attempts
  are over 1.03 and one is over 1.10. The final tree's peak varies by 15% between attempts of
  one input where Z0's varies by 0.3%.
- The call on the same pairs is 0.224 [0.224, 0.225] of Z0's.

### 2.4 Guards

M40's 24 guard rows, final ÷ Z0, three pairs a cell (jobs 8 and 9; `tables.md` §6).

| Rows | Workers | Cells | Call, final ÷ Z0: range of cell medians | Over 1.02 | Peak: largest median ratio |
|---|--:|--:|---|--:|--:|
| 13 at BabyBear | 1 | 13 | 0.958–1.002 | 0 | 1.007 |
| | 8 | 13 | 0.537–0.958 | 0 | 1.005 |
| 11 at 2⁶⁴ − 59 | 1 | 11 | 0.993–1.005 | 0 | 1.003 |
| | 8 | 11 | 0.671–0.993 | 0 | 1.003 |

- **All 48 cells hold.** The largest median is 1.005 (Noon-9 at 2⁶⁴ − 59, one worker). One
  one-worker cell has a pair past 1.02 (Noon-10 at BabyBear, 1.047): one attempt of three, on
  a cell whose median is 0.992.
- **At 8 workers every row is faster than at Z0**, by up to 1.86× (Chandrasekhar-14 at
  BabyBear, 0.537): K's team for the pair loop reaches the guard rows too.
- No guard cell's peak is over 1.02 of Z0's on its largest attempt.
