# M43 K: the pinned adoption read of the pair loop's team (#1874)

**Verdict:** pending: declared, not yet read.
**Status:** M43 package K, bench-host stage, 2026-12-12. The laptop stage is [`1874-pairs-team-compaction-count.md`](1874-pairs-team-compaction-count.md); this note is the read its §7 asks for, against the gate in [`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §6.
**Measured at:** Zeebra `9b61b171` (Z0, tag `measured/1908-z0`), `--release`, package A's frozen `m34_matrix` (SHA-256 `61f7bcd6…`): every arm is that one binary under other flags. Threadripper PRO 5995WX (64 cores, 502 GB), CCDs 1–4 reserved (CPUs 8–39), every cell a `tools/bench-job` attempt on whole CCDs with the SMT siblings idle. The mode of each job is in the records' §0.
**Records:** [`research/1874-k-adoption/`](../../research/1874-k-adoption/README.md).
**Issue:** #1874. It is read after package L ([`m43-l-adoption.md`](m43-l-adoption.md)), whose verdict decides how the GF(31) row is read.

## 1. Declared before the read

### 1.1 What is read, and with which binary

- **The candidate is a flag of Z0's binary.** `m34_matrix --engine adaptive --pairs-team` sets `SignatureTuning::pairs_team = true` on the options the dispatcher hands the signature engine and nothing else (`examples/m34_matrix.rs` at Z0). That is the one line of the flip, `pairs_team: true` in `impl Default for SignatureTuning`. No candidate is built.
- **`main` since Z0** holds no change to the signature route's pair loop, its store or the team (`git diff --stat 9b61b171 origin/main -- src/grobner/sigf4/`: a dispatch rule that is off by default, and the stage split's conventional-F4 half). #1936's `pairs.rs` is conventional F4's pair update.
- **Limits and command line** are package A's for each row, through `research/1805-r-adoption/adoption_manifest.py`; the jobs are named in `research/1843-l-adoption/plan.py`.

### 1.2 Rows, arms, repetitions

Arms: `z0` (no flag), `team` (`--pairs-team`); on the GF(31) row also `lane` (`--lane16 --lane16-min-reuse 4`, L's rule) and `lane+team`. A `-stages` arm adds `--stages`: it attributes time and is paired only with the other staged arm.

| Job | Rows | Workers | Arms | Repetitions | Estimate |
|---|---|---|---|--:|--:|
| `k-w32` | `bilinear-4x12-s1@babybear`, `mq-dense-20-s20@m31`, `mq-dense-20-s20@gf31` | 32 | `z0`, `team`; at GF(31) also `lane`, `lane+team` | 9 | 21 min |
| `k-stages-w32` | the two planted MQ-20 rows | 32 | `z0-stages`, `team-stages`; at GF(31) also `lane-stages`, `lane+team-stages` | 3 | 5 min |
| `k-w8` | the six panel rows on the signature route | 8 | as `k-w32` | 3 | 27 min |
| `k-w16` | the same six | 16 | as `k-w32` | 3 | 17 min |
| `k-guards-w1` | `eco-14@babybear`, `katsura-13@w59`, `noon-10@w59`; staged on `eco-13@babybear` | 1 | `z0`, `team` | 3 | 6 min |

- **Nine pairs at 32 workers**, the count the speed-claim rule asks of a ratio read against a bar.
- **The GF(31) row is read both ways** in the same job: with the lane off (`team ÷ z0`) and on (`lane+team ÷ lane`). The one that counts for the gate is the one L's verdict leaves as the default; the other is reported.
- **The panel's seventh row, Poseidon2 R_P = 3, is not timed.** It takes conventional F4 (`Shipping(SparseHighDegree)` at Z0), which has no signature pair loop, and the dispatcher's choice does not read the switch.
- **At one worker the switch is not read**: `Engine::pairs_on_team` is `pairs_team && workers > 1`, and `test_pairs_team_is_off_by_default_and_ignored_at_one_worker` holds it. So the one-worker guard is a control of two arms that run the same code. It is timed on a sample of three of M40's guard rows, and one staged pair shows the team's clock at zero.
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

## 2. Results

Not yet read.
