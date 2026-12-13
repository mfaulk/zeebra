# M43 L: the pinned adoption read of the small-prime lane's default (#1843, #1840)

**Verdict:** adopted: the small-prime lane on by default under the reuse rule (`SMALL_PRIME_LANE_BY_DEFAULT = true`). With the rule on, the one-worker call is 0.218 of Z0's on planted MQ-20 at GF(31) and 0.210 on MinRank d=3 q=8 (bar 0.30; package A's proposed 0.25 is met too), no Noon row is slower than 1.013× and no M40 guard row slower than 1.009×, and every digest is Z0's. One cell is over the memory gate's 1.10 on its largest attempt (GF(31) at 8 workers, 1.15, about 0.1 GiB; median 1.08). #1840's interreduction lane is rejected as a default: 1.03–1.06 on every Noon row at one worker.
**Status:** M43 package L, bench-host stage, read done 2026-12-13. The switch and its development read are in [`1843-small-lane-default-switch.md`](1843-small-lane-default-switch.md); this note is the read its §6 asks for, against the gate in [`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §6.
**Measured at:** Zeebra `9b61b171` (Z0, tag `measured/1908-z0`), `--release`, package A's frozen `m34_matrix` (SHA-256 `61f7bcd6…`): every arm is that one binary under other flags. Threadripper PRO 5995WX (64 cores, 502 GB), CCDs 1–4 reserved (CPUs 8–39), every cell a `tools/bench-job` attempt on whole CCDs with the SMT siblings idle. The mode of each job is in the records' §0.
**Records:** [`research/1843-l-adoption/`](../../research/1843-l-adoption/README.md).
**Issue:** #1843, with #1840's interreduction lane as its own arm.

## 1. Declared before the read

### 1.1 What is read, and with which binary

- **The candidate is a flag of Z0's binary.** `m34_matrix --engine adaptive --lane16 --lane16-min-reuse 4` sets `F4Lanes::small_prime_lane = true` and `SignatureTuning::small_prime_lane_min_reuse = 4` and nothing else (`examples/m34_matrix.rs` at Z0, the `shared` options). Those are the two values `SignatureTuning::small_prime_lane_defaults(true)` gives, and the dispatcher copies both to the signature engine, so the arm is what `SMALL_PRIME_LANE_BY_DEFAULT = true` would ship on the dispatched route. No candidate is built.
- **#1840's lane is a third arm**, `--interreduction-lane` (`SignatureTuning::interreduction_lane`), read by itself and with the rule, and given its own verdict.
- **`main` since Z0.** The flip lands on `main`, which has moved since Z0 (`git diff --stat 9b61b171 origin/main -- src/`). Nothing there reaches the lane's admission or the signature route's batches: #1792's byte lane is offered by no dispatcher, #1936 and #1937 are conventional F4's pair update and reducer search, and #1999 adds an off-by-default dispatch rule.
- **Limits and command line** are package A's for each row (the discovery tier's flags on the panel rows, the guard jobs' on the guards and on Noon), through `research/1805-r-adoption/adoption_manifest.py`.

### 1.2 Rows, arms, repetitions

Arms: `z0` (no flag), `rule` (`--lane16 --lane16-min-reuse 4`), `rule-ir` (the rule and `--interreduction-lane`), `ir` (`--interreduction-lane` alone), `never` (`--lane16 --lane16-min-reuse 4000000`: the lane on and no batch admitted, which places Noon-7's cost).

| Job | Rows | Workers | Arms | Repetitions | Estimate |
|---|---|---|---|--:|--:|
| `l-noon-w1` | Noon-6, -7, -8, -9 at GF(32003); Noon-7, -8 at GF(7681) | 1 | `z0`, `rule`, `never`, `ir`, `rule-ir` | 15 | 15 min |
| `l-noon-mw` | the same six | 8, 32 | `z0`, `rule`, `ir` | 5 | 8 min |
| `l-gf31-w1` | `mq-dense-20-s20@gf31` | 1 | `z0`, `rule`, `rule-ir` | 3 | 27 min |
| `l-minrank-w1` | MinRank d=3 q=8 at GF(32003) | 1 | `z0`, `rule`, `rule-ir` | 3 | 30 min |
| `l-targets-mw` | both target rows | 8, 32 | `z0`, `rule`, `rule-ir` | 3 | 13 min |
| `l-guards-w1` | M40's 24 guard rows (13 at BabyBear, 11 at 2⁶⁴ − 59) | 1 | `z0`, `rule`; on three rows the forced signature route's counters, with and without the rule | 3 | 22 min |

- **Noon has nine pairs and more.** The development read left Noon-7 at 1.02–1.03 with the cause not found. Fifteen repetitions at one worker give at least nine clean pairs a row after any flagged attempt; the calls are 5 ms to 1 s. The Noon inputs are Z0's generator's rows, written as `research/1843-small-prime-lane-rule/run.py inputs` writes them (`noon_base.py`).
- **Three pairs on the two target rows at one worker.** One pair costs 9 to 10 minutes (Z0's cells are 379 s and 438 s). The bar is 0.30 and the development read was 0.20–0.22, so three pairs are read against the bar and are no speed claim. Package A's own one-worker cells are a second denominator from another session.
- **The guards are at fields the lane cannot reach.** `LaneOptions::for_field` consults the small lane's switch only when the modulus is at most `MAX_LANE_PRIME` = 46,337; BabyBear and 2⁶⁴ − 59 take the 31-bit and 64-bit lanes' branches, where the switch is not read. That is shown by source and by counter (`lane_batches` of the forced signature route on three rows, with and without the rule), and timed: all 24 rows at one worker, three pairs, because the whole set costs 20 minutes. If the hours run short it falls back to five pairs on a sample of three (`eco-14@babybear`, `katsura-13@w59`, `noon-10@w59`; job `l-guards-sample`).
- **Mode.** Publication mode if its start conditions hold at submit; otherwise dev mode on the reserved CCDs, labelled *pinned beside other sessions*. A ratio is paired by repetition inside one job, arms rotated.

### 1.3 The gate, and how each part is judged

Plan §6: with the rule on, no M40 guard row and no Noon row slower than 1.02× of Z0, every digest unchanged, and the one-worker call on planted MQ-20 at GF(31) and MinRank q = 8 at most 0.30 of Z0's. Package A proposed 0.25 in place of 0.30 (`m43-a-z0.md` §6, #1997); 0.30 is the bar that applies until the owner accepts the other, and both are reported.

- A row is **slower than 1.02×** when the median of its paired ratios is above 1.02. A row whose median is at or under 1.02 and whose interval reaches past it is reported as such.
- The memory gate of plan §6 (peak at most 1.10× of Z0's cell) is read on every cell from the attempt cgroup's peak.
- **#1840's lane** passes its own reading if no Noon row and no target row is slower than 1.02× with it on, alone or with the rule. Its default is not part of L's flip either way.
- A gate that fails is a reject: no flip.

### 1.4 Budget and what gives way first

3 bench-session hours of child wall for L (5 with package K, hard), in jobs of at most about 50 minutes, each with an aggregate cap. The estimates above sum to about 1.9 hours. The jobs run in the table's order. If the hours run short: the 16-worker cells of K, then #1840's arm (`ir`, `rule-ir`), then the guards fall back to the sample. At the cap the read stops, and insufficient evidence is *defer*.

## 2. The read

Seven jobs, 867 attempts, all complete, 2 flagged (both `rest load ≥ 4` in publication mode, on Noon), 2.06 hours of child wall. Full tables: [`research/1843-l-adoption/tables.md`](../../research/1843-l-adoption/tables.md).

- **The one-worker jobs ran in publication mode**: Noon, both target rows and the guards.
- **The 8- and 32-worker cells are dev mode, pinned beside other sessions.** Publication mode's start condition reads the machine's `load1`, which holds the job's own 8 and 32 workers, so `l-targets-mw` waited between attempts and stopped `mode-refused` after 21 of 36 cells. Those 21 are kept; the job was run again whole in dev mode (`1b927d119bc7`) and the two are pooled, each pair inside its own job. `l-noon-mw` completed in publication mode because its calls are under a second.
- Every ratio below is the median of the per-repetition ratios to `z0` inside a job, with the paired bootstrap's 95% interval. Fewer than nine pairs is a read against the gate's bound and no speed claim.

### 2.1 The two target rows

| Row | Workers | `z0` (s) | `rule` (s) | `rule ÷ z0` | Pairs | `rule-ir ÷ z0` |
|---|--:|--:|--:|---|--:|---|
| `mq-dense-20-s20@gf31` | 1 | 372.26 | 81.02 | **0.218** [0.217, 0.218] | 3 | 0.218 |
| | 8 | 56.25 | 17.22 | 0.306 [0.305, 0.307] | 5 | 0.306 |
| | 32 | 19.40 | 9.97 | 0.514 [0.508, 0.533] | 5 | 0.521 |
| MinRank d=3 q=8, GF(32003) | 1 | 437.31 | 91.96 | **0.210** [0.210, 0.210] | 3 | 0.159 |
| | 8 | 62.83 | 18.53 | 0.295 [0.295, 0.295] | 5 | 0.245 |
| | 32 | 18.77 | 9.69 | 0.517 [0.506, 0.521] | 4 | 0.483 |

- **Both one-worker ratios are under 0.30, and under the 0.25 package A proposed.** Against package A's own one-worker cells (379.1 s and 438.2 s, another session) they are 0.214 and 0.210.
- **The gain shrinks with the worker count**, to about half the call at 32 workers: the lane divides elimination, and what is left at 32 is the serial remainder.

### 2.2 Noon

`rule ÷ z0`, and the lane on with no batch admitted (`never ÷ z0`), at one worker; 15 pairs a cell (14 where an attempt was flagged).

| Row | `z0` (s) | `rule ÷ z0` | `never ÷ z0` | `rule ÷ z0` at 8 | at 32 |
|---|--:|---|---|--:|--:|
| Noon-6, GF(32003) | 0.0049 | 0.994 [0.990, 0.995] | 0.991 | 0.986 | 0.980 |
| Noon-7, GF(32003) | 0.0256 | 0.995 [0.994, 0.996] | 0.995 | 0.995 | 0.989 |
| Noon-8, GF(32003) | 0.135 | 0.998 [0.992, 1.002] | 0.998 | 1.011 | 1.005 |
| Noon-9, GF(32003) | 0.848 | 1.013 [1.011, 1.032] | 1.013 | 0.994 | 0.997 |
| Noon-7, GF(7681) | 0.0255 | 1.010 [1.008, 1.012] | 1.011 | 0.998 | 0.970 |
| Noon-8, GF(7681) | 0.134 | 0.992 [0.987, 1.000] | 0.995 | 0.993 | 0.986 |

- **No Noon row is slower than 1.02×.** The largest medians are Noon-9 at GF(32003), 1.013, whose interval reaches 1.032, and Noon-7 at GF(7681), 1.010. The 8- and 32-worker columns are five pairs each.
- **Noon-7 at GF(32003), which the development read left at 1.02–1.03, reads 0.995** over 15 pinned pairs, every pair between 0.990 and 1.011. The development figure was the unpinned machine.
- **What cost there is belongs to having the lane on, not to the rule's choices**: `never`, which admits no batch, reads the same as `rule` on every row (within 0.003).

### 2.3 M40's guard rows

All 24 rows at one worker, three pairs each, publication mode: `rule ÷ z0` between **0.989** (`katsura-12@babybear`) and **1.009** (`gen-chandrasekhar-h-11@babybear`); the median over rows is 0.999. No row is over 1.02 and no row's interval reaches it but `eco-12@babybear` (1.009, pairs 0.992–1.034, a 0.6 s call) and `noon-9@w59` (1.003, pairs 0.995–1.045).

The lane is never admitted there: on the forced signature route `lane_batches` is the same with and without the rule on the three counted rows (17 of 27 batches on `eco-13@babybear`, which are the 31-bit lane's; 0 of 12 and 0 of 17 on `katsura-12@w59` and `noon-9@w59`), as §1.2's reading of `LaneOptions::for_field` says.

### 2.4 Memory and digests

- **Digests.** 32 rows completed an attempt, and each returned one basis digest from every arm at every count.
- **Peak memory** (the attempt cgroup's; the solver's peak RSS where a job set no cgroup limit), `rule ÷ z0` paired: 1.00–1.01 on the guard rows and on MinRank at every count, 0.99–1.01 on Noon at one worker (0.94–1.07 at 8 and 32 workers, on peaks of 15 to 300 MiB that move by attempt on both arms); on the GF(31) row 1.004 at one worker, 1.006 at 32 and **1.079 at 8 workers**.
- **That one cell does not clear the memory gate on its largest attempt.** At 8 workers `z0` peaks at 709–711 MiB on all five attempts and `rule` at 715, 765, 767, 793 and 819 MiB: the median ratio is 1.08 and the largest attempt is 1.15 of Z0's cell (1.14 of package A's 0.70 GiB). It is about 0.1 GiB and moves from attempt to attempt, which the field route's peak does not. Plan §6 lists the memory gate among those carried over and does not name it in L's adoption; read as M42 read it, largest attempt over largest, this cell is outside 1.10. It is reported here and in the flip's pull request for the owner to weigh.

## 3. #1840's interreduction lane

`--interreduction-lane` alone (`ir`) and with the rule (`rule-ir`), one worker:

| Row | `ir ÷ z0` | `rule-ir ÷ z0` | `rule-ir ÷ rule` |
|---|---|---|---|
| Noon-6, GF(32003) | 1.036 [1.032, 1.038] | 1.037 | – |
| Noon-7, GF(32003) | 1.030 [1.028, 1.033] | 1.033 | – |
| Noon-8, GF(32003) | 1.047 [1.044, 1.054] | 1.046 | – |
| Noon-9, GF(32003) | 1.046 [1.043, 1.051] | 1.048 | – |
| Noon-7, GF(7681) | 1.051 [1.050, 1.053] | 1.034 | – |
| Noon-8, GF(7681) | 1.062 [1.052, 1.070] | 1.056 | – |
| `mq-dense-20-s20@gf31` | – | 0.218 | 1.001 [1.000, 1.004] |
| MinRank d=3 q=8 | – | 0.159 | 0.756 [0.754, 0.758] |

- **Rejected as a default.** Every Noon row is 3–6% slower with it at one worker, on 14 or 15 pairs with intervals wholly above 1.02. At 8 and 32 workers the Noon medians are 0.97–1.04 on five pairs.
- **It is worth having where it pays**: MinRank goes from 0.210 to 0.159 of Z0 at one worker (0.83 of the rule at 8 workers, 0.94 at 32), and planted MQ at GF(31) does not move. An admission rule of its own, as the batches' lane has, is what would make it a default; that is not this package's.

## 4. Verdict

- **The rule: adopted.** Every part of L's adoption gate holds (§2.1–§2.3, digests in §2.4), against 0.30 and against 0.25. The flip is one line, `SMALL_PRIME_LANE_BY_DEFAULT = true`, in its own pull request.
- **Open for the owner:** the 8-worker peak on the GF(31) row (§2.4).
- **#1840's lane: rejected as a default**, kept as a switch (§3).

## 5. Limits of this read

- Three pairs on the two target rows at one worker and on each guard row; four or five at 8 and 32 workers. None is a speed claim.
- The 8- and 32-worker target cells are dev mode, pinned beside other sessions (load on the other CPUs 1–13); the ratios are paired inside a job.
- Not read: 16 workers; the guards at 8 workers (the lane cannot be admitted there at any count); a held-out seed of the GF(31) row.
- The candidate is a flag of Z0's binary, not a build of the flipped tree. The flip's pull request, #2059, runs the equality corpus on the flipped tree.

