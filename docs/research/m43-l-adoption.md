# M43 L: the pinned adoption read of the small-prime lane's default (#1843, #1840)

**Verdict:** pending: declared, not yet read.
**Status:** M43 package L, bench-host stage, 2026-12-12. The switch and its development read are in [`1843-small-lane-default-switch.md`](1843-small-lane-default-switch.md); this note is the read its §6 asks for, against the gate in [`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §6.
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

Arms: `z0` (no flag), `rule` (`--lane16 --lane16-min-reuse 4`), `rule+ir` (the rule and `--interreduction-lane`), `ir` (`--interreduction-lane` alone), `never` (`--lane16 --lane16-min-reuse 4000000`: the lane on and no batch admitted, which places Noon-7's cost).

| Job | Rows | Workers | Arms | Repetitions | Estimate |
|---|---|---|---|--:|--:|
| `l-noon-w1` | Noon-6, -7, -8, -9 at GF(32003); Noon-7, -8 at GF(7681) | 1 | `z0`, `rule`, `never`, `ir`, `rule+ir` | 15 | 15 min |
| `l-noon-mw` | the same six | 8, 32 | `z0`, `rule`, `ir` | 5 | 8 min |
| `l-gf31-w1` | `mq-dense-20-s20@gf31` | 1 | `z0`, `rule`, `rule+ir` | 3 | 27 min |
| `l-minrank-w1` | MinRank d=3 q=8 at GF(32003) | 1 | `z0`, `rule`, `rule+ir` | 3 | 30 min |
| `l-targets-mw` | both target rows | 8, 32 | `z0`, `rule`, `rule+ir` | 3 | 13 min |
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

3 bench-session hours of child wall for L (5 with package K, hard), in jobs of at most about 50 minutes, each with an aggregate cap. The estimates above sum to about 1.9 hours. The jobs run in the table's order. If the hours run short: the 16-worker cells of K, then #1840's arm (`ir`, `rule+ir`), then the guards fall back to the sample. At the cap the read stops, and insufficient evidence is *defer*.

## 2. Results

Not yet read.
