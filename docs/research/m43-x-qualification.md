# M43 X: qualifying the 56-worker arm on seven CCDs (#1795)

**Verdict:** pending
**Status:** M43 package X, bench-host stage. §1 was committed and pushed before any attempt; the read follows it. The laptop stage is PR #1914 (the arm's manifest keys, `run.park`, and its flagging test); the gate is [`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §6, *X's qualification*.
**Measured at:** Zeebra `14778157` (`main`, `147781572645acb2bae3fbae5f5ed82fff2b5e41`), `--release` (thin LTO, 16 codegen units), `CARGO_INCREMENTAL=0`, features `research-sigf4`, `m34_matrix` SHA-256 `09d8782a15781e672dd7a5d0d9c8f94d5b9cf3e00a1e212f65fc675833668887`, built from `git archive` into an empty target directory. Threadripper PRO 5995WX (64 cores in 8 CCDs, 502 GB), `tools/bench-job` in publication mode, CPUs 0-55 with the SMT siblings idle and every other process parked on CCD 7.
**Records:** [`research/1795-x-qualification/`](../../research/1795-x-qualification/README.md).
**Issue:** #1795 (the cause of the 64-worker flags is on #1762).

## 1. Declared before the read

### 1.1 Row, arms, attempts

- **Row:** `mq-full-14-s0@m31`, the dense MQ control of the campaign manifest (14 quadrics in 14 variables at 2³¹ − 1, `T-GB`, tier `discovery`). It is the row the guide's command for this arm names (`docs/guide/benchmarking.md`, *The 56-worker arm*).
- **Arm:** the dispatcher (`m34_matrix --engine adaptive` under the tier's flags and limits: 1,740 s solver wall, 64 GiB RSS ceiling, 68 GiB cgroup). One binary, built at the commit in the header; nothing is forced and no stage clock is on.
- **Worker counts, in one job:** 56 (CPUs 0-55, CCDs 0-6) and, as the reference cell, 32 (CPUs 0-31, CCDs 0-3). Both are whole CCDs with the SMT siblings idle.
- **Attempts:** three repetitions, so three attempts at 56 and three at 32, in the plan order of `bench-job`. One seed.
- **Session:** exactly the arm #1914 built. The manifest is `campaign_manifest.py arms --workers 32,56 --cpus 0-63,120-127 --park 56-63,120-127` with `mode` set to `publication`, three repetitions and a 600 s mode wait. Its `run.session` is `whole-box` with `run.park` naming CCD 7 (CPUs 56-63 and 120-127): seven CCDs are reserved and the eighth is left to every other session. It is not a reservation of all eight CCDs, and `bench-reserve.sh reserve --whole-box` is not called by hand: `bench-job run` is its only caller, inside a declared window announced on tracker #1912.

### 1.2 What counts as flagged

A 56-worker attempt is **flagged** when any of these holds:

- its `contamination.verdict.contaminated` is true under the publication rules as they stand at the header's commit (a compiler or a CI runner process, another benchlock owner, a reserved sibling over 5% busy, foreign time on the bench CPUs, a clock off its group's session median, `rest_load` of 4 or more on the park);
- its verdict is `null` (a snapshot could not be read), or the session is void;
- it did not complete (`ok`) with a basis digest.

No rule is changed, relaxed or re-judged for this read.

### 1.3 The gate

Plan §6: three attempts of one panel row at 56 workers, none flagged, with the spread of the 32-worker cell or less. Read as:

1. **Three unflagged 56-worker attempts** in one job.
2. **Digest:** every attempt's basis digest is the same, at 56 as at 32.
3. **Spread:** (max − min) ÷ median of the three 56-worker process walls is no wider than the same figure over the 32-worker cell's unflagged attempts.

The verdict is *qualified* when all three hold. Each part is reported separately. With three attempts a cell the spread comparison is coarse, and the note says by how much it passed or failed.

**Reported as observations, not gated and not a speed claim:** the 56 ÷ 32 wall ratio paired by repetition (three pairs, where nine are needed for a claim), each cell's peak memory (the solver's `wait4` peak and the attempt cgroup's), each 56-worker attempt's `rest_load` (the parked CCD's busy-CPU equivalents), each attempt's mode wait, and whether the session parked and released cleanly.

### 1.4 Estimate, cap, and what gives way first

- **Estimate:** the row took 94 s at 8 workers in M41's Z0. At 32 and 56 workers an attempt is expected to take under 100 s, so six attempts are about 10 minutes of child wall, and the session about 15 minutes with snapshots.
- **Cap:** the job's aggregate wall is 3,600 s of child wall, charged ahead by one attempt's cap (1,860 s). Package X's budget is 3 bench-session hours of child wall, hard; this stage may use at most 1.
- **Window:** 60 minutes at most, because an attempt does not start unless its full cap fits before the window's end. It is cleared as soon as the job ends.
- **Mode wait:** 600 s for the whole run. The session holds seven CCDs while it waits, so it does not wait long.
- **A flag from outside load** (a compiler, a runner, `rest_load`, foreign time on a bench CPU or a sibling that the job's own processes do not explain): one corrective re-run, a second job of the same manifest, inside the budget. The arm then qualifies on the second job alone, and both jobs are reported. After that the verdict is *not qualified: insufficient quiet attempts* (defer). There is no third job.
- **A flag the arm causes itself** (the harness on a worker's sibling, the job's own load read as foreign, the clock rule on an undisturbed session) is a finding about the arm: *not qualified*, with the reason, and no re-run.
- **What gives way first:** the corrective re-run, then the 32-worker pairs of the ratio. The three 56-worker attempts and their flags are the last thing dropped; without them the verdict is *defer*.
