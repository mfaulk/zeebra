# M43 X: qualifying the 56-worker arm on seven CCDs (#1795)

**Verdict:** rejected: the 56-worker arm is not qualified, on the spread clause, after the package's one corrective iteration. In nine pairs all nine 56-worker attempts are unflagged in publication mode and all eighteen attempts share one basis digest, but the spread of the 56-worker process walls is 7.17% against the 32-worker cell's 2.13% (10.36% against 3.58% on the solver call). The initial read of three pairs failed the same clause at 3.28% against 3.07%. The arm does what it was built for (no flag, where every 64-worker attempt had one); what fails is run-to-run spread on this row. This is final for package X.
**Status:** M43 package X, bench-host stage, done 2026-12-14: an initial read of three pairs (§1 to §4) and the corrective iteration of nine pairs (§6), each declared and pushed before its attempts (`a702baec`, tag `measured/1795-x-declaration`; `80f73b94`, tag `measured/1795-x-corrective-declaration`). 0.39 of package X's 3 bench hours used. The laptop stage is PR #1914 (the arm's manifest keys, `run.park`, and its flagging test); the gate is [`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §6, *X's qualification*.
**Measured at:** Zeebra `14778157` (`main`, `147781572645acb2bae3fbae5f5ed82fff2b5e41`), `--release` (thin LTO, 16 codegen units), `CARGO_INCREMENTAL=0`, features `research-sigf4`, `m34_matrix` SHA-256 `09d8782a15781e672dd7a5d0d9c8f94d5b9cf3e00a1e212f65fc675833668887`, built from `git archive` into an empty target directory. Threadripper PRO 5995WX (64 cores in 8 CCDs, 502 GB), `tools/bench-job` in publication mode, CPUs 0-55 with the SMT siblings idle and every other process parked on CCD 7.
**Corrective iteration:** §6, run at `main` `262e9bc2` with a rebuilt `m34_matrix` of the same SHA-256. §1 to §5 are left as written after the initial read; §6.3 is the package's verdict.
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

## 2. The session

- **Job** `cf92af6a3f4e`, publication mode, submitted from the manifest of §1.1. The window was declared for 17:53:00Z to 18:53:00Z on 2026-12-14 and announced on #1912 before it opened. The session started at 17:53:06Z and ended at 17:59:48Z; the window was cleared at 18:00:14Z.
- **Parking.** During the first attempt `bench-reserve.sh status` read `mode=whole-box rest=56-63,120-127 app.slice=56-63,120-127`: every fenced slice was on CCD 7. After the job it read `status=released` with `app.slice=0-127`, and no window was declared. Each attempt records `session.park` `56-63,120-127`, and the solver reported its own affinity as `0-31` or `0-55` with a team of 32 or 56.
- **Start conditions.** No attempt waited (1 s each, the check itself). `load1` stood between 4.9 and 10.0 before attempts 2 to 6, which the rule of #2063 read as the job's own: each probe measured 0.41 to 0.74 busy CPUs outside the job, against the bar of 4.
- **Six of six attempts completed**, all on the signature route. The session verdict is 0 contaminated of 6, not void.
- **One clock was sampled.** `perf` returned cycles and no task clock for `cf92af6a3f4e:3:0` (56 workers), so its clock is the sampled one and the clock rule judged it in a group of one. Its other rules were read as for any attempt.
- **Child wall:** 352 s, 0.10 bench-session hours.

## 3. The read

Tables are `research/1795-x-qualification/tables.md`, written by `summarize.py tables`.

| Attempt | Workers | Flagged | Process wall, s | Call, s | Solver peak, GiB | Cgroup peak, GiB | `rest_load` | `load1` | Bench foreign | Worst sibling |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|
| `cf92af6a3f4e:0:0` | 32 | no | 60.58 | 18.71 | 10.54 | 10.57 | 1.01 | 5.53 | 0.25% | 0.26% |
| `cf92af6a3f4e:1:0` | 56 | no | 56.21 | 15.35 | 10.54 | 10.58 | 0.52 | 6.51 | 0.27% | 0.16% |
| `cf92af6a3f4e:2:0` | 32 | no | 60.59 | 18.34 | 10.54 | 10.57 | 0.61 | 5.99 | 0.22% | 0.08% |
| `cf92af6a3f4e:3:0` | 56 | no | 57.66 | 16.05 | 10.54 | 10.58 | 0.67 | 10.88 | 0.27% | 0.12% |
| `cf92af6a3f4e:4:0` | 32 | no | 58.73 | 18.24 | 10.54 | 10.57 | 0.28 | 9.29 | 0.22% | 0.13% |
| `cf92af6a3f4e:5:0` | 56 | no | 58.11 | 16.59 | 10.53 | 10.58 | 0.78 | 7.44 | 0.29% | 0.19% |

*Process wall* is the whole child, which `bench-job` times and the gate reads. *Call* is the basis call inside it (`call_ns`); the 40 to 42 s between them are outside the call at both counts and is not attributed here.

| Workers | Unflagged | Median wall, s | Min–max, s | Spread | Median call, s | Call spread | Digest |
|--:|--:|--:|--:|--:|--:|--:|---|
| 32 | 3 of 3 | 60.58 | 58.73–60.59 | 3.07% | 18.34 | 2.56% | `a9298cc59dc6` |
| 56 | 3 of 3 | 57.66 | 56.21–58.11 | 3.28% | 16.05 | 7.74% | `a9298cc59dc6` |

### 3.1 The gate

| Part (§1.3) | Read | Result |
|---|---|---|
| Three unflagged 56-worker attempts | 3 of 3; no reason and no note on any verdict | pass |
| One digest, at 56 as at 32 | `a9298cc59dc6…` on all six | pass |
| Spread of the 56-worker walls no wider than the 32-worker cell's | 3.28% against 3.07% | **fail**, by 0.21 points |

The spread clause fails as declared, on process walls. It is not a rounding matter that another reading would reverse: on the solver call the 56-worker spread is three times the 32-worker cell's. The three 56-worker attempts slow in order (56.21, 57.66, 58.11 s; calls 15.35, 16.05, 16.59 s; CPU time 564, 585, 620 s), while the 32-worker cell does not drift that way. Three attempts cannot say whether that is a trend of the arm or chance, and no cause is claimed.

### 3.2 What the arm was built to fix, it fixes

- **No flag.** All 27 attempts at 64 workers carried a flag (#1762). None of these three does, under the same rules.
- **`rest_load` is the park's.** 0.52, 0.67 and 0.78 busy-CPU equivalents on CCD 7 at 56 workers (3% to 5% of its 16 threads), against the bar of 4. That is the harness's snapshots and sampler plus every other session, on a quiet afternoon; it answers #1795's open question for this session only, not for a night with builds running.
- **No sibling time and no foreign time.** The worst reserved sibling was 0.19% busy at 56 workers (bar 5%), and foreign time on the bench CPUs 0.27% to 0.29%.
- **No note** of the kind `rest_load unavailable: using load1`: the park gives the rule a non-bench CPU to read.

### 3.3 Observations, not claims

- **56 ÷ 32, paired by repetition:** process wall 0.928, 0.952, 0.989 (median 0.952); call 0.820, 0.875, 0.910 (median 0.875). Three pairs, where a speed claim needs nine on a held-out row. The row keeps about 10 CPUs busy on average at 56 workers (CPU time ÷ wall) and 7.5 at 32, so it is a weak probe of the extra 24 cores.
- **Peak memory:** the solver's peak is 10.54 GiB at both counts (ratio 1.000), the attempt cgroup's 10.57 and 10.58 GiB.
- **Clock:** `perf` reads about 3.0 GHz at 56 workers and 3.5 to 3.6 GHz at 32.

## 4. Verdict

**Not qualified, on the spread clause alone.** The plan's gate (§6) has three parts and the arm passes two. By the declaration of §1.4 this is not a flag from outside load, so no corrective re-run was taken, and package X's remaining 2.90 hours are unspent.

What this leaves for the owner:

1. **Whether the spread clause decides.** Three walls give a spread whose own uncertainty is larger than the 0.21 points it failed by, but the same clause on the solver call fails by a factor of three. A re-read with more attempts a cell (nine pairs take about 20 minutes of window on this row) would say whether the drift at 56 workers is real. That is a new declaration, not a re-run under this one.
2. **Package I's read of the panel at 56** (plan §11.3) is conditional on X qualifying. As read here it does not run.
3. **#1795's work items 3 and 4** (the 32-to-56 read of package C's rows, the restated bar) wait on the same decision, and #1762's question of a 64-worker cell is untouched.

## 5. Reproduce

```sh
C=147781572645acb2bae3fbae5f5ed82fff2b5e41; W=/buildcache/cargo-target/zeebra-1795-x
git archive "$C" | tar -x -C "$W/src"
(cd "$W/src" && RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 CARGO_TARGET_DIR="$W/target" cargo build --release \
  --locked -j24 --features research-sigf4 --example m34_matrix --example sig_f4_study --example m33_qualify)
B="$W/target/release/examples"
tools/campaign_manifest.py arms --row mq-full-14-s0@m31 --matrix "$B/m34_matrix" --commit "$C" \
  --inputs "$W/inputs" --bin "$B" --agent "$(scripts/agent/zb-claim.sh id)" --issue 1795 --budget-s 3600 \
  --workers 32,56 --workers-reason '#1795: the 56-worker arm on seven CCDs' \
  --cpus 0-63,120-127 --park 56-63,120-127 > arms.json
jq '.mode = "publication" | .run.repetitions = 3 | .run.mode_wait_seconds = 600
    | .arms |= map(select(.configuration == "dispatcher"))' arms.json > manifest.json
tools/bench-job window declare --start <start> --end <start + 1 h> --tracker 1912 --note '...'
tools/bench-job submit manifest.json && tools/bench-job run <job id> && tools/bench-job window clear
python3 research/1795-x-qualification/summarize.py extract /buildcache/bench-jobs/<job id> | gzip -9n > runs.jsonl.gz
python3 research/1795-x-qualification/summarize.py tables runs.jsonl.gz
```

The build took 12 min 8 s at `-j24`, over the ten-minute budget of #1462.

## 6. The corrective iteration

Plan §8 gives each package one initial experiment and one corrective iteration. §1 to §4 are the initial experiment. This is the corrective iteration, and it is the last: there is no further job under this package.

### 6.1 Declared before the read

- **Why.** The initial read failed only the spread clause, by 0.21 points on three walls a cell. A spread of three values cannot separate a trend at 56 workers from chance (§4, point 1). Nine attempts a cell can.
- **Row and arm:** unchanged. `mq-full-14-s0@m31`, the dispatcher under the tier's flags and limits, the manifest of §1.1 with `run.repetitions` 9 in place of 3.
- **Binary:** `m34_matrix` built from `git archive` of `main` `262e9bc2e25bbcdb3e86cc86ff20569ff36a8a1b` into an empty target directory, the recipe of §5. Its SHA-256 is `09d8782a15781e672dd7a5d0d9c8f94d5b9cf3e00a1e212f65fc675833668887`, the same bytes as the initial read's: `git diff 14778157 262e9bc2 -- src examples Cargo.toml Cargo.lock` is empty.
- **Attempts:** nine at 32 workers and nine at 56, in one publication-mode job, alternating 32 then 56 inside each repetition. The job has one arm, so `interleave: rotate` has nothing to rotate; the two counts are interleaved by the plan order.
- **Session:** as §1.1: CCDs 0-6 reserved, every other session parked on CCD 7, inside a declared window announced on #1912 before it opens.
- **Flagged** means what §1.2 says. No rule is changed.

**The gate, unchanged in its three parts:**

1. **None flagged:** all nine 56-worker attempts unflagged.
2. **Digest:** one basis digest on every attempt, at 56 as at 32.
3. **Spread:** the spread of the 56-worker cell is no wider than the 32-worker cell's.

**Which clock decides, and how spread is computed.** As in the initial read (§1.3, §3.1): the **process wall** (`process_wall_ns`, the whole child, which `bench-job` times) decides, and spread is **(max − min) ÷ median** over a cell's unflagged attempts. The same figure on the **solver call** (`call_ns`) is reported beside it and decides nothing. Neither choice is revisited after the read.

**Outcomes:**

- All three parts hold: **qualified**.
- Part 2 or part 3 fails, or a 56-worker attempt is flagged by the arm itself (§1.4): **not qualified**. This is final for package X.
- A 56-worker attempt is flagged by outside load, or fewer than seven 32-worker attempts are unflagged, or the job stops before all eighteen attempts have an outcome: **defer**, insufficient unflagged attempts. There is no further re-run.

**Reported, not gated:** the 56 ÷ 32 ratio paired by repetition on both clocks (nine pairs on a row that is not held out, so still no speed claim), peaks, `rest_load`, whether walls drift with attempt order at either count, and the parking.

**Estimate and cap.** An attempt took 56 to 61 s in the initial read, so eighteen are about 18 minutes of child wall and the session about 22 minutes. The job's aggregate wall is 3,600 s, charged ahead by one cap of 1,860 s. The window is declared for 75 minutes, because the last attempt starts only if its full cap fits, and is cleared when the job ends. The mode wait is 600 s for the run. Package X has used 0.10 of its 3 bench hours; this iteration may use at most 1 more.

**What gives way first:** if the window or the budget runs short, the job stops where it is and the verdict is *defer*. Nothing is re-declared to fit a partial read.

### 6.2 The read

Job `f6b8ae0d2ccb`, publication mode. The window was declared for 18:33:00Z to 19:48:00Z on 2026-12-14 and announced on #1912 before it opened; the session ran 18:33:03Z to 18:53:06Z and the window was cleared at 18:53:16Z. Parking and release read as in §2: `app.slice=56-63,120-127` during the run, `status=released` and `app.slice=0-127` after it. Eighteen of eighteen attempts completed on the signature route, none waited (1 s each), every clock is `perf`'s, and the session verdict is 0 contaminated of 18. Child wall 1,046 s.

Per-attempt rows are `research/1795-x-qualification/tables-f6b8ae0d2ccb.md`.

| Workers | Unflagged | Median wall, s | Min–max, s | **Wall spread** | Median call, s | Min–max, s | Call spread | Digest |
|--:|--:|--:|--:|--:|--:|--:|--:|---|
| 32 | 9 of 9 | 59.27 | 58.79–60.06 | **2.13%** | 18.44 | 17.97–18.63 | 3.58% | `a9298cc59dc6` |
| 56 | 9 of 9 | 57.00 | 55.32–59.41 | **7.17%** | 15.45 | 14.87–16.47 | 10.36% | `a9298cc59dc6` |

| Part (§6.1) | Read | Result |
|---|---|---|
| All nine 56-worker attempts unflagged | 9 of 9; no reason and no note | pass |
| One digest, at 56 as at 32 | `a9298cc59dc6…` on all eighteen | pass |
| Spread of the 56-worker process walls no wider than the 32-worker cell's | 7.17% against 2.13% | **fail** |

- **The spread is not one attempt.** The widest 56-worker wall, 59.41 s (`f6b8ae0d2ccb:7:0`), also has the session's largest `rest_load`, 1.22, still unflagged under the bar of 4. Without it the other eight span 55.32 to 57.53 s, 3.9% of their median, which is still wider than the 32-worker cell. On the solver call that attempt is not the extreme, and the 56-worker cell is 2.9 times as wide as the 32-worker one.
- **No drift with order.** The 56-worker walls in plan order are 56.45, 57.00, 55.32, 59.41, 57.27, 57.53, 55.85, 57.28, 55.85 s. The rise across the initial read's three attempts was chance; the wider scatter is not.
- **Flags.** `rest_load` at 56 workers 0.31 to 1.22 (bar 4); worst reserved sibling 2.09% busy in the session (bar 5%); foreign time on the bench CPUs 0.21% to 0.32%.

**Observations, not claims.** 56 ÷ 32 paired by repetition, nine pairs: process wall median 0.954 (0.940 to 1.003), solver call median 0.838 (0.816 to 0.917). The row is not held out, so this enters no speed claim. Peak memory is 10.54 GiB at both counts (ratio 0.999 to 1.000); the attempt cgroup's peak is 10.57 to 10.58 GiB.

### 6.3 Verdict

**Not qualified.** Both reads fail the spread clause and the larger one fails it clearly, on the deciding clock and on the other. Package X ends here with 0.39 of its 3 bench hours used; the rest are returned.

- **Package I does not read the panel at 56** (plan §11.3 makes it conditional on this), and the stretch tier *a clean read above 32* is not attempted.
- **#1795's work items 3 and 4** (the 32-to-56 read of package C's rows, the restated bar) do not run under this plan.
- **What the result does not say.** It is one row, and one whose 56-worker attempt keeps about 10 CPUs busy. The arm's attempts are clean by every contamination rule; the gate asked in addition for 32-worker repeatability, and on this row 56 workers do not have it. Whether that is the row (most of its wall is outside the basis call) or the placement is not separated here, and #2130 holds the question for the owner.
