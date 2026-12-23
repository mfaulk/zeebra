# M44 I: the integration read on the final tree (#2161)

**Verdict:** reference. M44 scores **Minimum**, on descriptive evidence. No solver completes
either primary row, so *Successful* and above are missed. No rung gives a matched frontier lead,
so *Strong* is missed even though bilinear 4×12 T32/T8 is 0.554 on the held-out seed with
the opt-in ranked cascade (bar 0.60). All 48 guard cells are within 1.02 of Z0 on the call clock
(worst 1.011), peaks are within 1.10 by median (worst 1.092; largest attempt 1.102), and every row
returns one basis digest. On the held-out rows the final tree is faster than Z0 in every cell on nine or more pairs: 0.752× on bilinear 4×12 at 32 workers (0.479× with the ranked cascade), 0.271× on MQ-20 at GF(31), and 0.960× and 0.982× on Poseidon2 R_P = 3's basis and point task.
**Status:** M44 package I, jobs declared in `research/2161-integration/plan.py` before any attempt
and read 2026-12-23.
**Measured at:** Zeebra `7c194615dbc4f5d875fb2a78a1a71ddc3fdb3922` (`main` after #2166, the frozen
final tree), `--release`, `m34_matrix` SHA-256 `15273c65…`, built from a `git archive` into an
empty target directory (`research/2161-integration/build.sh`), beside Z0 `9b61b171` (tag
`measured/1908-z0`, `m34_matrix` SHA-256 `61f7bcd6…`, not rebuilt). Threadripper PRO 5995WX
(64 cores in 8 CCDs, 502 GB), CCDs 1–4 reserved (CPUs 8–39, SMT siblings idle), `tools/bench-job`
publication mode, attended.
**Records:** [`research/2161-integration/`](../../research/2161-integration/README.md); every
figure below is in its generated `tables.md`.
**Issue:** #2161. Plan: [`MILESTONE-FOUR-HOUR-BARRIER.md`](../MILESTONE-FOUR-HOUR-BARRIER.md) §4
and §5; the milestone report is its §6. Z0, the guard rows and the held-out seed are package A's
([`m44-z0.md`](m44-z0.md)).

## 1. Declared before any attempt

- **The final tree** is `7c194615`. Between `2d4da7d0` (the tree M44 F read, #2252 included) and it,
  only CI configuration and one test's wall changed (#2166); no source the engine runs changed.
  Its defaults are package D's four F4 options, on since #2244. The ranked cascade and eight-row
  band claims stay opt-in (#2242, #2250).
- **After the freeze**, #2255, #2260, #2261, #2265 and #2263 merged while this read ran. They are in
  no figure here. #2255 changes the opt-in ranked cascade's path and #2265 adds an opt-in sort, so
  neither changes the default tree.
- **Guards** (job `95a5a066c982`, three repetitions): `guard-z0` and `guard-final` on M40's 24 guard
  rows at 1 and 8 workers, with M43 A's command line (jobs `8a34bb917fcf`, `9a9191db763f`).
  `wide-z0` and `wide-final` cover planted MQ-20 at GF(31) and at 2³¹ − 1 (`b67448f651aa`) and
  Poseidon2 R_P = 3 s0 at Goldilocks (`1804c4a25f61`) at 8 workers.
- **Held out** (nine repetitions): bilinear 4×12 s8014 at BabyBear at 8 and 32 workers on three
  arms (Z0, final, and final with `--ranked-cascade`). Poseidon2 R_P = 3 s8014's basis and point
  task are read at 32 workers, and M43's held-out `mq-dense-20-s1020@gf31` at 32. The s8014
  records were generated from `research/1442-campaign/manifest.json` with the final tree's
  `sig_f4_study` and matched the frozen digests (`e35bdccb…`, `86af0b1d…`).
- **Gates (plan §4):** a guard cell passes at a median paired call ratio ≤ 1.02 and a peak ratio
  ≤ 1.10 by median, with every attempt ≤ 1.25. A held-out speed claim needs nine clean pairs and a
  95% interval wholly below 1. The clock is the engine's `call_ns`, as in M43 and in #2242's read.

## 2. Guards

| Read | Cells | Call ratio, final ÷ Z0 | Peak, median / largest attempt | Gate |
|---|--:|---|---|---|
| Guard rows, 1 worker | 24 | 0.979–1.011 | ≤ 1.092 / ≤ 1.102 | pass |
| Guard rows, 8 workers | 24 | 0.555–0.992 | | pass |
| MQ-20 at GF(31), 8 workers | 1 | 0.220 [0.220, 0.221] | 1.012 / 1.081 | pass |
| MQ-20 at 2³¹ − 1, 8 workers | 1 | 0.813 [0.804, 0.813] | 1.051 / 1.083 | pass |
| Poseidon2 R_P = 3 s0, 8 workers | 1 | 0.977 [0.965, 0.999] | 0.997 / 0.998 | pass |

- The worst call cell is `w59/mq-full-11-s0` at one worker, 1.011. 306 attempts ran. Six were
  flagged and are not timed, and each cell keeps at least two pairs.
- **The process wall is not the call clock.** `bench-job report` prints the process wall, and on
  Noon it reads final ÷ Z0 at 1.27–1.81×. The engine call is unchanged (Noon-10 at one worker:
  6.05 s against 6.10 s). The `m34_matrix` process, however, spends 15–18 s outside the call on
  Noon-10, against Z0's 7 s. The same gap is in #2242's read at `59b549c5`, before the M44 flips,
  so it is older than them. It is a harness cost, reported separately as plan §4 asks (#2266).

## 3. Held out

Nine or more clean pairs in every cell, and so a speed claim wherever the interval lies below 1.
4×12 at 8 workers has ten pairs, because its rotation ran one more in the first job.

| Row | Workers | Arm ÷ Z0 | Pairs | Z0 (s) | Arm (s) | Call ratio [95%] | Peak, median / largest | Claim |
|---|--:|---|--:|--:|--:|--:|--:|---|
| bilinear 4×12 s8014 @ BabyBear | 8 | final | 10 | 36.345 | 29.867 | 0.822 [0.819, 0.828] | 1.001 / 1.004 | faster |
| | 8 | final, `--ranked-cascade` | 10 | 36.345 | 25.019 | 0.690 [0.686, 0.693] | 0.993 / 0.995 | faster |
| | 32 | final | 9 | 28.962 | 21.836 | 0.752 [0.744, 0.757] | 1.027 / 1.036 | faster |
| | 32 | final, `--ranked-cascade` | 9 | 28.962 | 13.866 | 0.479 [0.470, 0.482] | 1.023 / 1.034 | faster |
| Poseidon2 R_P = 3 s8014 @ Goldilocks, basis | 32 | final | 9 | 112.139 | 107.558 | 0.960 [0.945, 0.968] | 0.996 / 0.998 | faster |
| Poseidon2 R_P = 3 s8014 @ Goldilocks, point task | 32 | final | 9 | 323.846 | 318.933 | 0.982 [0.978, 0.990] | 0.996 / 0.998 | faster |
| MQ-20 s1020 @ GF(31) | 32 | final | 9 | 19.457 | 5.302 | 0.271 [0.269, 0.276] | 1.032 / 1.037 | faster |

**Bilinear 4×12 s8014, T32/T8** (ratio of medians): Z0 0.797, the final tree's default route
0.731, and the final tree with `--ranked-cascade` **0.554**, inside the plan's 0.60. With the
switch on, the call at 32 workers is 0.635× the default route's [0.630, 0.637]. The switch stays
opt-in (#2254), so the default tree misses 0.60.

Each held-out row returns one basis digest across its arms and attempts. On MQ-20 s1020 the
final tree is 0.271× Z0, against 0.278 for M43 I's final tree on the same row (job `6d77c1630052`): M44 adds little here.

## 4. Scorecard

| Tier (plan §4) | Status | Evidence |
|---|---|---|
| **Minimum**: B reaches 2× on selected elimination batches with a faster call, or C cuts 8×8 wall by 25% | **met, descriptive, with an opt-in switch** | C: with `ranked_cascade` on, bilinear 8×8 at 32 workers takes 0.461× Z0's wall at Goldilocks and 0.284× at BabyBear, one attempt per arm, same digests ([`2137-ranked-cascade-p620.md`](2137-ranked-cascade-p620.md) §7). #2242's guard read with the switch on passed against Z0 (worst 1.007). B's fitted teams are not adopted ([`2136-rp4-fit-read.md`](2136-rp4-fit-read.md)). |
| **Successful**: a primary completion and 2× faster AIR calls at heights 1–3 | **missed** | The AIR half is met: D's options are 2.48–5.90× faster than Z0 in every cell and on by default ([`2157-air-options.md`](2157-air-options.md)). Neither primary row completes for Zeebra, grobx or msolve ([`m44-f-frontier.md`](m44-f-frontier.md) §2). |
| **Strong**: a matched competitive frontier lead and bilinear 4×12 T32/T8 ≤ 0.60 | **missed** | T32/T8 is 0.554 on the held-out row with the switch on (§3), and 0.731 on the default route. No matched lead: grobx stops on Feistel-MiMC r10 at 8 workers where Zeebra completed at 32, so the worker counts are not matched ([`m44-f-frontier.md`](m44-f-frontier.md) §4). |
| **Exceptional**: both primary completions and 20% lower verified point time at D = 16,807 | **missed** | No primary completion. G's moment certificate reads 0.773× Z0's point task, three pairs, descriptive and opt-in ([`m44-g-point.md`](m44-g-point.md)). |

## 5. Packages

| Package | Outcome | Note |
|---|---|---|
| A, Z0 | frozen at `9b61b171`; references read | [`m44-z0.md`](m44-z0.md) |
| B, conventional F4 | `fit_parallel_workers` kept opt-in; R_P = 4 does not complete | [`2136-rp4-fit-read.md`](2136-rp4-fit-read.md), [`2155-parallel-reduction.md`](2155-parallel-reduction.md), [`2146-pivot-dependencies.md`](2146-pivot-dependencies.md) |
| C, signature F4 | ranked cascade and eight-row band claims opt-in; the default flip waits on BabyBear Eco-14 at 8 workers (#2254) | [`2137-ranked-cascade-p620.md`](2137-ranked-cascade-p620.md), [`2156-ranked-cascade.md`](2156-ranked-cascade.md), [`2250-band-rows.md`](2250-band-rows.md), [`2242-2244-default-flips.md`](2242-2244-default-flips.md) |
| D, AIR chains | four F4 options adopted and on by default | [`2157-air-options.md`](2157-air-options.md), [`2242-2244-default-flips.md`](2242-2244-default-flips.md) |
| E, reduce work first | rejected: no mechanism projects 20% net savings | [`2149-elimination-reuse.md`](2149-elimination-reuse.md) |
| F, campaign | every solver stops on both primary rows; grobx's missing cells four of five read | [`m44-f-frontier.md`](m44-f-frontier.md) |
| G, verified points | reference; the border ceiling stays opt-in | [`m44-g-point.md`](m44-g-point.md) |
| H, memory | the batch-memory forecast is advisory | [`m44-h-batch-memory-forecast.md`](m44-h-batch-memory-forecast.md) |

## 6. Deviations

- **Inputs from the jobs' copies.** Everything under `/buildcache/cargo-target` was deleted between
  the 2026-12-21 and 2026-12-22 sweeps ([`m44-f-frontier.md`](m44-f-frontier.md) §5). The guard
  and MQ records therefore come from each M43 job's own `inputs/` copy, SHA-checked against the
  hash that job recorded. Z0's binary was restored from job `97bbb0ed5cda`'s copy and checked
  against `61f7bcd6…`.
- **The held-out job ran in two parts.** `fcdf5c2e0b8d` stopped at its aggregate cap after 75 of 108
  attempts: the point task runs about 325 s a call, not the ~120 s estimated. The three missing
  repetitions ran as `24eec3326b00`, with the same arms, binaries and (regenerated, byte-identical)
  records. Pairs never cross a job, so the per-repetition ratios pool.

## 7. Unresolved

- #2136 and #2137: the primary rows still stop at four hours.
- #2138: grobx on bilinear 8×8 Goldilocks and MQ-16 at 2³¹ − 1.
- #2254: the ranked cascade's 1.18× on BabyBear Eco-14 at 8 workers, which keeps it opt-in. #2255
  (after the freeze) bands phase A under the switch, and a laptop read puts Eco-14 at 0.995× of the
  switch-off call; the default flip waits on a pinned guard read.
- #2266: `m34_matrix`'s time outside the call on Noon.
