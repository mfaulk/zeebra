# M44 C: the ranked cascade against Z0 on the P620, bilinear 4×12 and 8×8 (#2137)

**Verdict:** pending: passes on 4×12 and waits on the guards. With `ranked_cascade` on, bilinear 4×12 T32/T8 is
0.55 at BabyBear and 0.49 at Goldilocks, past the plan's 0.60. At 32 workers the call takes
0.48× Z0 at BabyBear and 0.45× at Goldilocks, and the switch alone accounts for 0.64× and 0.52×.
Peaks hold (median on ÷ Z0 at most 1.021, every attempt at most 1.037), and the three arms return
one basis digest per row. The default stays **off**: no guard row has been read with the switch on,
so plan §4's 1.02× guard gate has no evidence (#2242). Five pairs on a development row are
descriptive, not a speed claim. On 8×8 at 32 workers (one attempt per arm, §7) the switch cuts
the wall by 54% against Z0 at Goldilocks (5,811 s → 2,677 s), past the 25% target, and by 72% at
BabyBear (2,898 s → 822 s). Peaks are within 1.01 of Z0 and digests agree. That warrants the 9×9
re-attempt, which is staged as job `1e9ebd9a3940` and has not run.
**Status:** 4×12 read 2026-12-17, 00:54–01:44 UTC, 60 of 60 attempts clean; 8×8 read 2026-12-17,
18:34–23:58 UTC, 6 of 6 clean; 9×9 submitted, not run.
**Measured at:** Zeebra `7e10f19d521df8a9479452d8543fb29b8d94b5f5` (`main`, contains #2189 `d56f9c23`;
tag `measured/2137-ranked-4x12`) for the off and on arms, one binary (SHA-256 `1ce0fd33…`); Z0
`9b61b17146f98443ad2b1c0fb4346b9183c4b0ba` with its pinned binary (`61f7bcd6…`,
[`m44-z0.md`](m44-z0.md) §1.2). Both `--release` (thin LTO, 16 codegen units), `RUSTC_WRAPPER=""
CARGO_INCREMENTAL=0`, built into empty target directories. Threadripper PRO 5995WX, `bench-job`
publication mode, CPUs 8–39 under `bench-reserve.sh reserve 1,2,3,4`, SMT siblings idle.
**Records:** [`research/2137-ranked-cascade-stage/`](../../research/2137-ranked-cascade-stage/README.md)
(`records.jsonl.gz` and `tables.md` for 4×12, `records-8x8.jsonl.gz` and `tables-8x8.md` for 8×8,
the manifests under `jobs/`).
**Issue:** #2137, plan `MILESTONE-FOUR-HOUR-BARRIER.md` §3 C and §4; the switch is #2156
([`2156-ranked-cascade.md`](2156-ranked-cascade.md)).

## 1. What ran

Job `da08934d1936` ran bilinear 4×12 `-s1` at BabyBear and Goldilocks, at 8 and 32 workers, with
five repetitions and arms interleaved by rotation. It used `m34_matrix --task gb --engine adaptive`
under M43 I's limits with a 900 s cap per attempt. The three arms:

- `zeebra-z0` is the frozen Z0 binary.
- `zeebra-off` is the `main` binary with `--no-ranked-cascade`.
- `zeebra-on` is the same binary with `--ranked-cascade`.

Every attempt took the signature route. No attempt was flagged: zero compilers, CPU PSI at most
3.4%, one kernel worker seen once on a bench CPU. The child wall was 0.71 h.

The BabyBear 4×12 and both 8×8 records equal M43's records apart from the generator stamp
(`inputs.py`). Goldilocks 4×12 has no M43 record.

## 2. Wall

Medians of `call_ns`, in seconds. Ratios are paired per repetition, with a 95% bootstrap interval
and n = 5.

| Row | W | Z0 | off | on | off ÷ Z0 | on ÷ Z0 | on ÷ off |
|---|--:|--:|--:|--:|---|---|---|
| 4×12 BabyBear | 8 | 36.1 | 29.6 | 24.8 | 0.82 [0.81, 0.83] | 0.69 [0.68, 0.69] | 0.84 [0.84, 0.84] |
| 4×12 BabyBear | 32 | 28.9 | 21.7 | 13.8 | 0.75 [0.74, 0.76] | 0.48 [0.47, 0.48] | 0.64 [0.63, 0.64] |
| 4×12 Goldilocks | 8 | 83.2 | 77.0 | 48.7 | 0.93 [0.92, 0.94] | 0.59 [0.58, 0.59] | 0.63 [0.62, 0.64] |
| 4×12 Goldilocks | 32 | 52.8 | 45.6 | 23.8 | 0.86 [0.86, 0.87] | 0.45 [0.44, 0.46] | 0.52 [0.51, 0.52] |

**T32 ÷ T8** (plan target at most 0.60):

| Row | Z0 | off | on |
|---|--:|--:|--:|
| 4×12 BabyBear | 0.80 | 0.73 | **0.55** |
| 4×12 Goldilocks | 0.63 | 0.59 | **0.49** |

- **Agreement with M43.** Z0's BabyBear ratio, 0.80, agrees with M43 I's 0.807.
- **Main without the switch.** `main` is already faster than Z0 without the switch. That is the
  `off ÷ Z0` column, and it is why on ÷ off is reported beside on ÷ Z0.
- **Goldilocks off arm.** Goldilocks 4×12 meets 0.60 at 0.59 with the switch off. Only the on arm
  meets it with a margin.
- **Against the laptop read.** #2156 read Goldilocks at 0.69 with the switch on, on a loaded box
  with no reservation. The reserved read is faster at 32 workers (23.8 s against 41.5 s) and the
  ratio moved with it.

## 3. Equality and memory

Equality: each row has one `basis_sha256` across all three arms and all 30 attempts:
`4067d57a…` at BabyBear and `13922870…` at Goldilocks.

Memory: peaks are paired per repetition. The plan gates a median of at most 1.10 and every attempt
at most 1.25.

| Row | W | Peak | on ÷ Z0 median | on ÷ Z0 max | on ÷ off median | on ÷ off max |
|---|--:|---|--:|--:|--:|--:|
| 4×12 BabyBear | 8 | cgroup / solver RSS | 0.992 / 0.992 | 0.998 / 0.999 | 0.991 / 0.990 | 0.992 / 0.992 |
| 4×12 BabyBear | 32 | cgroup / solver RSS | 1.019 / 1.020 | 1.036 / 1.037 | 0.998 / 0.998 | 1.016 / 1.014 |
| 4×12 Goldilocks | 8 | cgroup / solver RSS | 1.001 / 1.001 | 1.002 / 1.002 | 0.994 / 0.994 | 0.997 / 0.997 |
| 4×12 Goldilocks | 32 | cgroup / solver RSS | 1.021 / 1.021 | 1.029 / 1.030 | 0.995 / 0.996 | 1.026 / 1.025 |

The 2% rise at 32 workers against Z0 comes from `main`, not from the switch (on ÷ off is about 1.00).

## 4. Against the M44 gates (plan §4)

| Gate | Evidence here | Result |
|---|---|---|
| Exact basis agreement | one digest per row across Z0, off and on | pass on 4×12 |
| Peak, median at most 1.10 and every attempt at most 1.25 | at most 1.021 and 1.037 | pass on 4×12 |
| No guard slower than 1.02× Z0 | **not read**: no guard row ran with the switch on | open, #2242 |
| Speed claim: nine clean pairs on a held-out row | five pairs on `-s1`; the held-out `bilinear-4x12-s8014@babybear` is read at integration (#2161) | descriptive only |
| Target: 4×12 T32/T8 at most 0.60 | 0.55 and 0.49 | met (descriptive) |
| Target: Goldilocks 8×8 at least 25% less wall than Z0 | 53.9% less, one attempt per arm (§7) | met (descriptive) |

## 5. Decision

- **Keep `ranked_cascade` off by default for now.** It passes every gate this job can test, but
  plan §4's guard gate has no evidence, and missing evidence earns no credit.
- **#2242 holds the rest.** It reads M40's 24 guard rows at 1 and 8 workers with Z0, off and on,
  and flips the default if every guard stays at most 1.02× Z0. #2018's four conventional-F4 guards
  take a route the switch does not reach.
- **The 8×8 job is not needed for the adoption decision.** The 25% cut is a package target and
  the Minimum tier's evidence, not an adoption gate.
- **The 8×8 job is needed for two other things.** It scores that target, and it gates the
  re-attempt of 9×9 that closes #2137. Its 6.2 h estimate stands: about 2.3 h at Goldilocks for Z0
  and on, which is the pair the target names, plus BabyBear and the off arms.

## 6. Reproduce

The commands are in [`research/2137-ranked-cascade-stage/README.md`](../../research/2137-ranked-cascade-stage/README.md):
`build.sh 7e10f19d`, `inputs.py`, `plan.py 4x12`, `bench-job run`, then `tables.py extract` and
`tables.py tables`.

## 7. Bilinear 8×8 at 32 workers

Job `0484d60c164e` used the same binaries, arms and rows' M43 records as the 4×12 job. Each
attempt had a 10,800 s cap, 256 GiB, and `--stages --heartbeat` on every arm. There was one
attempt per arm, and all 6 were clean. The job used 5.38 h of child wall. Its tables are in
`tables-8x8.md`.

| Row | Z0 (s) | off (s) | on (s) | on ÷ Z0 | on ÷ off | off ÷ Z0 |
|---|--:|--:|--:|--:|--:|--:|
| 8×8 BabyBear | 2,898 | 1,969 | 822 | 0.28 | 0.42 | 0.68 |
| 8×8 Goldilocks | 5,811 | 4,908 | 2,677 | 0.46 | 0.55 | 0.84 |

- **Target.** The switch cuts the Goldilocks wall by 53.9% against Z0, so the plan's 25% target
  is met. With the switch off, `main` alone cuts it by 15.5%. These are single attempts, so the
  cut is descriptive. Every arm finished far inside its cap.
- **Equality.** All three arms return one digest per row: `b7363eee…` at BabyBear and
  `91fbdf8d…` at Goldilocks.
- **Peaks.** On ÷ Z0 is 1.002 at BabyBear (about 28.5 GiB) and 0.971 at Goldilocks (about
  33.5 GiB). On ÷ off is at most 1.009. Both are inside the 1.10 and 1.25 gates.
- **Agreement with earlier reads.** #2156's laptop read put on ÷ off at 0.24 at BabyBear and 0.60
  at Goldilocks. The reserved read gives 0.42 and 0.55. The BabyBear off call is faster here
  (1,969 s against 3,772 s on the loaded box), so the ratio is smaller.
- **Adoption.** It still waits on #2242's guard read; the 8×8 read changes nothing there.

### 7.1 The 9×9 re-attempt

#2137's last work item is warranted now: the switch removes most of the 8×8 wall at BabyBear,
the field 9×9 is read at. Job `1e9ebd9a3940` (`plan.py 9x9`) runs `bilinear-9x9-s1@babybear`
under the selected tier: 32 workers, a 14,400 s cap, 256 GiB, and one attempt with the switch
on. The arm uses the same `main` binary (`1ce0fd33…`) and M43 F's kept record (`eae90fb7…`).

There is no Z0 arm. Z0's shape of tree stopped at the wall on this row in M43 F (job
`e6af6e268f73`, with batch 10 open 9,440 s at the stop), so a Z0 attempt would spend 4 h
repeating that.

**Estimate: up to 4 h, with stopping at the wall a real possibility.** If 9×9 scaled like 8×8
(on ÷ Z0 0.28), it would need Z0 to finish inside about 14 h. M43 F says only that Z0 needs more
than 4 h. A stop with the heartbeat's stage split is the issue's other accepted outcome: a count
that names what is serial.
