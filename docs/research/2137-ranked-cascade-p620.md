# M44 C: the ranked cascade against Z0 on the P620, bilinear 4×12, 8×8 and 9×9 (#2137)

**Verdict:** adopted in part: on bilinear inputs the ranked cascade is the default, through `SignatureTuning::ranked_on_bilinear` (#2378), after M45's combined read ([`m45-s-combined.md`](m45-s-combined.md) §4): 0.569 and 0.524 of the kept cascade's call on the held-out BabyBear 4×12 row at 8 and 32 workers, nine pairs. The unconditioned `ranked_cascade` stays opt-in; its blocking row is BabyBear Eco-14 at 8 workers, 1.036 [1.032, 1.040] ([`m45-s-signature.md`](m45-s-signature.md) §4). T32 ÷ T8 on that row is 0.673 with the rule, not the 0.60 of M45's Successful tier. When written: Passes on 4×12 and waits on the guards. With `ranked_cascade` on, bilinear 4×12 T32/T8 is 0.55 at BabyBear and 0.49 at Goldilocks, past the plan's 0.60. At 32 workers the call takes 0.48× Z0 at BabyBear and 0.45× at Goldilocks, and the switch alone accounts for 0.64× and 0.52×. Peaks hold (median on ÷ Z0 at most 1.021, every attempt at most 1.037), and the three arms return one basis digest per row. The default stays **off**: no guard row has been read with the switch on, so plan §4's 1.02× guard gate has no evidence (#2242). Five pairs on a development row are descriptive, not a speed claim. On 8×8 at 32 workers (one attempt per arm, §7) the switch cuts the wall by 54% against Z0 at Goldilocks (5,811 s → 2,677 s), past the 25% target, and by 72% at BabyBear (2,898 s → 822 s). Peaks are within 1.01 of Z0 and digests agree. **The 9×9 goal is not met: BabyBear 9×9 stops at the 4-hour cap even with the switch on** (job `1e9ebd9a3940`, §8). It gets one batch further than M43 F's attempt and finishes degree 10, which M43 F left open, but it stops with degree 11 open at 196 GiB. The call is no longer bound by a serial stage: 30.2 of 32 cores are busy on average, against 23.4 in M43 F. A model of the remaining work (§8.3, a model, not a measurement) puts a completion at roughly 13–16 h at 32 workers. A user-mode profile of the degree-10 batch (§9) puts 89.7% of user cycles in the band kernel's sparse scatter (`apply_band`). Synchronisation and pair bookkeeping are each under 0.5%, so the next lever is that kernel (#2250).
**Status:** 4×12 read 2026-12-17, 00:54–01:44 UTC, 60 of 60 attempts clean; 8×8 read 2026-12-17,
18:34–23:58 UTC, 6 of 6 clean; 9×9 read 2026-12-18, 00:38–04:37 UTC, one attempt, timeout at the cap.
**Measured at:** Zeebra `7e10f19d521df8a9479452d8543fb29b8d94b5f5` (`main`, contains #2189 `d56f9c23`;
tag `measured/2137-ranked-4x12`) for the off and on arms, one binary (SHA-256 `1ce0fd33…`); Z0
`9b61b17146f98443ad2b1c0fb4346b9183c4b0ba` with its pinned binary (`61f7bcd6…`,
[`m44-z0.md`](m44-z0.md) §1.2). Both `--release` (thin LTO, 16 codegen units), `RUSTC_WRAPPER=""
CARGO_INCREMENTAL=0`, built into empty target directories. Threadripper PRO 5995WX, `bench-job`
publication mode, CPUs 8–39 under `bench-reserve.sh reserve 1,2,3,4`, SMT siblings idle.
**Records:** [`research/2137-ranked-cascade-stage/`](../../research/2137-ranked-cascade-stage/README.md)
(`records.jsonl.gz` and `tables.md` for 4×12, `records-8x8.jsonl.gz` and `tables-8x8.md` for 8×8,
`batches-9x9.md` and `batches-9x9.json` for 9×9, `profile-deg10.txt` for the degree-10 profile,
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

## 8. Bilinear 9×9 at BabyBear: a stop at the wall

Job `1e9ebd9a3940` read `bilinear-9x9-s1@babybear` under the selected tier with the switch on. It
used the `main` binary (`1ce0fd33…`), 32 workers on CPUs 8–39, a 14,400 s cap (`--wall-s 14340`)
and 256 GiB. It ran once and stopped with `TimeBudgetExceeded { degree: 11 }` after 14,344 s, with
no basis.

The comparison is M43 F's attempt on the same record (job `e6af6e268f73`, `main` at `b49e7e85`, the
switch absent, the same tier). It is not a Z0 read: Z0 has never attempted 9×9 (`m44-z0.md` §1.6).
`batches.py` reads both replies; the full per-batch tables are in `batches-9x9.md`.

### 8.1 How far each attempt got

| | M43 F (`b49e7e85`) | Ranked on (`7e10f19d`) |
|---|--:|--:|
| Batches published, last degree finished | 9, degree 9 | 10, degree 10 |
| Basis elements at the stop | 46,997 | 90,755 |
| Batch open at the stop | degree 10, open 9,443 s | degree 11, open 136 s (symbolic done) |
| Cumulative wall through degree 9 | 4,459 s | 760 s |
| Degree 10 batch (290,767 × 384,973, 6.39 G entries) | unfinished at 9,443 s | 13,444 s (elimination 11,217, bookkeeping 2,207) |
| Average busy cores, CPU time ÷ call wall | 23.4 | 30.2 |
| Pending pairs at the stop | 138 M | 479 M |
| Peak RSS (solver) | 104.6 GiB | 196.1 GiB |
| Criteria and pair-team clocks (whole call) | 226 s, 215 s | 2,420 s, 2,335 s |

- **Degrees 2–9.** The switch takes these from 4,459 s to 760 s (5.9×).
- **Degree 10.** This batch is now the whole problem. Its 13,444 s is more than M43 F spent on
  everything, though M43 F never finished it, so the two cannot be divided.
- **The degree-11 batch.** It is 690,098 × 740,907 with 15.7 G entries, 2.46 times degree 10's.
  Only its setup had run at the stop.

### 8.2 What is ordered

The plan asks, if 9×9 still stops, for the ordered work and the unfinished parallel batch.

- **Ordered work is small now.** CPU time over call wall is 432,544 s over 14,344 s, so 30.2 of 32
  workers are busy on average. That bounds every serial and waiting stage together at about 6% of
  the wall. In M43 F it was 23.4 of 32, with an hour on one thread in `reduce_pivots`. The serial
  pass #2137 opened on is gone.
- **Bookkeeping is the largest stage that is not elimination.** `criteria_ns` is 2,420 s (17% of
  the wall), over 479–493 M pending pairs. Nearly all of it is at degree 10 (2,207 s of that
  batch's bookkeeping). The pair team runs it, so it is parallel too.
- **The unfinished batch** is degree 11, past symbolic preprocessing with elimination 53 s in.
  Nothing of it can be scored.
- **Elimination cost per input entry jumps at degree 10.** It is 0.15 s per million entries at
  degree 9 (423 s for 2,804 M) and 1.75 s per million at degree 10 (11,217 s for 6,394 M), 11.6
  times more per entry. On 8×8 at the same field, the first expensive batch (degree 9) costs 0.46 s
  per million and the next (degree 10) 0.28.

### 8.3 Remaining time: a model, not a measurement

**Model.** Assume 9×9 repeats 8×8's batch profile one degree higher. On 8×8, the first expensive
batch is degree 9, and every later batch together costs a fixed multiple of its wall: 2.42 at
BabyBear and 3.15 at Goldilocks (`tables-8x8.md`, the on arm). Apply that multiple to 9×9's first
expensive batch, degree 10 at 13,444 s.

**Evidence that the shift holds.** The entry growth of the next batch matches: degree 11 ÷ degree
10 is 2.46 on 9×9, and degree 10 ÷ degree 9 is 2.45 on 8×8. The jump into the first expensive batch
matches roughly too: 17.7× its predecessor's wall on 8×8 and 21.5× on 9×9.

**Result.** The model leaves 32,500–42,300 s after the 14,204 s already spent, a completion at
about **13–16 h at 32 workers**. That is three to four times the selected tier's wall.

**What the model ignores.** It assumes the per-entry cost of the remaining batches scales as it did
on 8×8, but §8.2 shows 9×9's per-entry cost already behaves worse. It also ignores memory. The
attempt was at 196 GiB of 256 when the degree-11 batch opened, and that batch's input alone is
15.7 G entries against degree 10's 6.4 G. A stop at the memory cap before the time is plausible.
The 13–16 h figure is therefore a floor-like estimate, not a forecast.

### 8.4 The next lever

**The single most promising lever is the cost per entry of the post-regularity elimination, not
more parallelism.**

- **The call is already parallel.** At 30.2 busy cores of 32, removing all remaining ordered work
  is worth at most about 6%.
- **Pair bookkeeping is too small a target.** Even removed entirely it is 17% of the wall, against
  a model gap of three to four times.
- **The per-entry cost is where the gap is.**
  - At 1.75 s per million entries, the degree-10 batch costs 3.8 to 6.3 times what the large batches
    of 8×8 do per entry. The fill of the reduction is the suspect: `peak_live_entries` is 4.77 G
    against 1.86 G in M43 F, which stopped one batch earlier.
  - Bringing degree 10 and later to 8×8's per-entry cost would cut the model's remaining work by
    that same factor and bring a completion under 4 h within reach.
- **The first step.** Find where the degree-10 batch's time goes: user-mode `perf` stacks of one
  9×9 degree-10 batch at 32 workers. #1952's capture skips ranked batches, so it has to be a live
  run.

## 9. Profile of the degree-10 batch

`research/2137-ranked-cascade-stage/profile-deg10.sh` reran job `1e9ebd9a3940`'s binary
(`1ce0fd33…`), record and command line on CPUs 8–39 through `bench-reserve.sh run`. When the
degree-10 batch had been in elimination for 121 s, the script attached one `perf record -e
cycles:u` session (199 Hz) to the solver for 720 s, then stopped the solver by its recorded pid.
That was 2026-12-18, 05:02–05:31 UTC. `perf_event_paranoid` is 2, so there are no call stacks and
no kernel samples. `profile-summary.sh` writes `profile-deg10.txt` from the output directory. The
figures below are shares of samples or cycles; this read adds no wall-clock figures.

| Where | Share of user cycles |
|---|--:|
| `zeebra::linalg::lane::band::apply_band` | 89.7% |
| no user symbol (ip 0) | 8.4% |
| `LaneBand::sweep` (both instances) | 0.9% |
| `MonomialOrder::cmp` | 0.4% |
| `Claim` (`known`), `claim::backoff`, `sched_yield` | 0.4% together |

- **The threads are balanced.** Each of the 32 takes 3.10–3.15% of user cycles. Nothing
  waits: the ranked cascade's frontier and the claim lock do not appear.
- **About 88% of `apply_band`'s samples are its sparse AVX2 path** (`sparse_avx2`, inlined). Per
  pivot entry, that loop loads the column index and bounds-checks it (about 9% of the symbol). It
  then broadcasts the coefficient, multiplies it into the four band rows' multipliers, and
  read-modify-writes one 32-byte `BandCell` (`BAND_ROWS = 4`, half a cache line) with a
  conditional subtract. The dense path takes most of the rest.
- **29% of the symbol's samples sit on the instruction after the accumulator load**
  (`vpaddq (%rsi,%rdi)`), the usual skid of a load that stalls.

**Classification.** The 1.75 s per million entries of §8.2 is the band kernel's work. It is not
synchronisation or idle time (under 0.5% together), and not bookkeeping (0.4%). Within the kernel
the profile points at the scattered read-modify-write of the band's accumulator: memory and
scatter rather than modular arithmetic. Cycles alone cannot separate a stall from arithmetic, so
that last step is a reading of the skid, not a counter.

The profile also cannot say whether degree 10 does more products per entry or slower ones. The
`research-sigf4` product counters would, and #2250 asks for both.

**The lever (#2250).** Halve the accumulator traffic per product with 8-row bands, one 64-byte
cell per column. Drop the per-entry bounds check. Settle memory against arithmetic with
user-mode cache or stall events. Read the change paired on 8×8 at 32 workers before 9×9 is
attempted again.
