# M48 N: bilinear 9×9 at BabyBear projected on the second lane, with the go rule (#2630)

**Verdict:** reference: no-go. The corrected model projects the 9×9 call at **27,900 s (7.7 h) at 32 workers**, 2.2 times the go rule's 3.5 h, with a peak of **301–399 GiB**. No four-hour attempt is scheduled. #2137 stays open and unscheduled. This is a model, not a measurement, and the probe checked it on the degree-9 prefix. M44's model (#2137 §8.3), re-run on the 0.12.0 tree, takes each 9×9 batch at M44's wall times the 0.12.0 ÷ M44 factor of the 8×8 batch one degree lower. Bilinear 8×8 at BabyBear, read again on 0.12.0 with per-batch stages, gives those factors: 0.32 on degree 9 and 0.54 on degree 10, where the second lane acts, and 0.76–1.13 elsewhere. The model puts the prefix to the end of degree 9 at 847 s. The probe measured **848.6 s** (degree 9: model 704 s, measured 709.5 s). Mapping 9×9 degree *d* to 8×8 degree *d* instead predicts 353 s and is off by 2.4×, so the probe rules it out. Degree 9 is not the 9×9 batch the second lane speeds up: by the shift those are degrees 10 and 11. The call fails the rule even in the most favourable case: with every batch from degree 10 on at the best 8×8 factor (0.32), it takes 15,600 s (4.3 h).

**Status:** read 2026-12-30, 01:42–02:16 UTC: one job, two attempts, both clean.
**Measured at:** Zeebra `8c8b6836a0e582c626f75b365193806cadbd0fe6` (tag `v0.12.0`, M48's Z0;
tag `measured/2630-9x9-probe`). Its `m34_matrix` (SHA-256 `a4b53f90…e387`) came from the pinned
store, built `--release` (thin LTO, 16 codegen units), `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`.
The comparison rows are M44's at `7e10f19d` (`measured/2137-ranked-4x12`, binary `1ce0fd33…`) and
M46 C's development pair at `0c7f205a` and `17ea5556` (`measured/2457-lane-dev`), read from their
journals. Machine: Threadripper PRO 5995WX, `tools/bench-job` publication mode, CPUs 8–39 (CCDs
1–4, reserved by the drain), 32 workers, SMT siblings idle.
**Records:** [`research/2630-9x9-projection/`](../../research/2630-9x9-projection/README.md)
(`jobs/probe.json` as declared, `batches.json`, `model.md`; `extract.py` and `model.py` rebuild
both files).
**Issue:** #2630; plan [`MILESTONE-PRODUCT-RATE.md`](../MILESTONE-PRODUCT-RATE.md) §3 N; the
model it re-runs is [`2137-ranked-cascade-p620.md`](2137-ranked-cascade-p620.md) §8.3.

## 1. What ran

Job `eac997891b5c` (`plan.py`) ran one binary with no flag at 32 workers:

- **`b8`:** `bilinear-8x8-s1@babybear` to completion on #2460's scored line with `--stages
  --heartbeat`. No committed 8×8 record on the 0.12.0 tree has per-batch stages. #2460's scored
  read of the final tree has none, and the per-batch rows of #2457's development pair come from a
  pre-merge build.
- **`b9`:** `bilinear-9x9-s1@babybear` (record `eae90fb7…`, the one M43 F and M44 read) on M44's
  selected-tier line under `--wall-s 1500`. The engine has no stop-at-degree flag, so the wall is
  the stop. The reply's batch list carries every batch through degree 9 and the open degree-10
  batch.

The two attempts used 0.56 h of child wall (520.8 s and 1,508.9 s). Neither attempt was
contaminated: zero compilers, CPU PSI at most 1.2%, median clock 2.82 and 2.67 GHz. The 8×8 call took
**496.2 s** with basis digest `b7363eee…`, the same digest as every earlier read. #2460 scored
481.6 s at `fdc3dc22` (five pairs a session), so this single attempt is 3% slower. Peak RSS was
28.1 GiB.

## 2. The 8×8 factors

Batch walls in seconds, at 32 workers. M44's row is the ranked-cascade arm of job `0484d60c164e`.
Degrees 2–6 take under 1 s on both trees.

| 8×8 degree | Entries (M) | M44 `7e10f19d` | 0.12.0 | factor | lane dev pair, lane ÷ base |
|--:|--:|--:|--:|--:|--:|
| 7 | 64 | 2.9 | 3.1 | 1.05 | 1.07 |
| 8 | 197 | 13.1 | 14.8 | 1.13 | 1.11 |
| 9 | 446 | 230.1 | 73.8 | **0.32** | 0.33 |
| 10 | 1,093 | 343.6 | 186.4 | **0.54** | 0.56 |
| 11 | 1,407 | 148.4 | 142.8 | 0.96 | 0.97 |
| 12 | 371 | 32.5 | 24.7 | 0.76 | 0.78 |
| 13–17 | – | 31.2 | 31.1 | 0.94–1.02 | – |
| call | | 822.4 | 496.2 | 0.60 | 0.62 |

The second lane accounts for almost all of the difference. The development pair, lane against
the `main` it branched from, gives the same factors to within 0.03. M46 C's census put the cascade
chain in exactly these batches (degrees 9, 10 and 11; [`m46-c-census.md`](m46-c-census.md) §3).
Degrees 7–8 are 5–13% slower in both comparisons. The lane's heads are charged to the live budget, and
the live peak of those batches rises by the same order: 2.0 → 2.4 GiB at degree 8, 4.9 → 6.5 at
degree 9.

## 3. The model, and the probe

M44's model at BabyBear assumes 9×9 repeats 8×8's batch profile one degree higher. The batches
after 8×8's first expensive one (degree 9) cost 2.42 times its wall. That multiple, applied to
9×9's degree 10 (13,444 s), gives the rest of the call. The re-run keeps M44's measured 9×9 walls
for degrees 2–10 and the per-batch profile of the rest. It scales every 9×9 batch by the factor of
its 8×8 counterpart. Two maps between the inputs are tried:

- **shift**, M44's: 9×9 degree *d* is 8×8 degree *d* − 1.
- **same**: degree *d* is degree *d*.

| Seconds at 32 workers | M44 `7e10f19d` | shift | same |
|---|--:|--:|--:|
| prefix to the end of degree 9 | 760 | 847 | 353 |
| degree 9 batch | 624 | 704 | 200 |
| degree 10 batch | 13,444 | 4,314 | 7,293 |
| degrees 11 on | 32,514 | 22,485 | 29,536 |
| call | 46,718 (13.0 h) | 27,645 (7.7 h) | 37,182 (10.3 h) |
| **probe**, measured prefix ÷ model | | **1.00** | 2.40 |
| probe, measured degree 9 ÷ model | | 1.01 | 3.55 |
| call, corrected by the probe | | **27,874 (7.7 h)** | 131,436 (36.5 h) |

The correction keeps the measured prefix and scales the rest of the call by measured ÷ modelled
degree 9, the prefix's only large batch.

**The probe** (`b9`) against M44's attempt on the same record:

| | M44 `7e10f19d` | 0.12.0 probe |
|---|--:|--:|
| cumulative wall through degree 8 | 137 s | 139 s |
| degree 9 batch: elimination, bookkeeping, wall | 423, 194, 624 s | 511, 191, 709.5 s |
| cumulative wall through degree 9 | 760 s | **848.6 s** |
| degree 9 live peak | 27.7 GiB | 34.6 GiB (1.25×) |
| degree 10 batch | 290,767 × 384,973, 6.39 G entries; 13,444 s | same shape; open 633 s in elimination at the stop |
| process peak RSS at the stop | – | 104.5 GiB (cgroup 104.7) |
| busy cores, CPU ÷ call wall | 30.2 (whole call) | 28.8 (to the stop) |

- **Degree 9 is a regular batch on 9×9, not a cascade-bound one.** It costs 0.18 s per million
  entries, against 0.46 on 8×8's degree 9 under M44. Under the shift it maps to 8×8's degree 8,
  which the lane makes 13% slower. Measured, it is 14% slower than M44.
- **Under the shift the second lane acts on 9×9's degrees 10 and 11.** Those two carry 72% of
  M44's modelled call, and the probe did not reach either. Their factors, 0.32 and 0.54, are 8×8's and
  untested on 9×9. The probe confirms the map that assigns them, not their values.
- **The live-memory factor agrees with 8×8.** Degree 9's live peak rose 1.25× over M44's, against
  1.22–1.33× on 8×8's degrees 9–10.

## 4. Peak

M44 stopped at 196.1 GiB with degree 10's matrix (71.1 GiB live) and 493 M pending pairs
resident. That leaves at most 272 B for each pending pair, since basis and other state share the
remainder. The degree-11 batch's live matrix is projected at 176 GiB: degree 10's, times 2.46 for
the growth in entries, times 0.83 for 8×8's per-entry step one degree down, times 1.22 for the
0.12.0 tree's live per entry. The pairs stay between the 479 M of M44's stop and 880 M, which is
8×8's growth of 1.79× across the matching batch. The peak is therefore **301–399 GiB**. That sits
under the 400 GiB of the go rule only at its top end, and it is an estimate. M44's attempt ran
under 256 GiB. Any later attempt needs a limit near 400 GiB, or it stops at the memory cap first.

## 5. Go rule

| Clause | Corrected model | Rule | Result |
|---|--:|--:|---|
| completion at 32 workers | 27,874 s (7.7 h) | inside 3.5 h (12,600 s) | **fails**, 2.2× over |
| peak | 301–399 GiB | under 400 GiB | at the edge |

**No-go.** The projection is the result. #2137 stays open and unscheduled, and the plan's
*Exceptional* 9×9 clause is not attempted in M48. The sensitivity above (4.3 h at the best 8×8
factor on every later batch) means no factor the second lane has shown closes the gap. What is
left is the per-entry cost of the post-regularity batches. M44 §8.2 measured 9×9's degree 10 at
1.75 s per million entries, 3.8–6.3 times 8×8's large batches. The model carries M44's measured
degree-10 wall, so that cost is in the projection. For the batches after it, the model takes
8×8's profile, which is cheaper per entry, so 7.7 h is closer to a floor than a forecast. #2250
attacked that kernel. Completion inside 3.5 h needs the remaining batches about 2.3 times cheaper
again, and inside 4 h about 2.0 times. That should be shown on 8×8's degrees 10–11 and 9×9's degree 10 before another attempt.

## 6. What this does not settle

- **The factors of degrees 10 and 11 on 9×9.** These are 8×8's, assumed to carry across. A probe
  through degree 10 costs about 1.4 h by this model (849 s of prefix, then about 4,300 s). It would
  measure the largest single term directly.
- **Single attempts.** There is one attempt an arm, and the 8×8 call reads 3% above #2460's
  scored median. That is small against a 2.2× miss.
- **The peak.** The split of M44's 125 GiB between pairs and the rest is not measured, and the
  pair count at degree 11 is bounded, not known.
- **Model form.** The remainder after degree 10 keeps M44's assumption that 9×9's later batches
  repeat 8×8's profile one degree up. Its evidence (entry growth 2.46 against 2.45) is unchanged
  here.

## 7. Reproduce

The commands are in
[`research/2630-9x9-projection/README.md`](../../research/2630-9x9-projection/README.md):
`plan.py`, `bench-job submit --unattended`, `extract.py > batches.json`, `model.py --markdown >
model.md`.
