# M44 B: the P620 read of `fit_parallel_workers` on Poseidon2 R_P = 3 and R_P = 4 (#2136)

**Verdict:** rejected as a default for now, kept opt-in. `F4Reduction::fit_parallel_workers` is not adopted,
and R_P = 4 did not complete under either arm. At R_P = 3 (the guard row) the fitted arm reproduces the shipped basis
digest and is 0.919× Z0's wall (0.919 to 0.929 over three paired repetitions) with peak RSS 1.003× Z0.
At R_P = 4, 7,200 s bounded, 32 workers: the shipped arm published 28 batches (peak 36.4 GiB, batch 29
open 672 s), the fitted arm 30 batches (peak 80.1 GiB, batch 31 open 1,806 s). The fitted arm is two
batches ahead, so the single-thread stop is confirmed as serial by omission, but the 4 h / 256 GiB goal
is not shown and the extrapolation below does not put it under 4 h. The optional 4 h job `4abe22a9704a`
is not worth running; `ce98a168ee77` (Z0 at R_P = 4) is not needed for this decision.

**Measured at:** `7e10f19d` (`main`, arms `main-shipped`, `main-fit`, `main-fit-fl`; tag
`measured/2136-rp4-fit-read`) and `9b61b171` (Z0, arm `z0-shipped`; tag `measured/2136-z0`).
`m34_matrix --engine adaptive --workers 32 --stages`, `release`, `CARGO_INCREMENTAL=0`, publication mode,
CPUs 8-39 on the Threadripper PRO 5995WX host, 2026-12-17. Records:
[`research/2136-rp4-read/`](../../research/2136-rp4-read/README.md).

## 1. R_P = 3, complete (job `dc361ade35b5`, 12 of 12 attempts ok, 3 repetitions, arms rotated)

| Arm | Median wall | Wall ÷ Z0 (per repetition) | Peak RSS ÷ Z0 (per repetition) |
|---|--:|---|---|
| `z0-shipped` | 127.5 s | 1 | 1 (7.6 GiB) |
| `main-shipped` | 117.4 s | 0.924, 0.932, 0.910 | 1.0035, 1.0001, 1.0027 |
| `main-fit` | 117.2 s | 0.919, 0.929, 0.919 | 1.0033, 1.0025, 1.0035 |
| `main-fit-fl` | 131.3 s | 1.027, 1.050, 1.030 | 1.052, 1.050, 1.051 |

Every attempt of every arm has basis digest `063b306bfd18`: equal. The fitted arm changes no dispatch below
the workspace cap, so its R_P = 3 time is the shipped team's; the 0.92× against Z0 is `main`'s, not the
option's. Against the gates: `main-fit` passes the 1.02× wall guard on this row and the peak gates
(median 1.003 ≤ 1.10, worst 1.0035 ≤ 1.25). `main-fit-fl` fails the wall guard on its worst repetition
(1.050) and stays opt-in. `bench-job` reports n = 3 as "stopped (n = 3 < 9)": the CI is a three-pair
figure, not a 9-pair verdict. This is the only guard row the read covered; the cyclic-7 and other M40
guards were not rerun, so the default gate is not fully evaluated.

## 2. R_P = 4, bounded at 7,200 s (job `172f07382a14`, one attempt per arm, shipped then fitted)

| Arm | Process wall | Batches published | Elimination clock at last publish | Open at stop | Peak RSS | Largest matrix |
|---|--:|--:|--:|---|--:|--:|
| `main-shipped` | 6,733 s (wall stop) | 28 | 6,049 s | batch 29, 672 s | 36.4 GiB | 215,923 rows |
| `main-fit` | 6,727 s (wall stop) | 30 | 4,905 s | batch 31, 1,806 s | 80.1 GiB | 277,633 rows |

Both are wall stops: no basis, no digest, no completion. The shipped arm is on its 29th batch, open 672 s,
the shape M43 named (one open batch on the calling thread). The fitted arm crossed the width cap at batch 26
and had published two batches more, its 30th at 4,905 s against the shipped arm's 28th at 6,049 s. `parallel_fallback_batches`
is not in a stopped record, so "fallback from batch 26" on the shipped arm rests on #2146 §5 and its batch
clock, not on a count. The arms ran in sequence (shipped, then fitted), so host state is confounded
with arm; the interference table shows PSI cpu 0.1% and no compiler on either, and a 15 M page-scan count
during the fitted attempt (`report-b-rp4.md`).

Peak ratio at R_P = 4 is not a gate reading: the arms stopped at different batches, and peak grows with the
batch (36.4 GiB shipped with 28 published; M43's shipped stop was 53.4 GiB with 29 published; fitted 80.1 GiB with
30). Both are far under the 256 GiB ceiling at the stop, but the ratio at equal batches was not measured.

## 3. Decisions

- **Adopt as default?** No. The fitted arm is the only one past batch 28 and passes the R_P = 3 guard and
  peak gates, but the R_P = 4 peak ratio cannot be read (different batches), the M40 guard rows were not
  rerun, and nothing completed. It stays opt-in. A default needs the guard rows and a completed R_P = 4.
- **Job `4abe22a9704a` (fitted, 4 h)?** The issue's rule needs the fitted arm past batch 26 (it is, at
  batch 30) and an extrapolation under 4 h. Elimination to batch 30 took 4,761 s, columns grow 1.3 to 1.5×
  a batch, and batch 31 was still open at 1,806 s. With a per-batch growth of 1.4× the sum to batch 30 puts
  batch 30 near 1,360 s, batch 31 near 1,900 s, then about 2,650 s, 3,700 s, 5,200 s: cumulative about
  6,800 s after batch 31, 9,500 s after 32, 13,200 s after 33 and 18,400 s after 34. Completion under
  14,400 s needs the basis to close by batch 33 at the latest, and the total batch count is unknown (M43's
  shipped call published 29; the fitted arm has already published 30). This is a crude geometric model, not a
  measurement, and it does not put completion under 4 h. Do not run it as is.
- **Job `ce98a168ee77` (Z0 at R_P = 4)?** No: it would show Z0's stop, which M43 already read.
- **What would change the answer:** a per-batch clock in the stopped record (the heartbeat keeps only the
  last beat; extraction needs the beat history) and a larger parallel budget for batches 31 and beyond, so
  that the fitted arm's time per batch, not its count, can be extrapolated.

## 4. Uncertainty

Single attempt per arm at R_P = 4; n = 3 at R_P = 3; the extrapolation is a model; the arm order
confounds host state at R_P = 4.
