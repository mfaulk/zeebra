# Live F4 stage accounting (#1953)

**Verdict:** reference: a census or count, not a switch ([`m45-a-baseline.md`](m45-a-baseline.md) §4). The counters are in both engines' replies as a kept diagnostics option
(`research-team-idle`, `m34_matrix --team-idle`). Development reads on the bench host agree with
M42's shares on 7 of 18 cells within two points and on all 18 within 6.7; the pinned share read
and the 0.5% cost gate remain open (*What remains*). The pinned read is
[`live-team-accounting-pinned.md`](live-team-accounting-pinned.md).

**Measured at:** the smoke check at `26319445`, local macOS debug build, narrow shapes. The M42
rows at `e053ca4a` (tag `measured/1953-stage-accounting`), `m34_matrix` built `--release --locked --features research-team-idle`, on the
bench host (Threadripper PRO 5995WX) on unreserved CPUs beside other sessions at load 15–149,
2026-12-15. Records: [`research/1953-stage-accounting/`](../../research/1953-stage-accounting/README.md).
The [M42 study](m42-t-team-idle-count.md) remains the reference for occupancy.

## Reading a reply

The caller partitions the solve into stages. A helper contributes one
seat from entry to exit. Each seat and each explicit wait contributes
only its overlap with a stage, even when a helper survives several stage
changes. For wall W, team size n, helper time S and waits Q, busy time
is W + S − Q and idle time is nW − busy. The [harness](../../tools/bench_team.py)
nets any overlapping caller join against the last occupied seat before
separating waiting and empty capacity. It compares busy plus spinning
with process CPU on each attempt. Descheduling, thread creation and
unmarked waits can move that ratio away from one.

The signature stages retain M42's names. Pair insertion now includes
the pair team's seats when it runs. Conventional F4 reports setup,
selection, criteria, symbolic preprocessing, matrix construction,
elimination, separate backward work where available, extraction, basis
updates, new pairs and interreduction. A fused pass stays in elimination.
The `f4_` prefix keeps those stages distinct on adaptive fallback.
Forced conventional replies have no dispatcher team decision, so the
harness uses the requested workers when `team` is null.

## Reproduce the smoke check

Set `CARGO_TARGET_DIR` outside the checkout. From the repository root run

```sh
set -e
D=research/1953-stage-accounting
bash tools/ci-research.sh research-team-idle
cargo build --locked --example m34_matrix --features research-team-idle,m34-narrow-shapes
python3 -B "$D/smoke.py" "$CARGO_TARGET_DIR/debug/examples/m34_matrix" > "$CARGO_TARGET_DIR/attempts.jsonl"
python3 -B tools/bench_team.py --check "$CARGO_TARGET_DIR/attempts.jsonl" > "$CARGO_TARGET_DIR/stages.jsonl"
```

The [driver](../../research/1953-stage-accounting/smoke.py) takes four
Mersenne31 inputs from the [MinRank smoke panel](../../research/1789-minrank/smoke.jsonl).
It checks one and eight workers on `sig`, `adaptive`, `f4` and `cap16`.
Each attempt runs once with the counters and once without. Both reduced
basis digests must match the archived Singular result. The last command
exits 1 on any CPU discrepancy beyond two percent. It still emits all
stage records.

## Smoke results

Across two passes, all 64 measured replies reconciled by stage and all
128 basis digests agreed with Singular. The CPU check flagged three
attempts in the first pass and nine in the second. The largest ratio,
22.27, came from an eight-worker adaptive attempt on
`minrank-sm-m5-n5-k4-r2-s1@m31`. It charged 1.532 thread-seconds to
spinning over 250 ms of wall while the process used only 72 ms of CPU.
In particular, the [claim loop](../../src/grobner/sigf4/claim.rs)
switches from spinning to yielding. For compatibility with M42 the
counter classifies that entire wait as spinning, even if the scheduler
runs another process. Reject the CPU comparison on such attempts.
The development passes overlapped other test workloads.

## The M42 rows, development reads

`m42.py` runs the six rows of the M42 count with the discovery tier's flags. Every basis digest
matched M42's on every attempt.

**Shares against M42, in its configuration.** The pairs team (#1874) and the small-prime lane
(#1843) became defaults after M42, so the comparison arm turns both off
(`--no-pairs-team --no-lane16`). Busy / waiting / empty, percentage points from the M42 note's
lower-median attempt:

| Row | 8 | 16 | 32 |
|---|---|---|---|
| `bilinear-4x12-s1@babybear` | +2.1 / +0.7 / −2.7 | +4.1 / +0.9 / −5.1 | +4.0 / +0.5 / −4.5 |
| `gamba-minrank_d_3_p_2_q_8_r_2-15` | −1.8 / +1.7 / +0.1 | −1.8 / +1.8 / −0.0 | −0.0 / +1.2 / −1.1 |
| `mq-dense-20-s20@gf31` | −2.5 / +3.1 / −0.6 | −1.2 / +2.6 / −1.5 | +5.6 / +1.1 / −6.7 |
| `mq-dense-20-s20@m31` | +0.5 / −0.3 / −0.2 | −0.3 / +1.4 / −1.0 | +3.4 / +1.3 / −4.7 |
| `mq-full-13-s0@goldilocks` | −2.3 / +1.8 / +0.4 | −0.1 / +0.2 / −0.1 | +0.3 / +1.2 / −1.5 |
| `mq-full-14-s0@babybear` | −2.0 / +1.8 / +0.2 | +4.9 / +0.1 / −5.0 | +5.4 / +0.1 / −5.6 |

Seven cells are within two points on all three shares. Every larger gap is busy up and empty down,
and the gaps grow with the worker count. That is the direction descheduling takes: busy is
wall-clock, so a seat the scheduler has taken away still counts as busy. M42 ran on reserved CCDs
at load 6–60; these ran unreserved at load 53–145. The same load moves the CPU cross-check: busy
plus spinning over process CPU is 1.005–1.037 on the four attempts read below load 30 and up to
1.35 above it, against M42's 1.01–1.02. This read cannot tell load from a fault in the port; the
pinned read can.

**Today's defaults at 32 workers.** The same rows with the defaults (lower-median attempt; the two
stages with the most empty seat-seconds, as wall seconds and share of the call's seats):

| Row | Call s | Busy / waiting / empty | Most empty seats |
|---|--:|---|---|
| `bilinear-4x12-s1@babybear` | 25.30 | 0.24 / 0.08 / 0.67 | `serial_pass` 13.51 s (52%), `select` 1.06 s (4%) |
| `mq-full-14-s0@babybear` | 27.63 | 0.75 / 0.11 / 0.15 | `setup` 2.39 s (8%), `settle` 0.61 s (2%) |
| `mq-dense-20-s20@m31` | 11.36 | 0.74 / 0.05 / 0.20 | `insert` 0.83 s (6%), `setup` 0.67 s (6%) |
| `mq-full-13-s0@goldilocks` | 8.95 | 0.83 / 0.10 / 0.07 | `interreduction_rest` 0.15 s (2%), `setup` 0.13 s (1%) |
| `mq-dense-20-s20@gf31` | 6.50 | 0.69 / 0.08 / 0.23 | `insert` 0.65 s (8%), `settle` 0.37 s (5%) |
| `gamba-minrank_d_3_p_2_q_8_r_2-15` | 11.70 | 0.56 / 0.19 / 0.25 | `setup` 1.85 s (15%), `settle` 0.45 s (4%) |

Against M42 the pairs team moves `mq-dense-20-s20@m31` from 0.45 busy to 0.74: insertion, M42's
46% of the call, is now 6% of the seats. On the gamba row the default is 0.56 busy against M42's
0.86, with waiting at 0.19 and `setup` the largest term. With the lane and pairs team off the row
reads M42's shares, so the shift is the configuration and not the counter.

**Cost.** Not resolved. Ten pairs at 8 workers on CPUs 56–63, arms interleaved, give a median
on/off ratio of 1.145 on `mq-full-13-s0@goldilocks` and 0.977 on `mq-dense-20-s20@gf31`, with
single pairs from 0.69 to 1.60. Unreserved CPUs beside load 28–92 do not resolve 0.5%. The
default build compiles the probes out, so the cost applies only to `--team-idle` replies.

## What remains

The pinned read: the six rows at 8, 16 and 32 workers on reserved CCDs through `tools/bench-job`,
the `on-m42cfg` arm for the two-point share check against M42 and paired `on`/`off` arms of one
binary for the strict 0.5% cost gate. Read the CPU cross-check on every attempt before relying on
the shares. Until then keep `--team-idle` off for timing reads.
