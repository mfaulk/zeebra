# The signature engine reads the wall inside a batch: overshoot from up to 151 s to under 0.2 s (#2600)

**Verdict:** adopted. On #2010's top rungs at one worker the in-process Zeebra arm overran its wall by 23–151 s, every second of it inside one batch's serial pass. The signature engine now polls `max_wall_time` inside a batch, from the second batch on: the symbolic closure every 256 rows, phase A and the serial pass every 8 target rows. On the same cells it returns 0.015–0.16 s past the wall, at 10, 20, 40 and 120 s walls, at one and eight workers. With no wall set the guard rows (Katsura-11, Cyclic-7, Eco-12, MQ10, homogeneous MQ n = 12) are at 0.998–1.017 of base at one and eight workers, inside run-to-run spread, and so are three of them under a wall that is never reached; every basis is byte-identical. Conventional F4's serial kernels still read the wall between batches only, filed as #2603.

**Measured at:** `8774e499` (rebased without change onto `f3ca5ff3` as `ab595a6f`) against base `8d93de81`, 2026-12-28, on a macOS arm64 laptop (Apple M4 Pro, 14 cores, 48 GB) shared with another agent's builds, rustc 1.95.0, `--release` (thin LTO). **Development figures**: no bench host, no pinning; each guard row is a median of interleaved runs. Tag `measured/2600-wall-inside-steps`.

**Records:** [`research/2600-wall-inside-steps/`](../../research/2600-wall-inside-steps/README.md), with #2010's harness and fixtures from [`research/2010-extension-field-compare/`](../../research/2010-extension-field-compare/README.md).

**Issue:** #2600, filed from [`2010-extension-field-compare.md`](2010-extension-field-compare.md) §2, *Stops*.

## 1. Where the overrun went

`ZeebraSolver` at default options runs graded batches on the signature engine. Its batch loop read
the wall at the top of each batch; inside a batch only the parallel cascade (pivot safe points) and
pair creation (once per new element, #1841) read it. At one worker a batch at the top of #2010's
ladders is one serial pass over tens of thousands of target rows, and nothing in it looked at the
clock.

`sample` on the running arm, a few seconds past a 10 or 20 s wall, put every sample of the main
thread in `Engine::eliminate`'s serial pass, in its row subtractions (`subtract_shared` and
`subtract_field`, from about 4:1 on MQ-18 to 4:3 on bilinear 8×8): MQ n = 18 over GF(16) at 3, 12 and 25 s, bilinear 8×8 over
GF(16) and MQ n = 20 over GF(16) at 45 s. None was in symbolic preprocessing or the pair update.
At eight workers the batch runs on the cascade, which already polled, and base stopped within
0.53 s.

## 2. The change

`sigf4/step_wall.rs` holds a `StepWall`: a deadline that is `None` unless a wall is set and a batch
before this one was reduced (the loop's one-batch rule, so the report is never empty), and a row
counter that reads `Instant::now()` on the first row and every `k`-th after. Without a wall it
reads no clock. Polled at:

| Loop | `k` | On a stop |
|---|--:|---|
| serial symbolic closure, per reducer column | 256 | return the wall error; nothing of the batch is in the basis |
| symbolic rounds on the team: per round, and per searched column | 1, 256 | leave the round loop, join the helpers, return the error |
| phase A's pre-reduction, per target (per four-row band) on each worker | 8 | the worker leaves its slots empty; the batch is abandoned |
| the serial pass, per target or promoted row | 8 | abandoned whole, as a live-budget crossing is (`Engine::abandon`) |

Every stop is the existing `F4Error::TimeBudgetExceeded` with the batch's degree. A batch is
abandoned before any row of it is settled, so the basis and the statistics describe the batches
completed before it, and a resumable session restores the state it captured at the batch's
boundary (`checkpoint::stopped`), as it already did for a cascade stop.

`test_a_wall_passing_inside_a_step_stops_the_step` checks each loop deterministically: a test-only
hook makes one loop's polls see the wall as passed while the budget itself is an hour, so the batch
loop's own check never fires. In each case the run stops with the wall error inside the second
batch, with exactly the first batch's elements and coefficient products, so no row of the stopped
batch was reduced. It fails on base for all five (loop, workers) cases.

## 3. Overshoot

`overshoot.sh` runs #2010's `extfield_arm` once per cell; the overshoot is the arm's engine wall
minus the wall. Base `8d93de81`, branch `8774e499`:

| Cell | Workers | Wall s | Base overshoot s | Branch overshoot s |
|---|--:|--:|--:|--:|
| `mq-n18-m36@gf16` | 1 | 10 | 22.60 | 0.019 |
| `mq-n18-m36@gf256-0x11d` | 1 | 10 | 26.87 | 0.015 |
| `bilinear-8x8-m18@gf16` | 1 | 20 | 82.13 | 0.048 |
| `bilinear-8x8-m18@gf16` | 1 | 40 | 62.34 | 0.158 |
| `mq-n20-m40@gf16` | 1 | 20 | 139.44 | 0.064 |
| `mq-n20-m40@gf256-0x11d` | 1 | 20 | 150.70 | 0.065 |
| `mq-n18-m36@gf16` | 8 | 2 | 0.006 | 0.006 |
| `mq-n20-m40@gf16` | 8 | 20 | 0.528 | 0.025 |
| `mq-n20-m40@gf16` | 1 | 120 | 34–56 (#2010's four cells) | 0.145 |
| `bilinear-8x8-m18@gf256-0x11d` | 1 | 120 | (as above) | 0.110 |

Every branch run returned `timeout` by itself. The residue is the last rows between polls, the
batch's abandonment and the arm's own return. At eight workers base was already inside a second,
the cascade's own polling (§1).

## 4. Cost

`ab.py` (#2511's script) runs the `zeebra` CLI, `--engine adaptive`, alternating base and branch.

| Row | Workers | No wall: base s | new / base | `--time-limit 1000`: base s | new / base |
|---|--:|--:|--:|--:|--:|
| Katsura-11 | 1 | 0.910 | 1.001 | 0.909 | 0.998 |
| Cyclic-7 | 1 | 0.081 | 1.006 | | |
| Eco-12 | 1 | 0.542 | 1.000 | 0.542 | 1.001 |
| MQ10 | 1 | 0.094 | 1.004 | | |
| homogeneous MQ n = 12 | 1 | 0.574 | 1.005 | 0.577 | 1.004 |
| Katsura-11 | 8 | 0.333 | 0.998 | 0.332 | 1.011 |
| Cyclic-7 | 8 | 0.054 (21 runs) | 1.005 | | |
| Eco-12 | 8 | 0.275 | 1.000 | 0.274 | 1.003 |
| MQ10 | 8 | 0.109 | 1.004 | | |
| homogeneous MQ n = 12 | 8 | 0.146 | 1.003 | 0.146 | 1.005 |

Nine runs an arm unless stated; spread was 1–5 % of the median (one Katsura-11 outlier of 92 % in
the first branch arm, whose median it does not move). A first nine-run pass put Cyclic-7 at eight
workers at 1.017; 21 runs put it at 1.005. Every row printed byte-identical bases on both binaries.
Without a wall the polls are a branch on a `None`; with one they are a clock read every 8 rows of a
pass whose rows cost microseconds or more.

## 5. What is left

- **Conventional F4** (`GradedEngine::Conventional`, `--engine f4`) still reads the wall between
  batches and inside its two worker passes only (#872, #1867). Its serial closure, construction,
  serial forward kernels and candidate finishing are not interrupted; `benchmarking.md` records a
  forced conventional MQ-20 at 2^31 − 1 returning at 174 s under a 20 s wall. The kernels sit in
  `src/linalg/` behind several entry points, each returning `Result<_, usize>`, so a stop is its own
  change: #2603.
- The bench host's `discovery` tier (1,740 s) has not been read. The polling is per row, so the
  residue should not grow with the wall; the 120 s laptop cells agree.
