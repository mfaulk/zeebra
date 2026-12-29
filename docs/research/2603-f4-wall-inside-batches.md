# Conventional F4 reads the wall inside a batch: overshoot from up to 424 s to under 0.1 s (#2603)

**Verdict:** adopted. Under `--engine f4` at one worker a batch whose serial forward pass outlasted the wall carried it 9–424 s past it: dense MQ-18 and MQ-20 and Katsura-12 at 2^31 − 1 in the word-lane kernel, MQ-20 over GF(16) in the field kernel. Conventional F4 now reads #1867's per-run watchdog flag inside a batch, from the second batch on: one relaxed load per row of the serial symbolic closure, per target row of every forward kernel and per target of candidate finishing. Every cell measured returns 0.012–0.096 s past the wall, at one and eight workers. With no wall the guard rows are at 0.998–1.013 of base except MQ10 at one worker, at 1.045–1.052 in three passes with instructions retired +0.18 %; every basis is byte-identical.

**Measured at:** `ccf5d843` (rebased without change onto `5234ba58` as `7d73ec3b`) against base `6fe7561c`, 2026-12-29, on a macOS arm64 laptop (Apple M4 Pro, 14 cores, 48 GB) shared with another agent's builds, rustc 1.95.0, `--release` (thin LTO). **Development figures**: no bench host, no pinning; each guard row is a median of interleaved runs. Tag `measured/2603-f4-wall-inside-batches`.

**Records:** [`research/2603-f4-wall-inside-batches/`](../../research/2603-f4-wall-inside-batches/README.md), with #2010's harness and fixtures from [`research/2010-extension-field-compare/`](../../research/2010-extension-field-compare/README.md) and #2600's scripts from [`research/2600-wall-inside-steps/`](../../research/2600-wall-inside-steps/README.md).

**Issue:** #2603, filed from [`2600-wall-inside-steps.md`](2600-wall-inside-steps.md) §5.

## 1. Where the overrun went

`f4_run` reads `max_wall_time` between batches. Inside a batch only the two worker passes read it,
through #1867's watchdog flag: the parallel forward pass and parallel candidate finishing. At one
worker neither runs, and a batch is symbolic preprocessing, construction, one serial forward kernel
and serial finishing, none of which looked at the clock.

`sample` on #2010's arm (`extfield_arm --engine zeebra-f4`, which forces
`GradedEngine::Conventional`) a few seconds past the wall put every sample of the main thread in
the forward kernel: `LaneKernel::reduce_rows_against_pivots`, under `eliminate_to_in`, on dense
MQ-18 and MQ-20 and Katsura-12 at 2^31 − 1; `accumulator::eliminate_rows`, through
`reduce_rows_against_pivots_tuned`, on MQ-20 over GF(16). None was in symbolic preprocessing,
construction or finishing. At eight workers the forward pass runs on the workers, which already
read the flag, and base stopped within 0.09 s.

The `zeebra` CLI serves 2^31 − 1 only up to 14 variables, so these rows go through the arm with a
prime-field label added (`extfield_arm.rs` in the records).

## 2. The change

`linalg::Stop` is an `Option<&AtomicBool>`; `requested()` is one relaxed load, or a branch on
`None`. The kernels behind conventional F4's batch take one, and a stop returns `Halt::Stopped`
where a budget refusal returns `Halt::Entries(n)`. The public kernels keep their `Result<_, usize>`
signatures and call the stoppable form with `Stop::NEVER`.

| Loop | Reads | On a stop |
|---|---|---|
| serial symbolic closure (dense and sparse) | per row popped | `ClosureHalt::Stopped`; no matrix is built |
| word-lane and wide-lane forward kernels, sparse, dense and accumulated field kernels, the sweep below the split | per target row | `Halt::Stopped`; the batch is dropped |
| Faugère–Lachartre's concurrent pass | its existing cancel flag is the watchdog's | as above |
| packed GF(2) elimination and its residual | per pivot group, per 64-column word, per written-back row | `Refusal::Stopped` |
| back substitution, serial candidate finishing | per pivot column, per target | `Halt::Stopped` |
| parallel candidate finishing | per wave | as above |

`f4/batch_stop.rs` builds the stop for one batch: `BatchStop::armed()` takes the deadline that
`symbolic_intern::arm_deadline` sets from the second batch on (the one-batch rule, so the report is
never empty) and calls `parallel::watched`, the watchdog the worker passes already use. With no
wall it is `None`: no thread, no clock read, and every read is a branch on `None`. Every stop is the
existing `F4Error::TimeBudgetExceeded`. The batch is dropped before any element of it is added, so
the basis, the pair queue and the statistics describe the completed batches only.

`test_a_stop_inside_a_batch_abandons_the_batch` checks each loop deterministically: a test-only hook
makes one step of an armed batch read a flag that is already set while the budget itself is an
hour. In each of eight cases (serial closure, word lane, serial finishing, finishing on two workers,
Faugère–Lachartre serial and on workers, a GF(256) field kernel, packed GF(2)) the run returns the
wall error with exactly the batches, elements and row operations of a run stopped by a zero wall
after one batch. It fails on base for all eight.

## 3. Overshoot

`overshoot.sh` runs the arm once per cell; the overshoot is the arm's engine wall minus the wall.
Base `6fe7561c`, branch `ccf5d843`:

| Cell | Workers | Wall s | Base overshoot s | Branch overshoot s |
|---|--:|--:|--:|--:|
| dense MQ-18 at 2^31 − 1 | 1 | 10 | 20.04 | 0.014 |
| dense MQ-20 at 2^31 − 1 | 1 | 20 | 172.73 | 0.047 |
| Katsura-12 at 2^31 − 1 | 1 | 10 | 8.96, 1.05 | 0.096 |
| Katsura-12 at 2^31 − 1 | 1 | 16 | 20.05 | 0.032 |
| `mq-n18-m36@gf16` | 1 | 10 | 0.40 | 0.012 |
| `mq-n20-m40@gf16` | 1 | 20 | 424.18 | 0.031 |
| dense MQ-18 at 2^31 − 1 | 8 | 4 | 0.023 | 0.017 |
| dense MQ-20 at 2^31 − 1 | 8 | 20 | 0.085 | 0.051 |
| Katsura-12 at 2^31 − 1 | 8 | 5 | 0.020 | 0.029 |
| `mq-n18-m36@gf16` | 8 | 10 | 0.033 | 0.016 |
| `mq-n20-m40@gf16` | 8 | 20 | 0.040 | 0.033 |

Every branch run returned `timeout` by itself. Base's overshoot depends on where the wall falls in
the batch: Katsura-12 under a 10 s wall overran by 9 s in one run and 1 s in another. The 20 s
MQ-20 at 2^31 − 1 cell is the one `benchmarking.md` recorded at 174 s (#1870).

## 4. Cost

`ab.py` (#2600's script) runs the `zeebra` CLI, `--engine f4`, alternating base and branch.

| Row | Workers | No wall: base s | new / base | `--time-limit 1000`: base s | new / base |
|---|--:|--:|--:|--:|--:|
| Katsura-11 | 1 | 16.785 | 1.002 | 17.663 | 0.993 |
| Cyclic-7 | 1 | 0.081 | 1.012, 1.013 (21 runs) | | |
| Eco-12 | 1 | 5.127 | 1.005 | 5.059 | 1.009 |
| MQ10 | 1 | 0.310 | 1.052, 1.051 (21 runs) | 0.328 (21 runs) | 1.045 |
| homogeneous MQ n = 12 | 1 | 4.571 | 1.000 | 4.604 | 1.002 |
| Katsura-11 | 8 | 4.930 | 1.000 | 4.999 | 1.003 |
| Cyclic-7 | 8 | 0.054 | 1.005 | | |
| Eco-12 | 8 | 1.414 | 0.998 | 1.543 | 1.004 |
| MQ10 | 8 | 0.110 | 1.002 | | |
| homogeneous MQ n = 12 | 8 | 1.653 | 1.000 | 1.925 | 1.028 |

Nine runs an arm unless stated. The first eight-worker pass under a wall ran while the other
agent's builds held the load near 25 (Katsura-11 1.023, Eco-12 1.055, spread 24–41 %); the table
gives the rerun at lower load, where spread was 6–15 %. Every row printed byte-identical bases on
both binaries.

MQ10 at one worker is the exception, at 1.045–1.052 in three passes. `/usr/bin/time -l` over 12
interleaved runs each puts instructions retired at 1.0018 of base and cycles at 1.0512: the branch
runs the same work at a lower rate. A system-wide Time Profiler capture over 40 runs of each
binary gives the same split of samples on both, `eliminate_rows` 55.8 and 55.9 %, the lane
kernel 17.2 and 17.2 %, `MonomialOrder::cmp`, which this change does not touch, 2.8 and 2.8 %;
a cost in the new reads would have raised the kernels' share. `cmp`'s instances are the same size
in both binaries at different addresses. The reading here is a code-layout effect of the relinked
binary, not the reads, but a laptop cannot settle it: the bench host's pinned read should confirm
or refute it.

## 5. What is left

- Matrix construction is not interrupted, nor the final interreduction between its own stop
  points; `max_wall_time`'s rustdoc and `f4.md` say so, and `m34_matrix` keeps its grace bound.
- The pinned bench-host read of MQ10 at one worker (§4).
