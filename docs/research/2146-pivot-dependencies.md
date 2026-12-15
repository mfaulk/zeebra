# M44 B: pivot dependencies of conventional F4's forward pass, and an exact replay (#2146)

**Verdict:** reference. On Goldilocks Poseidon2 R_F = 2, R_P = 0 to 3, 75 to 85% of the forward
pass's coefficient products reduce rows against the batch's frozen reducer pivots, but no row
reaches any of that work before it meets a pivot the batch itself discovers, so in the forward
order none of it can be split off without changing a pivot. The Faugère–Lachartre sweep takes it
out exactly: 85 to 91% of the products become row-independent, the reduced rows handed to F4 are
identical, and forward plus backward work falls to 0.79× of the forward order's. Separately, the
shipped concurrent forward pass refuses any Goldilocks batch wider than 215,092 columns at 32
workers (its 64 MiB workspace cap); R_P = 4 is at 156,575 columns by batch 24 and growing 1.33× a
batch, so the M43 single-thread stop (#2136) is most likely that refusal: serial by omission.

**Status:** laptop-scale evidence for M44 package B, 2026-12-15. Nothing in the library changed;
the instrument is an example. Scored timings and any default belong to #2136 and #2155.

**Measured at:** `b5bcb28d` (every replay, census and gate run) and `0710a923` (the R_P = 4 shape
read, which only adds `--shapes`), kept reachable as tags `measured/2146-replay` and
`measured/2146-shapes`. Threadripper PRO 5995WX bench host, rustc 1.99.1, `release`
profile, one logical CPU per run under `taskset`, **no CCD reservation and other sessions building
(load average 40 to 90): every duration is a development figure.** Counts are exact and
deterministic. Records: [`research/2146-pivot-dependencies/`](../../research/2146-pivot-dependencies/README.md).

## 1. The question

M43 stopped Poseidon2 R_P = 4 at Goldilocks at the four-hour wall with elimination holding 12,261
of 12,316 staged seconds, the calling thread alone in `linalg::dense::accumulator::eliminate_rows`
under `reduce_rows_against_pivots_tuned` ([`m43-f-frontier.md`](m43-f-frontier.md) §2.1). #2136
asks whether that reduction is serial by nature (each row needs the pivot the previous one made)
or by omission. This note counts, per batch, how the forward pass's work splits between frozen
reducer pivots and the batch's own new pivots, how deep the dependencies between new pivots run,
and what a schedule that keeps every pivot and row would leave serial.

Prior work this builds on: [`concurrent-pivots.md`](concurrent-pivots.md) (#728, the concurrent
claim-and-publish kernel and its serial census), [`parallel-forward.md`](parallel-forward.md)
(#752, the gate that dispatches it, adopted as `ParallelForward::Auto`) and
[`residual-split.md`](residual-split.md) (#803, #828, the Faugère–Lachartre batch order, opt-in,
with 64-bit fields unmeasured).

## 2. Method

`examples/pivot_dependency_map.rs` runs exact conventional F4 with the dispatcher's conventional
options at one worker. At every batch matrix it partitions a copy reducers first and:

1. runs the shipped kernel (`reduce_rows_against_pivots_with`, `Backend::Adaptive`, which is
   `eliminate_rows`), timed;
2. replays the same pass row by row in its own dense-accumulator loop, classifying every
   application by the pivot's origin, and asserts the rows equal the shipped kernel's. Under
   `research-work` the library's own discovery trace (`work::measure_discovery`) of the shipped
   kernel must agree with the replay row by row: products against frozen and new pivots,
   dependencies and the claimed column;
3. replays in **panels** of P consecutive lower rows: phase A takes every row of a panel as far as
   pivots published before the panel reach (row-independent work), phase B finishes the panel's
   rows in order. Each row's operations are the serial ones in the serial order, so rows and pivots
   are identical at every P; the replay asserts it;
4. runs the **sweep**: every lower row cleared of every reducer-led column independently (asserted
   equal to the library's `sweep_rows_against_pivots`), then the swept rows echelonized in order.
   Its echelon rows differ from the forward order's, so both results are fully reduced (every lower
   pivot row cleared of every other pivot column) and asserted equal: the same pivot columns and the
   same reduced rows, which is what F4 extracts candidates from. The products of that reduction are
   counted on both sides, since the forward order leaves frozen columns right of each lead for the
   backward pass;
5. models `ParallelForward::Auto { max_workers: 32 }`: the workers `auto_workers` asks for and the
   bytes `concurrent::reduce` charges (one dense row per worker plus a 56-byte publication slot per
   column at Goldilocks) against `f4::parallel::WORKSPACE_LIMIT`, 64 MiB. `--gate-run` checks the
   model against a real F4 run.

Unit tests in the example pin: equality at panel widths 0 to 64 on random matrices, the
classification on a hand-built matrix, that the whole-block panel's phase A is exactly the frozen
prefix, the sweep against the library's and against the forward order's reduced rows, a whole
Katsura-5 run, the 215,092-column threshold, and (under `research-work`) that tracing changes no
row and leaves no state.

## 3. The dependency map

Totals over every batch. R_P = 3 is bounded: the 50-minute run (one CPU, with replays) stopped
after batch 27 of its call.

| R_P | Batches | Lower rows | New pivots | Zero rows | Independent rows | New-pivot uses | Deepest chain |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 20 | 228 | 137 | 91 | 79 | 937 | 7 |
| 1 | 26 | 832 | 452 | 380 | 222 | 7,671 | 12 |
| 2 | 32 | 4,090 | 1,909 | 2,181 | 953 | 141,894 | 49 |
| 3 (to batch 27) | 28 | 8,877 | 4,075 | 4,802 | 1,867 | 1,309,763 | 240 |

| R_P | Forward products | Against frozen pivots | Frozen prefix | Critical chain / products |
|---:|---:|---:|---:|---:|
| 0 | 230,457 | 85.0% | 0 | 26.4% |
| 1 | 17,959,789 | 81.3% | 0 | 5.0% |
| 2 | 3,056,858,018 | 84.3% | 0 | 2.1% |
| 3 (to batch 27) | 115,070,263,716 | 75.1% | 0 | 3.2% |

*Independent* rows use no new pivot; a *use* is one application of a new pivot; *critical chain*
is the heaviest dependency chain in products. The per-row map is in `map-rp{0,1,2}.jsonl.gz`.

- **Reduction against existing pivots is most of the work, and none of it comes first.** The
  frozen prefix is zero in every batch: every lower row is an S-pair component whose leading
  monomial is a pair lcm, which no reducer leads, so each row's first lead is a column the batch
  must discover or has just discovered. Frozen reductions happen only after that, interleaved with
  new-pivot reductions. In the forward order a deterministic phase that touches only frozen pivots
  has nothing to do.
- **Almost every new pivot is reused.** At R_P = 2, 1,894 of 1,909 new pivots are used by a later
  row, 74 times each on average and up to 384; at R_P = 3 up to 1,682. Half the lower rows reduce to
  zero.
- **The dependency chains are short against the work.** The heaviest chain is 2 to 5% of a batch's
  products on R_P ≥ 1, so the serial trajectory itself is not what bounds parallelism; the order of
  pivot discovery is.

The largest batches decide the time. At R_P = 3 the last three bounded batches (48,828 to 59,506
columns, 1,287 to 2,535 lower rows against 35,825 to 43,794 reducers) hold 385.6 of the 425.7 s the
shipped kernel took; each is 73 to 76% frozen work.

## 4. Separating discovery from reduction

**Panels, identical rows.** Phase A's share of the products, with the number of barriers (panels)
across the run:

| R_P | P = whole block, 4096, 1024 | P = 256 | P = 64 |
|---:|---:|---:|---:|
| 1 | 0% | 0% | 35.4% (34) |
| 2 | 0% | 22.8% (39) | 55.4% (85) |
| 3 (to batch 27) | 0% | 59.2% (57) | 65.4% (159) |

Narrow panels recover parallel work only because phase A then sees pivots published by earlier
panels, so it reaches the new-pivot reductions too; the cost is a barrier every P rows and a phase B
that stays serial for the rest. This is a deterministic option, not a large one.

**The sweep, identical reduced rows.**

| R_P | Sweep products (independent) | Echelon products (serial) | Sweep share | Backward after forward order | Backward after sweep | Total, sweep / forward order |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 457,645 | 43,948 | 91.2% | 305,314 | 28,477 | 0.94× |
| 1 | 18,918,668 | 2,380,789 | 88.8% | 10,442,533 | 1,665,022 | 0.81× |
| 2 | 2,998,369,399 | 314,065,383 | 90.5% | 1,343,392,197 | 164,918,592 | 0.79× |
| 3 (to batch 27) | 102,205,612,101 | 17,501,211,436 | 85.4% | 47,380,865,470 | 8,508,273,677 | 0.79× |

The sweep's reduced rows equal the forward order's in every batch of all four runs. It does no more
forward work than the forward order (0.98× at R_P = 2, 0.89× at R_P = 3 to batch 27) and
moves 85 to 91% of it into rows that need no pivot the batch discovers. What remains serial is the
echelon of the swept rows: 9.5 to 15% of the products, with a heaviest dependency chain of 0.5%
(R_P = 2) to 1.0% (R_P = 3) of the products. The backward pass shrinks by 8× because swept rows carry
no frozen column. In time on one CPU (development figures, a plain dense loop, not the shipped
kernel), R_P = 2's sweep took 6.6 s and its echelon 1.2 s; R_P = 3's, to batch 27, 299 s and 75 s,
against 426 s for the shipped forward pass alone.

## 5. Why R_P = 4 ran on one thread

At R_P = 3, every bounded batch is under 60,000 columns, so `Auto { max_workers: 32 }` dispatches
it; the gate run on six CPUs at R_P = 2 dispatched exactly the 14 batches the model predicted, with
no fallback. R_P = 4's first 24 batches, read with `--shapes` (25 minutes, one CPU):

| Batch | Rows | Columns | Lower rows | 32-worker workspace | Refused |
|---:|---:|---:|---:|---:|---|
| 21 | 41,351 | 61,182 | 495 | 19.1 MB | no |
| 22 | 60,325 | 87,240 | 830 | 27.2 MB | no |
| 23 | 83,728 | 118,917 | 1,171 | 37.1 MB | no |
| 24 | 112,192 | 156,575 | 1,688 | 48.9 MB | no |

The workspace is 312 bytes per column at 32 workers (8 per worker plus a 56-byte slot), so the cap
falls at 215,092 columns; at 16 workers it is 364,722. Columns grow 1.32 to 1.48× a batch here, so
batch 26 (about 207,000 columns at batch 25, 270,000 at 26) crosses it. M43 published 29 batches with a largest matrix of 243,285 rows; at this
row-to-column ratio (0.72) that is about 340,000 columns. From that batch on, the concurrent pass is
refused before any row moves, counted as a `fallback_batches`, and the batch runs in
`reduce_rows_against_pivots_tuned` on the calling thread: the stack M43 sampled. This is a
prediction from shapes and the gate's arithmetic, not an observation of R_P = 4's later batches;
§7 says how #2136 confirms it.

So the answer to #2136's second question is **by omission, twice over**: the shipped parallel pass
is refused on width, and the work it would share is in any case 75 to 85% reductions against pivots
that exist before the batch starts.

## 6. Tracing overhead

With tracing off the replay and the library trace are not on the shipped path at all: the stock
build has no instrumentation, and in a `research-work` build the discovery hooks only test a
thread-local that is empty outside a `measure` scope. The unit test
`tracing_off_and_on_give_the_same_rows` holds that tracing changes no row and leaves no state. In
the same `research-work` binary, the shipped kernel with the discovery trace on took 1.05× (R_P = 1)
and 1.04× (R_P = 2) its untraced time. Between the stock and `research-work` builds the load on
the box swamped the difference (0.73× at R_P = 1, 1.17× at R_P = 2), so no build-level overhead is
claimed.

## 7. For #2136: sampling R_P = 3 and a bounded R_P = 4

Build `--release` at this commit or later (no feature needed), then:

```sh
python3 -B tools/permutation_corpus.py catalog poseidon2-rf2-rp3-s0@goldilocks \
    poseidon2-rf2-rp4-s0@goldilocks > catalog.json
bin=$CARGO_TARGET_DIR/release/examples/pivot_dependency_map
# 1. Shapes and the gate at the run's worker count, cheap: F4 only. Do NOT taskset to fewer CPUs
#    than --workers, or read the unclamped_* columns, which ignore this process's parallelism.
$bin --catalog catalog.json --id poseidon2-rf2-rp4-s0@goldilocks --shapes --workers 32
# 2. The dependency map and both replays on R_P = 3, every batch (about an hour on one CPU):
$bin --catalog catalog.json --id poseidon2-rf2-rp3-s0@goldilocks --batches --panels 0,256,64 \
    --map rp3-map.jsonl
# 3. The same on R_P = 4's first K batches, bounded by --max-batches K and an outer timeout:
$bin --catalog catalog.json --id poseidon2-rf2-rp4-s0@goldilocks --batches --panels 0 \
    --max-batches 26
```

To confirm §5 in the real route, run the M43 arm (`m34_matrix --engine adaptive --workers 32
--stages`) with a bound and read `parallel_forward.fallback_batches`: a nonzero count from about
batch 26 on is the refusal. Replays hold three copies of a batch matrix, so on the late R_P = 4
batches (tens of GiB) use `--shapes` alone.

## 8. What #2155 should build

1. **Lift the width refusal first.** Charge the workspace per worker against the live-byte budget
   (or cap workers by `WORKSPACE_LIMIT / (columns × size_of::<F>())`) instead of refusing the whole
   batch, so R_P = 4's late batches get some workers rather than none. This alone changes the M43
   stop from one thread to many; it needs no new kernel.
2. **Then make the frozen work row-independent.** Use the Faugère–Lachartre order
   (`BatchOrder::FaugereLachartre`, already on `ParallelForward` through `faugere_lachartre.rs`):
   a team sweeps each lower row against the immutable reducer block with a private accumulator,
   targets scheduled by estimated work (the row's frozen products are known from its support), and
   the swept rows go to the existing concurrent echelon or a serial one. That is 85 to 91% of the
   forward products with no shared state, and 0.79× the forward-plus-backward products. #828 found
   the parallel FL order 1.08 to 2.46× over the 16-worker forward order on 31-bit cases; 64-bit
   fields and the `cyclic-7` small-control regression are what kept it opt-in, and are what #2155
   must re-measure.
3. **Panels only if pivot selection must stay the forward order's.** They keep every row identical
   but leave 35 to 65% parallel at P = 64 with a barrier every 64 rows.

Replay equality (rows for the panels, reduced rows for the sweep) is what the instrument checks
before any time is reported, and is the gate #2155 should keep.

## 9. The instrument

`examples/pivot_dependency_map.rs` is an example with no feature of its own (`research-work` only
adds the cross-check against the library trace), so the instrument-retirement rule for `research-*`
features does not apply. It should leave with #2155's study, whose note records its last commit.
