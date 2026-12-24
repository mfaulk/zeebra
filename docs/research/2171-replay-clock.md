# Why does a saved signature batch replay faster than the engine ran it? (#2171)

**Verdict:** reference. The Eco-13 gap is warming: its first replay pass
reads 1.10 of the engine clock and its later passes 0.88, on the same
clock boundary. The observer costs nothing this laptop can resolve.

**Measured at:** `6dab83f8f9b3abc24aa40594a7542f16773c1011`, 2026-12-24 UTC.
Apple M4 Pro, macOS 15.7.3 arm64, rustc 1.95.0, `--release`, one worker,
unpinned, other builds running (load average 9 to 18): development
figures. [Records and reproduction](../../research/2171-replay-clock/README.md).

This settles items 2 and 3 of #2171 on the laptop. Item 1, the large
pins, needs the bench host. It follows
[the #1952 note](signature-matrix-replay.md), which left Eco-13 at 0.867
of the engine clock and two figures unmeasured.

## Cold and warmed replay

The engine clock and the replay clock are the same two fields of the
same claim report, phase A plus the cascade, so there is no boundary
difference to find. What differs is that the engine meets a batch once,
and the replay's median is over passes that follow a verification pass
on the same prepared rows. The driver now prints that first pass too.

Median over seven rounds, each a new capture and a new replay process,
with the range in brackets:

| Case | Engine, ms | First pass / engine | Later passes / engine | Later / first |
|---|---:|---:|---:|---:|
| eco13 | 0.318 | 1.104 [1.047, 1.167] | 0.877 [0.824, 0.897] | 0.787 [0.769, 0.807] |
| katsura12 | 1.495 | 1.026 [0.480, 1.033] | 0.960 [0.445, 0.984] | 0.936 [0.927, 0.952] |
| mq12 | 11.332 | 1.000 [0.884, 1.232] | 0.987 [0.904, 1.011] | 0.993 [0.801, 1.035] |
| mq14 | 44.638 | 0.981 [0.827, 1.022] | 0.985 [0.923, 1.017] | 1.000 [0.979, 1.117] |
| mq20-31 | 12.824 | 1.001 [0.987, 1.228] | 0.988 [0.950, 1.034] | 0.988 [0.785, 1.039] |
| mq20-m31 | 14.123 | 1.008 [0.990, 1.084] | 1.005 [0.994, 1.030] | 0.997 [0.918, 1.040] |

The engine's clock sits between the two replay clocks, and the spread
between them shrinks as the batch grows: 21% on a 0.3 ms batch, 6% at
1.5 ms, about 1% from 11 ms up. Eco-13's later passes read 0.877 here
and 0.867 in the earlier note, so the earlier figure was the warmed
pass. Its first pass misses the 5% target on the other side in every
round. That pass runs in a process that has done nothing else, where
the engine reaches batch 4 after three batches of the same code; the
records do not separate that from the cost of meeting the rows cold.

So the 5% acceptance holds for batches of about 10 ms and more on either
clock, and cannot be met by either on Eco-13's batch. A kernel compared
on a batch this small should be compared replay against replay, not
against the recorded engine time. The wide ranges on the larger cases
are single rounds disturbed by the other builds.

## Bytes addressed per product

`Snapshot::stream` reduces each target in column order against the
reducers its signature admits and the elements found before it, checks
that this gives the captured rows, and counts what the applied pivots
address. Pivot bytes are the rows as the lane stores them (columns and
values for a sparse pivot, the whole span for a dense one). Cells are
the accumulator cells an application touches, a dense pivot's zeros
included. Streamed bytes are the pivot bytes plus one read and one
write of each cell. It is a count of addressed bytes, not measured
memory traffic, and it does not see reuse of a pivot still in cache.

| Case | Cell, bytes | Products | Applications | Pivot bytes / product | Cells / product | Streamed bytes / product |
|---|---:|---:|---:|---:|---:|---:|
| eco13 | 8 | 52,013 | 1,133 | 8.51 | 1.23 | 28.19 |
| katsura12 | 8 | 1,304,701 | 11,602 | 8.98 | 1.82 | 38.02 |
| mq12 | 8 | 27,027,542 | 174,924 | 9.02 | 1.96 | 40.45 |
| mq14 | 8 | 121,127,565 | 405,737 | 8.89 | 1.90 | 39.31 |
| mq20-31 | 4 | 38,748,366 | 113,132 | 4.20 | 1.38 | 15.24 |
| mq20-m31 | 8 | 41,417,967 | 116,954 | 6.89 | 1.37 | 28.80 |

The earlier `input_bytes/product`, the sparse input divided by
products, read 0.03 to 1.04 on these batches. A pass addresses 15 to
40 bytes per product, because a pivot is applied many times.

On five batches the count's products equal the kernel's. On Katsura-12
the count does 1,304,701 and the kernel 1,389,070, 6.5% more. The count
clears each column once, in order. The kernel clears reducer columns
before it applies the batch's new elements, which can refill a reducer
column and clear it a second time. That is the likely source and was
not confirmed by counting inside the kernel, so the Katsura-12 row
describes the count's reduction, and the kernel's may differ by that
much.

## Overhead with capture off

Whole-run wall clocks, in rotating order: no observer, an observer that
offers no sink, and a sink that selects no batch. Ratios to the run
with no observer, median and range:

| Case | Rounds | No observer, ms | No sink | Sink, nothing selected |
|---|---:|---:|---:|---:|
| eco13 | 9 | 3235.6 | 1.041 [1.021, 1.066] | 1.039 [1.017, 1.051] |
| eco13, repeated | 12 | 3120.5 | 1.005 [0.916, 1.032] | 1.004 [0.983, 1.030] |
| katsura12 | 15 | 879.6 | 1.007 [0.966, 1.119] | 1.002 [0.987, 1.025] |
| mq12 | 45 | 32.3 | 0.998 [0.737, 1.420] | 1.001 [0.760, 1.746] |
| mq14 | 15 | 272.8 | 1.035 [0.863, 1.722] | 1.038 [0.983, 1.755] |

A sink that selects nothing reads the same as no sink in every row, so
the capture hook itself shows no cost when unused. Whether attaching an
observer at all costs anything is not resolved: the first Eco-13
session read 4% in all nine rounds and the session straight after read
0.5% with a range that includes 1; MQ-14 read 3.5% with a range from
0.86 to 1.72. An observer also turns on the
per-batch stage clocks, which is where a real cost would come from. A
run without an observer, which is every route the library takes by
default, does not pay it. The build has `research-sigf4` on in all
three arms, since the entry point with no observer is public only
there.

## What remains

- The large pins (#2171 item 1) on the bench host.
- A pinned read of the observer's cost on Eco-13, if anything comes to
  depend on it.
