# What narrower sparse pivots save per 31-bit product (#1974)

**Verdict:** rejected. In a one-row scatter the largest read ratio from narrowing columns is 1.143×, below the 1.2× stop rule.

**Measured at:** `ac69789d` with [counting overlay](../../research/1974-sparse-bytes/README.md),
Apple M4 Pro, aarch64 macOS, rustc 1.95.0, release, research-sigf4, LTO off,
one worker. The [#1572 samples](../../research/1572-sparse-arm-screen/) are from
`ee4d5b7e`, release with research-lane-census. Counts only. No timing or cache measurement.

## Which bytes

Count operands of the inner scatter per nonzero pivot-tail product. Exclude the lead,
the outer column scan, row headers and the multiplier loaded once per application.
Count an accumulator load and store separately. This is logical traffic. Cache lines,
write allocation, hardware prefetch and hits on reused coefficients can change physical traffic.
In [lane.rs](../../src/linalg/lane.rs) the wide step updates a u64 cell with a u32
coefficient. Sharing the basis array removes a copy at construction. Each step still
needs its coefficient. Both fields here use four-byte coefficient payloads in the probe.

| Layout | Index | Coefficient | Cell read | Total read | Store | Total | Default ÷ reads |
|---|---:|---:|---:|---:|---:|---:|---:|
| Zeebra sparse, shared wide or grobx one-row wide | 4 | 4 | 8 | 16 | 8 | 24 | 1.000 |
| Shared narrow or grobx one-row narrow | 2 | 4 | 8 | 14 | 8 | 22 | 1.143 |
| grobx four active, wide | 1 | 1 | 8 | 10 | 8 | 18 | 1.600 |
| grobx four active, narrow | 0.5 | 1 | 8 | 9.5 | 8 | 17.5 | 1.684 |

The [grobx 0.202.1 layout](m38-31bit-counts.md#84-pivot-row-layout) uses two-byte
reducer columns up to 65,536 columns and four above or for new pivots. The last two
rows give best cases for **another traversal**, amortizing a pivot over four targets.
For two or three active lanes the narrow band reads (32 + 6) / active bytes per
useful product. One active lane takes the one-row path. Band-enabled rounds do not
tell us occupancy. Counting only pivot bytes gives 8/6, omitting half the original reads.

Perfect four-way sharing can exceed the 1.5× build threshold on reads alone,
but the wide band already does so. Narrowing within that band buys 10/9.5.
Including stores gives at most 24/17.5 across traversals and 24/22 within one row.
Thus there is no 1.5× index-layout case for a new encoding. See the separate
[band census](m39-band-census.md) for the traversal question.

## Replay on Mersenne31

The collector takes every archived application in order, using #1572's seeded trace
(seed 1974). It compares the shipped corrected `SparsePivot31::apply` against the actual
`apply_shared` kernel with wide and checked u16 columns. The coefficient payload is
the saved raw u32 vector with a skipped lead. Both outputs match every touched cell
after every application and the entire final row. Each byte total multiplies the
product count by the corresponding one-row read cost above.

| Sample | Pivots | Applications | Width | Products | Shipped or wide B | Narrow B |
|---|---:|---:|---:|---:|---:|---:|
| Eco-13 | 341 | 344 | 20,755 | 93,309 | 1,492,944 | 1,306,326 |
| Katsura-12 | 120 | 120 | 10,779 | 91,292 | 1,460,672 | 1,278,088 |

These sampled columns fit. The files omit the full batch width and which pivots
were reducers. Treating **all** pivots as shareable gives the maximum saving.
The actual switch applies only to eligible reducer rows.

## The switch on BabyBear

Run the serial signature engine twice per input, default and `shared_lane_reducers`.
Count tail entries per application in the sparse 31-bit branch of `reduce_in`.
Both calls agree on basis SHA-256, target and batch counts, lane batches, all batch
products and sparse products. A second collection reproduced the counts and heap peaks.
No shared wide applications contributed products. With N sparse products and S shared
narrow ones the mean read is 16 − 2S/N. The rest retain owned four-byte indices.

| Input | Sparse products N | Share of batch products | Shared narrow S | B read/product | Default ÷ shared | Peak heap MiB default → shared |
|---|---:|---:|---:|---:|---:|---:|
| Eco-13 | 135,627,011 | 3.14% | 108,390,791 | 14.402 | 1.111 | 134.16 → 98.38 |
| Katsura-12 | 27,308,161 | 1.87% | 26,130,286 | 14.086 | 1.136 | 59.82 → 44.74 |
| Chandrasekhar-H 13 | 17,184,999 | 0.21% | 16,010,231 | 14.137 | 1.132 | 467.10 → 366.99 |
| Dense MQ-12, 24 equations, seed 12 | 269,585 | 0.40% | 269,585 | 14.000 | 1.143 | 5.28 → 5.23 |

MQ shows why the denominator matters. All its sparse products benefit, yet only
0.40% of its batch products take this step. The tracked heap peak falls most in
absolute terms on H. That includes holding the reducer rows across the whole batch.
Neither peak nor product share measures time. The count closes #1974 below 1.2×.
No new delta encoding, change of default or pinned adoption run follows. The
1.10× call speed and 1.02× guard limits remain untested.
