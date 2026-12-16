# Should dense 31-bit signature batches enter the four-row band? (#1972)

**Verdict:** rejected on the laptop. Both newly admitted batches missed 1.25×.

**Measured at:** `23c83ace8c252a7032d5e68fc65b3a4b3181d8cd`, 2026-12-16 UTC.
Apple M4 Pro, macOS 15.7.3 arm64, rustc 1.95.0, release with LTO off,
one worker, unpinned. [Records and reproduction](../../research/1972-dense-band/README.md).

## Which batches change?

The [existing band](../../src/linalg/lane/band.rs) already reads dense
pivots directly with NEON and AVX2. The question is whether to admit more
batches. All five 31-bit [pinned inputs](signature-matrix-replay.md) already
use the band. To test a change in admission, advance the two BabyBear MQ
recipes to batch 4, degree 5. Both are over 80% dense by the gate's measure.
The new [replay command](../guide/f4-matrix-files.md#signature-claim-matrices)
forces the band on these same saved inputs. Production dispatch is unchanged.

| Input | Batch | Dense share | Band at capture | Single ms | Band ms | Single / band | Pair range |
|---|---:|---:|---|---:|---:|---:|---:|
| mq12 | 3 | 40.96% | True | 12.334 | 10.452 | 1.182 | 1.161–1.205 |
| mq14 | 3 | 34.69% | True | 54.191 | 40.854 | 1.327 | 1.304–1.334 |
| katsura12 | 4 | 28.34% | True | 1.143 | 1.291 | 0.881 | 0.873–0.912 |
| eco13 | 4 | 6.96% | True | 0.178 | 0.230 | 0.776 | 0.751–0.797 |
| mq20-m31 | 2 | 24.87% | True | 16.942 | 12.840 | 1.317 | 1.291–1.341 |
| mq12 | 4 | 92.41% | False | 12.747 | 12.011 | 1.061 | 1.050–1.068 |
| mq14 | 4 | 81.38% | False | 175.787 | 176.563 | 0.996 | 0.992–0.999 |

Dense share counts nonzero reducer tail entries held in dense rows, divided
by all nonzero reducer tail entries. A nonempty tail is dense at 25% of
its span, from just after the lead to the last nonzero column. The admission
rule asks for at least 50% sparse entries. This initial mix does not measure
how often a pivot is used.

Each time column is a median over ten processes. Each process reports the
median of five passes after one warmup. Ratios are medians of ten paired
single / band ratios with alternating order. Each pass checks pivots,
every reduced row and the product total. The clocks cover phase A and
cascade, including worker startup, with prepared reducers. They exclude
file decoding and verification.

The gain on MQ-14 batch 3 would clear the threshold if considered alone.
That batch already runs banded. In batch 4 the best of ten ratios was below
parity. Even the best MQ-12 batch 4 ratio was below 1.07. Keep the admission
rule. The two sparse controls are slower when banded in these small replays.
Changing their existing admission would need whole-call evidence.

## Dense inner loops

For the corrected one-row step, LLVM vectorized across columns. For the
band, NEON works across four rows at one column. Both use the existing
31-bit accumulation bound. With these fields and column counts the
[one-row lane](../../src/linalg/lane.rs) needs correction because the
column count times (p − 1)² plus p exceeds the maximum u64.

| Isolated loop | Instructions | Product slots | Instructions / slot | Operand bytes / slot |
|---|---:|---:|---:|---:|
| Single, corrected | 45 | 16 | 2.8125 | 20 |
| Four-row band | 14 | 4 | 3.5 | 17 |

A one-row step reads a four-byte coefficient and reads and writes an
eight-byte cell. A full band shares that coefficient across four cells.
That saves three bytes per slot but takes more instructions per slot in
these loops. Zeros inside dense spans and idle rows still occupy slots.
The figures describe static loop bodies and operand sizes. Actual retired
instructions and cache traffic per useful nonzero product remain unmeasured.

## Scope

The Mersenne31 MQ-20 control is degree 3. The larger degree 5 and 6 pins
remain with [#2171](https://github.com/mfaulk/zeebra/issues/2171). This
experiment covers the existing Zeebra band on Apple Silicon. It leaves
the independent reference kernel, AVX2 measurements, wide-field control
and pinned whole-call qualification open. The 64-bit lane has no band
and falls outside the capture format.
