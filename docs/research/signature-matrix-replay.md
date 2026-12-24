# Can a saved signature batch reproduce the claim kernel? (#1952)

**Verdict:** pending. All six laptop matrices reproduced every result row and
product count. Five median replay times were within 5% of the engine clock.
Eco-13 missed the target in all five runs.

**Measured at:** `3da14cbe79630d6d6be0ca27d291ae3b6a7f537c`, 2026-12-14 UTC.
Apple M4 Pro, macOS 15.7.3 arm64, rustc 1.95.0, release with LTO off,
one worker, unpinned. [Inputs and reproduction](../../research/1952-signature-matrix/README.md)
and [clock boundaries](../guide/f4-matrix-files.md#signature-claim-matrices).

| Case | Products | Median replay / engine | Range |
|---|---:|---:|---:|
| mq12 | 27,027,542 | 0.994 | 0.986–1.011 |
| mq14 | 121,127,565 | 0.994 | 0.984–1.001 |
| katsura12 | 1,389,070 | 0.964 | 0.942–0.992 |
| eco13 | 52,013 | 0.867 | 0.857–0.879 |
| mq20-31 | 38,748,366 | 1.040 | 1.014–1.051 |
| mq20-m31 | 41,417,967 | 0.963 | 0.950–0.994 |

Each of five runs generated a new file, then started a fresh replay
process. The ratio divides the median of three verified replays after
one verification pass by that capture's single engine time. Both clocks
include worker startup. The engine sees each batch once and replay
reuses its prepared rows. This asymmetry could matter most on Eco-13,
which has by far the least work. The data do not establish the cause.

The single-row alternative also reproduced the captured results. The
table uses the original band decision throughout. The MQ-20 controls
here are degree 3. The degree 5 and 6 batches and MinRank still need
a large-memory host. Actual bytes streamed per product and overhead
with capture disabled remain unmeasured.

Later: [#2171](2171-replay-clock.md) read the first replay pass beside
the later ones (Eco-13's 0.867 is the warmed pass), and those two
figures.
