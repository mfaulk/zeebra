# Can early batches choose between conventional and signature F4? (#1944)

**Verdict:** rejected. The cheaper first batch on the AIR chain cost 15% of the winning call, above the 10% limit.

Keep #1943 and #1946 as budget protections. This study changes no route.

**Measured at:** `10bda8aef05491d7b948bcafd2bea23848452c6f` with a private measurement
overlay, Apple M4 Pro, macOS 15.7.3 arm64, rustc 1.95.0, release with LTO disabled,
default features plus `research-sigf4`. Unpinned development counts and timings.
[Records and replay](../../research/1944-prefix/README.md) ·
[Every batch, cost and threshold](../../research/1944-prefix/tables.md)

## The cost gate fails before classification

The rule must choose correctly on every family while spending less than 10% of the
winner's time. For the height-one BabyBear AIR chain, even a single arm misses that
budget. No matrix batch has completed at 5% of winner wall. Reading both arms in
parallel would still require waiting for the slower first batch at these speeds.

| Workers | Winning F4 call (ms) | F4 first batch (ms) | Signature first batch (ms) | Serial total / winner | Peak MiB at first batch, F4 / signature |
|---|---:|---:|---:|---:|---:|
| 1 | 1,420 | 257 | 216 | 33.3% | 863 / 601 |
| 8 | 1,353 | 255 | 214 | 34.6% | 862 / 576 |

The first F4 matrix has only 32 rows and 33 columns, yet by then F4 has formed
54,285 pair LCMs. Measuring just elimination would miss the cost of getting there.
The signature call stops at its live-byte limit after three matrices at each team size.

## Transfer across families

There were 23 cells and 22 observed winners. Both MQ-15 calls hit the live limit,
so its prefixes remain in the tables without a winner or a vote. All 17 pairs
that completed on both arms agreed on the reduced basis digest. Signature finished
before the stops on Noon-10 and MinRank q=8.

For each k, fit a threshold on all other families and predict the held-out family.
Repeat with each family held out, keeping worker counts together. Try each engine's
reading alone and the signature minus F4 difference where both supply a value.
None of the 215 tests was error-free even on the cells it covered. The table shows
one lowest-error reading per k among those covering all 22 labels. Choosing after
seeing the errors makes these optimistic summaries.

| k | Reading | Held-out errors | Worst probe / winner |
|---:|---|---:|---:|
| 1 | Signature minus F4 new leads | 7/22 | 34.6% |
| 2 | F4 pending pairs | 6/22 | 49.1% |
| 3 | Signature degree | 6/22 | 171.2% |
| 4 | F4 degree | 8/22 | 96.7% |
| 5 | F4 estimated live bytes | 6/22 | 227.5% |

For example, on the 15-equation bilinear seed 1, signature won at one worker
(461 vs 619 ms) and F4 won at eight (142 vs 342 ms). All five signature batches
gave identical count signals across those worker settings. Poseidon2 also flipped,
from signature at one to F4 at eight. On this build both MQ10 and Katsura-9
favored signature at four and eight workers, so that historical contrast did not
recur. The [full tables](../../research/1944-prefix/tables.md) also show the
reverse experiment, fitting on one family and predicting the others.

## Scope and limits

Each arm ran once per cell per budget, conventional first, in its own process. A cell
is one fixture and team size. The panel pairs KoalaBear Poseidon2 RF2/RP3 seed 0
with the AIR chain, spans three BabyBear 6×6 bilinear systems with 14, 15 and 18
equations, and includes square Kipnis–Shamir 8×8 k=4 r=6 seed 1 over GF(31).
Over GF(32003) it includes random MQ10 seed 11, Katsura-9, Cyclic-7 and Reimer-6
for degree spread, Noon-10 and GamBa MinRank d=3 p=2 q=8 r=2. Full MQ-15 seed 0
uses Mersenne31. Small differences on this laptop can change with load.

The initial live estimate limit was 600 MB per engine. After early stops, both arms
of Poseidon2, Noon and MinRank were rerun at 3 GB with F4 dimensions allowed up to
two million. Tables use those reruns throughout for the three fixtures. Wall limits
were 45 seconds for Noon and MinRank and 25 seconds otherwise, checked by the engines.
A completed arm wins against a stop only if it finished before the other arm stopped.
The operating system's process peak includes input preparation. Engine estimates
cover a narrower set of allocations. Neither arm reuses work from the other.

The result concerns fixed thresholds on these completed batches. It leaves open a
cheaper observation during setup or a model that explicitly includes worker count.
