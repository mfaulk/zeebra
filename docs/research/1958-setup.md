# Where signature F4 spends elimination setup time (#1958)

**Verdict:** reference: a census or count, not a switch ([`m45-a-baseline.md`](m45-a-baseline.md) §4). Ordered row conversion awaits the 32-worker benchmark. Keep the serial pivot map. No shipping code changes.

**Measured at:** `70e0647807aad1f8ccef9e962ff792fac32962a2`, 2026-12-13.
Apple M4 Pro, macOS 15.7.3 arm64, 48 GiB, rustc 1.95.0, release without
LTO, `research-sigf4`. [Reproduction and records](../../research/1958-setup/README.md)
and [each process](../../research/1958-setup/tables.md).

## What moved

The engine already has symbolic column handles. For a target it pairs
each handle with a coefficient. For a reducer on the lane path it makes
a temporary field row, then packs the monic row into the lane format.
That second path dominates setup. The first two timing columns below separate
those paths. The pivot column measures filling the lookup table after
allocating and initializing it.

| Row | Target conversion | Lane packing and shared rows | Pivot fill | Total setup | Allocator in separate run | Setup in that run |
|---|---:|---:|---:|---:|---:|---:|
| MQ-12 | 9.35 | 104.00 | 0.16 | 113.73 | 21.31 | 105.22 |
| Katsura-13 | 7.51 | 162.37 | 0.72 | 171.65 | 35.83 | 188.97 |
| MQ-14 | 61.17 | 1283.67 | 1.09 | 1346.84 | 332.67 | 1378.49 |

All times above are milliseconds at eight workers. The ordinary serial
setup columns average two processes. A separate serial setup build timed
calls to the system allocator on the caller during setup, including frees
and reallocations. Its time overlaps both conversion paths and includes
timer overhead. It accounts for about a fifth to a quarter of that build's
setup. First writes to allocated pages outside allocator calls stay with
the conversion. The other setup cuts cover initialization, splitting
columns, allocating the pivot array, assembling metadata and lane selection.
The summary checks that the disjoint cuts sum to the engine's clock.

## Experiment

In a private source copy, `SETUP=team` dispatches target conversion and
ordinary lane packing independently above a fixed minimum of 65,536 terms
per pass. Each uses the existing worker budget and scoped `team::run`
including the caller. These are separate launches before phase A.
The caller prepares borrowed term views and transfers the column vectors.
Workers allocate their own output rows. Each owns one contiguous chunk,
and the caller concatenates results in chunk order. The pivot map,
signatures and policy stay on the caller. The one-worker arm bypasses
both jobs. These fields support concurrent jobs. A shipping version would
need a serial fallback for fields that decline them.

The check arm rebuilds every dispatched row serially from a copy of its
inputs. It compares ordered column and coefficient pairs, unpacking lane
rows first. The same packing routine and policy apply to each row, with
no change to its position. The check covers matrix contents, including
the lead. Allocation addresses and padding are outside the comparison.
All modes must match the input and ordered basis digests across worker
counts, and batch dimensions and lane choices within each count.

## Whole calls

| Eight workers | Base wall s | Team wall s | Wall speedup | Setup speedup | Peak ratio |
|---|---:|---:|---:|---:|---:|
| MQ-12 | 0.844 | 0.758 | 1.114 | 4.764 | 1.057 |
| Katsura-13 | 1.238 | 1.098 | 1.127 | 3.605 | 1.038 |
| MQ-14 | 32.552 | 31.463 | 1.035 | 5.715 | 1.009 |

On MQ-14 the base setup is just 4.1% of wall at this count. Removing
it entirely would yield at most 1.043× with all else fixed. Moving it
from 1347 to 236 ms saved about as much as the whole call gained.
At one worker the largest slowdown was 0.2% (MQ-14) and the largest peak
ratio was 1.064 (Katsura-13). One pair per row gives a smoke check only.

The square full MQ rows use seed zero. MQ-14 uses BabyBear, MQ-12 and
Katsura-13 use 2³¹ − 1. All use graded reverse lexicographic order.
Each call ran in a fresh unpinned process. At eight workers the order was
base, team, team, base. At one worker it was base, team. Speedups divide
mean base time by mean team time. Peak ratios divide the largest team
RSS by the largest base RSS at the same count. RSS covers the whole
process including digest generation. Wall covers the solver only, including
the per-batch instrumentation in both arms. Validation and allocator
runs are excluded from the ratios.

These short development runs establish where to spend the next benchmark.
Repeat on a pinned host at 32 workers on MQ-14. Require at least 1.05×
whole-call speedup, at most 1.02× one-worker time and 1.10× peak RSS,
and repeat the eight-worker controls and matrix checks before adoption.
