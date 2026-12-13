# Why the abandoned Poseidon2 signature attempt spent 253 seconds in symbolic preprocessing (#1769)

**Verdict:** reference. Keep the existing Poseidon2 dispatch rule. The rejected batch alone required at least 7.9 billion sparse entries before the live budget could stop it.

**Measured at:** `8acc419b` on the Threadripper PRO 5995WX in
[M41 package C](m41-c-stage-table.md) and `14e690d8` on an M4 Pro with the
[private timing overlay](../../research/1769-symbolic/README.md). Eight workers,
forced signature route, Goldilocks Poseidon2 RF=2, RP=3, seed 0.
[Records and tables](../../research/1769-symbolic/tables.md).

## The dispatcher can skip this attempt

The [M42 adoption run](m42-r-adoption.md) answers the routing question. With
`sparse_high_degree` enabled by default, the dispatcher sends this input directly
to conventional F4. At 32 workers it took 119.7 s against 121.0 s for forced F4.
The [rule](m42-r-row-sized-rules.md) checks nonlinear degrees and input density.
It predicts neither the stopping matrix nor the memory limit. The evidence for
this branch still covers only Poseidon2. There is no reason here to add a general
abandon timer or change the budget for other families.

## What the 253 seconds paid for

The two clean M41 forced attempts spent 252.926 and 248.780 s in symbolic
preprocessing across 17 batches. The clock includes the last batch. Starting
with target multiples, the engine looks for a reducer for each newly encountered
column. Multiplying that reducer by a monomial can introduce more columns, so
the search repeats until no more rows are needed. It then sorts columns and
rewrites every row's handles. Both runs counted 2,052 targets (including
promotions), 17,615,144 reducer rows and 14,868 pieces sent through the team.
Columns are shared across rows, but every occurrence needs a handle.

The size of the last batch can be bounded without assuming the high-water
dimensions occurred together. In Z0's `src/grobner/sigf4/engine.rs`,
`batch_fixed_bytes` charges 16 bytes per Goldilocks sparse entry, two u32 pivot
maps, one field workspace and a bitset. Lane64 and row reuse were off.
For C columns the overhead is `16 C + 8 ceil(C / 64)` bytes.

The stop reported 126,598,896,160 bytes against a limit of 68,720,000,000.
That gap identifies the initial charge. Later charges are individual output
rows. The serial cascade stops on the first excess. In `claim.rs` each worker
that crosses the limit sets the stop flag before it can take another row.
Even eight simultaneous full-width rows at the observed maximum of 5,517,159
columns could overshoot by only 706,196,352 bytes. Subtracting the maximum
overhead from the reported charge and dividing by 16 gives at least
7,906,870,748 entries. With at most 5,500,867 rows that is over 1,437 entries
per row on average. This is a bound on sparse work. Process RSS is accounted separately.

## Which work dominates the prefix?

On the M4 Pro, forcing the same input through the first 12 symbolic batches
gave identical counts in three processes. From batch 10 to batch 12, columns
grew 2.47× (339,748 to 838,453) while entries grew 4.80× (61,536,244 to
295,256,578). More rows and longer rows compound. Batch 12 started with 117
targets and added 827,156 reducers before hitting the 600,000-column cap.

Building rows took 75–86% of total symbolic time in each replay. Almost all of
that time was inside the loop that copies term IDs into pieces, scans products
against the monomial table, merges first occurrences in order and fills row
handles. The timer includes synchronization. Serial reducer searches and
preparation took 216–221 ms per run and column ordering and renumbering took
310–312 ms. The team loop varied substantially, even reversing the timing order
of the last two batches in some runs. These clocks cannot separate waiting
from useful work inside that loop.

The entire prefix held 547,549,620 entries summed across batches. The historical
rejected batch alone was over 14 times that size. This explains why a late
budget stop leaves so much symbolic work in the call. The M41 records lack
subphase clocks, so the local shares cannot assign exact seconds on the
workstation or establish why scaling flattened above eight workers.
