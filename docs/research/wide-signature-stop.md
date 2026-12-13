# #1940 Wide signature F4 on AIR chain 1

**Verdict:** reference. Term interning takes the most time, followed by reducer lookup. The two dense column vectors together use the most memory, followed by the run-wide table. The adaptive search tries the lead trie once. This supports investigating compact exponent storage and table costs in #1925. This study changes no solver code.

**Measured at:** Zeebra `0ac54f2b0ce6cde49a60a7dfe102edcfba7d4c6b`, 2026-12-13. Apple M4 Pro, 48 GiB, macOS 15.7.3, rustc 1.95.0, release with LTO off and research-sigf4. One unpinned worker, development figures. [Reproduction and records](../../research/1940-wide/README.md) · [All counts and trials](../../research/1940-wide/tables.md).

## Where the measurement ends

I ran signature F4 directly on the 314-variable Poseidon2 AIR chain 1 over
BabyBear in grevlex order. The example checks the exported trace witness first.
The solver has a 90 s wall budget, an 8 GB memory ceiling, a 512 MB elimination
live budget and limits of two million rows and 50,000 columns. A separate
watchdog samples process RSS about every 100 ms and kills above 8 GB or 120 s.

All four processes finished three batches and stopped at the column check after
symbolic preprocessing of batch four, before its elimination. The check runs
after materialization, so the last matrix already has 34,327 rows and 406,658
columns, up from 36,834 columns in batch three. This gives a repeatable stop
on the full input. It leaves later elimination and basis growth unmeasured.
The [earlier 55 GiB stop](1855-grobx-air-chain.md#2-the-rows) was much later
and used 16 workers. These figures cannot apportion that peak.

## Time through the stop

Medians of three instrumented solver calls, excluding AIR import, give 25.99 s
wall. The two largest native stages were symbolic preprocessing (24.32 s)
and criteria (0.88 s). Completed eliminations took 0.53 s in total.

Inside symbolic preprocessing, multiplying and interning terms and appending
their handles took **16.07 s**. That clock surrounds both calls to
`View::intern_times`, so it includes exponent work and table access together.
Reducer lookup took **7.38 s**, including an extra cache read for classification.
Materializing columns, sorting and remapping handles took 0.84 s. These clocks
include instrumentation overhead. The separate support census is excluded.

Of 450,634 column queries, 33 had no new basis elements to search, 450,600
scanned and **one** used the trie. That query entered 340 internal nodes
including the root and visited 343 child entries passing the exponent bound,
the engine's cost counter. This is a single observation in batch three.
The adaptive rule first requires more than 32 new elements, then compares
their count with eight times mean child visits. After that query the threshold
was 2,744, well above even the final basis size of 409. Trie depth matters
for that choice but accounts for little of the measured lookup time.

In the separate census 445,542 queries (98.9%) had a nonzero exponent in
variables 65–314. Of all queries, 440,712 (97.8%) had such support and a zero
fixed mask. A zero query mask can still rule out leads using the first 64
variables. The census measures missing support information, not the number
of extra exact comparisons a wider mask would save.

## Memory at the column check

The two column vectors hold the same monomials in discovery and sorted order.
Each costs 406,658 × 314 × 4 = 510,762,448 bytes. Together they occupy
**1,021,524,896 bytes**. The **679,477,248-byte** table is the largest
individual allocation group, with 408,011 entries, reducer cache and slots.
Row handles and row descriptors together add 551,180,444 bytes. Basis terms
already use IDs and coefficients and take only 22,994,392 bytes.

The [allocation table](../../research/1940-wide/tables.md) sums vector capacities
and slice payloads at that instant to 2,565,927,312 bytes. Inputs include the
engine's normalized copies and hashes. Positions include column IDs and
permutations. Metadata covers basis descriptors, masks and auxiliary indexes.
The count excludes the caller's polynomials, outer selection buffers, map nodes,
allocator overhead and earlier temporary peaks. Unused capacity need not be
resident. Sampled process peaks ranged from 2.32 to 2.41 GB (decimal).

## Pair accounting

All 83,436 pair visits created nonsingular pairs. The product criterion removed
77,938. Koszul syzygies removed 1,322 and zero-row syzygies removed none.
That leaves exactly 4,176 queue pushes, so the combined syzygy counters
leave no additional rejections at selection here. Selection rejected 342
rewrites and 215 duplicates. Including the 314 input entries and subtracting
2,322 still pending gives 1,611 selected targets. The reported 1,613 includes
two more from reducer promotion during elimination.

## Which conventional F4 remedies transfer?

- Compact exponents (#1939) address both column copies and the table. Keeping
  handles longer (#1941) could avoid a copy. The current sort already orders
  positions, so changing the comparator alone leaves both allocations.
- The additive hash and interning proposed in #1942 already exist here.
  Measuring probes (#1410) could separate their cost from dense multiplication.
- Wider support masks (#1937) and cheaper failed divisibility checks (#1916)
  have a large scan population to test. A speedup still needs measurement.
- Pair update and storage (#1936, #1938) have little leverage at this stop.
  The pair loop outside criteria took 0.02 s and queued vectors used 3.91 MB.
  The [conventional F4 study](1909-air-chain-attribution.md) covers the shipped route.
