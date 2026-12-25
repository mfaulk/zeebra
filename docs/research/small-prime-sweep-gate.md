# #1949 Small-prime final interreduction by column occupancy

**Verdict:** rejected as a default: the 512-entry gate of `interreduction_lane` stays opt-in after M45's pinned read ([`m45-s-signature.md`](m45-s-signature.md) §4; final table in [`m45-s-combined.md`](m45-s-combined.md) §5). Blocking row: BabyBear Noon-9 at one worker, 1.083 of off; Noon-10, 1.063. When written: A minimum of 512 entries per column selects both MinRank sweeps and avoids packing all four Noon sweeps in the census. Keep the rule opt-in until the pinned comparisons at 1, 8 and 32 workers.

**Measured at:** `adcfba200a011516fef2a1196e454a336aeee577` for the one-worker probes and `af0b488b` for the [#1843 census](1843-small-prime-lane-rule.md). The probes ran on an Apple M4 Pro, 48 GiB, macOS 15.7.3, rustc 1.95.0, release with LTO off and research-sigf4, 2026-12-13. Unpinned development figures. [Reproduction](../../research/1949-sweep/README.md) · [All rows and counts](../../research/1949-sweep/tables.md).

## A decision before packing

By the time the signature engine knows the actual number of coefficient
products, it has finished the sweep. It already has the nonzero count and
column count after symbolic closure. A column that occurs in many rows
offers more chances to use the same pivot. The rule compares the mean
number of entries per column with a minimum before allocating lane rows.
It counts seed and reducer entries together. The comparison uses integer
division and needs no additional matrix pass.

| Fixture | Products per entry | Entries per column |
|---|---:|---:|
| Noon 6–9, GF(32003) | 0.36–2.10 | 14.9–123.2 |
| MinRank q = 7, 8, GF(32003) | 89.00–270.51 | 839.4–2,701.2 |
| Planted MQ 18, 20, GF(31) | 4.86–5.37 | 9.7–10.6 |
| Katsura-11, GF(32003) | 3.69 | 248.1 |
| Eco-12, GF(32003) | 48.87 | 145.1 |

512 is the first power of two above the largest control's occupancy.
This is a conservative fit on these rows. Eco illustrates the limitation.
It reuses entries much more than Katsura at lower occupancy. The proxy can
miss a profitable sweep, and the census gives no independent validation of
the threshold. The existing unconditional switch remains available.

## Noon-7 and the allocation hypothesis

At GF(32003) the [pinned M43 L study](m43-l-adoption.md) found a 0.995
call ratio with the elimination lane enabled but never admitted, and 1.033
with the elimination rule and the unconditional final lane. That distinguishes
two different costs behind the earlier laptop concern.

On this laptop, `off` disabled the elimination lane, `never` enabled it with
a reuse minimum of 4,294,967,295, and `default` used the shipped reuse rule.
All three admitted zero elimination batches. In five counted processes each,
all three used 29,436 allocation requests and 25,999,601 requested bytes.
Their 13 elimination workspaces totaled 124,460 payload bytes and 125,476
budgeted bytes. The last two workspaces scan and omit the touched words
still included in the charge. Both the field and the small lane use four
bytes per cell here. The budget accounts for the enabled lane, while
`ReducerBlock::workspace` constructs scratch for the selected representation.
There is no unused wider buffer to defer on this fixture.

With the default elimination rule, always packing the final sweep (`pack`)
added 1,481 requests and 1,093,616 bytes. The gated sweep (`gate`) restored
the default counts. In fifteen separate timing repetitions per arm, median
final stage times were 1.835 ms default, 2.410 ms packed and 1.829 ms gated.
This comparison includes the entire final stage. It does not isolate the
packing instructions from the subsequent arithmetic.

## Positive cases and remaining decision

On MinRank q = 7 the final stage fell from 0.919 s to 0.104 s. At q = 8 it
fell from 28.834 s to 2.160 s and the full call from 76.522 s to 49.800 s.
These are single reads per arm. All 104 probe calls reproduced the earlier
basis digests, row and column counts, nonzeros and products. The gated
adaptive arm also matched conventional F4 on the quick and nightly equality
tiers. The gate leaves 31-bit interreduction and batch admission unchanged.

For the bench host, compare the shipped elimination rule alone and with
`--interreduction-lane --interreduction-min-column-entries 512` against M43
Z0. Include the M40 guards and every Noon row. Require identical digests,
no guard above 1.02 of Z0 and q = 8 final interreduction at most 0.20 of
Z0. A default change needs its own PR.
