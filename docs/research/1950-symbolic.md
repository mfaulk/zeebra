# How much symbolic work can MinRank reuse? (#1950)

**Verdict:** reference: a census or count, not a switch ([`m45-a-baseline.md`](m45-a-baseline.md) §4). At q = 7 the existing buffer closes an estimated 41% of the symbolic gap. Prioritize throughput and repeat at q = 8 on the bench host.

**Measured at:** Zeebra `c768ae3c3d29993335ad82ed07154be6238ca046` and grobx
0.202.1 `0ac297af`, 2026-12-13, Apple M4 Pro, one worker, unpinned.
The historical stage comparison uses [#1787](1787-small-field-gap.md)
at `610eb940` and the same grobx revision. [Protocol and records](../../research/1950-symbolic/README.md)
and [per-degree tables](../../research/1950-symbolic/tables.md).

## Work

The GamBa MinRank input at GF(32003) has six variables and 21 generators.
The control is planted dense MQ-20 at GF(31), seed 20, 40 equations.
Both use graded reverse lexicographic order. Every solve matched the
archived reduced-basis digest. Zeebra's target and reducer totals match
the earlier census. The grobx replay matches the archived input hash,
kept count and entry count.

| One worker | MinRank q = 7 | Planted MQ-20 |
|---|---:|---:|
| Zeebra matrix entries | 77,768,024 | 102,082,034 |
| New monomial ids during symbolic preprocessing | 10,389 | 23,235 |
| Hash lookups / slots read | 77,748,366 / 83,669,319 | 102,052,715 / 123,056,682 |
| Reducer requests / searches after cache | 68,192 / 67,268 | 37,784 / 37,553 |
| Repeated reducer rows / all reducers | 14,372 / 19,658 | 6,085 / 29,319 |
| Terms in repeated rows | 52,327,640 | 10,266,527 |
| grobx matrix entries | 87,578,840 | 103,102,328 |
| grobx kept rows / reducers | 10,960 / 27,428 | 0 / 35,474 |
| Terms in kept rows | 44,325,429 | 0 |

On MinRank, degrees 15–17 account for 29.74 million repeated terms.
At degree 17 only 11 new ids enter the table while 10.54 million lookups
remain. These are exact repeats of an element and multiplier from the
preceding batch. The grobx count uses its own definition of kept rows.
A private counter sums their column spans, since counting rows alone
misses the higher density of the late matrices.

## Work and throughput

Use the two engines' symbolic clocks together from the archived stage
run. Zeebra includes the initial generator batch. grobx reports the
signature rounds after its input echelon step. Both exclude final
interreduction. A unit here is a monomial occurrence in a matrix row.
A kept row still costs traversal and remapping, so rates per entry
outside kept rows include that overhead.

| Input | Zeebra ms | grobx ms | Zeebra ns/entry | grobx ns/entry | grobx ns/entry outside kept rows |
|---|---:|---:|---:|---:|---:|
| MinRank | 343.203 | 106.465 | 4.413 | 1.216 | 2.461 |
| MQ | 846.729 | 322.444 | 8.295 | 3.127 | 3.127 |

Price the difference in gross entries and the kept entries separately
at grobx's rate outside kept rows. Divide each by the stage time gap.
On MinRank, lower gross volume saves Zeebra 10.2% of the gap, kept rows
cost it 46.1%, and the residual rate difference accounts for 64.1%.
On MQ the split is −0.6%, zero and 100.6%. This accounting depends on
the rate chosen. At Zeebra's rate MinRank's kept share rises to 82.6%,
so counts alone cannot settle the half-gap threshold.

## Direct check with Zeebra's existing buffer

In two fresh pairs with reversed order, the 64 MiB buffer served all
14,372 recurring MinRank rows and 52,313,268 terms, exactly the repeated
terms less one known lead per row. Mean symbolic wall fell from 343.1 to
247.1 ms. Whole calls averaged 2.541 and 2.457 s. On MQ, 5,964 rows were
served and symbolic time fell from 824.5 to 786.2 ms. Mean whole-call
time rose slightly from 59.95 to 60.26 s.

Divide the measured fractional symbolic saving by the archived fractional
gap `1 − grobx_time / Zeebra_time`. This gives 40.6% on MinRank and 7.5%
on MQ if the measured saving transfers. This is a projection across builds,
and the buffer's own costs are included. The residual includes all other
stage differences. It cannot be assigned to hash probes alone.

For the laptop rows the measured intervention favors investigating
throughput (#1410, #1942). Repeat the counts and stage comparison at
q = 8 before drawing a conclusion for the larger case. Multiple workers
need separate accounting because the current buffer selects serial
symbolic preprocessing. No default changes.
