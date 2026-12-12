# Symbolic preprocessing in the signature engine: what could run beside itself (#1636)

**Verdict:** reference. The census bounds work available within symbolic rounds.

**Status:** counted 2026-12-05. A count, not a build, and no go rule: that belongs to the next
milestone's plan. The order of the stage's work does not hold it to one thread. Its dependency
chain is 2 to 8 rounds long on four rows and up to 19 on Noon-9, every round is wide, and 0.02–0.05%
of its table lookups are inserts (1.4% on Noon-9).

**Measured at:** `9e28075f` (tag `measured/1636-symbolic-census`: `main` at `55320494` plus the
instrument). §1 to §5 are deterministic counts of `examples/m34_matrix` built
`--release --locked --features research-symbolic-census` (Thin LTO, 16 codegen units), rustc
1.95.0, aarch64-apple-darwin; binary SHA-256 `8ba01001fc940056…`. §6's clocks are
`examples/sig_f4_study` of the same commit built with `--features research-sigf4-split`,
`023b344a92d51cb1…`. Both with `CARGO_INCREMENTAL=0`.

**Mode:** §6 is a development read and nothing else here is a timing. An Apple M4 Pro laptop,
unpinned, one process at a time, three reads a row, not idle. It gives each part's **share** of
the stage and no seconds that are quoted. The seconds in §7 are the bench host's from
[`m39-t-scaling-attribution.md`](m39-t-scaling-attribution.md) §3 (`measured/1609-clocks`, job
`88a6d46ee1f1`), multiplied by a laptop share: an estimate across two machines, not a read.

**Origin:** M39 package T found symbolic preprocessing first or second among the serial stages at
8 workers on all ten of its rows.
**Data:** [`research/1636-symbolic-census/`](../../research/1636-symbolic-census/README.md);
every figure is in its generated [`tables.md`](../../research/1636-symbolic-census/tables.md).

## Outcome

Rows: Eco-13, Katsura-13, Chandrasekhar-H 13, dense MQ-12 and Noon-9 at 2³¹ − 1.

| Question (#1636) | Answer |
|---|---|
| 1. What orders each part? | A row needs the search that found it, a search needs the column a row of an earlier round produced, the sort needs the whole closure, the renumbering needs the sort. Nothing else orders anything (§1) |
| 2. Units that need nothing the batch produces | Only the target rows: 5–17% of the stage's products and lookups, and no search at all. Every other unit waits on one search (§3) |
| 2. The depth of the chain | 2 to 8 rounds a batch on four rows (3 on dense MQ-12), up to 19 on Noon-9. Round 1 alone holds 33–74% of the terms (§3) |
| 3. Inserts against lookups | 0.020–0.046% of lookups insert on four rows, 1.36% on Noon-9. 99.65–99.91% of lookups repeat a column the batch already holds (95.7% on Noon-9) (§5) |
| 4. The bound at 8 workers | By the issue's rule, 0.90–0.96 of the one-thread time: no gain to speak of. With each round's units on 8 workers and the rounds in turn, 0.18–0.21 (4.7–5.7×) on four rows and 0.45 (2.2×) on Noon-9. With a parallel sort too, 0.14–0.16 and 0.22 (§7) |
| Does the census change with the worker count? | No. At 8 workers it is equal to one worker's, batch for batch, on all five rows (§2) |

**What the count decides and what it does not.**

- **The dependency structure is not the obstacle.** Taken literally, the issue's rule frees almost
  nothing, because every reducer row waits on a search. But the waiting is 2 to 8 deep, not
  thousands deep, and a round is wide enough that running its units on 8 workers costs at most
  0.4% over a perfect split (§7).
- **Products and lookups are the part to build first** on four rows: multiplying and interning
  are 86–93% of the stage there. On Noon-9 they are 34%, and the reducer search and the sort are
  28% and 27% each.
- **The table is read far more than it is written.** A concurrent table would contend on a few
  hundred to a few thousand inserts a batch, against millions of lookups.
- **This is an upper bound from counts, and a design of this shape was built and measured
  below it.** M32's level-synchronous closure ([`m32-parallel-symbolic.md`](m32-parallel-symbolic.md)
  §2, §4) is bound B with the inserts merged on one thread, which is bound C. Replayed on Eco-12
  at 2⁶⁴ − 353 in November it read 2.70× at 8 workers and 2.95× at 16, and its scan alone 3.9× at
  16; #940's build of it failed Gate S on Noon-7. The bound here is 4.7× on Eco-13. The difference
  is not in the order of the work, which this note counts. It is in how the units scale: a lookup
  is a cache miss (#1410), and eight workers share one memory system. Nothing here measures that.
- **Whether to build is not answered by a count.** The count says the ceiling is high and where
  the units are. #1040 holds the retained M32 code and the reprofile that would say what today's
  rows, table (#994) and lead index (#1434) do to its measured figures.

## 1. The stage and what orders its parts

`Engine::symbolic` builds one batch's matrix as a closure
([`m32-parallel-symbolic.md`](m32-parallel-symbolic.md) §1 describes it; the monomial table is
now run-wide, #994):

1. **Target rows.** Each target is a basis element or an input times a monomial. Every term is
   multiplied and looked up in the monomial table. A monomial the batch has not held is appended
   to the work list and becomes a column.
2. **Closure.** The work list is first in, first out. Each column is searched once for its
   least-signature reducer. A reducer found is built as a row the same way, and the columns it
   is first to hold join the list.
3. **Sort and renumbering.** The columns are sorted by the monomial order and every row's terms
   are renumbered to their column's place.

The basis does not change while the stage runs, so a search reads only its column and the basis.

| Part | Unit | A unit needs | Shared state it writes |
|---|---|---|---|
| Row construction | a monomial product, one a term | its row: for a target, nothing of the batch; for a reducer, the search that found it | none |
| Table lookups | one a term | the product | the table on an insert; the batch's column list on a first sighting; nothing on a repeat |
| Reducer search | one a column | the column, which a row of the round before produced | the column's own cached answer |
| Column sort | one sort of the batch's columns | every column: the closure finished | none |
| Renumbering | one a term | the sort | none |

A reducer row's lead is the column that was searched. It is renumbered and is neither a product
nor a lookup.

**Rounds.** The census files every unit under its round. Round 0 builds the target rows. Round
`k` searches the columns first seen in round `k − 1` and builds the rows of the reducers found. A
unit of round `k` needs one result of round `k − 1` and nothing later, so the number of rounds is
the length of the dependency chain. The work list is first in, first out, so a column's round is
the least any order could give it.

| Row | batches | target rows | reducer rows | terms | columns | terms a column |
|---|--:|--:|--:|--:|--:|--:|
| Eco-13 | 27 | 5,607 | 160,630 | 60,655,021 | 209,669 | 289 |
| Katsura-13 | 15 | 2,668 | 107,394 | 109,164,655 | 144,608 | 755 |
| Chandrasekhar-H 13 | 14 | 16,291 | 152,562 | 153,352,030 | 238,562 | 643 |
| dense MQ-12 | 12 | 2,492 | 22,672 | 64,204,629 | 56,889 | 1,129 |
| Noon-9 | 17 | 4,413 | 370,582 | 11,921,953 | 514,238 | 23 |

The engine also counts a promoted reducer row (#961) as a target. It was built as a reducer and
is one here.

## 2. One worker against eight

The stage runs on the calling thread at every worker count. The census at 8 workers, where the
adaptive engine takes the parallel cascade, is equal to one worker's batch for batch and round
for round on all five rows, and the basis digest is equal. Eco-13's nine batches that the
cascade abandons and redoes (T, §4) do not run the symbolic stage again.

## 3. Rounds: the dependency chain

Rounds a batch, weighted by the batch's terms; the shares are of the run's terms.

| Row | rounds a batch: least | weighted mean | most | terms in round 0 | round 1 | round 2 | round 3 | later |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| Eco-13 | 2 | 7.1 | 8 | 6.3% | 41.7% | 30.5% | 14.1% | 7.4% |
| Katsura-13 | 2 | 6.1 | 7 | 5.4% | 62.1% | 28.6% | 2.9% | 0.9% |
| Chandrasekhar-H 13 | 2 | 4.5 | 6 | 13.0% | 53.5% | 33.4% | 0.1% | 0.0% |
| dense MQ-12 | 2 | 3.0 | 3 | 11.5% | 73.6% | 14.9% | 0.0% | 0.0% |
| Noon-9 | 2 | 14.9 | 19 | 17.0% | 32.6% | 4.7% | 2.2% | 43.4% |

Searches by round. Round 1 searches the targets' own columns:

| Row | searches | round 1 | round 2 | round 3 | later | found a reducer |
|---|--:|--:|--:|--:|--:|--:|
| Eco-13 | 209,669 | 40.4% | 36.9% | 15.7% | 7.0% | 76.6% |
| Katsura-13 | 144,608 | 64.8% | 26.1% | 6.9% | 2.1% | 74.3% |
| Chandrasekhar-H 13 | 238,562 | 69.2% | 30.4% | 0.4% | 0.0% | 64.0% |
| dense MQ-12 | 56,889 | 76.2% | 23.8% | 0.0% | 0.0% | 39.9% |
| Noon-9 | 514,238 | 35.6% | 13.7% | 4.7% | 46.0% | 72.1% |

- **Units that need nothing the batch produces** are round 0's: 5.4–17.0% of the products and
  lookups. No search is among them, because a search needs its column.
- **Units that wait** are the other 83–95% of the terms and every search. Each waits on a chain
  of at most (rounds − 1) searches: 7 on Eco-13, 6 on Katsura-13, 5 on Chandrasekhar-H 13, 2 on
  dense MQ-12 and 18 on Noon-9.
- **Round 1 is the largest round on every row**: 33–74% of the terms and 36–76% of the searches.
- **Noon-9 has a long tail.** 43% of its terms and 46% of its searches fall after round 3, in
  rows of 23 terms a column.

## 4. Reducer search

| Row | searches | from the cache alone | lead index | scan | examined a search |
|---|--:|--:|--:|--:|--:|
| Eco-13 | 209,669 | 24.1% | 35.3% | 40.6% | 55.6 |
| Katsura-13 | 144,608 | 0.0% | 64.0% | 36.0% | 58.8 |
| Chandrasekhar-H 13 | 238,562 | 0.0% | 60.2% | 39.7% | 82.6 |
| dense MQ-12 | 56,889 | 0.2% | 52.2% | 47.7% | 51.9 |
| Noon-9 | 514,238 | 0.0% | 56.2% | 43.8% | 99.6 |

A search is answered from the monomial's cached answer alone when the basis has not grown since,
by the lead index (#1434), or by a scan of the elements added since the cache. "Examined" is
elements scanned and index nodes visited.

- A search writes one thing, its own column's cached answer, and reads the basis, which the
  stage does not change. Two searches of one round share no write.
- One thing is order-dependent: the engine chooses between the index and the scan from running
  totals of what the index has cost (`Engine::reducer`). Both give the same reducer, so a
  parallel search would change which route answers and not the answer.

## 5. The monomial table: inserts against lookups

A lookup is an **insert** when the table has never held the monomial, a **carried first
sighting** when an earlier batch left the monomial in the table and this batch has not held it,
and a **repeat** of a column this batch already holds otherwise.

| Row | lookups | inserts | of lookups | carried first sightings | of lookups | repeats | of lookups | inserts a batch: median | most |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Eco-13 | 60,655,021 | 27,899 | 0.046% | 181,770 | 0.300% | 60,445,352 | 99.65% | 30 | 4,826 |
| Katsura-13 | 109,164,655 | 30,890 | 0.028% | 113,718 | 0.104% | 109,020,047 | 99.87% | 1,155 | 7,140 |
| Chandrasekhar-H 13 | 153,352,030 | 45,593 | 0.030% | 192,969 | 0.126% | 153,113,468 | 99.84% | 1,615 | 9,510 |
| dense MQ-12 | 64,204,629 | 12,845 | 0.020% | 44,044 | 0.069% | 64,147,740 | 99.91% | 930 | 2,527 |
| Noon-9 | 11,921,953 | 161,785 | 1.357% | 352,453 | 2.956% | 11,407,715 | 95.69% | 7,161 | 41,250 |

Inserts by round, as a share of the run's inserts:

| Row | round 0 | round 1 | round 2 | later |
|---|--:|--:|--:|--:|
| Eco-13 | 31.1% | 33.7% | 15.6% | 19.6% |
| Katsura-13 | 57.7% | 26.3% | 11.5% | 4.5% |
| Chandrasekhar-H 13 | 94.0% | 4.5% | 1.3% | 0.2% |
| dense MQ-12 | 84.3% | 15.7% | 0.0% | 0.0% |
| Noon-9 | 22.2% | 12.1% | 3.8% | 61.8% |

- **An insert changes the table's structure.** It is what a concurrent table contends on, and
  what M32's design kept for a serial merge. There are 12,845 to 45,593 of them a run on four
  rows, against 60 to 153 million lookups.
- **A carried first sighting writes less**: the monomial's batch mark and the column list. It is
  3 to 7 times as frequent as an insert on four rows, twice on Noon-9, and still at most 0.3%
  of lookups on the four.
- **A repeat writes nothing.** It reads a monomial some row of the batch has already put in the
  column list. In a parallel round, which lookup of a new column comes first is a race; it is one
  of the first sightings above and no more.
- On Chandrasekhar-H 13 and dense MQ-12 the target rows bring 84–94% of the inserts. The closure
  after them mostly meets monomials the table already holds.

## 6. The clocks by part

`research-sigf4-split` (#939) clocks the reducer search, the multiplication, the interning and
the sort with its renumbering, and `other` is the rest of the stage's clock. That build keeps
products in a scratch buffer before interning them, so its total runs above the shipping
stage's ([`split-instrument-per-row-vector.md`](split-instrument-per-row-vector.md)). The
shares are a laptop's, the median of three reads; its searches and terms equal the census's on
every row and read.

| Row | reducer search | multiply | interning | sort and renumber | other |
|---|--:|--:|--:|--:|--:|
| Eco-13 | 3.7% | 42.9% | 43.4% | 6.0% | 4.0% |
| Katsura-13 | 2.1% | 45.1% | 46.7% | 4.0% | 2.1% |
| Chandrasekhar-H 13 | 2.8% | 45.6% | 44.8% | 4.1% | 2.7% |
| dense MQ-12 | 1.0% | 43.3% | 49.8% | 3.9% | 2.1% |
| Noon-9 | 28.1% | 8.1% | 26.1% | 27.3% | 10.3% |

Noon-9 is a different stage from the other four: half a million columns of 23 terms each, so the
search and the sort with its renumbering are 55% of it.

## 7. The bounds at 8 workers

Each bound is the stage's time as a fraction of its one-thread time. A unit's time is its part's
share over the part's units, the same for every unit of a part. The sort, the renumbering and
`other` stay on one thread in A, B and C.

- **A, the issue's rule.** Units that need nothing the batch produces run on 8 workers and the
  rest on one. That is round 0.
- **B, by rounds.** Every round's units run on 8 workers and the rounds run in turn. A round of
  rows takes at least its longest row, and a round of searches at least one search.
- **C.** B with every insert and every carried first sighting on one thread, at a lookup's cost.
  This is M32's design in units: a parallel scan and a serial merge.
- **D.** B with the sort and the renumbering on 8 workers too, so that only `other` is serial:
  what a parallel sort that scaled perfectly would reach.

| Row | A | B | C | D | B's speedup | D's |
|---|--:|--:|--:|--:|--:|--:|
| Eco-13 | 0.952 | 0.212 | 0.214 | 0.160 | 4.71× | 6.26× |
| Katsura-13 | 0.957 | 0.178 | 0.179 | 0.144 | 5.61× | 6.97× |
| Chandrasekhar-H 13 | 0.897 | 0.185 | 0.186 | 0.149 | 5.41× | 6.72× |
| dense MQ-12 | 0.907 | 0.177 | 0.177 | 0.143 | 5.66× | 6.99× |
| Noon-9 | 0.949 | 0.454 | 0.464 | 0.216 | 2.20× | 4.64× |

**The stage's seconds at 8 workers.** T read the stage on the bench host at 8 workers (its §3).
Those seconds times each bound:

| Row | bench host, at 8 workers (s) | under A | under B | under C | under D |
|---|--:|--:|--:|--:|--:|
| Eco-13 | 0.846 | 0.806 | 0.180 | 0.181 | 0.135 |
| Katsura-13 | 1.535 | 1.469 | 0.274 | 0.275 | 0.220 |
| Chandrasekhar-H 13 | 2.264 | 2.031 | 0.419 | 0.420 | 0.337 |
| dense MQ-12 | 0.730 | 0.662 | 0.129 | 0.129 | 0.104 |
| Noon-9 | 0.427 | 0.405 | 0.194 | 0.198 | 0.092 |

- **The rounds cost nothing.** Against a perfect split of every unit in eight, B's rounds add
  0.0–0.4% to the products and lookups and nothing to the searches. 96 of 480 rounds are held to
  their longest row, and they are narrow rounds that hold little.
- **Under B the serial remainder is the sort, the renumbering and `other`**: 6–10% of the stage
  on four rows, which is why B stops at 4.7–5.7×, and 38% on Noon-9.
- **C is B within 0.002** on four rows and 0.010 on Noon-9. A serial merge of the inserts and
  first sightings costs almost nothing at a lookup's cost each. An insert costs more than a
  lookup; at ten times the cost C would still be within 0.02 of B on four rows.
- **These are fractions of a laptop's split-build clock applied to the bench host's seconds.**
  The shares may differ on the bench host, and the split build's interning share is not the
  shipping stage's.

## 8. What this does not show

- **How a unit scales.** The bounds give every unit an eighth of its time on 8 workers. M32's
  replay of the same shape measured 2.70× at 8 on Eco-12, against 4.7× counted here for Eco-13
  (a different row, field and month). Memory bandwidth, the table's cache misses and the clock
  under an all-core load are in that gap, and none is counted.
- **Team cost.** No wake-up, barrier or merge-order cost is in any bound. A stage of 19 rounds
  pays a barrier 19 times.
- **Uniform unit cost.** A product in a row of 4,000 terms and one in a row of 23 are given the
  same time, and so are a scan and an indexed search.
- **Other rows and fields.** Five rows at 2³¹ − 1. A 64-bit field has the same closure and other
  clock shares.
- **Row reuse.** The census counts the default row construction. `SigF4Options::row_reuse`
  (#1608, off by default) skips lookups for rows a previous batch built, and the hooks are not
  in its path.

## 9. The instrument

`sigf4::symbolic_census` (feature `research-symbolic-census`) is per thread and off until
`start`. Its hooks are in `Engine::symbolic` and `Engine::reducer`, and it counts from lengths the
stage already has: a row's terms, and the table's and the work list's growth across the row.
Nothing is added to the per-term loop. `m34_matrix --engine sig --symbolic-census` reports it.
The default build compiles none of it.

Its tests: the hooks on a hand-built batch; Katsura-7 against the engine's own totals (batches,
targets, reducer rows, one search and one first sighting a column, a round's searches equal to
the round before's first sightings); and in `m34_matrix`, the basis digest with and without the
census and the census equal at one and four workers.

## Instrument retired

The research features this note names (`research-sigf4-split`, `research-symbolic-census`) left the
tree in #1303. `6f22e1e7` is the last commit that carried them; build from there to rerun a figure
that needs one.
