## 1. The stage's units

| Row | batches | target rows | reducer rows | terms | columns | terms a column |
|---|--:|--:|--:|--:|--:|--:|
| Eco-13 | 27 | 5,607 | 160,630 | 60,655,021 | 209,669 | 289 |
| Katsura-13 | 15 | 2,668 | 107,394 | 109,164,655 | 144,608 | 755 |
| Chandrasekhar-H 13 | 14 | 16,291 | 152,562 | 153,352,030 | 238,562 | 643 |
| dense MQ-12 | 12 | 2,492 | 22,672 | 64,204,629 | 56,889 | 1,129 |
| Noon-9 | 17 | 4,413 | 370,582 | 11,921,953 | 514,238 | 23 |

A term is one monomial product and one table lookup, and is renumbered once after the sort.
A reducer row's lead is the column that was searched: it is renumbered and not counted a term.
A column is searched once and sorted once.

## 2. One worker against eight

| Row | census at 8 workers | basis digest |
|---|---|---|
| Eco-13 | equal, batch for batch | equal |
| Katsura-13 | equal, batch for batch | equal |
| Chandrasekhar-H 13 | equal, batch for batch | equal |
| dense MQ-12 | equal, batch for batch | equal |
| Noon-9 | equal, batch for batch | equal |

## 3. Rounds: the dependency chain

Round 0 builds the targets. Round k searches the columns first seen in round k − 1 and builds
the reducer rows found. Rounds a batch, weighted by the batch's terms; shares are of the run's terms.

| Row | rounds a batch: least | weighted mean | most | terms in round 0 | round 1 | round 2 | round 3 | later |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| Eco-13 | 2 | 7.1 | 8 | 6.3% | 41.7% | 30.5% | 14.1% | 7.4% |
| Katsura-13 | 2 | 6.1 | 7 | 5.4% | 62.1% | 28.6% | 2.9% | 0.9% |
| Chandrasekhar-H 13 | 2 | 4.5 | 6 | 13.0% | 53.5% | 33.4% | 0.1% | 0.0% |
| dense MQ-12 | 2 | 3.0 | 3 | 11.5% | 73.6% | 14.9% | 0.0% | 0.0% |
| Noon-9 | 2 | 14.9 | 19 | 17.0% | 32.6% | 4.7% | 2.2% | 43.4% |

Searches by the round they fall in (round 1 searches the targets' own columns):

| Row | searches | round 1 | round 2 | round 3 | later | found a reducer |
|---|--:|--:|--:|--:|--:|--:|
| Eco-13 | 209,669 | 40.4% | 36.9% | 15.7% | 7.0% | 76.6% |
| Katsura-13 | 144,608 | 64.8% | 26.1% | 6.9% | 2.1% | 74.3% |
| Chandrasekhar-H 13 | 238,562 | 69.2% | 30.4% | 0.4% | 0.0% | 64.0% |
| dense MQ-12 | 56,889 | 76.2% | 23.8% | 0.0% | 0.0% | 39.9% |
| Noon-9 | 514,238 | 35.6% | 13.7% | 4.7% | 46.0% | 72.1% |

## 4. Reducer search

| Row | searches | from the cache alone | lead index | scan | examined a search |
|---|--:|--:|--:|--:|--:|
| Eco-13 | 209,669 | 24.1% | 35.3% | 40.6% | 55.6 |
| Katsura-13 | 144,608 | 0.0% | 64.0% | 36.0% | 58.8 |
| Chandrasekhar-H 13 | 238,562 | 0.0% | 60.2% | 39.7% | 82.6 |
| dense MQ-12 | 56,889 | 0.2% | 52.2% | 47.7% | 51.9 |
| Noon-9 | 514,238 | 0.0% | 56.2% | 43.8% | 99.6 |

## 5. The monomial table: inserts against lookups

A lookup is an insert (the table never held the monomial), a first sighting of a monomial an
earlier batch left in the table, or a repeat of a column this batch already holds.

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

## 6. The clocks by part (laptop, the split build)

| Row | stage (s) | reducer search | multiply | interning | sort and renumber | other |
|---|--:|--:|--:|--:|--:|--:|
| Eco-13 | 0.711 | 3.7% | 42.9% | 43.4% | 6.0% | 4.0% |
| Katsura-13 | 1.214 | 2.1% | 45.1% | 46.7% | 4.0% | 2.1% |
| Chandrasekhar-H 13 | 1.733 | 2.8% | 45.6% | 44.8% | 4.1% | 2.7% |
| dense MQ-12 | 0.578 | 1.0% | 43.3% | 49.8% | 3.9% | 2.1% |
| Noon-9 | 0.276 | 28.1% | 8.1% | 26.1% | 27.3% | 10.3% |

The split build's searches and terms equal the census's on every row and read.

## 7. The bounds at 8 workers

Each is the stage's time as a fraction of its one-thread time. The sort, the renumbering and
`other` stay on one thread in A, B and C.

- **A, the issue's rule:** units that need nothing the batch produces run on 8 workers, the rest
  on one. That is round 0: the targets' products and lookups. Every search needs a column.
- **B, by rounds:** every round's units run on 8 workers and the rounds run in turn. A round of
  rows takes at least its longest row; a round of searches at least one search.
- **C:** B with every insert and every carried first sighting on one thread, at a lookup's cost.
- **D:** B with the sort and the renumbering on 8 workers too, so that only `other` is serial:
  the limit a parallel sort that scaled would reach.

| Row | A | B | C | D | B's speedup | D's | bench-host seconds at 8 workers | under A | under B | under C | under D |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Eco-13 | 0.952 | 0.212 | 0.214 | 0.160 | 4.71× | 6.26× | 0.846 | 0.806 | 0.180 | 0.181 | 0.135 |
| Katsura-13 | 0.957 | 0.178 | 0.179 | 0.144 | 5.61× | 6.97× | 1.535 | 1.469 | 0.274 | 0.275 | 0.220 |
| Chandrasekhar-H 13 | 0.897 | 0.185 | 0.186 | 0.149 | 5.41× | 6.72× | 2.264 | 2.031 | 0.419 | 0.420 | 0.337 |
| dense MQ-12 | 0.907 | 0.177 | 0.177 | 0.143 | 5.66× | 6.99× | 0.730 | 0.662 | 0.129 | 0.129 | 0.104 |
| Noon-9 | 0.949 | 0.454 | 0.464 | 0.216 | 2.20× | 4.64× | 0.427 | 0.405 | 0.194 | 0.198 | 0.092 |

What B's rounds cost over a perfect split in eight, by part (1.00 is no cost):

| Row | searches | terms | rounds held to their longest row |
|---|--:|--:|--:|
| Eco-13 | 1.000 | 1.002 | 37 of 154 |
| Katsura-13 | 1.000 | 1.000 | 12 of 75 |
| Chandrasekhar-H 13 | 1.000 | 1.001 | 5 of 52 |
| dense MQ-12 | 1.000 | 1.000 | 2 of 34 |
| Noon-9 | 1.000 | 1.004 | 40 of 165 |
