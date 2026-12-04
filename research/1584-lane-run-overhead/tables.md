Every basis digest and sparse-arm run bucket is #1438's (5 rows).

## 1. Runs per pivot

Per stored pivot: each sparse pivot once in every batch that applies it. Shares: of the sparse arm's products, so weighted by application.

| Row | Sparse applications | Stored pivots | Entries a pivot | Runs 4–7 a pivot | Entries in them | Runs ≥ 8 a pivot | Entries in them | Remainder a pivot | 4–7, of products | ≥ 8, of products | Remainder, of products |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-13 | 13,845,001 | 105,228 | 358.5 | 33.87 | 165.3 | 3.23 | 34.6 | 158.6 | 48.5% | 8.2% | 43.2% |
| katsura-12 | 1,061,907 | 28,344 | 494.4 | 28.61 | 139.4 | 16.10 | 252.9 | 102.1 | 28.5% | 52.0% | 19.5% |
| gen-chandrasekhar-h-12 | 4,201,218 | 66,752 | 413.4 | 30.38 | 150.2 | 4.92 | 77.4 | 185.8 | 40.5% | 13.6% | 45.9% |
| mq-full-12-s0 | 374,122 | 3,518 | 513.4 | 1.02 | 6.2 | 13.67 | 489.9 | 17.3 | 0.2% | 97.9% | 1.9% |
| noon-9 | 0 | 0 | – | – | – | – | – | – | – | – | – |

## 2. The per-run overhead of a segmented pivot

Per sparse-arm application unless stated. Instructions: 12 a scalar step, 10 a four-column step, 8 a segment, 4 an application with a segment.

| Row | Headers read an application | Segments per 100 products | Runs of 4 / 5 / 6 / 7 | Entries changing form | Left in scalar tails | Bytes a stored pivot, now → segmented | Bytes read an application | Runs 4–7, instructions segmented ÷ scalar | All segments, the same |
|---|---:|---:|---|---:|---:|---|---:|---:|---:|
| eco-13 | 31.47 | 10.8 | 45.3% / 28.2% / 16.8% / 9.7% | 47.2% | 9.6% | 2,868 → 2,365 (-17.5%) | -17.6% | 0.49 | 0.47 |
| katsura-12 | 74.99 | 9.0 | 42.9% / 34.6% / 18.2% / 4.4% | 71.2% | 9.3% | 3,955 → 2,744 (-30.6%) | -31.3% | 0.48 | 0.37 |
| gen-chandrasekhar-h-12 | 29.64 | 9.3 | 42.4% / 28.3% / 18.2% / 11.1% | 45.3% | 8.8% | 3,307 → 2,679 (-19.0%) | -17.7% | 0.50 | 0.45 |
| mq-full-12-s0 | 15.71 | 2.2 | 6.2% / 12.2% / 31.1% / 50.5% | 94.5% | 3.6% | 4,107 → 2,240 (-45.5%) | -46.9% | 0.60 | 0.25 |
| noon-9 | – | – | – | – | – | – | – | – | – |

## 3. The bound, on top of S

The call's speedup if the runs named go 2× faster than S's step and the layout pays its counted overhead. r is S's per-entry ratio on the sparse arm. Break-even: the instructions a segment may cost before the bound falls to 1.10× ("–": under it at no cost).

| Row | Sparse arm, of the call | r = 1.00: 4–7, no overhead | r = 1.00: 4–7, counted | r = 1.00: break-even | r = 1.00: all ≥ 4, counted | r = 1.25: sparse arm with S on | r = 1.25: 4–7, no overhead | r = 1.25: 4–7, counted | r = 1.25: break-even | r = 1.25: all ≥ 4, counted |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-13 | 58.0% | 1.164× | **1.114×** | 10.3 | 1.140× | 52.5% | 1.146× | 1.091× | 6.6 | 1.113× |
| katsura-12 | 41.1% | 1.062× | 1.044× | – | 1.164× | 35.8% | 1.054× | 1.034× | – | 1.133× |
| gen-chandrasekhar-h-12 | 33.9% | 1.074× | 1.053× | – | 1.076× | 29.1% | 1.063× | 1.040× | – | 1.059× |
| mq-full-12-s0 | 3.2% (MQ-11) | 1.000× | 1.000× | – | 1.015× | 2.6% | 1.000× | 1.000× | – | 1.012× |
| noon-9 | 0.0% | 1.000× | 1.000× | – | 1.000× | 0.0% | 1.000× | 1.000× | – | 1.000× |

Go rule at r = 1.00 (≥ 1.10× on two families, runs of 4–7 at 2×, counted overhead): passing: Eco; not met. Every run of 4 or more at 2×, not the rule: passing: Eco, Katsura.

Go rule at r = 1.25 (≥ 1.10× on two families, runs of 4–7 at 2×, counted overhead): passing: none; not met. Every run of 4 or more at 2×, not the rule: passing: Eco, Katsura.
