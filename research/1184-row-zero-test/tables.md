# #1184 item 2, row-sketch count: 14 rows

Commit: 8c1c0e95. Counts only; one worker, serial cascade, no lanes.
Products are coefficient products in Mega (10^6); shares are of the row's elimination products.

## 1. The split, against the engine and #1296

| Row | Rows reduced | Zero rows | Elimination products | On zero rows | On singular rows | On elements | #1296 (elimination / zero) |
|---|---:|---:|---:|---:|---:|---:|---|
| eco-12@m31 | 2,897 | 1,013 | 585.6 | 323.7 (55.3%) | 0.0% | 44.7% | same |
| eco-12@w59 | 2,897 | 1,013 | 585.6 | 323.7 (55.3%) | 0.0% | 44.7% | same |
| eco-13@m31 | 5,756 | 2,036 | 4,320.1 | 2,416.1 (55.9%) | 0.0% | 44.1% | same |
| eco-13@w59 | 5,756 | 2,036 | 4,320.1 | 2,416.1 (55.9%) | 0.0% | 44.1% | same |
| katsura-12@m31 | 1,351 | 273 | 1,460.1 | 571.3 (39.1%) | 0.0% | 60.9% | same |
| katsura-12@w59 | 1,351 | 273 | 1,460.1 | 571.3 (39.1%) | 0.0% | 60.9% | same |
| gen-chandrasekhar-h-12@m31 | 8,112 | 4,017 | 1,489.6 | 1,144.9 (76.9%) | 0.0% | 23.1% | same |
| gen-chandrasekhar-h-12@w59 | 8,112 | 4,017 | 1,489.6 | 1,144.9 (76.9%) | 0.0% | 23.1% | same |
| mq-full-11-s0@m31 | 1,307 | 540 | 1,744.9 | 898.6 (51.5%) | 0.0% | 48.5% | – |
| mq-full-11-s0@w59 | 1,307 | 540 | 1,744.9 | 898.6 (51.5%) | 0.0% | 48.5% | – |
| mq-full-12-s0@m31 | 2,492 | 1,029 | 12,269.9 | 6,127.9 (49.9%) | 0.0% | 50.1% | – |
| mq-full-12-s0@w59 | 2,492 | 1,029 | 12,269.9 | 6,127.9 (49.9%) | 0.0% | 50.1% | – |
| noon-9@m31 | 4,419 | 683 | 17.4 | 0.7 (4.0%) | 0.0% | 96.0% | – |
| noon-9@w59 | 4,419 | 683 | 17.4 | 0.7 (4.0%) | 0.0% | 96.0% | – |

## 2. What the test rules

| Row | Ruled, s = 1 / s = 2 | Products saved | False zeros | Missed zeros | Zero products no element reduced |
|---|---:|---:|---:|---:|---:|
| eco-12@m31 | 1,013 / 1,013 | 55.3% / 55.3% | 0 / 0 | 0 / 0 | 2.9% of zero |
| eco-12@w59 | 1,013 / 1,013 | 55.3% / 55.3% | 0 / 0 | 0 / 0 | 2.9% of zero |
| eco-13@m31 | 2,036 / 2,036 | 55.9% / 55.9% | 0 / 0 | 0 / 0 | 2.7% of zero |
| eco-13@w59 | 2,036 / 2,036 | 55.9% / 55.9% | 0 / 0 | 0 / 0 | 2.7% of zero |
| katsura-12@m31 | 273 / 273 | 39.1% / 39.1% | 0 / 0 | 0 / 0 | 0.0% of zero |
| katsura-12@w59 | 273 / 273 | 39.1% / 39.1% | 0 / 0 | 0 / 0 | 0.0% of zero |
| gen-chandrasekhar-h-12@m31 | 4,017 / 4,017 | 76.9% / 76.9% | 0 / 0 | 0 / 0 | 0.4% of zero |
| gen-chandrasekhar-h-12@w59 | 4,017 / 4,017 | 76.9% / 76.9% | 0 / 0 | 0 / 0 | 0.4% of zero |
| mq-full-11-s0@m31 | 540 / 540 | 51.5% / 51.5% | 0 / 0 | 0 / 0 | 0.0% of zero |
| mq-full-11-s0@w59 | 540 / 540 | 51.5% / 51.5% | 0 / 0 | 0 / 0 | 0.0% of zero |
| mq-full-12-s0@m31 | 1,029 / 1,029 | 49.9% / 49.9% | 0 / 0 | 0 / 0 | 0.0% of zero |
| mq-full-12-s0@w59 | 1,029 / 1,029 | 49.9% / 49.9% | 0 / 0 | 0 / 0 | 0.0% of zero |
| noon-9@m31 | 683 / 683 | 4.0% / 4.0% | 0 / 0 | 0 / 0 | 68.1% of zero |
| noon-9@w59 | 683 / 683 | 4.0% / 4.0% | 0 / 0 | 0 / 0 | 68.1% of zero |

## 3. What the sketch costs, one vector (share of elimination products)

| Row | Pivots: admitted + elements (replaced) | Pivot entries | Tests | Eager: recompute | Eager: push | Eager total | Lazy: recompute | Lazy total | Lazy marks |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-12@m31 | 65,902 + 1,884 (394) | 2.4% | 0.2% | 2.4% | 0.7% | 3.3% | 3.8% | 4.0% | 0.3% |
| eco-12@w59 | 65,902 + 1,884 (394) | 2.4% | 0.2% | 2.4% | 0.7% | 3.3% | 3.8% | 4.0% | 0.3% |
| eco-13@m31 | 157,139 + 3,720 (775) | 1.4% | 0.1% | 1.4% | 0.5% | 1.9% | 2.1% | 2.2% | 0.1% |
| eco-13@w59 | 157,139 + 3,720 (775) | 1.4% | 0.1% | 1.4% | 0.5% | 1.9% | 2.1% | 2.2% | 0.1% |
| katsura-12@m31 | 35,567 + 1,078 (26) | 1.6% | 0.1% | 1.6% | 1.4% | 3.1% | 3.2% | 3.3% | 0.3% |
| katsura-12@w59 | 35,567 + 1,078 (26) | 1.6% | 0.1% | 1.6% | 1.4% | 3.1% | 3.2% | 3.3% | 0.3% |
| gen-chandrasekhar-h-12@m31 | 70,001 + 4,095 (0) | 2.6% | 0.4% | 2.6% | 0.0% | 3.0% | 3.8% | 4.2% | 0.0% |
| gen-chandrasekhar-h-12@w59 | 70,001 + 4,095 (0) | 2.6% | 0.4% | 2.6% | 0.0% | 3.0% | 3.8% | 4.2% | 0.0% |
| mq-full-11-s0@m31 | 11,513 + 767 (0) | 0.9% | 0.1% | 0.9% | 3.3% | 4.3% | 19.6% | 19.7% | 3.1% |
| mq-full-11-s0@w59 | 11,513 + 767 (0) | 0.9% | 0.1% | 0.9% | 3.3% | 4.3% | 19.6% | 19.7% | 3.1% |
| mq-full-12-s0@m31 | 22,672 + 1,463 (0) | 0.5% | 0.1% | 0.5% | 3.2% | 3.8% | 19.1% | 19.2% | 3.0% |
| mq-full-12-s0@w59 | 22,672 + 1,463 (0) | 0.5% | 0.1% | 0.5% | 3.2% | 3.8% | 19.1% | 19.2% | 3.0% |
| noon-9@m31 | 370,582 + 3,736 (54) | 73.2% | 11.7% | 73.0% | 0.3% | 84.9% | 49.1% | 60.8% | 2.4% |
| noon-9@w59 | 370,582 + 3,736 (54) | 73.2% | 11.7% | 73.0% | 0.3% | 84.9% | 49.1% | 60.8% | 2.4% |

## 4. Net, and the rule

The rule reads the column at the field's own `s` (2 at `m31`, 1 at `w59`): at least 15% on every row of two families.

| Row | Family | s | Saved | Eager cost | Lazy cost | Net (cheaper) | Wall bound 1/(1 − net) | Net at the other s | Meets 15% |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| eco-12@m31 | Eco | 2 | 55.3% | 6.5% | 7.9% | +48.7% | 1.95× | +52.0% (s = 1) | yes |
| eco-12@w59 | Eco | 1 | 55.3% | 3.3% | 4.0% | +52.0% | 2.08× | +48.7% (s = 2) | yes |
| eco-13@m31 | Eco | 2 | 55.9% | 3.9% | 4.3% | +52.1% | 2.09× | +54.0% (s = 1) | yes |
| eco-13@w59 | Eco | 1 | 55.9% | 1.9% | 2.2% | +54.0% | 2.17× | +52.1% (s = 2) | yes |
| katsura-12@m31 | Katsura | 2 | 39.1% | 6.2% | 6.7% | +32.9% | 1.49× | +36.0% (s = 1) | yes |
| katsura-12@w59 | Katsura | 1 | 39.1% | 3.1% | 3.3% | +36.0% | 1.56× | +32.9% (s = 2) | yes |
| gen-chandrasekhar-h-12@m31 | Chandrasekhar-H | 2 | 76.9% | 6.0% | 8.3% | +70.9% | 3.43× | +73.9% (s = 1) | yes |
| gen-chandrasekhar-h-12@w59 | Chandrasekhar-H | 1 | 76.9% | 3.0% | 4.2% | +73.9% | 3.82× | +70.9% (s = 2) | yes |
| mq-full-11-s0@m31 | Dense MQ | 2 | 51.5% | 8.6% | 39.4% | +42.9% | 1.75× | +47.2% (s = 1) | yes |
| mq-full-11-s0@w59 | Dense MQ | 1 | 51.5% | 4.3% | 19.7% | +47.2% | 1.89× | +42.9% (s = 2) | yes |
| mq-full-12-s0@m31 | Dense MQ | 2 | 49.9% | 7.5% | 38.3% | +42.4% | 1.74× | +46.2% (s = 1) | yes |
| mq-full-12-s0@w59 | Dense MQ | 1 | 49.9% | 3.8% | 19.2% | +46.2% | 1.86× | +42.4% (s = 2) | yes |
| noon-9@m31 | Noon | 2 | 4.0% | 169.8% | 121.5% | -117.5% | – | -56.7% (s = 1) | no |
| noon-9@w59 | Noon | 1 | 4.0% | 84.9% | 60.8% | -56.7% | – | -117.5% (s = 2) | no |

- `m31`: 4 of 5 families meet the rule on every row (Eco, Katsura, Chandrasekhar-H, Dense MQ).
- `w59`: 4 of 5 families meet the rule on every row (Eco, Katsura, Chandrasekhar-H, Dense MQ).

**Rule: met.**

## 5. A gate by batch

Eager schedule at the field's `s`. "Gated" sketches a batch when the batch before it spent at least 2 products an entry (its pivots' and rows' entries), and never the first; "oracle" sketches exactly the batches where the sketch nets a saving.

| Row | Batches | Net, every batch | Batches sketched, gated | Net, gated | Batches, oracle | Net, oracle |
|---|---:|---:|---:|---:|---:|---:|
| eco-12@m31 | 25 | +48.7% | 17 | +45.5% | 12 | +50.1% |
| eco-12@w59 | 25 | +52.0% | 17 | +48.0% | 13 | +52.6% |
| eco-13@m31 | 27 | +52.1% | 19 | +50.5% | 14 | +52.5% |
| eco-13@w59 | 27 | +54.0% | 19 | +52.1% | 15 | +54.2% |
| katsura-12@m31 | 12 | +32.9% | 9 | +32.9% | 6 | +33.1% |
| katsura-12@w59 | 12 | +36.0% | 9 | +36.0% | 7 | +36.1% |
| gen-chandrasekhar-h-12@m31 | 13 | +70.9% | 10 | +70.9% | 9 | +71.2% |
| gen-chandrasekhar-h-12@w59 | 13 | +73.9% | 10 | +73.9% | 9 | +73.9% |
| mq-full-11-s0@m31 | 11 | +42.9% | 10 | +42.9% | 8 | +43.0% |
| mq-full-11-s0@w59 | 11 | +47.2% | 10 | +47.2% | 8 | +47.2% |
| mq-full-12-s0@m31 | 12 | +42.4% | 11 | +42.4% | 9 | +42.4% |
| mq-full-12-s0@w59 | 12 | +46.2% | 11 | +46.2% | 9 | +46.2% |
| noon-9@m31 | 17 | -165.8% | 0 | +0.0% | 0 | +0.0% |
| noon-9@w59 | 17 | -80.9% | 0 | +0.0% | 0 | +0.0% |
