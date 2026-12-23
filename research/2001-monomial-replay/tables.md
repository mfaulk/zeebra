# #2001 replay tables

From `results.jsonl.gz` (SHA-256 `fd022a4da803522d456ded5bcd9d8c0e3ef584df1b94ac98127db0210f9ee1c7`), by `tables.py`. Times are the minimum of the passes, unpinned: development figures.

## Traces

| Row | Variables | Batches | Inserts | Queries | With a divisor | Divisors | Most per query | Generator terms | New-row terms | Engine's queries | Call (ms) | Trace SHA-256 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| air:1 | 314 | 49 | 1,396 | 24,630 | 12,193 | 21,423 | 29 | 130,243 | 186,001 | 23,594 | 617.7 | 29ac908d7539 |
| air:2 | 612 | 97 | 2,806 | 50,500 | 24,389 | 42,893 | 29 | 260,455 | 383,295 | 48,412 | 2,647.4 | 64dd1fba4949 |
| air:3 | 910 | 145 | 4,216 | 76,370 | 36,585 | 64,363 | 29 | 390,667 | 580,589 | 73,230 | 7,397.4 | 2fc98ac66657 |
| air:4 | 1208 | 193 | 5,626 | 102,240 | 48,781 | 85,833 | 29 | 520,879 | 777,883 | 98,048 | 11,857.9 | 05bc7e302d6d |
| mq:11 | 11 | 12 | 777 | 71,300 | 53,139 | 82,280 | 12 | 858 | 1,224,501 | 67,994 | 6,208.9 | 58450971b245 |

## Bytes per term

| Row | Largest exponent | Largest degree | `Monomial<N>` | Mathic, one byte each | FLINT packed | FLINT, next width | Degree that forces it | Support list, mean |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| air:1 | 3 | 3 | 1256 | 314 | 8 bits: 320 | 9 bits: 360 | 127 | 12.0 |
| air:2 | 3 | 3 | 2448 | 612 | 8 bits: 616 | 9 bits: 704 | 127 | 12.0 |
| air:3 | 3 | 3 | 3640 | 910 | 8 bits: 912 | 9 bits: 1048 | 127 | 12.0 |
| air:4 | 3 | 3 | 4832 | 1208 | 8 bits: 1216 | 9 bits: 1384 | 127 | 12.0 |
| mq:11 | 13 | 13 | 44 | 11 | 10 bits: 16 | 16 bits: 24 | 511 | 15.5 |

## Divisor lookup

### air:1: 24,630 queries

| Arm | Elements tested | Per query | Queries (ms) | ns per query | Share of the call | Answers that are not the first divisor |
|---|--:|--:|--:|--:|--:|--:|
| Zeebra: full-width scan (`find_divisor`) | 17,954,340 | 729.0 | 339.2 | 13,773 | 54.92% | 0 |
| Zeebra: folded mask, full-width test (#1937) | 159,602 | 6.5 | 14.0 | 568 | 2.26% | 0 |
| Zeebra: folded mask, support lists (#1939) | 159,602 | 6.5 | 8.5 | 345 | 1.38% | 0 |
| FLINT packed: scan | 17,954,340 | 729.0 | 108.0 | 4,387 | 17.49% | 0 |
| FLINT packed: folded mask, then scan | 159,602 | 6.5 | 7.8 | 317 | 1.26% | 0 |
| Mathic `list`, any divisor | 17,954,340 | 729.0 | 745.3 | 30,261 | 120.66% | 0 |
| Mathic `list`, all divisors, smallest index | 18,398,804 | 747.0 | 791.3 | 32,127 | 128.10% | 0 |
| Mathic `list-mask`, any divisor | 8,950,435 | 363.4 | 365.1 | 14,822 | 59.10% | 0 |
| Mathic `list-mask`, all divisors, smallest index | 9,214,114 | 374.1 | 379.7 | 15,417 | 61.47% | 0 |
| Mathic `tree-leaf1`, any divisor | 58,546 | 2.4 | 11.4 | 464 | 1.85% | 5,869 |
| Mathic `tree-leaf1`, all divisors, smallest index | 55,147 | 2.2 | 12.5 | 509 | 2.03% | 0 |
| Mathic `tree-mask-leaf1`, any divisor | 47,112 | 1.9 | 11.1 | 449 | 1.79% | 5,869 |
| Mathic `tree-mask-leaf1`, all divisors, smallest index | 40,576 | 1.6 | 12.3 | 499 | 1.99% | 0 |
| Mathic `tree-mask-leaf8`, any divisor | 128,813 | 5.2 | 16.2 | 658 | 2.62% | 5,593 |
| Mathic `tree-mask-leaf8`, all divisors, smallest index | 159,103 | 6.5 | 19.0 | 773 | 3.08% | 0 |

### air:2: 50,500 queries

| Arm | Elements tested | Per query | Queries (ms) | ns per query | Share of the call | Answers that are not the first divisor |
|---|--:|--:|--:|--:|--:|--:|
| Zeebra: full-width scan (`find_divisor`) | 75,538,090 | 1,495.8 | 4,291.4 | 84,978 | 162.10% | 0 |
| Zeebra: folded mask, full-width test (#1937) | 609,804 | 12.1 | 81.5 | 1,614 | 3.08% | 0 |
| Zeebra: folded mask, support lists (#1939) | 609,804 | 12.1 | 32.9 | 652 | 1.24% | 0 |
| FLINT packed: scan | 75,538,090 | 1,495.8 | 854.0 | 16,911 | 32.26% | 0 |
| FLINT packed: folded mask, then scan | 609,804 | 12.1 | 37.6 | 745 | 1.42% | 0 |
| Mathic `list`, any divisor | 75,538,090 | 1,495.8 | 5,764.5 | 114,149 | 217.74% | 0 |
| Mathic `list`, all divisors, smallest index | 76,836,844 | 1,521.5 | 7,051.6 | 139,635 | 266.36% | 0 |
| Mathic `list-mask`, any divisor | 45,386,896 | 898.8 | 5,225.9 | 103,484 | 197.40% | 0 |
| Mathic `list-mask`, all divisors, smallest index | 46,345,278 | 917.7 | 3,874.4 | 76,722 | 146.35% | 0 |
| Mathic `tree-leaf1`, any divisor | 120,045 | 2.4 | 45.0 | 892 | 1.70% | 11,672 |
| Mathic `tree-leaf1`, all divisors, smallest index | 112,061 | 2.2 | 51.2 | 1,013 | 1.93% | 0 |
| Mathic `tree-mask-leaf1`, any divisor | 108,788 | 2.2 | 45.5 | 900 | 1.72% | 11,610 |
| Mathic `tree-mask-leaf1`, all divisors, smallest index | 96,907 | 1.9 | 50.4 | 997 | 1.90% | 0 |
| Mathic `tree-mask-leaf8`, any divisor | 361,724 | 7.2 | 62.0 | 1,228 | 2.34% | 11,197 |
| Mathic `tree-mask-leaf8`, all divisors, smallest index | 447,861 | 8.9 | 78.4 | 1,553 | 2.96% | 0 |

### air:3: 76,370 queries

| Arm | Elements tested | Per query | Queries (ms) | ns per query | Share of the call | Answers that are not the first divisor |
|---|--:|--:|--:|--:|--:|--:|
| Zeebra: full-width scan (`find_divisor`) | 172,750,856 | 2,262.0 | 19,751.5 | 258,629 | 267.01% | 0 |
| Zeebra: folded mask, full-width test (#1937) | 1,373,895 | 18.0 | 257.2 | 3,367 | 3.48% | 0 |
| Zeebra: folded mask, support lists (#1939) | 1,373,895 | 18.0 | 76.7 | 1,004 | 1.04% | 0 |
| FLINT packed: scan | 172,750,856 | 2,262.0 | 2,868.7 | 37,563 | 38.78% | 0 |
| FLINT packed: folded mask, then scan | 1,373,895 | 18.0 | 91.5 | 1,198 | 1.24% | 0 |
| Mathic `list`, any divisor | 172,750,856 | 2,262.0 | 19,171.7 | 251,037 | 259.17% | 0 |
| Mathic `list`, all divisors, smallest index | 175,312,180 | 2,295.6 | 19,652.7 | 257,336 | 265.67% | 0 |
| Mathic `list-mask`, any divisor | 110,692,495 | 1,449.4 | 13,116.6 | 171,751 | 177.32% | 0 |
| Mathic `list-mask`, all divisors, smallest index | 112,653,326 | 1,475.1 | 13,468.2 | 176,355 | 182.07% | 0 |
| Mathic `tree-leaf1`, any divisor | 181,204 | 2.4 | 113.2 | 1,483 | 1.53% | 17,543 |
| Mathic `tree-leaf1`, all divisors, smallest index | 168,885 | 2.2 | 127.8 | 1,674 | 1.73% | 0 |
| Mathic `tree-mask-leaf1`, any divisor | 171,367 | 2.2 | 98.1 | 1,284 | 1.33% | 17,445 |
| Mathic `tree-mask-leaf1`, all divisors, smallest index | 157,255 | 2.1 | 109.8 | 1,438 | 1.48% | 0 |
| Mathic `tree-mask-leaf8`, any divisor | 573,187 | 7.5 | 142.6 | 1,867 | 1.93% | 16,761 |
| Mathic `tree-mask-leaf8`, all divisors, smallest index | 731,363 | 9.6 | 179.9 | 2,355 | 2.43% | 0 |

### air:4: 102,240 queries

| Arm | Elements tested | Per query | Queries (ms) | ns per query | Share of the call | Answers that are not the first divisor |
|---|--:|--:|--:|--:|--:|--:|
| Zeebra: full-width scan (`find_divisor`) | 309,592,638 | 3,028.1 | 35,101.3 | 343,322 | 296.02% | 0 |
| Zeebra: folded mask, full-width test (#1937) | 2,452,362 | 24.0 | 494.7 | 4,838 | 4.17% | 0 |
| Zeebra: folded mask, support lists (#1939) | 2,452,362 | 24.0 | 133.0 | 1,301 | 1.12% | 0 |
| FLINT packed: scan | 309,592,638 | 3,028.1 | 7,375.5 | 72,139 | 62.20% | 0 |
| FLINT packed: folded mask, then scan | 2,452,362 | 24.0 | 179.6 | 1,757 | 1.51% | 0 |
| Mathic `list`, any divisor | 309,592,638 | 3,028.1 | 44,721.2 | 437,414 | 377.14% | 0 |
| Mathic `list`, all divisors, smallest index | 313,824,812 | 3,069.5 | 48,483.9 | 474,216 | 408.87% | 0 |
| Mathic `list-mask`, any divisor | 201,105,513 | 1,967.0 | 29,187.7 | 285,482 | 246.15% | 0 |
| Mathic `list-mask`, all divisors, smallest index | 204,267,282 | 1,997.9 | 31,724.3 | 310,293 | 267.54% | 0 |
| Mathic `tree-leaf1`, any divisor | 242,363 | 2.4 | 285.3 | 2,791 | 2.41% | 23,414 |
| Mathic `tree-leaf1`, all divisors, smallest index | 225,709 | 2.2 | 320.6 | 3,136 | 2.70% | 0 |
| Mathic `tree-mask-leaf1`, any divisor | 233,014 | 2.3 | 202.6 | 1,982 | 1.71% | 23,216 |
| Mathic `tree-mask-leaf1`, all divisors, smallest index | 214,906 | 2.1 | 222.2 | 2,173 | 1.87% | 0 |
| Mathic `tree-mask-leaf8`, any divisor | 785,043 | 7.7 | 310.0 | 3,032 | 2.61% | 22,351 |
| Mathic `tree-mask-leaf8`, all divisors, smallest index | 1,000,832 | 9.8 | 397.7 | 3,890 | 3.35% | 0 |

### mq:11: 71,300 queries

| Arm | Elements tested | Per query | Queries (ms) | ns per query | Share of the call | Answers that are not the first divisor |
|---|--:|--:|--:|--:|--:|--:|
| Zeebra: full-width scan (`find_divisor`) | 14,457,062 | 202.8 | 62.4 | 875 | 1.01% | 0 |
| Zeebra: folded mask, full-width test (#1937) | 721,329 | 10.1 | 9.0 | 126 | 0.14% | 0 |
| Zeebra: folded mask, support lists (#1939) | 721,329 | 10.1 | 10.1 | 141 | 0.16% | 0 |
| FLINT packed: scan | 14,457,062 | 202.8 | 12.7 | 178 | 0.20% | 0 |
| FLINT packed: folded mask, then scan | 721,329 | 10.1 | 7.0 | 99 | 0.11% | 0 |
| Mathic `list`, any divisor | 14,457,062 | 202.8 | 31.7 | 445 | 0.51% | 0 |
| Mathic `list`, all divisors, smallest index | 41,070,933 | 576.0 | 202.3 | 2,838 | 3.26% | 0 |
| Mathic `list-mask`, any divisor | 76,917 | 1.1 | 5.8 | 82 | 0.09% | 0 |
| Mathic `list-mask`, all divisors, smallest index | 215,587 | 3.0 | 15.7 | 220 | 0.25% | 0 |
| Mathic `tree-leaf1`, any divisor | 632,299 | 8.9 | 6.2 | 86 | 0.10% | 5,320 |
| Mathic `tree-leaf1`, all divisors, smallest index | 619,755 | 8.7 | 6.6 | 93 | 0.11% | 0 |
| Mathic `tree-mask-leaf1`, any divisor | 138,024 | 1.9 | 5.5 | 77 | 0.09% | 4,457 |
| Mathic `tree-mask-leaf1`, all divisors, smallest index | 89,233 | 1.3 | 6.1 | 85 | 0.10% | 0 |
| Mathic `tree-mask-leaf8`, any divisor | 149,870 | 2.1 | 4.9 | 68 | 0.08% | 4,164 |
| Mathic `tree-mask-leaf8`, all divisors, smallest index | 115,111 | 1.6 | 5.6 | 79 | 0.09% | 0 |

## Mathic's index

| Row | Mathic arm | Entries | Repeated leads left out | Inserts and rebuilds (ms) | Index bytes, without the monomials | Exponent reads, all queries |
|---|--:|--:|--:|--:|--:|--:|
| air:1 | `list` | 1,396 | 0 | 0.0 | 32,768 | 2,485,632,881 |
| air:1 | `list-mask` | 1,396 | 0 | 0.8 | 49,152 | 1,188,965,699 |
| air:1 | `tree-leaf1` | 1,218 | 178 | 1.3 | 114,384 | 20,863,460 |
| air:1 | `tree-mask-leaf1` | 1,218 | 178 | 3.0 | 134,784 | 24,224,148 |
| air:1 | `tree-mask-leaf8` | 1,218 | 178 | 2.5 | 265,472 | 45,945,877 |
| air:2 | `list` | 2,806 | 0 | 0.0 | 65,536 | 19,740,659,319 |
| air:2 | `list-mask` | 2,806 | 0 | 4.5 | 98,304 | 12,251,466,446 |
| air:2 | `tree-leaf1` | 2,466 | 340 | 4.9 | 245,072 | 81,478,941 |
| air:2 | `tree-mask-leaf1` | 2,466 | 340 | 10.2 | 269,568 | 93,322,775 |
| air:2 | `tree-mask-leaf8` | 2,466 | 340 | 8.6 | 530,944 | 186,012,383 |
| air:3 | `list` | 4,216 | 0 | 0.1 | 131,072 | 66,926,323,813 |
| air:3 | `list-mask` | 4,216 | 0 | 15.2 | 196,608 | 45,306,968,622 |
| air:3 | `tree-leaf1` | 3,714 | 502 | 11.9 | 506,448 | 181,678,321 |
| air:3 | `tree-mask-leaf1` | 3,714 | 502 | 25.8 | 800,512 | 209,700,627 |
| air:3 | `tree-mask-leaf8` | 3,714 | 502 | 23.7 | 539,136 | 424,992,646 |
| air:4 | `list` | 5,626 | 0 | 0.1 | 131,072 | 159,203,985,475 |
| air:4 | `list-mask` | 5,626 | 0 | 14.2 | 196,608 | 110,255,284,407 |
| air:4 | `tree-leaf1` | 4,962 | 664 | 24.1 | 506,448 | 321,522,347 |
| air:4 | `tree-mask-leaf1` | 4,962 | 664 | 47.2 | 539,136 | 378,693,023 |
| air:4 | `tree-mask-leaf8` | 4,962 | 664 | 43.6 | 1,061,888 | 771,300,441 |
| mq:11 | `list` | 777 | 0 | 0.0 | 16,384 | 204,027,244 |
| mq:11 | `list-mask` | 777 | 0 | 0.1 | 24,576 | 4,617,102 |
| mq:11 | `tree-leaf1` | 767 | 10 | 0.1 | 114,416 | 6,504,902 |
| mq:11 | `tree-mask-leaf1` | 767 | 10 | 0.3 | 130,944 | 6,518,531 |
| mq:11 | `tree-mask-leaf8` | 767 | 10 | 0.2 | 65,600 | 6,125,643 |

## Sorts and packing

| Row | Lists | Terms | Zeebra comparisons | Zeebra comparator sort (ms) | FLINT comparisons | FLINT comparison sort (ms) | FLINT `sort_terms` (ms) | Zeebra ÷ FLINT comparison sort |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| air:1 | generators | 130,243 | 1,557,796 | 184.8 | 1,465,016 | 21.9 | 115.1 | 8.4× |
| air:1 | new rows | 186,001 | 2,103,966 | 231.7 | 1,975,938 | 28.5 | 149.9 | 8.1× |
| air:2 | generators | 260,455 | 3,114,677 | 756.0 | 2,929,985 | 69.5 | 428.0 | 10.9× |
| air:2 | new rows | 383,295 | 4,312,999 | 996.9 | 4,064,383 | 93.3 | 595.5 | 10.7× |
| air:3 | generators | 390,667 | 4,660,880 | 1,683.8 | 4,392,412 | 138.4 | 997.9 | 12.2× |
| air:3 | new rows | 580,589 | 6,515,014 | 2,261.9 | 6,126,017 | 185.4 | 1,381.8 | 12.2× |
| air:4 | generators | 520,879 | 6,214,425 | 2,799.3 | 5,861,625 | 242.9 | 1,732.6 | 11.5× |
| air:4 | new rows | 777,883 | 8,721,805 | 3,816.5 | 8,216,082 | 334.0 | 2,488.7 | 11.4× |
| mq:11 | generators | 858 | 5,668 | 0.1 | 5,048 | 0.0 | 0.1 | 2.0× |
| mq:11 | new rows | 1,224,501 | 14,167,659 | 317.0 | 13,285,195 | 115.4 | 167.8 | 2.7× |

| Row | Terms packed | Bytes written | Pack (ms) | Bytes at the next width | Repack (ms) |
|---|--:|--:|--:|--:|--:|
| air:1 | 316,244 | 101,198,080 | 111.7 | 113,847,840 | 113.0 |
| air:2 | 643,750 | 396,550,000 | 475.0 | 453,200,000 | 469.5 |
| air:3 | 971,256 | 885,785,472 | 996.2 | 1,017,876,288 | 978.3 |
| air:4 | 1,298,762 | 1,579,294,592 | 2,108.7 | 1,797,486,608 | 3,531.3 |
| mq:11 | 1,225,359 | 19,605,744 | 21.0 | 29,408,616 | 16.9 |

