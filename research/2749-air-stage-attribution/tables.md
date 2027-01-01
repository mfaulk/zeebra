## call (ms), medians of 3
| h | w | Zeebra plain | staged | grobx plain | grobx default | Z/plain | Z/default | route | digest |
| 1 | 1 | 149.3 | 152.7 | 25.7 | 65.9 | 5.81 | 2.27 | Shipping(SparseCubic) team 1 | 4e12d9b7 |
| 1 | 8 | 118.5 | 117.6 | 26.9 | 66.0 | 4.40 | 1.80 | Shipping(SparseCubic) team 8 | 4e12d9b7 |
| 2 | 1 | 523.5 | 534.0 | 85.3 | 201.6 | 6.14 | 2.60 | Shipping(SparseCubic) team 1 | fb8d35ab |
| 2 | 8 | 445.1 | 441.8 | 84.6 | 189.5 | 5.26 | 2.35 | Shipping(SparseCubic) team 8 | fb8d35ab |
| 3 | 1 | 1179.1 | 1182.7 | 199.8 | 450.5 | 5.90 | 2.62 | Shipping(SparseCubic) team 1 | 3c98edf3 |
| 3 | 8 | 1001.3 | 1009.8 | 193.2 | 390.2 | 5.18 | 2.57 | Shipping(SparseCubic) team 8 | 3c98edf3 |
| 4 | 1 | 2084.3 | 2088.4 | 404.8 | 877.1 | 5.15 | 2.38 | Shipping(SparseCubic) team 1 | c6e78a0f |
| 4 | 8 | 1807.7 | 1795.9 | 391.5 | 722.1 | 4.62 | 2.50 | Shipping(SparseCubic) team 8 | c6e78a0f |

## staged split (ms), medians
| h | w | call | dispatch | symbolic | construction | elimination | forward | backward | extraction | interreduction | total | setup | selection | pairs | criteria | update | other | pairs_team | setup_sort |
| 1 | 1 | 152.7 | 18.8 | 28.1 | 7.2 | 21.0 | 8.9 | 12.1 | 6.1 | 8.5 | 133.9 | 32.4 | 0.9 | 19.0 | 1.9 | 1.9 | 4.0 | 0.0 | 0.0 |
| 1 | 8 | 117.6 | 17.5 | 28.1 | 7.5 | 15.3 | 5.6 | 9.7 | 6.0 | 7.6 | 100.1 | 7.4 | 0.9 | 19.1 | 1.9 | 2.0 | 3.7 | 0.0 | 0.0 |
| 2 | 1 | 534.0 | 73.0 | 94.4 | 23.4 | 60.5 | 19.4 | 41.1 | 20.8 | 41.3 | 461.0 | 100.9 | 3.5 | 93.5 | 7.2 | 4.8 | 11.5 | 0.0 | 0.0 |
| 2 | 8 | 441.8 | 67.9 | 94.9 | 24.1 | 49.5 | 12.4 | 37.0 | 20.7 | 42.4 | 373.9 | 20.0 | 3.5 | 93.8 | 7.3 | 4.6 | 12.6 | 0.0 | 0.0 |
| 3 | 1 | 1182.7 | 142.0 | 202.5 | 57.0 | 124.5 | 35.5 | 89.0 | 44.0 | 123.1 | 1040.7 | 206.9 | 8.6 | 220.1 | 16.4 | 9.2 | 28.3 | 0.0 | 0.0 |
| 3 | 8 | 1009.8 | 156.2 | 205.4 | 54.5 | 102.5 | 23.7 | 78.7 | 44.4 | 125.6 | 853.7 | 38.0 | 8.4 | 223.5 | 16.5 | 9.3 | 27.2 | 0.0 | 0.0 |
| 4 | 1 | 2088.4 | 235.8 | 341.9 | 93.4 | 196.8 | 51.3 | 145.7 | 74.2 | 271.6 | 1852.6 | 327.3 | 15.2 | 431.9 | 30.6 | 12.7 | 53.0 | 0.0 | 0.0 |
| 4 | 8 | 1795.9 | 234.8 | 345.9 | 94.2 | 169.0 | 36.0 | 132.7 | 73.9 | 271.5 | 1561.1 | 60.0 | 15.4 | 433.9 | 29.8 | 13.5 | 51.0 | 0.0 | 0.0 |

## counters (1 worker)
| counter | h1 | h2 | h3 | h4 |
| batches | 49 | 97 | 145 | 193 |
| pairs_reduced | 1225 | 2464 | 3703 | 4942 |
| zero_rows | 127 | 254 | 381 | 508 |
| reducer_rows | 11563 | 23113 | 34663 | 46213 |
| total_columns | 25027 | 51294 | 77561 | 103828 |
| initial_nonzeros | 548807 | 1110289 | 1671771 | 2233253 |
| final_nonzeros | 602766 | 1229437 | 1856108 | 2482779 |
| row_operations | 212658 | 418176 | 623694 | 829212 |
| coefficient_products | 3543617 | 7146618 | 10749619 | 14352620 |
| backward_products | 3543617 | 7146618 | 10749619 | 14352620 |
| divisor_queries | 24000 | 49224 | 74448 | 99672 |
| divisor_scan_steps | 17600801 | 74009371 | 169223576 | 303243281 |
| monomials_enqueued | 548807 | 1110289 | 1671771 | 2233253 |
| pair_updates | 1412 | 2822 | 4232 | 5642 |
| pairs_inserted | 9230 | 18786 | 28342 | 37898 |
| pair_candidates | 996166 | 3980431 | 8952796 | 15913261 |
| pair_divisibility_tests | 571389 | 2717520 | 6469421 | 11813180 |
| pair_prefiltered | 9641059 | 40613130 | 92895055 | 166500746 |
| gebauer_moller | 994941 | 3977967 | 8949093 | 15908319 |
| inserted_terms | 186033 | 383327 | 580621 | 777915 |
| max_matrix_rows | 4416 | 4416 | 4416 | 4416 |
| max_matrix_columns | 6547 | 13093 | 19639 | 26185 |
| max_live_nonzeros | 226039 | 268819 | 406704 | 544589 |

## peak RSS (MB, /usr/bin/time, median)
h1 w1: plain 2495 route-only 2494 grobx-plain 26 grobx-default 27
h1 w8: plain 2495 route-only 2494 grobx-plain 40 grobx-default 41
h2 w1: plain 9812 route-only 9807 grobx-plain 56 grobx-default 77
h2 w8: plain 9807 route-only 9807 grobx-plain 85 grobx-default 85
h3 w1: plain 15167 route-only 15046 grobx-plain 96 grobx-default 150
h3 w8: plain 15047 route-only 15046 grobx-plain 127 grobx-default 162
h4 w1: plain 30611 route-only 30610 grobx-plain 158 grobx-default 240
h4 w8: plain 30611 route-only 30610 grobx-plain 195 grobx-default 253
| stage | h1 | h2 | h3 | h4 | share h4 | growth exponent h1->h4 |
| pairs_ns | 19.1 | 93.8 | 223.5 | 433.9 | 24% | 2.25 |
| symbolic_ns | 28.1 | 94.9 | 205.4 | 345.9 | 19% | 1.81 |
| interreduction_ns | 7.6 | 42.4 | 125.6 | 271.5 | 15% | 2.58 |
| dispatch | 17.8 | 67.9 | 152.9 | 234.2 | 13% | 1.86 |
| elimination_ns | 15.3 | 49.5 | 102.5 | 169.0 | 9% | 1.73 |
| construction_ns | 7.5 | 24.1 | 54.5 | 94.2 | 5% | 1.82 |
| extraction_ns | 6.0 | 20.7 | 44.4 | 73.9 | 4% | 1.81 |
| setup_ns | 7.4 | 20.0 | 38.0 | 60.0 | 3% | 1.51 |
| other_ns | 3.7 | 12.6 | 27.2 | 51.0 | 3% | 1.89 |
| criteria_ns | 1.9 | 7.3 | 16.5 | 29.8 | 2% | 1.99 |
| selection_ns | 0.9 | 3.5 | 8.4 | 15.4 | 1% | 2.04 |
| update_ns | 2.0 | 4.6 | 9.3 | 13.5 | 1% | 1.37 |

| per-unit (8 workers) | h1 | h2 | h3 | h4 |
| symbolic ns / column | 1122.28 | 1849.79 | 2647.88 | 3331.49 |
| symbolic ns / enqueued monomial | 51.18 | 85.46 | 122.85 | 154.89 |
| divisor scan steps / query | 733.37 | 1503.52 | 2273.04 | 3042.41 |
| pair stage ns / candidate visited | 19.19 | 23.56 | 24.97 | 27.27 |
| pair candidates / pair inserted | 107.93 | 211.88 | 315.88 | 419.90 |
| construction ns / initial nonzero | 13.72 | 21.74 | 32.59 | 42.17 |
| elimination ns / coefficient product | 4.31 | 6.92 | 9.53 | 11.77 |
| extraction ns / inserted term | 32.22 | 54.06 | 76.48 | 94.96 |
| dispatch ns / input term | 136.93 | 261.34 | 392.27 | 450.57 |
| Zeebra columns / grobx plain columns | 1.09 | 1.09 | 1.09 | 1.09 |
| Zeebra nonzeros / grobx plain entries | 1.42 | 1.41 | 1.41 | 1.41 |
| Zeebra call ns / column | 4699.67 | 8613.90 | 13020.04 | 17296.42 |
| grobx plain ns / column | 1170.23 | 1791.92 | 2704.48 | 4092.53 |
grobx columns/entries [(22987, 387658), (47212, 787452), (71437, 1187246), (95662, 1587040)]
