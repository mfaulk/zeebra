| Row | Workers | Pairs | Pair update main / four-lane (ms) | Ratio [95%] | Call main / four-lane (ms) | Ratio [95%] |
|---|--:|--:|--:|--:|--:|--:|
| cyclic-5@m31 | 1 | 9 | 0.08 / 0.07 | 0.953 [0.946, 1.109] | 1.13 / 1.20 | 1.050 [0.963, 1.158] |
| cyclic-5@m31 | 8 | 9 | 0.07 / 0.07 | 0.965 [0.871, 1.091] | 1.14 / 1.19 | 1.008 [0.957, 1.136] |
| cyclic-7@m31 | 1 | 9 | 22.86 / 14.99 | 0.652 [0.645, 0.690] | 128.64 / 121.47 | 0.941 [0.928, 1.017] |
| cyclic-7@m31 | 8 | 9 | 23.30 / 15.01 | 0.640 [0.606, 0.650] | 89.76 / 80.75 | 0.900 [0.841, 0.909] |
| katsura-7@m31 | 1 | 9 | 0.08 / 0.07 | 0.801 [0.792, 0.819] | 3.08 / 3.11 | 1.003 [0.992, 1.019] |
| katsura-7@m31 | 8 | 9 | 0.08 / 0.07 | 0.811 [0.773, 0.848] | 3.23 / 3.23 | 1.003 [0.952, 1.017] |
| katsura-11@m31 | 1 | 9 | 14.67 / 26.12 | 1.776 [1.729, 1.857] | 3509.46 / 3609.47 | 1.001 [0.990, 1.060] |
| katsura-11@m31 | 8 | 9 | 17.62 / 33.71 | 1.773 [1.650, 2.063] | 1392.20 / 1467.31 | 1.009 [0.932, 1.171] |
| zb-col-grid-4x5@p31 | 1 | 9 | 4.10 / 6.16 | 1.348 [1.026, 1.787] | 876.85 / 892.41 | 1.047 [0.864, 1.225] |
| zb-col-grid-4x5@p31 | 8 | 9 | 4.12 / 5.41 | 1.328 [1.300, 1.384] | 379.29 / 380.07 | 1.004 [0.990, 1.076] |
| pmqt-20-s1@m31 | 1 | 9 | 505.02 / 599.03 | 1.176 [1.141, 1.378] | 7319.96 / 7452.32 | 1.011 [0.828, 1.196] |
| pmqt-20-s1@m31 | 8 | 9 | 634.96 / 742.99 | 1.162 [1.147, 1.173] | 3980.69 / 4028.70 | 1.048 [0.993, 1.065] |

differences: ["('cyclic-7@m31', 8, ['backward_products', 'candidate_reserved_entries', 'coefficient_products', 'final_nonzeros', 'max_estimated_bytes', 'max_live_nonzeros', 'pivot_inversions', 'row_operations'])", "('katsura-11@m31', 8, ['backward_products', 'candidate_reserved_entries', 'coefficient_products', 'final_nonzeros', 'max_estimated_bytes', 'max_live_nonzeros', 'pivot_inversions', 'row_operations'])", "('katsura-11@m31', 8, ['backward_products', 'candidate_reserved_entries', 'coefficient_products', 'max_estimated_bytes', 'max_live_nonzeros', 'pivot_inversions', 'row_operations'])", "('pmqt-20-s1@m31', 8, ['backward_products', 'candidate_reserved_entries', 'coefficient_products', 'max_estimated_bytes', 'max_live_nonzeros', 'pivot_inversions', 'row_operations'])", "('pmqt-20-s1@m31', 8, ['backward_products', 'candidate_reserved_entries', 'coefficient_products', 'max_estimated_bytes', 'max_live_nonzeros', 'pivot_inversions'])", "('pmqt-20-s1@m31', 8, ['backward_products', 'coefficient_products', 'max_estimated_bytes', 'max_live_nonzeros', 'pivot_inversions', 'row_operations'])", "('zb-col-grid-4x5@p31', 8, ['backward_products', 'candidate_reserved_entries', 'coefficient_products', 'final_nonzeros', 'max_estimated_bytes', 'max_live_nonzeros', 'pivot_inversions', 'row_operations'])", "('zb-col-grid-4x5@p31', 8, ['backward_products', 'candidate_reserved_entries', 'coefficient_products', 'final_nonzeros', 'pivot_inversions', 'row_operations'])"]
