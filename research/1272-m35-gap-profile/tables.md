# #1272 tables

Rendered by `profile.py tables` from `records/`. Rows `eco-14` and `ch-14` ran with raised limits; `ch-14-default` is the stop.

## Zeebra signature engine: work and where it lands (counts)

| Row | status | batches | targets | zero rows | reducer rows | products | on zero rows | share | elements | reduced |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-12 | complete | 25 | 2897 | 1013 | 67359 | 5.856e+08 | 3.237e+08 | 55.3% | 1884 | 743 |
| eco-13 | complete | 27 | 5756 | 2036 | 160630 | 4.32e+09 | 2.416e+09 | 55.9% | 3720 | 1465 |
| eco-14 | complete | 30 | 11543 | 4083 | 463450 | 3.575e+10 | 1.879e+10 | 52.5% | 7460 | 2852 |
| ch-11 | complete | 12 | 4028 | 1981 | 31889 | 2.744e+08 | 2.109e+08 | 76.9% | 2047 | 2047 |
| ch-12 | complete | 13 | 8112 | 4017 | 70001 | 1.49e+09 | 1.145e+09 | 76.9% | 4095 | 4095 |
| ch-13 | complete | 14 | 16291 | 8100 | 152562 | 8.095e+09 | 6.224e+09 | 76.9% | 8191 | 8191 |
| ch-14 | complete | 15 | 32661 | 16278 | 330356 | 4.407e+10 | 3.39e+10 | 76.9% | 16383 | 16383 |
| ch-14-default | stopped | 15 | 32661 | 16278 | 330356 | 4.407e+10 | 3.39e+10 | 76.9% | 16383 | 0 |
| katsura-12 | complete | 12 | 1351 | 273 | 35569 | 1.46e+09 | 5.713e+08 | 39.1% | 1078 | 1050 |
| katsura-13 | complete | 15 | 2695 | 552 | 107394 | 1.143e+10 | 4.44e+09 | 38.8% | 2143 | 2091 |
| eco-13-ids | complete | 27 | 5756 | 2036 | 160630 | 4.32e+09 | 2.416e+09 | 55.9% | 3720 | 1465 |
| eco-14-ids | complete | 30 | 11543 | 4083 | 463450 | 3.575e+10 | 1.879e+10 | 52.5% | 7460 | 2852 |
| ch-13-ids | complete | 14 | 16291 | 8100 | 152562 | 8.095e+09 | 6.224e+09 | 76.9% | 8191 | 8191 |

## Zeebra stage clocks (development mode, one CPU: read the shares, not the seconds)

| Row | call s | bookkeeping | symbolic | elimination | interreduction | other | ns per product |
|---|---:|---:|---:|---:|---:|---:|---:|
| eco-12 | 1.85 | 8.1% | 11.8% | 74.1% | 5.1% | 0.9% | 2.337 |
| eco-13 | 12.67 | 6.1% | 8.8% | 80.9% | 3.5% | 0.7% | 2.371 |
| eco-14 | 103.25 | 4.1% | 6.0% | 85.2% | 4.3% | 0.4% | 2.462 |
| ch-11 | 1.17 | 15.4% | 15.0% | 58.1% | 10.0% | 1.4% | 2.483 |
| ch-12 | 5.58 | 14.4% | 13.2% | 63.6% | 7.6% | 1.2% | 2.382 |
| ch-13 | 29.87 | 16.1% | 11.2% | 66.0% | 5.7% | 1.0% | 2.435 |
| ch-14 | 150.16 | 16.9% | 8.8% | 69.6% | 4.0% | 0.7% | 2.371 |
| ch-14-default | 307.26 | 8.5% | 4.4% | 34.1% | 0.0% | 53.0% | 2.379 |
| katsura-12 | 4.04 | 1.0% | 8.9% | 84.7% | 4.7% | 0.7% | 2.344 |
| katsura-13 | 28.99 | 0.6% | 6.8% | 89.3% | 2.9% | 0.5% | 2.264 |
| eco-13-ids | 13.16 | 6.0% | 8.7% | 82.0% | 3.2% | 0.1% | 2.498 |
| eco-14-ids | 102.38 | 4.3% | 6.2% | 85.5% | 4.0% | 0.1% | 2.448 |
| ch-13-ids | 29.14 | 16.4% | 11.6% | 66.8% | 5.1% | 0.2% | 2.404 |

## Zeebra memory accounting (counts; RSS is the process peak)

| Row | peak RSS MiB | basis terms | term bytes MiB | bytes/term | metadata MiB | peak batch live MiB | interreduction entries | × 16 B MiB | in columns |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| eco-12 | 140 | 1050870 | 64 | 64.0 | 15 | 31 | 808904 | 12 | True |
| eco-13 | 569 | 3989722 | 274 | 72.0 | 57 | 143 | 3164513 | 48 | True |
| eco-14 | 2149 | 15688923 | 1077 | 72.0 | 227 | 622 | 12492164 | 191 | True |
| ch-11 | 207 | 941711 | 57 | 64.0 | 18 | 33 | 1885471 | 29 | True |
| ch-12 | 704 | 3318853 | 203 | 64.0 | 63 | 114 | 6641803 | 101 | True |
| ch-13 | 2649 | 11684789 | 802 | 72.0 | 226 | 406 | 23377771 | 357 | True |
| ch-14 | 9223 | 41120509 | 2824 | 72.0 | 827 | 1449 | 82257403 | 1255 | True |
| ch-14-default | 11102 | 41120509 | 2824 | 72.0 | 827 | 1449 | 0 | 0 | False |
| katsura-12 | 343 | 1508775 | 92 | 64.0 | 14 | 83 | 2986412 | 46 | True |
| katsura-13 | 1441 | 5881968 | 404 | 72.0 | 52 | 344 | 11671028 | 178 | True |
| eco-13-ids | 347 | 3989722 | 46 | 12.0 | 27 | 143 | 3164513 | 48 | True |
| eco-14-ids | 1251 | 15688923 | 180 | 12.0 | 107 | 622 | 12492164 | 191 | True |
| ch-13-ids | 1981 | 11684789 | 134 | 12.0 | 137 | 406 | 23377771 | 357 | True |

## Zeebra final interreduction (counts; the stage clock is development mode)

| Row | in columns | elements | rows | columns | entries | products | products per element | stage s | share of call | µs per element |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-12 | True | 743 | 2972 | 3253 | 807879 | 2.306e+07 | 31035 | 0.09 | 5.1% | 127 |
| eco-13 | True | 1465 | 6606 | 7189 | 3162464 | 1.064e+08 | 72622 | 0.44 | 3.5% | 303 |
| eco-14 | True | 2852 | 16473 | 17717 | 12488067 | 1.519e+09 | 532585 | 4.40 | 4.3% | 1542 |
| ch-11 | True | 2047 | 4094 | 4095 | 1883422 | 2.181e+06 | 1066 | 0.12 | 10.0% | 57 |
| ch-12 | True | 4095 | 8190 | 8191 | 6637706 | 8.539e+06 | 2085 | 0.42 | 7.6% | 104 |
| ch-13 | True | 8191 | 16382 | 16383 | 23369578 | 3.284e+07 | 4010 | 1.69 | 5.7% | 207 |
| ch-14 | True | 16383 | 32766 | 32767 | 82241018 | 1.245e+08 | 7600 | 5.97 | 4.0% | 364 |
| ch-14-default | False | 0 | 0 | 0 | 0 | 0 | 0 | 0.00 | 0.0% | 0 |
| katsura-12 | True | 1050 | 2100 | 3098 | 2984364 | 6.369e+06 | 6065 | 0.19 | 4.7% | 182 |
| katsura-13 | True | 2091 | 4182 | 6187 | 11666932 | 2.861e+07 | 13682 | 0.84 | 2.9% | 403 |
| eco-13-ids | True | 1465 | 6606 | 7189 | 3162464 | 1.064e+08 | 72622 | 0.42 | 3.2% | 285 |
| eco-14-ids | True | 2852 | 16473 | 17717 | 12488067 | 1.519e+09 | 532585 | 4.08 | 4.0% | 1432 |
| ch-13-ids | True | 8191 | 16382 | 16383 | 23369578 | 3.284e+07 | 4010 | 1.47 | 5.1% | 180 |

## Zeebra products by what the row became (from `records/zeebra-split.jsonl.gz`, the instrumented build; counts)

| Row | products | zero rows | singular rows | elements the reduced basis drops | elements it keeps |
|---|---:|---:|---:|---:|---:|
| eco-12 | 5.856e+08 | 55.3% | 0.0% | 35.1% (1141 elements) | 9.6% |
| eco-13 | 4.32e+09 | 55.9% | 0.0% | 35.2% (2255 elements) | 8.9% |
| ch-11 | 2.744e+08 | 76.9% | 0.0% | 0.0% (0 elements) | 23.1% |
| ch-12 | 1.49e+09 | 76.9% | 0.0% | 0.0% (0 elements) | 23.1% |
| ch-13 | 8.095e+09 | 76.9% | 0.0% | 0.0% (0 elements) | 23.1% |
| katsura-12 | 1.46e+09 | 39.1% | 0.0% | 0.2% (28 elements) | 60.7% |
| eco-14 | 3.575e+10 | 52.5% | 0.0% | 37.0% (4608 elements) | 10.5% |

## Zeebra resident memory by phase (sampled series; development mode)

| Row | peak before interreduction MiB | at its start | peak during it | peak after | process peak |
|---|---:|---:|---:|---:|---:|
| eco-12 | 101 | 101 | 129 | 141 | 140 |
| eco-13 | 413 | 413 | 520 | 569 | 569 |
| eco-14 | 1675 | 1675 | 1966 | 2150 | 2149 |
| ch-11 | 105 | 104 | 182 | 209 | 207 |
| ch-12 | 354 | 354 | 609 | 704 | 704 |
| ch-13 | 1300 | 1300 | 2309 | 2650 | 2649 |
| ch-14 | 4520 | 4520 | 7997 | 9224 | 9223 |
| katsura-12 | 184 | 184 | 298 | 344 | 343 |
| katsura-13 | 762 | 762 | 1257 | 1442 | 1441 |
| eco-13-ids | 226 | 226 | 292 | 348 | 347 |
| eco-14-ids | 919 | 919 | 1069 | 1253 | 1251 |
| ch-13-ids | 674 | 645 | 1641 | 1982 | 1981 |

## grobx 0.155.1 default route: its own report, summed over the call (counts)

| Row | engine of the last run | rounds | rows given | reductions | pivots | zero | subtracted | interreduction subtracted | reduce s | symbolic s | inter s | solve s | peak RSS MiB |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-12 | plain (combinations) | 23 | 12820 | 1381 | 941 | 384 | 4.739e+08 | 5.241e+07 | 2.84 | 0.19 | 0.31 | 3.43 | 35 |
| eco-13 | plain (combinations) | 28 | 26869 | 4345 | 1684 | 2006 | 2.984e+09 | 3.237e+07 | 17.85 | 0.79 | 0.19 | 19.15 | 113 |
| eco-14 | plain (combinations) | 27 | 56201 | 10175 | 3201 | 5157 | 2.423e+10 | 3.279e+09 | 82.12 | 2.15 | 9.94 | 95.03 | 417 |
| ch-11 | signature (tests) | 11 | 4017 | 3977 | 2036 | 1743 | 2.6e+08 | 2.185e+06 | 0.84 | 0.05 | 0.02 | 1.08 | 67 |
| ch-12 | signature (tests) | 12 | 8100 | 8000 | 4083 | 3503 | 1.365e+09 | 8.547e+06 | 4.37 | 0.19 | 0.07 | 5.45 | 218 |
| ch-13 | signature (tests) | 13 | 16278 | 15991 | 8178 | 6986 | 7.184e+09 | 3.286e+07 | 23.24 | 0.83 | 0.24 | 28.92 | 772 |
| ch-14 | signature (tests) | 14 | 32647 | 31869 | 16369 | 13888 | 3.806e+10 | 1.246e+08 | 125.63 | 3.72 | 0.95 | 161.27 | 2776 |
| katsura-12 | signature (tests) | 11 | 1535 | 1320 | 1066 | 223 | 1.229e+09 | 6.374e+06 | 3.81 | 0.08 | 0.03 | 4.01 | 112 |
| katsura-13 | signature (tests) | 12 | 2873 | 2482 | 2116 | 331 | 9.088e+09 | 2.863e+07 | 33.40 | 0.54 | 0.19 | 34.54 | 438 |

## Work ratio: Zeebra products ÷ grobx subtracted (both whole-call, counts)

| Row | Zeebra products | Zeebra less zero rows | grobx subtracted (rounds + inter) | ratio | ratio less zero rows |
|---|---:|---:|---:|---:|---:|
| eco-12 | 5.856e+08 | 2.619e+08 | 5.263e+08 | 1.11 | 0.50 |
| eco-13 | 4.32e+09 | 1.904e+09 | 3.017e+09 | 1.43 | 0.63 |
| eco-14 | 3.575e+10 | 1.697e+10 | 2.751e+10 | 1.30 | 0.62 |
| ch-11 | 2.744e+08 | 6.348e+07 | 2.622e+08 | 1.05 | 0.24 |
| ch-12 | 1.49e+09 | 3.448e+08 | 1.373e+09 | 1.08 | 0.25 |
| ch-13 | 8.095e+09 | 1.871e+09 | 7.217e+09 | 1.12 | 0.26 |
| ch-14 | 4.407e+10 | 1.016e+10 | 3.818e+10 | 1.15 | 0.27 |
| katsura-12 | 1.46e+09 | 8.888e+08 | 1.235e+09 | 1.18 | 0.72 |
| katsura-13 | 1.143e+10 | 6.99e+09 | 9.116e+09 | 1.25 | 0.77 |
