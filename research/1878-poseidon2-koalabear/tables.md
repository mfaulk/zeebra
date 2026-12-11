# #1878 tables

Generated: `python3 summarize.py count.jsonl.gz heldout.jsonl.gz`. Medians in seconds: the basis
stage (`grevlex_ns`) on the count's point rows, the call on the held-out `gb` rows. Regret is
the arm's median over the faster of `sig` and `f4` at that count.

| Set | Row | W | adaptive (s) | f4 (s) | rule (s) | sig (s) | sig ÷ f4 | regret, shipped | regret, rule | reps |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| count | pt-poseidon2-rf2-rp3-s0@koalabear | 1 | 12.00 | 18.92 |  | 12.08 | 0.64 | 0.99 |  | 3 |
| count | pt-poseidon2-rf2-rp3-s0@koalabear | 2 | 12.90 | 10.06 |  | 12.91 | 1.28 | 1.28 |  | 3 |
| count | pt-poseidon2-rf2-rp3-s0@koalabear | 4 | 10.60 | 5.50 |  | 10.50 | 1.91 | 1.93 |  | 3 |
| count | pt-poseidon2-rf2-rp3-s0@koalabear | 8 | 9.95 | 3.21 |  | 9.90 | 3.09 | 3.10 |  | 3 |
| count | pt-poseidon2-rf2-rp3-s2@koalabear | 1 | 12.06 | 18.91 |  | 12.02 | 0.64 | 1.00 |  | 3 |
| count | pt-poseidon2-rf2-rp3-s2@koalabear | 2 | 12.82 | 10.05 |  | 12.75 | 1.27 | 1.28 |  | 3 |
| count | pt-poseidon2-rf2-rp3-s2@koalabear | 4 | 10.48 | 5.51 |  | 10.51 | 1.91 | 1.90 |  | 3 |
| count | pt-poseidon2-rf2-rp3-s2@koalabear | 8 | 9.95 | 3.20 |  | 9.96 | 3.11 | 3.11 |  | 3 |
| count | pt-poseidon2-rf2-rp3-s3@koalabear | 1 | 12.04 | 18.91 |  | 11.97 | 0.63 | 1.01 |  | 3 |
| count | pt-poseidon2-rf2-rp3-s3@koalabear | 2 | 12.73 | 10.05 |  | 12.88 | 1.28 | 1.27 |  | 3 |
| count | pt-poseidon2-rf2-rp3-s3@koalabear | 4 | 10.52 | 5.51 |  | 10.50 | 1.91 | 1.91 |  | 3 |
| count | pt-poseidon2-rf2-rp3-s3@koalabear | 8 | 9.95 | 3.20 |  | 9.99 | 3.12 | 3.11 |  | 3 |
| heldout | poseidon2-rf2-rp2-s1@koalabear | 1 | 0.60 | 1.04 | 0.61 | 0.57 | 0.55 | 1.05 | 1.07 | 3 |
| heldout | poseidon2-rf2-rp2-s1@koalabear | 2 | 0.62 | 0.58 | 0.58 | 0.58 | 1.00 | 1.07 | 1.01 | 3 |
| heldout | poseidon2-rf2-rp2-s1@koalabear | 4 | 0.54 | 0.34 | 0.34 | 0.52 | 1.49 | 1.58 | 1.00 | 3 |
| heldout | poseidon2-rf2-rp2-s1@koalabear | 8 | 0.49 | 0.23 | 0.23 | 0.47 | 2.05 | 2.16 | 1.00 | 3 |
| heldout | poseidon2-rf2-rp2-s6@koalabear | 1 | 0.61 | 1.05 | 0.61 | 0.58 | 0.55 | 1.06 | 1.05 | 3 |
| heldout | poseidon2-rf2-rp2-s6@koalabear | 2 | 0.61 | 0.57 | 0.58 | 0.60 | 1.05 | 1.07 | 1.01 | 3 |
| heldout | poseidon2-rf2-rp2-s6@koalabear | 4 | 0.55 | 0.34 | 0.35 | 0.51 | 1.49 | 1.59 | 1.00 | 3 |
| heldout | poseidon2-rf2-rp2-s6@koalabear | 8 | 0.49 | 0.23 | 0.23 | 0.47 | 2.04 | 2.16 | 1.00 | 3 |
| heldout | poseidon2-rf2-rp3-s1@koalabear | 1 | 12.26 | 18.82 | 12.30 | 11.99 | 0.64 | 1.02 | 1.03 | 3 |
| heldout | poseidon2-rf2-rp3-s1@koalabear | 2 | 13.11 | 10.06 | 10.06 | 12.89 | 1.28 | 1.30 | 1.00 | 3 |
| heldout | poseidon2-rf2-rp3-s1@koalabear | 4 | 10.83 | 5.50 | 5.50 | 10.60 | 1.93 | 1.97 | 1.00 | 3 |
| heldout | poseidon2-rf2-rp3-s1@koalabear | 8 | 10.22 | 3.21 | 3.21 | 9.98 | 3.11 | 3.19 | 1.00 | 3 |
| heldout | poseidon2-rf2-rp4-s0@koalabear | 1 | 274.72 | 402.33 | 274.65 | 274.51 | 0.68 | 1.00 | 1.00 | 1 |
| heldout | poseidon2-rf2-rp4-s0@koalabear | 2 | 304.90 | 203.61 | 203.17 | 305.03 | 1.50 | 1.50 | 1.00 | 3 |
| heldout | poseidon2-rf2-rp4-s0@koalabear | 4 | 265.31 | 114.89 | 114.42 | 265.56 | 2.31 | 2.31 | 1.00 | 1 |
| heldout | poseidon2-rf2-rp4-s0@koalabear | 8 | 231.94 | 61.10 | 60.02 | 230.52 | 3.77 | 3.80 | 0.98 | 3 |


digests ('count', 'pt-poseidon2-rf2-rp3-s0@koalabear'): 1
digests ('count', 'pt-poseidon2-rf2-rp3-s2@koalabear'): 1
digests ('count', 'pt-poseidon2-rf2-rp3-s3@koalabear'): 1
digests ('heldout', 'poseidon2-rf2-rp2-s1@koalabear'): 1
digests ('heldout', 'poseidon2-rf2-rp2-s6@koalabear'): 1
digests ('heldout', 'poseidon2-rf2-rp3-s1@koalabear'): 1
digests ('heldout', 'poseidon2-rf2-rp4-s0@koalabear'): 1
