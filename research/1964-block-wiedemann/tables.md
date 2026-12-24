# #1964: tables of the count and of the generator measured in isolation

**Measured at:** Zeebra `33ca34bba0c1616b3f1ffc728a4aef49221e4def` (tag `measured/1964-block-wiedemann`), 2026-12-24, Apple M4 Pro (10 performance and 4 efficiency cores, 48 GB), `--release`. **Development figures, unpinned, laptop.** Written by `count.py tables records.jsonl.gz`. Figures marked *quoted* are other notes', at their commits, on the bench host. The finding is [`docs/research/1964-block-wiedemann.md`](../../docs/research/1964-block-wiedemann.md).

## 1. Today's stage split (quoted)

| Row | D | Workers | Team | Conversion (s) | Sequence (s) | share | Reconstruction (s) | Certificate (s) | share | Source |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|
| `pt-poseidon2-rf2-rp3-s0@goldilocks` | 16,807 | 8 | 8 | 296.51 | 206.37 | 69.6% | – | 87.23 | 29.4% | research/1845-v-adoption/tables.md §1, `z0` arm, at `9b61b171` |
| `pt-poseidon2-rf2-rp3-s0@goldilocks` | 16,807 | 16 | 16 | 206.06 | 129.83 | 63.0% | – | 70.18 | 34.1% | research/1845-v-adoption/tables.md §1, `z0` arm, at `9b61b171` |
| `pt-poseidon2-rf2-rp3-s0@goldilocks` | 16,807 | 32 | 16 | 196.75 | 127.17 | 64.6% | – | 66.58 | 33.8% | research/1845-v-adoption/tables.md §1, `z0` arm, at `9b61b171` |
| `pt-poseidon2-rf2-rp3-s0@goldilocks` | 16,807 | 32 | 16 | 210.70 | 135.50 | 64.3% | – | – | – | M42 report §13.3, single read at `73c40399` |
| `pt-poseidon2-rf2-rp3-s1@goldilocks` | 16,807 | 8 | 1 | 2,090.80 | 1,545.40 | 73.9% | – | 542.30 | 25.9% | m42-s-adoption.md §1, one pair at `49757a2a` |
| `pt-poseidon2-rf2-rp3-s1@goldilocks` | 16,807 | 8 | 8 | 311.20 | 217.50 | 69.9% | – | 90.70 | 29.1% | m42-s-adoption.md §1, one pair at `49757a2a` |
| `pt-poseidon2-rf2-rp3-s1@goldilocks` | 16,807 | 16 | 16 | 223.20 | 144.10 | 64.6% | – | 76.20 | 34.1% | m42-s-adoption.md §1, one pair at `49757a2a` |
| `conv-katsura-13@wide64` | 4,096 | 8 | 8 | 17.21 | 9.86 | 57.3% | – | 6.33 | 36.8% | research/1845-v-adoption/tables.md §1, `z0` arm, at `9b61b171` |
| `conv-katsura-13@wide64` | 4,096 | 16 | 16 | 12.42 | 6.91 | 55.6% | – | 4.57 | 36.8% | research/1845-v-adoption/tables.md §1, `z0` arm, at `9b61b171` |
| `conv-katsura-13@wide64` | 4,096 | 32 | 16 | 13.15 | 7.33 | 55.7% | – | 4.87 | 37.0% | research/1845-v-adoption/tables.md §1, `z0` arm, at `9b61b171` |
| `conv-katsura-14@wide64` | 8,192 | 16 | 16 | 87.68 | 55.79 | 63.6% | – | 28.47 | 32.5% | research/1845-v-adoption/tables.md §1, `z0` arm, at `9b61b171` |
| `wd-6-6 at GF(65537)` | 46,656 | 1 | 1 | 11.07 | 5.11 | 46.1% | 4.15 | 1.70 | 15.3% | research/1039-wiedemann-lex/tables.md, `zb-adaptive`, at `5cce19f0` |

- `conv-katsura-13@wide64`: one worker: conversion 100.1 s (m42-w-adoption.md §4, `d291ebe5`), no stage split published.
- `conv-katsura-14@wide64`: 8 workers: conversion 122.9 s (m42-w-adoption.md §4), no stage split published; one worker and 32 workers never read.
- `pquad-12-1`: no pinned split. One development attempt at `5cce19f0`, before #1233: 212.6 s for the lex pipeline, of which the sequence and certificate were 98 s (polymatrix-change-of-order.md §6.2).

## 2. Operation counts (field products)

`L = 2 ceil(D / w)`. *Quadratic* is `matrix_generator`'s arm, counted exactly for a generic sequence when w divides D and from above otherwise; *counted* is what the run itself tallied, over that count (under 1 where w does not divide D, and at GF(65537) where a residual was by chance deficient). *Divided* is the modelled PM-Basis over entrywise univariate products at a base order of 32; *substrate* is the same recursion over a transform-once polynomial-matrix product. *Block sequence* is `L w` operator products, the scalar route's `2 D` to within rounding, and its dense projections are `L w^2 D`.

| D, field | w | L | Quadratic: residuals | updates | total | ÷ 3 w D² | counted | Divided (model) | Substrate (model) | Quadratic ÷ substrate | Dense projections |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 2,401, goldilocks | 4 | 1,202 | 4.64e+07 | 2.32e+07 | 6.96e+07 | 1.006 | 0.9992 | 7.60e+07 | 1.84e+07 | 3.8 | 4.62e+07 |
| 2,401, goldilocks | 8 | 602 | 9.35e+07 | 4.67e+07 | 1.40e+08 | 1.014 | 0.9981 | 2.37e+08 | 4.47e+07 | 3.1 | 9.25e+07 |
| 2,401, goldilocks | 16 | 302 | 1.90e+08 | 9.46e+07 | 2.85e+08 | 1.028 | 0.9959 | 7.07e+08 | 1.23e+08 | 2.3 | 1.86e+08 |
| 2,401, goldilocks | 32 | 152 | 3.91e+08 | 1.94e+08 | 5.85e+08 | 1.057 | 0.9917 | 1.97e+09 | 3.67e+08 | 1.6 | 3.74e+08 |
| 16,807, goldilocks | 4 | 8,404 | 2.26e+09 | 1.13e+09 | 3.39e+09 | 1.001 | 1.0000 | 1.07e+09 | 2.34e+08 | 14.5 | 2.26e+09 |
| 16,807, goldilocks | 8 | 4,202 | 4.53e+09 | 2.26e+09 | 6.79e+09 | 1.001 | 1.0000 | 3.59e+09 | 5.61e+08 | 12.1 | 4.52e+09 |
| 16,807, goldilocks | 16 | 2,102 | 9.07e+09 | 4.53e+09 | 1.36e+10 | 1.003 | 0.9996 | 1.18e+10 | 1.53e+09 | 8.9 | 9.04e+09 |
| 16,807, goldilocks | 32 | 1,052 | 1.82e+10 | 9.10e+09 | 2.73e+10 | 1.007 | 0.9990 | 3.81e+10 | 4.64e+09 | 5.9 | 1.81e+10 |
| 4,096, wide353 | 4 | 2,048 | 1.35e+08 | 6.72e+07 | 2.02e+08 | 1.002 | 1.0000 | 1.71e+08 | 4.13e+07 | 4.9 | 1.34e+08 |
| 4,096, wide353 | 8 | 1,024 | 2.70e+08 | 1.35e+08 | 4.04e+08 | 1.005 | 1.0000 | 5.38e+08 | 1.01e+08 | 4.0 | 2.68e+08 |
| 4,096, wide353 | 16 | 512 | 5.42e+08 | 2.71e+08 | 8.13e+08 | 1.009 | 1.0000 | 1.62e+09 | 2.81e+08 | 2.9 | 5.37e+08 |
| 4,096, wide353 | 32 | 256 | 1.09e+09 | 5.45e+08 | 1.64e+09 | 1.018 | 1.0000 | 4.57e+09 | 8.56e+08 | 1.9 | 1.07e+09 |
| 8,192, wide353 | 4 | 4,096 | 5.38e+08 | 2.69e+08 | 8.06e+08 | 1.001 | 1.0000 | 4.22e+08 | 9.78e+07 | 8.2 | 5.37e+08 |
| 8,192, wide353 | 8 | 2,048 | 1.08e+09 | 5.38e+08 | 1.61e+09 | 1.002 | 1.0000 | 1.37e+09 | 2.39e+08 | 6.8 | 1.07e+09 |
| 8,192, wide353 | 16 | 1,024 | 2.16e+09 | 1.08e+09 | 3.24e+09 | 1.005 | 1.0000 | 4.31e+09 | 6.65e+08 | 4.9 | 2.15e+09 |
| 8,192, wide353 | 32 | 512 | 4.34e+09 | 2.16e+09 | 6.50e+09 | 1.009 | 1.0000 | 1.30e+10 | 2.04e+09 | 3.2 | 4.29e+09 |
| 4,096, f65537 | 4 | 2,048 | 1.35e+08 | 6.72e+07 | 2.02e+08 | 1.002 | 1.0000 | 1.71e+08 | 4.13e+07 | 4.9 | 1.34e+08 |
| 4,096, f65537 | 8 | 1,024 | 2.70e+08 | 1.35e+08 | 4.04e+08 | 1.005 | 1.0000 | 5.38e+08 | 1.01e+08 | 4.0 | 2.68e+08 |
| 4,096, f65537 | 16 | 512 | 5.42e+08 | 2.71e+08 | 8.13e+08 | 1.009 | 1.0000 | 1.62e+09 | 2.81e+08 | 2.9 | 5.37e+08 |
| 4,096, f65537 | 32 | 256 | 1.09e+09 | 5.45e+08 | 1.64e+09 | 1.018 | 1.0000 | 4.57e+09 | 8.56e+08 | 1.9 | 1.07e+09 |
| 46,656, m31 | 4 | 23,328 | 1.74e+10 | 8.71e+09 | 2.61e+10 | 1.000 | 1.0000 | 2.56e+09 | 5.65e+08 | 46.3 | 1.74e+10 |
| 46,656, m31 | 8 | 11,664 | 3.48e+10 | 1.74e+10 | 5.23e+10 | 1.000 | 1.0000 | 8.75e+09 | 1.39e+09 | 37.5 | 3.48e+10 |
| 46,656, m31 | 16 | 5,832 | 6.97e+10 | 3.49e+10 | 1.05e+11 | 1.001 | 1.0000 | 2.95e+10 | 3.93e+09 | 26.6 | 6.97e+10 |
| 46,656, m31 | 32 | 2,916 | 1.40e+11 | 6.98e+10 | 2.09e+11 | 1.002 | 1.0000 | 9.77e+10 | 1.23e+10 | 17.0 | 1.39e+11 |

- At D = 16,807 the operator has 27,059,270 cells (quoted), so the sequence is 9.10e+11 products at any width: the block does the same work in `L` dependent steps where the scalar route takes `2 D`.

## 3. The generator, measured (development figures)

Median seconds over the attempts (n); one fresh process an attempt. A cell whose first attempt passed 30 s has one. Every attempt returned a generator of determinant degree D that holds on four held-out terms.

| Row (D, field) | w | Quadratic, 1 thread (n) | ns a product | 8 threads (n) | Divided, 1 thread (n) | 8 threads (n) | Scalar BM, 2 D terms (n) | Quadratic ÷ divided, 1 thread |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| `pt-poseidon2-rf2-rp2-s1@goldilocks` (2,401, goldilocks) | 4 | 0.063 (3) | 0.91 | 0.058 (3) | 0.075 (3) | 0.023 (3) | 0.013 (3) | 0.84 |
| `pt-poseidon2-rf2-rp2-s1@goldilocks` (2,401, goldilocks) | 8 | 0.103 (3) | 0.74 | 0.097 (3) | 0.196 (3) | 0.059 (3) | 0.013 (3) | 0.52 |
| `pt-poseidon2-rf2-rp2-s1@goldilocks` (2,401, goldilocks) | 16 | 0.202 (3) | 0.71 | 0.081 (3) | 0.498 (3) | 0.100 (3) | 0.013 (3) | 0.41 |
| `pt-poseidon2-rf2-rp2-s1@goldilocks` (2,401, goldilocks) | 32 | 0.405 (3) | 0.70 | 0.145 (3) | 1.207 (3) | 0.331 (3) | 0.013 (3) | 0.34 |
| `pt-poseidon2-rf2-rp3-s0@goldilocks` (16,807, goldilocks) | 4 | 2.567 (3) | 0.76 | 1.904 (3) | 1.312 (3) | 0.426 (3) | 0.131 (3) | 1.96 |
| `pt-poseidon2-rf2-rp3-s0@goldilocks` (16,807, goldilocks) | 8 | 4.827 (3) | 0.71 | 1.338 (3) | 4.079 (3) | 0.659 (3) | 0.131 (3) | 1.18 |
| `pt-poseidon2-rf2-rp3-s0@goldilocks` (16,807, goldilocks) | 16 | 9.805 (3) | 0.72 | 1.818 (3) | 11.740 (3) | 2.131 (3) | 0.131 (3) | 0.84 |
| `pt-poseidon2-rf2-rp3-s0@goldilocks` (16,807, goldilocks) | 32 | 19.265 (3) | 0.71 | 3.016 (3) | 32.309 (1) | 5.763 (3) | 0.131 (3) | 0.60 |
| `conv-katsura-13@wide64` (4,096, wide353) | 4 | 0.221 (3) | 1.10 | 0.218 (3) | 0.241 (3) | 0.050 (3) | 0.033 (3) | 0.92 |
| `conv-katsura-13@wide64` (4,096, wide353) | 8 | 0.409 (3) | 1.01 | 0.260 (3) | 0.600 (3) | 0.115 (3) | 0.033 (3) | 0.68 |
| `conv-katsura-13@wide64` (4,096, wide353) | 16 | 0.808 (3) | 0.99 | 0.186 (3) | 1.510 (3) | 0.302 (3) | 0.033 (3) | 0.54 |
| `conv-katsura-13@wide64` (4,096, wide353) | 32 | 1.586 (3) | 0.97 | 0.270 (3) | 3.790 (3) | 0.903 (3) | 0.033 (3) | 0.42 |
| `conv-katsura-14@wide64` (8,192, wide353) | 4 | 0.872 (3) | 1.08 | 0.812 (3) | 0.734 (3) | 0.206 (3) | 0.087 (3) | 1.19 |
| `conv-katsura-14@wide64` (8,192, wide353) | 8 | 1.607 (3) | 1.00 | 0.568 (3) | 1.904 (3) | 0.595 (3) | 0.087 (3) | 0.84 |
| `conv-katsura-14@wide64` (8,192, wide353) | 16 | 3.275 (3) | 1.01 | 0.870 (3) | 5.011 (3) | 1.217 (3) | 0.087 (3) | 0.65 |
| `conv-katsura-14@wide64` (8,192, wide353) | 32 | 6.461 (3) | 0.99 | 1.014 (3) | 12.213 (3) | 2.691 (3) | 0.087 (3) | 0.53 |
| `pquad-12-1` (4,096, f65537) | 4 | 0.159 (3) | 0.79 | 0.152 (3) | 0.155 (3) | 0.060 (3) | 0.014 (3) | 1.03 |
| `pquad-12-1` (4,096, f65537) | 8 | 0.296 (3) | 0.73 | 0.193 (3) | 0.458 (3) | 0.089 (3) | 0.014 (3) | 0.65 |
| `pquad-12-1` (4,096, f65537) | 16 | 0.568 (3) | 0.70 | 0.149 (3) | 1.185 (3) | 0.233 (3) | 0.014 (3) | 0.48 |
| `pquad-12-1` (4,096, f65537) | 32 | 1.118 (3) | 0.68 | 0.444 (3) | 2.853 (3) | 0.638 (3) | 0.014 (3) | 0.39 |
| `wd-6-6@m31` (46,656, m31) | 4 | 16.289 (3) | 0.62 | 6.259 (3) | 6.195 (3) | 1.136 (3) | 0.638 (3) | 2.63 |
| `wd-6-6@m31` (46,656, m31) | 8 | 27.691 (3) | 0.53 | 8.147 (3) | 18.582 (3) | 3.416 (3) | 0.638 (3) | 1.49 |
| `wd-6-6@m31` (46,656, m31) | 16 | 54.809 (1) | 0.52 | 10.922 (3) | 53.042 (1) | 9.534 (3) | 0.638 (3) | 1.03 |
| `wd-6-6@m31` (46,656, m31) | 32 | 104.424 (1) | 0.50 | 18.122 (3) | 132.386 (1) | 23.007 (3) | 0.638 (3) | 0.79 |

- `goldilocks`: 0.70–0.91 ns a product on one thread, median 0.72, over 8 cells.
- `wide353`: 0.97–1.10 ns a product on one thread, median 1.00, over 8 cells.
- `f65537`: 0.68–0.79 ns a product on one thread, median 0.72, over 4 cells.
- `m31`: 0.50–0.62 ns a product on one thread, median 0.53, over 4 cells.
- No cell is extrapolated: all 102 cells of the grid ran inside the 20-minute bound, the longest attempt in 132 s.

## 4. Predicted conversion at D = 16,807 (modelled)

`block = (today's conversion − today's sequence) + block sequence + generator`. Today's figures are the bench host's (§1, `z0` arm); the block sequence is `block_sequence_seconds` (each column a scalar sequence of 1/w the length on workers / w members, from the pinned team figures); the generator is the laptop's faster arm at 8 threads, as measured, not rescaled to the bench host. *Ideal* has no contention between columns; *#731* multiplies the block sequence by 1.144, the overhead `block-threads 8` measured.

| Workers | Today (s) | w | Members a column | Block sequence, ideal (s) | Generator (s) | Block conversion, ideal (s) | Speedup, ideal | Speedup, #731 overhead | Sequence saving, ideal (s) | Generator ÷ saving |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 8 | 296.5 | 4 | 2 | 206.4 | 0.43 | 296.9 | 1.00 | 0.91 | 0.0 | no saving |
| 8 | 296.5 | 8 | 1 | 193.2 | 0.66 | 284.0 | 1.04 | 0.95 | 13.2 | 0.050 |
| 8 | 296.5 | 16 | 1 | 193.2 | 1.82 | 285.1 | 1.04 | 0.95 | 13.2 | 0.138 |
| 8 | 296.5 | 32 | 1 | 193.2 | 3.02 | 286.3 | 1.04 | 0.94 | 13.2 | 0.229 |
| 16 | 206.1 | 4 | 4 | 103.2 | 0.43 | 179.8 | 1.15 | 1.06 | 26.6 | 0.016 |
| 16 | 206.1 | 8 | 2 | 103.2 | 0.66 | 180.1 | 1.14 | 1.06 | 26.6 | 0.025 |
| 16 | 206.1 | 16 | 1 | 96.6 | 1.82 | 174.6 | 1.18 | 1.09 | 33.2 | 0.055 |
| 16 | 206.1 | 32 | 1 | 96.6 | 3.02 | 175.8 | 1.17 | 1.09 | 33.2 | 0.091 |
| 32 | 196.8 | 4 | 8 | 51.6 | 0.43 | 121.6 | 1.62 | 1.52 | 75.6 | 0.006 |
| 32 | 196.8 | 8 | 4 | 51.6 | 0.66 | 121.8 | 1.61 | 1.52 | 75.6 | 0.009 |
| 32 | 196.8 | 16 | 2 | 51.6 | 1.82 | 123.0 | 1.60 | 1.51 | 75.6 | 0.024 |
| 32 | 196.8 | 32 | 1 | 48.3 | 3.02 | 120.9 | 1.63 | 1.54 | 78.9 | 0.038 |

- Against the M42 report's single read at 32 workers (210.7 s, sequence 135.5 s): w = 4: 1.66 ideal, 1.56 with #731's overhead; w = 8: 1.65 ideal, 1.56 with #731's overhead; w = 16: 1.64 ideal, 1.55 with #731's overhead; w = 32: 1.67 ideal, 1.58 with #731's overhead.
- The ceiling with a free sequence and a free generator is 2.83 at 32 workers: what is left is the certificate.
- If 32 columns scale no better than the 16-member scalar team does (0.74 of ideal), the block sequence is 64.9 s and the conversion 134.5 s plus the generator: 1.46 before the generator is charged.

**Katsura-13 (D = 4,096)** has pinned team figures at 8 and 16 members only, so one cell can be modelled: 32 workers at w = 4, eight members a column. Today 13.15 s (sequence 7.33 s); block sequence 2.46 s, generator 0.05 s; block conversion 8.34 s, **1.58** ideal and 1.51 with #731's overhead. Katsura-14 has one pinned split, at 16 members, and `pquad-12-1` none: no cell of theirs can be modelled from pinned figures.

## 5. The control, `wd-6-6` (D = 46,656)

Today, one worker (quoted, at GF(65537)): sequence 5.11 s, reconstruction 4.15 s, certificate 1.70 s of 11.07 s. The largest possible saving is the sequence less 1/w of it, which needs w threads. Generator seconds are the laptop's at 2³¹ − 1, set beside the bench host's split: the ratio is a development figure.

| w | Largest possible saving (s) | Generator, faster arm, 1 thread (s) | 8 threads (s) | Scalar BM (s) | Generator less scalar BM ÷ saving, 1 thread | 8 threads | Dense projections (products) |
|--:|--:|--:|--:|--:|--:|--:|--:|
| 4 | 3.83 | 6.20 | 1.14 | 0.638 | 1.45 | 0.13 | 1.74e+10 |
| 8 | 4.47 | 18.58 | 3.42 | 0.638 | 4.01 | 0.62 | 3.48e+10 |
| 16 | 4.79 | 53.04 | 9.53 | 0.638 | 10.94 | 1.86 | 6.97e+10 |
| 32 | 4.95 | 104.42 | 18.12 | 0.638 | 20.97 | 3.53 | 1.39e+11 |

