<!-- generated: summarize.py raw > tables.md -->

## Field operations (`field_vs_arkworks`, ISA floor build)

Median over the processes of each arm's per-process minimum; the ratio is the median of
the per-process paired ratios (`zeebra / ark`).

| Op | bn254_fr Zeebra | bn254_fr ark | bn254_fr ratio | bls12_381_fr Zeebra | bls12_381_fr ark | bls12_381_fr ratio | Read |
|---|---:|---:|---:|---:|---:|---:|---|
| `mul_chain` | 16.8 ns | 17.6 ns | 0.92 | 18.5 ns | 19.1 ns | 0.97 | ahead, 1.06x |
| `mul` | 16.4 ns | 18.8 ns | 0.96 | 19 ns | 19.5 ns | 0.97 | parity |
| `square` | 20.7 ns | 16.4 ns | 1.18 | 20.4 ns | 18 ns | 1.13 | behind, 1.15x |
| `neg` | 1.41 ns | 1.32 ns | 1.05 | 1.55 ns | 1.51 ns | 1.03 | parity |
| `double` | 1.41 ns | 1.26 ns | 1.11 | 1.55 ns | 1.38 ns | 1.08 | behind, 1.10x |
| `add` | 5.62 ns | 1.55 ns | 3.63 | 6.36 ns | 1.76 ns | 3.60 | **behind, 3.61x** |
| `sub` | 1.87 ns | 1.57 ns | 1.05 | 1.83 ns | 1.76 ns | 1.04 | parity |
| `inverse` | 1.5 µs | 3.62 µs | 0.41 | 1.71 µs | 4.15 µs | 0.41 | ahead, 2.42x |
| `pow` | 8.04 µs | 6.18 µs | 1.30 | 9.61 µs | 7.49 µs | 1.30 | **behind, 1.30x** |
| `sqrt` | 41.1 µs | 9.88 µs | 3.98 | 51.4 µs | 13.3 µs | 3.88 | **behind, 3.93x** |
| `batch_inverse/2^8` | 58.6 ns | 61.2 ns | 0.85 | 61.9 ns | 67.7 ns | 0.91 | ahead, 1.14x |
| `batch_inverse/2^10` | 50.4 ns | 54.9 ns | 0.92 | 60.5 ns | 62 ns | 0.97 | ahead, 1.06x |
| `batch_inverse/2^12` | 50.2 ns | 53.5 ns | 0.94 | 61 ns | 61.3 ns | 0.99 | parity |
| `batch_inverse/2^14` | 50.3 ns | 53.5 ns | 0.94 | 62.4 ns | 62.1 ns | 1.00 | parity |
| `batch_inverse/2^16` | 51.5 ns | 56.7 ns | 0.94 | 62.4 ns | 62.3 ns | 1.00 | parity |
| `batch_inverse/2^18` | 54 ns | 60.1 ns | 0.95 | 62.7 ns | 62.5 ns | 1.00 | parity |
| `batch_inverse/2^20` | 73.3 ns | 76 ns | 0.96 | 78.5 ns | 77.2 ns | 1.01 | parity |

## The asm pair (both binaries built with `-C target-cpu=native`)

`ark asm / ark` is the asm binary's ark time over the no-asm binary's: what the assembly
buys arkworks. The Zeebra ratios are each read inside one binary.

| Op | bn254_fr zeebra/ark | bn254_fr zeebra/ark-asm | bn254_fr ark asm/ark | bls12_381_fr zeebra/ark | bls12_381_fr zeebra/ark-asm | bls12_381_fr ark asm/ark |
|---|---:|---:|---:|---:|---:|---:|
| `mul_chain` | 0.92 | 1.02 | 0.91 | 0.98 | 1.04 | 0.94 |
| `mul` | 0.96 | 1.05 | 1.03 | 0.93 | 1.06 | 0.89 |
| `square` | 1.06 | 1.11 | 1.09 | 1.04 | 1.10 | 0.95 |
| `neg` | 1.04 | 1.04 | 1.00 | 1.02 | 1.02 | 1.00 |
| `double` | 1.16 | 1.08 | 1.19 | 1.06 | 1.11 | 0.95 |
| `add` | 3.42 | 3.85 | 1.02 | 3.46 | 3.45 | 1.03 |
| `sub` | 1.05 | 1.19 | 0.97 | 1.03 | 1.13 | 0.92 |
| `inverse` | 0.42 | 0.45 | 1.05 | 0.42 | 0.46 | 0.93 |
| `pow` | 1.38 | 1.30 | 1.14 | 1.29 | 1.29 | 1.03 |
| `sqrt` | 4.13 | 4.06 | 1.02 | 3.85 | 3.78 | 1.02 |
| `batch_inverse/2^8` | 0.89 | 0.96 | 0.90 | 0.91 | 1.03 | 0.88 |
| `batch_inverse/2^10` | 0.96 | 1.04 | 0.90 | 0.97 | 1.10 | 0.89 |
| `batch_inverse/2^12` | 0.98 | 1.06 | 0.90 | 1.00 | 1.11 | 0.89 |
| `batch_inverse/2^14` | 0.98 | 1.07 | 0.90 | 1.00 | 1.12 | 0.89 |
| `batch_inverse/2^16` | 0.98 | 1.07 | 0.90 | 1.01 | 1.12 | 0.89 |
| `batch_inverse/2^18` | 0.99 | 1.07 | 0.90 | 1.00 | 1.12 | 0.89 |
| `batch_inverse/2^20` | 0.99 | 1.04 | 0.94 | 1.01 | 1.09 | 0.92 |

## Transforms and polynomials, serial (`poly_vs_arkworks`)

**`fft`** (254/255-bit)

| n | bn254_fr Zeebra | bn254_fr ark | bn254_fr ratio | bls12_381_fr Zeebra | bls12_381_fr ark | bls12_381_fr ratio | Read |
|---|---:|---:|---:|---:|---:|---:|---|
| 2^10 | 102 µs | 117 µs | 0.88 | 117 µs | 133 µs | 0.88 | ahead, 1.14x |
| 2^12 | 620 µs | 683 µs | 0.91 | 719 µs | 801 µs | 0.90 | ahead, 1.11x |
| 2^14 | 2.98 ms | 3.25 ms | 0.92 | 3.45 ms | 3.83 ms | 0.89 | ahead, 1.11x |
| 2^16 | 13.7 ms | 14.9 ms | 0.92 | 15 ms | 16.8 ms | 0.90 | ahead, 1.10x |
| 2^18 | 63.6 ms | 67.9 ms | 0.93 | 71.2 ms | 78.2 ms | 0.91 | ahead, 1.09x |
| 2^20 | 343 ms | 360 ms | 0.95 | 334 ms | 366 ms | 0.93 | ahead, 1.06x |
| 2^22 | 1.42 s | 1.58 s | 0.91 | 1.52 s | 1.69 s | 0.90 | ahead, 1.11x |
| 2^24 | 6.38 s | 7.21 s | 0.92 | 6.46 s | 7.26 s | 0.91 | ahead, 1.09x |

**`ifft`** (254/255-bit)

| n | bn254_fr Zeebra | bn254_fr ark | bn254_fr ratio | bls12_381_fr Zeebra | bls12_381_fr ark | bls12_381_fr ratio | Read |
|---|---:|---:|---:|---:|---:|---:|---|
| 2^10 | 120 µs | 136 µs | 0.89 | 139 µs | 157 µs | 0.89 | ahead, 1.13x |
| 2^12 | 690 µs | 776 µs | 0.89 | 805 µs | 898 µs | 0.90 | ahead, 1.12x |
| 2^14 | 3.26 ms | 3.65 ms | 0.90 | 3.78 ms | 4.2 ms | 0.90 | ahead, 1.12x |
| 2^16 | 14.8 ms | 16.5 ms | 0.90 | 16.4 ms | 17.9 ms | 0.91 | ahead, 1.11x |
| 2^18 | 66.8 ms | 73.8 ms | 0.90 | 76.6 ms | 83.9 ms | 0.91 | ahead, 1.10x |
| 2^20 | 361 ms | 393 ms | 0.92 | 342 ms | 368 ms | 0.93 | ahead, 1.08x |
| 2^22 | 1.52 s | 1.66 s | 0.91 | 1.58 s | 1.77 s | 0.90 | ahead, 1.10x |
| 2^24 | 6.71 s | 7.17 s | 0.91 | 6.82 s | 7.55 s | 0.91 | ahead, 1.10x |

**`coset_fft`** (254/255-bit)

| n | bn254_fr Zeebra | bn254_fr ark | bn254_fr ratio | bls12_381_fr Zeebra | bls12_381_fr ark | bls12_381_fr ratio | Read |
|---|---:|---:|---:|---:|---:|---:|---|
| 2^10 | 136 µs | 150 µs | 0.92 | 160 µs | 170 µs | 0.94 | ahead, 1.07x |
| 2^12 | 761 µs | 814 µs | 0.94 | 906 µs | 958 µs | 0.95 | ahead, 1.06x |
| 2^14 | 3.55 ms | 3.78 ms | 0.94 | 4.2 ms | 4.45 ms | 0.93 | ahead, 1.07x |
| 2^16 | 16 ms | 17 ms | 0.94 | 18.5 ms | 19.3 ms | 0.94 | ahead, 1.06x |
| 2^18 | 72.8 ms | 75.1 ms | 0.95 | 83.6 ms | 88.3 ms | 0.95 | parity |
| 2^20 | 416 ms | 398 ms | 1.05 | 395 ms | 398 ms | 1.04 | parity |
| 2^22 | 1.74 s | 1.71 s | 1.01 | 1.79 s | 1.81 s | 1.00 | parity |
| 2^24 | 7.47 s | 7.67 s | 1.00 | 7.96 s | 7.7 s | 1.01 | parity |

**`eval_domain`** (254/255-bit)

| n | bn254_fr Zeebra | bn254_fr ark | bn254_fr ratio | bls12_381_fr Zeebra | bls12_381_fr ark | bls12_381_fr ratio | Read |
|---|---:|---:|---:|---:|---:|---:|---|
| 2^10 | 101 µs | 117 µs | 0.87 | 116 µs | 133 µs | 0.87 | ahead, 1.15x |
| 2^12 | 603 µs | 672 µs | 0.90 | 696 µs | 787 µs | 0.89 | ahead, 1.12x |
| 2^14 | 2.91 ms | 3.21 ms | 0.91 | 3.36 ms | 3.78 ms | 0.87 | ahead, 1.12x |
| 2^16 | 13.4 ms | 16.6 ms | 0.91 | 14.2 ms | 16.7 ms | 0.90 | ahead, 1.10x |
| 2^18 | 61.2 ms | 66.4 ms | 0.92 | 69.7 ms | 77.3 ms | 0.90 | ahead, 1.10x |
| 2^20 | 318 ms | 345 ms | 0.93 | 336 ms | 362 ms | 0.92 | ahead, 1.08x |

**`mul`** (254/255-bit)

| n | bn254_fr Zeebra | bn254_fr ark | bn254_fr ratio | bls12_381_fr Zeebra | bls12_381_fr ark | bls12_381_fr ratio | Read |
|---|---:|---:|---:|---:|---:|---:|---|
| 2^10 | 477 µs | 462 µs | 1.03 | 541 µs | 538 µs | 1.00 | parity |
| 2^12 | 2.32 ms | 2.24 ms | 1.03 | 2.47 ms | 2.63 ms | 0.94 | parity |
| 2^14 | 10.6 ms | 10.3 ms | 1.03 | 11.3 ms | 12.1 ms | 0.92 | parity |
| 2^16 | 54.4 ms | 53.3 ms | 1.03 | 49 ms | 50.6 ms | 0.93 | parity |
| 2^18 | 223 ms | 215 ms | 1.04 | 231 ms | 244 ms | 0.95 | parity |
| 2^20 | 1.07 s | 1.06 s | 1.00 | 1.05 s | 1.08 s | 0.99 | parity |

**`divrem`** (254/255-bit)

| n | bn254_fr Zeebra | bn254_fr ark | bn254_fr ratio | bls12_381_fr Zeebra | bls12_381_fr ark | bls12_381_fr ratio | Read |
|---|---:|---:|---:|---:|---:|---:|---|
| 2^10 | 4.41 ms | 3.94 ms | 1.13 | 4.98 ms | 4.52 ms | 1.10 | behind, 1.11x |
| 2^12 | 19.4 ms | 18.4 ms | 1.05 | 21.4 ms | 20.8 ms | 1.02 | parity |
| 2^14 | 87.8 ms | 84 ms | 1.05 | 96.2 ms | 95.2 ms | 1.00 | parity |
| 2^16 | 429 ms | 409 ms | 1.05 | 435 ms | 432 ms | 1.01 | parity |
| 2^18 | 1.93 s | 1.78 s | 1.07 | 2.05 s | 1.92 s | 1.04 | behind, 1.05x |
| 2^20 | 9 s | 8.71 s | 1.04 | 8.92 s | 8.85 s | 1.03 | parity |

**`mul_chain`** (word-size)

| n | babybear/fp64 Zeebra | babybear/fp64 ark | babybear/fp64 ratio | babybear/smallfp Zeebra | babybear/smallfp ark | babybear/smallfp ratio | goldilocks/fp64 Zeebra | goldilocks/fp64 ark | goldilocks/fp64 ratio | goldilocks/smallfp Zeebra | goldilocks/smallfp ark | goldilocks/smallfp ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4096 | 3.25 ns | 2.42 ns | 1.18 | 3.25 ns | 3.5 ns | 0.93 | 3.19 ns | 2.52 ns | 1.28 | 3.63 ns | 3.84 ns | 0.95 |

**`mul`** (word-size)

| n | babybear/fp64 Zeebra | babybear/fp64 ark | babybear/fp64 ratio | babybear/smallfp Zeebra | babybear/smallfp ark | babybear/smallfp ratio | goldilocks/fp64 Zeebra | goldilocks/fp64 ark | goldilocks/fp64 ratio | goldilocks/smallfp Zeebra | goldilocks/smallfp ark | goldilocks/smallfp ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4096 | 0.242 ns | 1.06 ns | 0.23 | 0.326 ns | 0.298 ns | 0.96 | 1.16 ns | 1.24 ns | 1.01 | 1.25 ns | 2.14 ns | 0.59 |

**`fft`** (word-size)

| n | babybear/fp64 Zeebra | babybear/fp64 ark | babybear/fp64 ratio | babybear/smallfp Zeebra | babybear/smallfp ark | babybear/smallfp ratio | goldilocks/fp64 Zeebra | goldilocks/fp64 ark | goldilocks/fp64 ratio | goldilocks/smallfp Zeebra | goldilocks/smallfp ark | goldilocks/smallfp ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2^10 | 9.97 µs | 12.9 µs | 0.77 | 11.3 µs | 15.5 µs | 0.73 | 13.3 µs | 15.4 µs | 0.87 | 15.2 µs | 19.3 µs | 0.79 |
| 2^12 | 46.2 µs | 98.1 µs | 0.47 | 52.7 µs | 70.4 µs | 0.75 | 71.4 µs | 161 µs | 0.44 | 71.7 µs | 86 µs | 0.83 |
| 2^14 | 218 µs | 524 µs | 0.42 | 248 µs | 322 µs | 0.77 | 339 µs | 942 µs | 0.36 | 338 µs | 390 µs | 0.86 |
| 2^16 | 1.08 ms | 2.42 ms | 0.44 | 1.22 ms | 1.45 ms | 0.84 | 1.59 ms | 3.94 ms | 0.36 | 1.6 ms | 1.79 ms | 0.89 |
| 2^18 | 4.97 ms | 10.8 ms | 0.46 | 5.61 ms | 6.46 ms | 0.87 | 6.47 ms | 17.5 ms | 0.37 | 7.26 ms | 8.01 ms | 0.90 |
| 2^20 | 25.6 ms | 52.8 ms | 0.48 | 25.7 ms | 28.4 ms | 0.91 | 29.5 ms | 78.5 ms | 0.37 | 32.6 ms | 35 ms | 0.94 |
| 2^22 | 121 ms | 252 ms | 0.49 | 120 ms | 124 ms | 0.99 | 185 ms | 378 ms | 0.48 | 189 ms | 167 ms | 1.09 |
| 2^24 | 762 ms | 1.3 s | 0.56 | 704 ms | 696 ms | 1.03 | 954 ms | 1.9 s | 0.50 | 954 ms | 988 ms | 0.98 |

## `ark-poly` with `parallel` (Zeebra serial against ark at 1, 8 and 16 workers)

Each ratio is `zeebra / ark` inside one process; Zeebra is serial in all of them.

**`fft`**, bn254_fr

| n | Zeebra | ark 1w | ratio | ark 8w | ratio | ark 16w | ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2^10 | 116 µs | 166 µs | 0.70 | 150 µs | 0.77 | 163 µs | 0.67 |
| 2^12 | 703 µs | 881 µs | 0.79 | 306 µs | 2.29 | 440 µs | 1.56 |
| 2^14 | 3.38 ms | 3.31 ms | 0.89 | 800 µs | 4.18 | 1.06 ms | 3.08 |
| 2^16 | 15.5 ms | 14.6 ms | 0.93 | 2.75 ms | 5.61 | 3.23 ms | 4.77 |
| 2^18 | 69.8 ms | 64.9 ms | 0.95 | 11 ms | 6.31 | 11.7 ms | 5.92 |
| 2^20 | 339 ms | 333 ms | 0.94 | 71.7 ms | 4.79 | 71 ms | 4.76 |
| 2^22 | 1.48 s | 1.5 s | 0.94 | 358 ms | 4.15 | 299 ms | 5.10 |
| 2^24 | 5.98 s |  |  | 1.56 s | 3.83 | 1.19 s | 5.02 |

**`ifft`**, bn254_fr

| n | Zeebra | ark 1w | ratio | ark 8w | ratio | ark 16w | ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2^10 | 136 µs | 185 µs | 0.74 | 173 µs | 0.78 | 199 µs | 0.66 |
| 2^12 | 782 µs | 957 µs | 0.80 | 338 µs | 2.29 | 499 µs | 1.56 |
| 2^14 | 3.68 ms | 3.61 ms | 0.89 | 847 µs | 4.32 | 1.1 ms | 3.20 |
| 2^16 | 16.7 ms | 16 ms | 0.92 | 2.91 ms | 5.72 | 3.4 ms | 4.83 |
| 2^18 | 72.4 ms | 77.3 ms | 0.94 | 11.8 ms | 6.25 | 12 ms | 5.99 |
| 2^20 | 357 ms | 336 ms | 0.98 | 79 ms | 4.54 | 75.1 ms | 4.65 |
| 2^22 | 1.53 s | 1.56 s | 0.98 | 370 ms | 4.25 | 311 ms | 5.15 |
| 2^24 | 6.3 s |  |  | 1.62 s | 3.87 | 1.22 s | 5.19 |

**`coset_fft`**, bn254_fr

| n | Zeebra | ark 1w | ratio | ark 8w | ratio | ark 16w | ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2^10 | 155 µs | 187 µs | 0.77 | 189 µs | 0.82 | 213 µs | 0.72 |
| 2^12 | 864 µs | 1.03 ms | 0.83 | 355 µs | 2.43 | 501 µs | 1.71 |
| 2^14 | 4.01 ms | 4.38 ms | 0.92 | 881 µs | 4.52 | 1.13 ms | 3.40 |
| 2^16 | 18.1 ms | 16.7 ms | 1.05 | 3.07 ms | 5.86 | 3.55 ms | 4.99 |
| 2^18 | 80.5 ms | 78.6 ms | 0.97 | 12.3 ms | 6.58 | 12.9 ms | 6.18 |
| 2^20 | 402 ms | 346 ms | 1.07 | 74.9 ms | 5.42 | 76 ms | 5.42 |
| 2^22 | 1.77 s | 1.71 s | 1.03 | 377 ms | 4.55 | 316 ms | 5.84 |
| 2^24 | 7.14 s |  |  | 1.64 s | 4.32 | 1.24 s | 5.79 |

**`eval_domain`**, bn254_fr

| n | Zeebra | ark 1w | ratio | ark 8w | ratio | ark 16w | ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2^10 | 115 µs | 160 µs | 0.69 | 150 µs | 0.77 | 159 µs | 0.70 |
| 2^12 | 685 µs | 797 µs | 0.79 | 306 µs | 2.21 | 457 µs | 1.48 |
| 2^14 | 3.3 ms | 3.27 ms | 0.89 | 796 µs | 4.11 | 1.06 ms | 3.07 |
| 2^16 | 15.2 ms | 14.6 ms | 0.92 | 2.72 ms | 5.55 | 3.21 ms | 4.70 |
| 2^18 | 68.6 ms | 72.7 ms | 0.94 | 10.9 ms | 6.25 | 11.6 ms | 5.88 |
| 2^20 | 331 ms | 319 ms | 0.95 | 69.1 ms | 4.49 | 70.6 ms | 4.67 |

**`mul`**, bn254_fr

| n | Zeebra | ark 1w | ratio | ark 8w | ratio | ark 16w | ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2^10 | 521 µs | 657 µs | 0.82 | 559 µs | 0.92 | 718 µs | 0.71 |
| 2^12 | 2.63 ms | 2.6 ms | 0.85 | 1.02 ms | 2.57 | 1.53 ms | 1.70 |
| 2^14 | 12 ms | 10.9 ms | 0.99 | 2.55 ms | 4.70 | 3.49 ms | 3.41 |
| 2^16 | 54.1 ms | 52.4 ms | 1.03 | 8.61 ms | 6.19 | 10.3 ms | 5.20 |
| 2^18 | 245 ms | 212 ms | 1.11 | 34.4 ms | 6.84 | 36.9 ms | 6.70 |
| 2^20 | 1.1 s | 1.01 s | 1.01 | 201 ms | 5.27 | 205 ms | 5.36 |

**`divrem`**, bn254_fr

| n | Zeebra | ark 1w | ratio | ark 8w | ratio | ark 16w | ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2^10 | 5.01 ms | 5.56 ms | 0.79 | 4.89 ms | 1.02 | 6.29 ms | 0.79 |
| 2^12 | 21.9 ms | 24 ms | 0.86 | 10.8 ms | 2.02 | 16 ms | 1.32 |
| 2^14 | 97.2 ms | 101 ms | 0.98 | 26.7 ms | 3.70 | 36.5 ms | 2.65 |
| 2^16 | 449 ms | 388 ms | 1.10 | 86.1 ms | 5.11 | 105 ms | 4.24 |
| 2^18 | 1.86 s | 1.71 s | 1.09 | 334 ms | 5.85 | 369 ms | 5.48 |
| 2^20 | 9.02 s | 8.17 s | 1.09 | 1.8 s | 5.06 | 1.56 s | 5.01 |

## The shipped squaring against `mul(a, a)` (`field_square`, ns/op)

Median over the processes of the per-process minimum.

| Kernel | Arm | bn254_fr | bls12_381_fr |
|---|---|---:|---:|
| `square_chain` | `mul_self` | 19.086 | 17.593 |
| `square_chain` | `square` | 17.425 | 16.896 |
| `square_chain` | `ark_square` | 17.878 | 18.971 |
| `square_chain` | `ark_mul_self` | 16.93 | 15.83 |
| `square_map` | `mul_self` | 17.441 | 17.78 |
| `square_map` | `square` | 20.637 | 20.164 |
| `square_map` | `ark_square` | 17.674 | 18.361 |
| `pow` | `mul_self` | 6832 | 7947.9 |
| `pow` | `square` | 9302.1 | 10597 |
| `pow` | `ark_pow` | 7237.8 | 8082.8 |

