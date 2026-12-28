# #2547: wrap and correct, for products a few coefficients past a power of two

**Verdict:** adopted. A transform product of `N + r` coefficients, `r <= min(64, sqrt N)`, now
runs as one cyclic product of length `N` with the `r` wrapped top coefficients computed directly
and taken back off. `multiply` at degree `2^k` costs 1.00–1.05× degree `2^k − 1` on BabyBear and
Goldilocks from `2^14` to `2^18` (it was 2.0–2.2×), so it is 2.0–2.3× faster than before; the
multi-modular rows (Mersenne-31, `2^64 − 59`) gain the same. Lengths the change does not touch
read 0.96–1.03×, inside the 0.99–1.03× an A/A pair of identical binaries reads on this laptop.
Development figures.

**Measured at:** Zeebra `4c557ee3` (tag `measured/2547-wrap-and-correct`) against its base
`74b19e95`, Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.6, `--release` (the crate's
profile: thin LTO, 16 codegen units), one worker, 2026-12-27. **Unpinned and unreserved**, with other agents'
builds running (load average 2.5–4.6): **development figures**. The two commits are two binaries
of a throwaway bench (`zeebra::multiply` or `&a * &b` on random operands, minimum of 5–21 calls
per process), run alternately with the arm order swapped each round; each figure is the median
over 5 rounds of those minima (11 × 2 for the controls). No records are committed: the tables
below are the whole result.

**Issue:** #2547, from #2428's `2428-primitive-axes.md` (in review as #2543), whose `cliff` set
found the padding. **Related:** #1226 (the multi-modular product).

## 1. What changed

A cyclic product of length `N` returns coefficient `t < r` as `c_t + c_(N+t)` when the product has
`N + r` coefficients. The top `r` are a short schoolbook product of the operands' top `r`
coefficients, `r (r + 1) / 2` multiplications, so they are computed, subtracted from the bottom
`r`, and appended. The transforms here are cyclic (the domain is the powers of a root from one),
so the wrap adds. `src/fft/wrap.rs` holds the size rule and the correction; it is applied in

- `multiply_over_domain`, which now accepts a domain up to the allowance shorter than the
  product; an operand longer than the domain folds modulo `x^N - 1` as it is copied into the
  transform buffer, so a product that fits runs the code it ran before;
- `try_multiply_via_fft`, which sizes its domain by the rule, so Zp65537's 2^16-point limit now
  hosts products up to 65 600 coefficients;
- the multi-modular product, per auxiliary prime before CRT, so the coefficient bound is
  unchanged;
- the operator's planner (`poly/univariate/product.rs`), whose block length and smallest size
  count the allowance. Its route choices move with it: a product one past a power of two that
  kept Karatsuba now takes the transform, and some unbalanced products block on a smaller domain.

The allowance is `min(64, sqrt N)` and none below `N = 16`: `sqrt N` keeps the correction under
half a multiplication per transform point on the smallest domains the routes reach, and §2's
`r` sweep shows no cost up to 64 at `N = 2^14`.

## 2. Results

`mulfft` is `zeebra::multiply` on two operands of degree `n` (the #2428 `cliff` set):

| field | n | before (ms) | after (ms) | after ÷ before |
|---|--:|--:|--:|--:|
| BabyBear | 16383 | 0.399 | 0.412 | 1.03 |
| BabyBear | 16384 | 0.803 | 0.413 | **0.51** |
| BabyBear | 65535 | 1.645 | 1.652 | 1.00 |
| BabyBear | 65536 | 3.485 | 1.742 | **0.50** |
| BabyBear | 262143 | 7.499 | 7.479 | 1.00 |
| BabyBear | 262144 | 15.824 | 7.538 | **0.48** |
| Goldilocks | 16383 | 1.428 | 1.431 | 1.00 |
| Goldilocks | 16384 | 3.183 | 1.415 | **0.44** |
| Goldilocks | 65535 | 6.911 | 6.932 | 1.00 |
| Goldilocks | 65536 | 14.734 | 6.983 | **0.47** |
| Goldilocks | 262143 | 32.038 | 31.725 | 0.99 |
| Goldilocks | 262144 | 70.589 | 32.122 | **0.46** |
| Mersenne-31 | 16384 | 6.611 | 3.091 | **0.47** |
| Mersenne-31 | 65536 | 30.105 | 14.686 | **0.49** |
| Mersenne-31 | 262144 | 144.141 | 66.945 | **0.46** |
| `2^64 − 59` | 16384 | 10.229 | 4.976 | **0.49** |
| `2^64 − 59` | 65536 | 46.687 | 23.390 | **0.50** |
| `2^64 − 59` | 262144 | 224.961 | 106.373 | **0.47** |

The `2^k − 1` rows of Mersenne-31 and `2^64 − 59` read 0.99–1.01×. (Mersenne-31 at `n = 16383`
is below its multi-modular crossover and stays on Karatsuba, which is why its `2^k` row is the
faster of the two.)

**The gate.** `2^k` against `2^k − 1`, after the change:

| field | 2^14 | 2^16 | 2^18 | gate |
|---|--:|--:|--:|---|
| BabyBear | 1.00× | 1.05× | 1.01× | ≤ 1.15×: met |
| Goldilocks | 0.99× | 1.01× | 1.01× | ≤ 1.15×: met |

**The allowance.** Operands of degree 8192 and `8191 + r`, a product of `2^14 + r` coefficients:

| field | r = 1 | 8 | 32 | 64 | 65 (padded) |
|---|--:|--:|--:|--:|--:|
| BabyBear | 0.47× | 0.45× | 0.46× | 0.49× | 0.97× |
| Goldilocks | 0.42× | 0.43× | 0.42× | 0.42× | 0.98× |

**The operator**, `&a * &b`, through the planner:

| shape (degrees) | field | after ÷ before |
|---|---|--:|
| 256 × 256 | Goldilocks | 0.86 |
| 800 × 256 (now three blocks on 512 points) | Goldilocks | 0.74 |
| 1024 × 1024 | Goldilocks | 0.42 |
| 4096 × 4096 | Goldilocks | 0.43 |
| 16384 × 16384 | Goldilocks | 0.44 |
| 3000 × 700 (unchanged plan) | Goldilocks | 1.01 |
| 16383 × 16383 (unchanged plan) | Goldilocks | 1.01 |
| 128 × 128, 1024 × 1024, 16384 × 16384 | BabyBear | 0.73, 0.50, 0.51 |
| 2048 × 2048, 4096 × 4096, 6300 × 2048 | `2^64 − 59` | 0.86, 0.59, 0.83 |

**Controls**, lengths whose plan and transform size do not change, against an A/A pair (the
before binary under both names), 22 alternating rounds each:

| case | A/A | before → after |
|---|--:|--:|
| BabyBear `mulfft` 16383 | 0.99 | 1.01 |
| BabyBear `mulfft` 8192 × 8256 | 0.99 | 1.03 |
| BabyBear `mulfft` 1023 | 1.00 | 1.01 |
| BabyBear `mulfft` 20000 | 1.00 | 0.99 |
| BabyBear `mulfft` 100000 | 1.01 | 1.00 |
| Goldilocks `mul` 3000 × 700 | 1.03 | 1.00 |
| `2^64 − 59` `mulfft` 262143 | 1.00 | 1.00 |
| Mersenne-31 `mulfft` 16383 (Karatsuba) | 0.99 | 0.99 |

The *no other length slower than 1.02×* clause cannot be read to 2% here: the A/A pair spans
0.99–1.03×, and the worst control (1.03×) is inside it, as is the 1.03× BabyBear 16383 row of the
main table. An earlier build of the change, whose padded path called `evaluate` and a second,
folding, `evaluate` in another function, read 1.02–1.05× on the BabyBear controls on every
rebuild. That was code generation, not work (the padded path executed the same operations), and
the single folding copy in `evaluate_cyclic` removed it. A pinned read on the bench host would
settle the last percent.

## 3. What is left

Candidates 2 and 3 of #2547 (two half products, a truncated transform or a radix-3 stage) cover
products far past a power of two, which wrapping does not reach. Nothing here needs them.
