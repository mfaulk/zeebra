# The generators' setup sort on support keys: 1.11–1.14× on the AIR chain call, with a density gate (#2262)

**Verdict:** adopted: `F4Reduction::support_term_sort` is the default since #2334, after the pinned read ([`m45-s-conventional.md`](m45-s-conventional.md) §2), and M45's combined read confirms it ([`m45-s-combined.md`](m45-s-combined.md) §3): 0.884–0.942 of Z0 on the Poseidon2 AIR chain at heights 1 to 4, 8 and 32 workers, and no guard over 1.008. When written: `F4Reduction::support_term_sort` ships opt-in, off at every preset, until a pinned read. On the laptop it makes the conventional F4 call 1.13×, 1.14×, 1.12× and 1.11× faster at heights 1 to 4 of the Poseidon2 AIR chain (314 to 1,208 variables), against #2001's prediction of 1.14×, 1.13×, 1.13× and 1.13×. Setup falls by 79–88% of the old sort's time. The basis digest is the same in all 80 replies. The keys lose on monomials with many nonzero exponents (level at 8 a monomial, 2–10× slower at half the variables), so the option serves only while a list averages at most 4.

**Status:** laptop stage done, 2026-12-22. The pinned read on the bench host is still owed by #2262.

**Measured at:** Zeebra `c411a6db650b659845a7081dc75175c1aff5ac88`, one `m34_matrix` binary for both
arms (`--release --locked --features research-sigf4`, thin LTO, 16 codegen units, rustc 1.95.0).
Apple M4 Pro laptop (macOS arm64), one worker, unpinned: every time below is a **development
figure**. Records and recipe:
[`research/2262-support-term-sort/`](../../research/2262-support-term-sort/README.md).

## 1. What the option does

Conventional F4's setup turns each generator into a descending term list. Today
(`indexed_term_sort`, #1941) it copies the terms out of the polynomial's hash map, sorts
`(degree, position)` keys, breaks a tie between equal degrees by comparing the two monomials'
`N` exponents, and then permutes the full-width terms.

With `support_term_sort` on, under a graded order at 32 or more variables:

- each monomial's key is its degree and its nonzero exponents as `(variable, exponent)` words,
  laid out so that one lexicographic comparison of two word lists is the order's tie-break
  (grevlex: variables descending, the smaller list is the larger monomial; graded lex: variables
  ascending and complemented, the larger list is the larger monomial);
- references are ordered on those keys, and each full-width term is then written once, in
  order, where the indexed sort writes it twice (the copy and the permutation).

It is the same total order, so the same basis. Under lex, below 32 variables, or past the
density gate of §3, the existing sort runs.

## 2. The AIR chain

`m34_matrix --engine f4 --workers 1 --task gb`, arms interleaved, five repetitions; medians, and
the range of the per-repetition ratio.

| | Chain 1 | Chain 2 | Chain 3 | Chain 4 |
|---|--:|--:|--:|--:|
| Variables | 314 | 612 | 910 | 1,208 |
| Call, off (s) | 0.534 | 2.235 | 5.259 | 9.920 |
| **Call, off ÷ on** | **1.13** (1.11–1.19) | **1.14** (1.09–1.15) | **1.12** (1.09–1.13) | **1.11** (1.11–1.14) |
| Predicted by #2001 | 1.14 | 1.13 | 1.13 | 1.13 |
| Setup, off → on (s) | 0.145 → 0.077 | 0.557 → 0.302 | 1.239 → 0.680 | 2.212 → 1.182 |
| Setup-sort clock, off → on (s) | 0.086 → 0.033 | 0.307 → 0.119 | 0.652 → 0.247 | 1.172 → 0.424 |
| Setup saved ÷ old sort clock | 79% | 83% | 86% | 88% |
| Distinct basis digests | 1 | 1 | 1 | 1 |

- **The prediction held.** #2001 transplanted FLINT's packed comparison sort into this stage and
  predicted 1.13–1.14×; the measured medians are 1.11–1.14×, and the ceiling if the sort
  vanished was 1.15–1.19×.
- **Read the setup row, not the sort clock.** With the option off the clock covers the sort and
  the permutation but not the copy out of the hash map; with it on, the clock covers key
  building, the sort and the only write. The two clocks are not the same quantity, and their
  ratio (0.36–0.39) understates the change. Setup itself falls by 0.068, 0.256, 0.559 and
  1.030 s, which is 79–88% of what the old sort clock held.
- **Half of setup remains** (0.077 to 1.18 s). It is no longer the term sort; the
  leading-coefficient scan and the monic copy in `normalized_generators_by` are the next place
  to look, and nothing here measured them.

## 3. Where the keys lose: the density gate

A sorted term vector from 16 unsorted lists of 2,000 distinct terms, by the indexed sort (copy,
sort, permute) and by support keys (order, write once), 21 paired rounds, release build. The
ratio is indexed ÷ support, so above 1 the keys win. Each monomial has exactly the stated number
of nonzero exponents, except the first row (degree at most 3) and the last (each exponent
nonzero with probability one half).

| Nonzero exponents a monomial | N = 32 | 64 | 128 | 314 | 1,208 |
|---|--:|--:|--:|--:|--:|
| grevlex, degree ≤ 3 | (lost) | 1.85 | 2.23 | 2.08 | 2.49 |
| grevlex, 4 | 1.21 | 1.45 | 1.52 | 1.51 | 1.58 |
| grevlex, 8 | 0.93 | 1.04 | 1.09 | 1.06 | 1.01 |
| grevlex, 12 | 0.68 | 0.73 | 0.86 | 0.85 | 0.81 |
| grevlex, 16 | 0.49 | 0.61 | 0.73 | 0.75 | 0.71 |
| grevlex, half of N | 0.35 | 0.31 | 0.22 | 0.17 | 0.10 |
| graded lex, degree ≤ 3 | 1.42 | 1.57 | 1.87 | 2.19 | 2.71 |
| graded lex, 4 | 1.36 | 1.23 | 1.25 | 1.22 | 1.73 |
| graded lex, 8 | 0.72 | 0.99 | 0.82 | 0.96 | 1.13 |
| graded lex, 16 | 0.39 | 0.65 | 0.63 | 0.73 | 0.82 |
| graded lex, half of N | 0.50 | 0.28 | 0.21 | 0.17 | 0.10 |

- **The crossover is a support size, not a width.** The keys win 1.2–2.7× at four nonzero
  exponents or fewer at every width from 32 to 1,208, are level at eight, and lose beyond.
  Random monomials with large supports differ in their first few exponents, so the full-width
  comparison ends early while a key costs a word a nonzero exponent to build.
- **The gate: a mean of at most four words a monomial** (`SUPPORT_MAX_MEAN`). Key building stops
  as soon as the words pass four times the term count and the existing sort takes the list, so a
  dense list pays for a small prefix of its keys and no more. Four is the largest size measured
  to win at every width and both orders; the true break-even is between four and eight and was
  not located more finely.
- **A dense polynomial is not a dense monomial.** A quadratic with every monomial of degree at
  most two has supports of one or two variables and is served; the basis test covers that shape
  at 34 variables.

The first grevlex cell is missing from the record: the test harness printed over that line.

## 4. What is checked

- `sorting::tests::test_the_support_order_matches_the_comparator_sort`: the key order equals the
  comparator sort at 32, 40 and 300 variables under both graded orders, and the function
  declines lex, a narrower ring and a list past the gate.
- `f4::tests::ordered_insert::test_the_support_term_sort_keeps_the_basis`: wide sparse chains at
  40 and 64 variables and a dense quadratic at 34 return the same basis with the option on and
  off, with `indexed_term_sort` on and off beneath it, under grevlex, graded lex and lex.
- Every AIR reply: one basis digest a height across both arms, staged and unstaged (80 replies).
  Heights 1 and 2 match the digests #1941 recorded on the bench host.

## 5. What the pinned read owes

- The §2 table on the bench host, one CCD reserved, with `research/2262-support-term-sort/read.sh`
  (it pins with `taskset` there). The gate for adoption is #2157's: at least 1.02× on the AIR
  call, no loss on the narrow guards.
- The narrow guards (Katsura-11, Cyclic-7, planted MQ-16). The option cannot serve them (fewer
  than 32 variables), so the expected read is 1.00×; they were not run here.
- A wide row that is not the Poseidon2 chain. Every wide timing here is one family.

## Limits

- Development figures: one laptop, unpinned, five repetitions.
- The off arm is today's default, which already has `indexed_term_sort` on. Against
  `F4Options::baseline()` the gain would be larger and is not what a user would see.
- The microbenchmark's lists are random; the engine's lists come from a hash map in its own
  order. §2 is the engine, §3 is not.
