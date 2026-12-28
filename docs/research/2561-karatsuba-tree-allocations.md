# #2561: allocation churn in the Karatsuba subproduct tree

**Verdict:** adopted. At 2^16 points over 2^64 − 59, `interpolate` allocates 27× less (965,272 →
35,741 per call) and runs 1.09× faster; `multipoint_evaluate` allocates 20× less and runs 1.10×
faster. Over Mersenne-31 the same calls allocate 125× and 93× less and run 1.07× and 1.08× faster.
Re-read after rebasing onto #2570's multi-modular product, 2^64 − 59 `interpolate` allocates 23×
less and runs 1.11× faster. The issue's gate (10× fewer allocations per `interpolate` at 2^16 over
2^64 − 59, and no slower) is met on both reads. Every size measured is faster, by 1.15–1.21× at 8192
and 1.45–1.7× at 1024. Every output is byte-identical to the base. Development figures.

**Measured at:** Zeebra `2ac041cc` against its base `0522c732` (origin/main). Apple M4 Pro
(aarch64), macOS 15.7.3, rustc 1.95.0, `--release` (thin LTO, 16 codegen units) on both arms, one
worker, unpinned and unreserved, load average 3–4, 2026-12-28. These are **development figures**:
two binaries of `examples/univariate_primitives` run on #1206's jobs, arm order alternating by
round, 7 rounds of 5 timed calls each, plus one call counted by the example's allocator. The
branch was then rebased onto `0ffe5031` (#2570's multi-modular product), and `3f640a68` was re-read
against that base on the same jobs, 5 rounds, load average 5–7 (§2, last table). Records:
[`research/2561-karatsuba-tree/`](../../research/2561-karatsuba-tree/README.md).

**Issue:** #2561, from #2549 ([`2549-allocation-churn.md`](2549-allocation-churn.md)).
**Follow-up:** #2583 (re-sweep the subproduct-tree crossovers against the non-allocating tree).

## 1. What changed

Over a field with no transform root, `lagrange_interpolate` and `multipoint_evaluate` take the
Karatsuba `SubproductTree` (`src/poly/univariate/subproduct_tree.rs`), which #2549 left alone. It
stored a `UnivariatePolynomial` per node at every level, built each product with `&a * &b` (a
fresh product and Karatsuba arena), divided through `div_with_remainder` (a quotient, a remainder
and two trimming copies per node), and summed `combine`'s two products into a third polynomial.

The change applies #2549's transform-tree patterns to this tree:

| source | fix |
|---|---|
| a polynomial per node, per level, in build, evaluate and combine | levels stored flat, the transform tree's `Level` (two allocations per level) |
| `&a * &b` per node | `product::multiply_into_in`: the operator's route on the trimmed operands, written into the level, with one `ProductCache` (its Karatsuba arena) per sweep |
| `div_with_remainder` per node | `div_with_remainder::rem_monic_into`: the same route choice, long division by the monic node in one reused buffer; the Newton route keeps its own products |
| `combine`'s sum | the second product into one reused buffer, added in place |

Large products keep the dispatched route (the multi-modular product over 2^64 − 59 and
Mersenne-31), and the Newton divisions keep theirs. `src/fft` is untouched. The transform tree's
in-place monic long division is now the shared `reduce_monic_in_place`.

## 2. Before and after

Medians over 7 rounds. The speed-up is the median of the per-round ratios. The allocation
columns are one counted call, identical in every round. Peak is live heap above the operands.

| job | base ms | new ms | speed-up | base allocs | new allocs | fewer | base MiB allocated | new MiB allocated | base peak MiB | new peak MiB |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| p64m59-interpolate-65536 | 556.4 | 512.0 | 1.09× | 965,272 | 35,741 | 27.0× | 514 | 469 | 19.4 | 19.5 |
| p64m59-multieval-65536 | 429.6 | 390.3 | 1.10× | 692,718 | 33,982 | 20.4× | 405 | 381 | 16.9 | 16.7 |
| m31-interpolate-65536 | 292.7 | 273.4 | 1.07× | 927,411 | 7,438 | 124.7× | 161 | 132 | 12.4 | 12.2 |
| m31-multieval-65536 | 225.4 | 209.5 | 1.08× | 662,983 | 7,106 | 93.3× | 124 | 109 | 11.2 | 10.8 |
| p64m59-interpolate-8192 | 41.8 | 36.3 | 1.15× | 119,789 | 3,894 | 30.8× | 30 | 24 | 2.2 | 2.3 |
| p64m59-multieval-8192 | 32.4 | 27.4 | 1.19× | 85,808 | 3,658 | 23.5× | 23 | 20 | 1.9 | 1.9 |
| m31-interpolate-8192 | 15.2 | 12.8 | 1.19× | 115,725 | 1,020 | 113.5× | 9 | 6 | 1.4 | 1.2 |
| m31-multieval-8192 | 11.6 | 9.7 | 1.20× | 82,678 | 882 | 93.7× | 7 | 5 | 1.3 | 1.0 |
| p64m59-interpolate-1024 | 2.2 | 1.5 | 1.49× | 14,806 | 510 | 29.0× | 2 | 1 | 0.2 | 0.2 |
| p64m59-multieval-1024 | 1.7 | 1.1 | 1.61× | 10,562 | 415 | 25.5× | 1 | 1 | 0.2 | 0.2 |
| m31-interpolate-1024 | 0.8 | 0.5 | 1.62× | 14,417 | 255 | 56.5× | 1 | 0 | 0.2 | 0.1 |
| m31-multieval-1024 | 0.6 | 0.4 | 1.64× | 10,275 | 165 | 62.3× | 0 | 0 | 0.1 | 0.1 |
| koalabear-interpolate-1024 | 1.2 | 0.8 | 1.48× | 14,561 | 405 | 36.0× | 1 | 1 | 0.2 | 0.1 |

The per-round ratios are tight: 1.08–1.09× on every round of `p64m59-interpolate-65536`, and
1.06–1.08× on the Mersenne-31 rows at 65 536. One round of `p64m59-multieval-65536` read 0.94×
against six at 1.09–1.11×.

**After the rebase.** On `0ffe5031`, whose multi-modular product runs over five 31-bit primes
(#2570), both arms are faster at 2^16 over 2^64 − 59 and the change still clears the gate.
`records/summary-3f640a68.md` has every row; the 65 536 rows:

| job | base ms | new ms | speed-up | base allocs | new allocs | fewer |
|---|--:|--:|--:|--:|--:|--:|
| p64m59-interpolate-65536 | 422.7 | 380.3 | 1.11× | 972,096 | 42,565 | 22.8× |
| p64m59-multieval-65536 | 330.5 | 292.3 | 1.13× | 698,684 | 39,948 | 17.5× |
| m31-interpolate-65536 | 271.5 | 252.5 | 1.08× | 927,470 | 7,497 | 123.7× |
| m31-multieval-65536 | 210.0 | 193.8 | 1.08× | 663,014 | 7,137 | 92.9× |

**Why the large sizes gain least.** At 2^16 the time is in the top levels' products and Newton
divisions, which go through the multi-modular product and allocate inside `src/fft`; the allocations
left over 2^64 − 59 (about 34,000) are mostly there. Over Mersenne-31, a 4-byte element whose
multi-modular crossover is 32,768 rather than 4096, fewer products reach it and the count falls to
about 7,000. The small nodes, where allocation was a large share of the work, are what the 1024 and
8192 rows measure.

## 3. What did not change

- No dispatch constant moved. `tree_crossover` (64 / 128 / 128) and `from_zeros_crossover` were
  measured against the allocating tree, whose cost at small `n` was partly its allocations; both
  are probably now too high (#2583).
- The transform tree's routes, the product dispatcher's plans, Newton division and `src/fft`.
- Every route computes the same polynomial: the harness compared all 13 jobs' outputs with the
  base's byte for byte on both reads, and the lib's tests pass (the subproduct tree against the
  quadratic form and Horner, the transform tree against the Karatsuba tree at every threshold, and
  new tests of `multiply_into_in` on padded and zero operands across the Karatsuba, multi-modular
  and blocked routes, and of `rem_monic_into` either side of the Newton crossover).
