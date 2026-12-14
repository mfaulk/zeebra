# Does packing conventional F4's column lookup reduce peak memory? (#268)

**Verdict:** rejected for the serial interner. Every observed key fit in
one word, yet none of the 18 paired comparisons saved 20% of peak RSS.
Keep the current representation. This result applies to the lookup
map alone.

**Measured at:** `8e31c62979b6b5aac6de2b4872ae5f76ad61d4f2`, based on
`f618c876`, 2026-12-14 UTC. Apple M4 Pro, macOS 15.7.3 arm64,
rustc 1.95.0, release without LTO. [Prototype and reproduction](../../research/268-guarded/README.md)
and [raw data](../../research/268-guarded/runs.jsonl.gz).

## Process peak at solver return

All three inputs use GF(2147483647), grevlex and one worker. The stock
and guard columns are median MiB. The ratios are medians of six paired
ratios, with the full range for guard. Each group of three fresh processes
uses one of the six possible orders. The decision rule committed at
`886d5e4f` required guard / stock ≤ 0.80 on each family.

| Case | Keys | Tiny spills | Stock MiB | Guard MiB | Guard / stock | Range | Tiny / stock |
|---|---:|---:|---:|---:|---:|---:|---:|
| Cyclic-7 | 14,528 | 14,199 | 32.39 | 34.12 | 1.075 | 0.872–1.260 | 1.046 |
| Katsura-11 | 81,489 | 70,849 | 256.51 | 258.51 | 1.008 | 0.846–1.089 | 1.004 |
| Planted MQ-16 s16 | 13,988 | 6,990 | 282.95 | 274.95 | 0.968 | 0.907–1.073 | 0.981 |

Keys count distinct monomials once per batch, summed over the solve.
Tiny spills count the subset stored at full width with one data bit.
Every configuration produced the same key count. Across 54 runs, the
collector compared all sorted terms and canonical coefficients within
each triple. All input and reduced-basis digests agreed with
[#1939](f4-exponent-width.md).

The process high-water mark includes startup and input parsing. It was
read before rendering the answer. These unpinned laptop runs overlapped
other local tests. Every range crosses 1.0, so the small differences do
not establish a benefit or a regression. Even on MQ-16, replacing each
64-byte key with eight bytes saves just 783,328 bytes of key payload
summed over all batches. This excludes spare hash capacity, alignment
and allocator effects, and the batches do not coexist.

## What the key replaces

The [serial symbolic queue](../../src/grobner/f4/symbolic.rs) gives each
distinct column monomial a u32 handle on first encounter. The prototype
changes only the keys of its `examined` map. One map holds u64 words,
another holds full monomials. Both share the original hash builder and
the original handle allocator. The control routes every key to the
full map. The maps disappear before elimination. Full monomials remain
in the queue and the column arena. The [matrix builder](../../src/grobner/f4/macaulay.rs)
already maps handles to column numbers with a flat array. Packing the
lookup key therefore cannot shrink the coefficient entries in that matrix.

For N positive, give each variable w = min(33, floor(64/N)) bits. Reserve
the high bit of each lane. A degree bound D guarantees a fit when
w ≥ 2 and D ≤ 2^(w−1)−1. Larger degrees can still fit if no individual
exponent exceeds that limit. Above 32 variables, select the full map
directly. The bound applies to the values actually inserted. A bound
on the selected degree alone cannot justify unchecked arithmetic.

| N | Bits per lane | Largest exponent admitted | Full key bytes | Packed key bytes |
|---:|---:|---:|---:|---:|
| 7 | 9 | 255 | 28 | 8 |
| 11 | 5 | 15 | 44 | 8 |
| 16 | 4 | 7 | 64 | 8 |

## Correctness and overflow

The low w−1 bits of lane i recover exponent i. Disjoint lanes make
packing injective at fixed N and width. Whether a key fits depends
only on its exponents, so equal keys always reach the same map. A miss
in either map gets the next handle in encounter order. A hit returns
the original handle. Induction over offers preserves the FIFO queue,
the generated rows and the column handles. Sorting and divisibility
still read full exponents. No packed key is used for arithmetic.

A failed width check sends just that key to the full map. The tiny arm
uses one data bit per variable to force this path even on narrow inputs.
The release test separately multiplies a monomial with last exponent
u32::MAX by the last variable. It still panics with compiler overflow
checks disabled. The standalone tests exercise all 32 eligible arities,
the first unrepresentable value in each lane and 4,096 distinct triples.

## Recommendations for H12

1. **Guarded words.** Keep full keys for the conventional interner.
   The [Sagebrush study](sagebrush-implementation.md#3-monomial-representation-packed-exponents-with-a-guard-bit)
   describes a guard-bit design under MIT OR Apache-2.0. This experiment
   implements the encoding independently. A fixed-width retry that can
   fail at the widest lane would lose valid u32 inputs. For the separate
   signature route see the [packed symbolic key measurements](m38-n-symbolic.md).
2. **Interning.** Keep conventional batch handles. The [cross-batch
   census](f4-hash-reuse.md) missed the majority threshold for a
   persistent table on both AIR chains. The [signature engine's
   ID-backed terms](m37-id-terms-default.md) have their own positive
   evidence. Neither result prices conventional matrix construction
   with persistent IDs on the H6 corpus.
3. **Sorted general polynomials.** Defer. The current
   [public polynomial](../../src/poly/multivariate/sparse_multivariate_polynomial.rs)
   uses a monomial map, while F4 already stores sorted terms in
   `MonicElement`. This comparison leaves that boundary intact. Measure
   conversion and output costs separately before changing the public type.
4. **Selection by arity and degree.** Use the bound above to exclude
   impossible layouts. Fitting a word is insufficient evidence of an RSS
   win. For 314–1,208 variables, the [width census](f4-exponent-width.md)
   motivates a checked six-slot sparse list. Dense packing into one
   word cannot cover these arities.

This leaves the wider H6 comparison and storage changes spanning other
live structures open. The explicit fallback protects correctness but it
can leave two maps allocated. No runtime gate was tested.
