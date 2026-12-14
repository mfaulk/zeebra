# Does packing conventional F4's column lookup reduce peak memory? (#268)

**Verdict:** rejected for the serial interner. No H6 entry or larger control saved 20% of median paired peak RSS.

**Measured at:** `8e31c62979b6b5aac6de2b4872ae5f76ad61d4f2`, based on
`f618c876`, 2026-12-14 UTC. Apple M4 Pro, macOS 15.7.3 arm64,
rustc 1.95.0, release without LTO. [Prototype and reproduction](../../research/268-guarded/README.md)
and [raw data](../../research/268-guarded/runs.jsonl.gz).
The H6 extension used `2c3b12afe3fcb8323fde6ff72b153fb400122a62` on the same
machine, date and build settings. [H6 reproduction](../../research/268-h6/README.md)
and [H6 data](../../research/268-h6/runs.jsonl.gz).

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

## Standard H6 corpus

The [standard H6 table](../../src/grobner/external/matrix_corpus.rs) has 18
entries at the measured revision. Each process solves the full system at
the specified order and preset, overriding dispatch to conventional F4 and
setting symbolic and forward execution to serial. This matches the route
used by matrix capture. Adaptive dispatch bypassed the measured map on
some graded inputs during a smoke test, so the runner now requires nonzero
key counts. The separate large corpus is outside this panel.

The [collector](../../research/268-h6/collect.py) rotates all six orders of
the three arms as above. It compares the complete sorted terms and serialized
coefficients within each triple. Across 324 solves every basis matched per
input, including the hashes across repetitions. On repetition zero each arm
also recaptured the selected batch after reading RSS. All 54 captures matched
the full pinned fingerprint, including the matrix digest.

Stock and guard are median process peaks in MiB, including startup and
generation. Ratios are medians of paired peaks. The range spans all six
guard / stock pairs. Spills are keys stored at full width.

| H6 label | Keys | Guard spills | Tiny spills | Stock MiB | Guard MiB | Guard / stock | Range | Tiny / stock |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| katsura-7/grevlex/m31/default | 1845 | 0 | 1299 | 4.08 | 4.06 | 0.996 | 0.996–0.996 | 0.996 |
| katsura-7/grevlex/m31/baseline | 26804 | 0 | 25755 | 49.35 | 55.54 | 1.048 | 1.024–1.285 | 1.056 |
| katsura-6/lex/m31/baseline | 34860 | 0 | 33496 | 15.80 | 16.16 | 1.030 | 0.856–1.184 | 1.004 |
| cyclic-6/grevlex/m31/default | 1768 | 0 | 1633 | 3.88 | 3.84 | 0.992 | 0.992–0.992 | 1.000 |
| cyclic-6/lex/m31/default | 18086 | 0 | 17879 | 5.17 | 5.16 | 0.997 | 0.665–1.006 | 0.997 |
| katsura-7/grevlex/p64/default | 1845 | 0 | 1299 | 4.05 | 4.03 | 0.996 | 0.796–0.996 | 1.004 |
| cyclic-6/grevlex/p64/default | 1768 | 0 | 1633 | 4.00 | 3.98 | 0.996 | 0.901–0.996 | 1.000 |
| katsura-6/lex/p64/baseline | 34860 | 0 | 33496 | 21.41 | 16.37 | 0.831 | 0.606–1.041 | 0.872 |
| katsura-6/grevlex/bn254/default | 707 | 0 | 456 | 3.72 | 3.70 | 0.996 | 0.996–0.996 | 0.992 |
| cyclic-5/grevlex/bn254/baseline | 4041 | 0 | 3901 | 5.52 | 5.53 | 1.003 | 1.003–1.230 | 1.003 |
| mq-random-6/grevlex/p31x64/default | 3379 | 0 | 2859 | 4.30 | 4.28 | 0.996 | 0.996–0.996 | 0.996 |
| mq-random-6/grevlex/p31x64/baseline | 10682 | 0 | 10057 | 29.88 | 27.05 | 0.992 | 0.749–1.230 | 1.001 |
| mq-random-10/grevlex/p31x64/default | 54292 | 0 | 48373 | 61.80 | 65.77 | 1.025 | 0.909–1.173 | 1.026 |
| cyclic-6/grevlex/gf2/default | 1723 | 0 | 1563 | 3.67 | 3.66 | 0.996 | 0.996–0.996 | 1.000 |
| cyclic-7/grevlex/gf2/default | 12975 | 0 | 12645 | 9.59 | 9.62 | 1.003 | 0.793–1.215 | 1.096 |
| cyclic-6/grevlex/gf256/default | 1723 | 0 | 1563 | 3.75 | 3.73 | 0.996 | 0.996–0.996 | 1.000 |
| cyclic-5/lex/gf256/default | 785 | 0 | 717 | 3.39 | 3.38 | 0.995 | 0.995–0.995 | 1.000 |
| mq-random-8/grevlex/gf256/default | 26136 | 0 | 24334 | 25.16 | 22.30 | 0.950 | 0.655–1.158 | 0.954 |

All 238,279 keys across one pass fit in a guarded word. Tiny sent 222,958
to the full map. The closest median to the 0.80 target was 0.831 on
Katsura-6 lex over the 64-bit prime. Its range includes a regression.
On MQ-10, the largest stock peak, the median ratio was 1.025. Even the
sum of key payload savings across that solve is only 54,292 × (40 − 8)
bytes, about 1.66 MiB. The result supports retaining full keys here.
It says little about packing longer-lived storage or the time to build
matrices with persistent IDs.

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

The wide-input storage question continues in #1939 and conventional
cross-batch reuse in #1942. The explicit fallback protects correctness but it
can leave two maps allocated. No runtime gate was tested.
