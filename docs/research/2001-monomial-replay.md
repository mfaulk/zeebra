# #2001: wide AIR monomial operations replayed on Mathic and FLINT: no index to build, and a setup sort that short keys would shorten

**Verdict:** reference: no divisor index, and one representation follow-up worth testing. The reducer search is 1.1–1.4% of the AIR chain call after #1937 and #1939, so no index can move the call by more than 1.014×. Mathic's KD tree does prune: it tests 1.6–2.1 elements per query where the shipped mask scan tests 6.5–24. It is still 1.4–1.7× slower than that scan on every height, because it reads a dense exponent vector, and its plain `findDivisor` returns a divisor other than the first-applicable one on 48% of the queries that have one. What the wide representation still costs is the generators' term sort in setup: 13–16% of the call at heights 1 to 4. FLINT's packed 8-bit exponent vectors sort the same lists 8–12× faster than the full-width comparator, and 4.7–7× faster than the shipped indexed sort clocks in the engine. A setup sort at that rate predicts 1.13–1.14× on the call. Development figures.

**Status:** laptop stage, 2026-12-22. The pinned replay is #2009; its manifest is written by `research/2001-monomial-replay/manifest.py` and has not been submitted.

**Measured at:** Zeebra `b5ad10db` (`examples/monomial_trace.rs` and, for the stage clocks, `m34_matrix --features external-runners`), built `--release --locked` with thin LTO and 16 codegen units, rustc 1.95.0. Mathic is `Macaulay2/mathic` `62fe3187` with `broune/memtailor` `722a30ce`; FLINT is 3.6.0 from Homebrew; both drivers built with Apple clang 17.0.0 at `-O3`. Apple M4 Pro, 48 GiB, macOS 15.7.3, unpinned, one thread: **development figures**. Counts are exact; ratios are the result and milliseconds are context.

**Records:** [`research/2001-monomial-replay/`](../../research/2001-monomial-replay/README.md); every table is in [`tables.md`](../../research/2001-monomial-replay/tables.md).

**Issue:** #2001, part of #2000 and #1925. It follows [`2157-air-options.md`](2157-air-options.md) §5 and re-reads the disposition of [`specialized-gb-engines.md`](specialized-gb-engines.md) §2.3 on a row that meets two of its three reopening conditions.

## 1. Eligibility

| Library | Pin | Terms | Use here |
|---|---|---|---|
| Mathic | `Macaulay2/mathic` `62fe3187` | LGPL-2.0-or-later, stated for every file in its `README.md` (read at the pin, 2026-12-22) | `DivList` and `KDTree`, instantiated in a separate driver process |
| Memtailor | `broune/memtailor` `722a30ce` | BSD-3-Clause | Mathic's allocator |
| FLINT | 3.6.0 | LGPL-3.0-or-later ([`external-provenance-policy.md`](external-provenance-policy.md) §2) | `mpoly` packing, comparison, division and `nmod_mpoly_sort_terms`, in a separate driver process |

- **MathicGB is not built.** Its headers assert GPL-2.0-or-later and it is an algorithmic reference only (policy §2). The study takes Mathic's index directly and gives it MathicGB's settings as [`specialized-gb-engines.md`](specialized-gb-engines.md) §2.1 recorded them: leaf size 1, divmasks in the leaves and the tree, the divisor cache on, rebuilds at ratio 0.5 with a minimum of 50.
- **`broune/mathic` is not used.** It carries no grant at its pin (policy §2); the maintained fork does.
- **Nothing is vendored or linked into the crate.** `build.sh` fetches the two sources at their pins and finds FLINT with `pkg-config`. Both drivers read a trace file, so the crate and the libraries share no address space (policy §2.1). No third-party code was copied: the Mathic configuration class is written against the interface `DivFinder.h` documents.

## 2. The traces

`examples/monomial_trace.rs` runs conventional F4 at `F4Options::conventional()` under grevlex over BabyBear with a `BatchObserver`, and records each batch's new basis elements (the index's inserts and the term lists a sort sees) and its columns (one divisor query each). The engine is not changed. An exhaustive scan on support lists, independent of every arm, supplies the first divisor and the divisor count of each query, and every arm of every tool is checked against it.

| Row | Variables | Batches | Inserts | Repeated leads | Queries | With a divisor | Generator terms | New-row terms |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| AIR chain 1 | 314 | 49 | 1,396 | 178 | 24,630 | 12,193 | 130,243 | 186,001 |
| AIR chain 2 | 612 | 97 | 2,806 | 340 | 50,500 | 24,389 | 260,455 | 383,295 |
| AIR chain 3 | 910 | 145 | 4,216 | 502 | 76,370 | 36,585 | 390,667 | 580,589 |
| AIR chain 4 (held out) | 1,208 | 193 | 5,626 | 664 | 102,240 | 48,781 | 520,879 | 777,883 |
| dense MQ-11 (control) | 11 | 12 | 777 | 10 | 71,300 | 53,139 | 858 | 1,224,501 |

- **Height 4 is held out.** #1937, #1939, #1941 and #2157 read heights 1 to 3. Nothing was tuned here, so every height is a read of shipped code.
- **There are no removes.** `MonicBasis` is append-only, and the capture asserts at every batch that no element changed its position or its lead. Mathic's removal support has nothing to replay.
- **Leads repeat.** One insert in eight repeats an earlier lead (a generator and a later element with the same lead). The KD tree throws on a duplicate, so the tree arms leave the later copy out; the first-applicable answer is the earlier copy either way.
- **The trace has slightly more queries than the engine makes.** It takes every column, and the engine does not search for a reducer of a lead it already covers: 23,594 and 48,412 engine queries on chains 1 and 2, the counts of [`1937-reducer-support-mask.md`](1937-reducer-support-mask.md) §1.
- **The monomials are tiny.** On every AIR height no monomial has more than three variables or an exponent above 3; a support list averages 12.0 bytes.

## 3. Divisor lookup: nothing left for an index

Elements whose exponents were read, per query, and the time for all queries. The Mathic row is MathicGB's configuration (`tree-mask-leaf1`) asked for all divisors with the smallest index kept, which is what a first-applicable search needs.

| Arm | Chain 1 | Chain 2 | Chain 3 | Chain 4 | MQ-11 |
|---|--:|--:|--:|--:|--:|
| Zeebra, full-width scan (`find_divisor`): tested per query | 729 | 1,496 | 2,262 | 3,028 | 203 |
| Zeebra, folded mask then support lists (shipped, #1937 with #1939): tested per query | 6.5 | 12.1 | 18.0 | 24.0 | 10.1 |
| Mathic KD tree, first divisor: tested per query | 1.6 | 1.9 | 2.1 | 2.1 | 1.3 |
| Zeebra shipped scan (ms) | 8.5 | 32.9 | 76.7 | 133.0 | 10.1 |
| FLINT packed leads behind the same mask (ms) | 7.8 | 37.6 | 91.5 | 179.6 | 7.0 |
| Mathic KD tree, first divisor (ms) | 12.3 | 50.4 | 109.8 | 222.2 | 6.1 |
| Mathic KD tree, any divisor (ms) | 11.1 | 45.5 | 98.1 | 202.6 | 5.5 |
| Mathic KD tree, inserts and rebuilds (ms) | 3.0 | 10.2 | 25.8 | 47.2 | 0.3 |
| Shipped scan ÷ the capture's call | 1.4% | 1.2% | 1.0% | 1.1% | 0.2% |

- **The ceiling is 1.014×.** The shipped scan is at most 1.4% of the call on the AIR chain, so an index that answered for free would give 1 / (1 − 0.014). The whole of symbolic preprocessing is 3.2–4.7% of the call (§5).
- **The tree prunes and still loses.** It reads the exponents of about two elements per query, against 6.5 to 24 for the mask scan, whose count grows with the basis. It is 1.4–1.7× slower on every height all the same. Mathic wants a dense monomial ("what is the exponent of variable x", its `README.md`), so each test and each tree step reads one byte per variable: 24 million exponent reads on chain 1 and 379 million on chain 4 for the tree arm, where a support-list test reads at most three entries. The scan's cost is one 128-bit mask per element, 729 to 3,028 of them per query, and that is still cheaper.
- **Preserving the first-applicable order costs Mathic about 10%.** `findDivisor` returns the first divisor it meets in the tree: on 48% of the queries that have a divisor it is not the first in index order (5,869 of 12,193 on chain 1). A different divisor is a different reducer row and a different matrix, so the engine cannot take it. Asking for all divisors and keeping the smallest index restores the answer at 1.10–1.12× of the any-divisor time.
- **Mathic's own 32-bit divmask does little at this width.** In the list it decides 50% of the tests on chain 1 and 40% on chain 2: it calibrates 32 bits across 314 and 612 variables, the case #1937 measured as having no bits. The folded 128-bit support decides 99.1–99.2%.
- **On the narrow control the tree is 1.7× faster than the shipped scan (6.1 ms against 10.1 ms) and it does not matter: lookup there is 0.2% of the call, and a dense monomial of 11 bytes is what Mathic was built for.**
- **Packed leads do not help the scan.** FLINT's `mpoly_monomial_divides` on 40 to 152 words per lead, behind the same mask, takes 0.92–1.35× the time of the support-list test, and falls behind as the leads widen.

The disposition of [`specialized-gb-engines.md`](specialized-gb-engines.md) §2.3 stands. The AIR chain meets its first reopening condition (more than 30 variables) and fails the other two: lookup is 1.4% of the call, not 5%, and the default rule is first-applicable.

## 4. Term storage and order

### Bytes per term

| Row | `Monomial<N>` (`u32` per variable) | Mathic (one byte per variable, as replayed) | FLINT packed | FLINT at the next width | Support list (mean) |
|---|--:|--:|--:|--:|--:|
| AIR chain 1 | 1,256 | 314 | 320 (8 bits) | 360 (9 bits) | 12.0 |
| AIR chain 2 | 2,448 | 612 | 616 | 704 | 12.0 |
| AIR chain 3 | 3,640 | 910 | 912 | 1,048 | 12.0 |
| AIR chain 4 | 4,832 | 1,208 | 1,216 | 1,384 | 12.0 |
| dense MQ-11 | 44 | 11 | 16 (10 bits) | 24 (16 bits) | 15.5 |

- **FLINT packs a degree field and every exponent at 8 bits here**, so a term is a quarter of Zeebra's. 8 bits hold a degree up to 127 (`mpoly_fix_bits`), and the AIR chain's largest degree is 3, so it would never widen. When it must, FLINT moves to the next width that fills its words, 9 bits here, not to double: repacking every term of chain 1 at 9 bits writes 114 MB in 113 ms.
- **Packing is not free at this width.** Filling 316,244 packed terms from dense exponents takes 112 ms on chain 1 and 2.1 s on chain 4: more than sorting them.
- **A dense packing is still 27× to 101× a support list.** The information in an AIR monomial is three `(variable, exponent)` pairs. That is #1939's direction, and FLINT's layout does not argue against it.

### Sorts

Each stored term list is shuffled by a fixed permutation and sorted descending. Zeebra's arm is `sort_by` with `MonomialOrder::cmp` on `Monomial<N>`; FLINT's are a comparison sort on packed terms with `mpoly_monomial_cmp` and its own `nmod_mpoly_sort_terms`. Both are checked against the engine's stored order, term for term, which also checks that FLINT's `ORD_DEGREVLEX` is Zeebra's grevlex.

| Generators' lists | Chain 1 | Chain 2 | Chain 3 | Chain 4 |
|---|--:|--:|--:|--:|
| Terms | 130,243 | 260,455 | 390,667 | 520,879 |
| Zeebra comparator sort (ms) | 184.8 | 756.0 | 1,683.8 | 2,799.3 |
| FLINT comparison sort on packed terms (ms) | 21.9 | 69.5 | 138.4 | 242.9 |
| FLINT `nmod_mpoly_sort_terms` (ms) | 115.1 | 428.0 | 997.9 | 1,732.6 |
| Comparator ÷ FLINT comparison sort | 8.4× | 10.9× | 12.2× | 11.5× |
| Engine's `setup_sort_ns`, the shipped indexed sort (ms, median of 3) | 103 | 383 | 908 | 1,678 |
| Engine's sort ÷ FLINT comparison sort | 4.7× | 5.5× | 6.6× | 6.9× |

- **The comparison counts agree to 6%** (1,557,796 against 1,465,016 on chain 1), so the difference is the cost of one comparison and one move: a grevlex comparison of two `[u32; N]` vectors and a swap of 4N + 4 bytes, against a compare of N/8 + 1 words from the top and a move of the same.
- **FLINT's own sort is the slow one.** `nmod_mpoly_sort_terms` is a radix sort over all 8(N + 1) key bits, and at 2,520 bits a key it is 5–7× slower than comparing on the AIR heights. It is built for narrow keys.
- **New rows are not sorted in the engine any more** (#2177 inserts them in column order), so only the generators' lists matter for the call. The new-row figures are in `tables.md`.
- **The shipped indexed sort is 1.7–2.0× faster than the comparator** in these clocks, against the 2.5–2.9× #1941 read for the sort alone. The engine's clock includes what the replay does not (its input order, and the leading-coefficient scan), so the two are not the same quantity.

## 5. The ceiling for the one change this supports

Stage clocks of `m34_matrix --engine f4 --workers 1 --stages` at the same commit, medians of three, as shares of the call:

| | Chain 1 | Chain 2 | Chain 3 | Chain 4 |
|---|--:|--:|--:|--:|
| Call (ms) | 651 | 2,817 | 6,789 | 12,829 |
| Setup | 28.8% | 25.5% | 27.5% | 23.0% |
| of which the generators' term sort | 15.9% | 13.6% | 13.4% | 13.1% |
| Symbolic preprocessing | 4.7% | 3.9% | 3.4% | 3.2% |
| Pair update | 12.0% | 13.2% | 13.4% | 15.7% |
| Unattributed (`other`) | 33.9% | 35.9% | 35.5% | 39.5% |

**The candidate: sort the generators' terms in setup on short keys** (support lists, or exponents packed at 8 bits behind a degree), and write full-width terms once, in order.

- If the sort vanished, the call would be at most 1.19×, 1.16×, 1.15× and 1.15× faster on heights 1 to 4.
- **Predicted: 1.14×, 1.13×, 1.13× and 1.13× on the call**, if the sort ran at FLINT's comparison-sort time on the same lists. The prediction is one tool's rate transplanted into another's stage, with the limits of §6.
- It is not a second implementation of #1937 or #1939 and none was written here. It is the setup-sort half of #1941 on a key #1939's support lists already provide: `MonicBasis::index_sparse_terms` builds those lists for the closure after the sort has run.

Nothing else in the replay supports a build. `other` is a third of the call and is neither a lookup nor a sort of these traces; [`2157-air-options.md`](2157-air-options.md) §6 already names splitting it as the next AIR question.

## 6. Limits

- **The lookup shares are of the capture's call**, which carries the observer. Against the stage reads' calls of §5 they are 1.3%, 1.2%, 1.1% and 1.0%. The MQ capture ran at 6.2 s here and 2.4 s in an earlier run on an idle machine, so its share is the less certain one.
- **Development figures**, one laptop, unpinned, one thread, minimum of five passes (the full-width reference scan is read once). The stage clocks cost 4–12% of a call, and height 4's sort clock ranged from 1.5 to 2.4 s over its three reads.
- **The replay's input order is a shuffle, not the engine's.** The engine sorts terms as a hash map yields them. Both are unordered, but they are not the same permutation.
- **The lookup arms are written in the example**, loop for loop as `MonicBasis::find_divisor_with` and `sparse_symbolic::find_divisor` write them, since the engine's own index is private. Their counts match the engine's counters; their times are the replay's.
- **The Mathic arms use one byte per exponent.** MathicGB's own monomial is wider, so its tree would read more, not less.
- **`setup_sort_ns` is the only engine clock compared with an external time.** Every other comparison is replay against replay on one trace.
- **One family.** Every wide row is the Poseidon2 chain; the control is one dense quadratic system.

## 7. The pinned replay (#2009)

`monomial_trace replay TRACE` runs the Zeebra arms on a stored trace, so all three tools read one file. On the bench host: build `monomial_trace` at the commit, run `build.sh` and `run.sh` once to write the traces (their SHA-256 digests must equal the `trace_sha256` values in `results.jsonl.gz`), then

```sh
python3 research/2001-monomial-replay/manifest.py --commit SHA --agent "$(scripts/agent/zb-claim.sh id)" \
    --trace-bin /abs/monomial_trace --replay-dir /abs/replay --traces /abs/traces > manifest.json
tools/bench-job submit manifest.json
```

The manifest has three arms (Zeebra, Mathic, FLINT), one instance per trace, one worker and nine repetitions in rotation. A manifest written from the laptop's binaries passes `bench-job`'s validation up to the CPU-topology read, which needs the bench host. What the pinned read should decide is §5's ratio: the engine's `setup_sort_ns` against a short-key sort of the same lists, on heights 1 to 4.
