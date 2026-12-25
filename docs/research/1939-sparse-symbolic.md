# #1939: the symbolic closure on support lists: 4.8× and 6.6× on symbolic preprocessing, 1.10× and 1.13× on the AIR chain call

**Verdict:** adopted: `F4Reduction::sparse_symbolic` is on by default ([`2242-2244-default-flips.md`](2242-2244-default-flips.md), #2244). When written: kept opt-in until M44's frozen baseline (#2145), then read for adoption with `F4Pairs::sparse_leads`. With `F4Reduction::sparse_symbolic` the serial symbolic closure forms row-term products, interns columns and searches for reducers on support lists of at most eight `(variable, exponent)` entries, writing a full-width monomial only for what it hands on: one per column, per reducer multiplier and per covered lead. On AIR chain 1 and 2 symbolic preprocessing is 4.8× and 6.6× faster at one worker and the call 1.10× and 1.13×; at eight workers, where the option also takes each batch from the parallel closure, 3.8× and 4.4× on the stage and 1.09× and 1.11× on the call. Rows, columns, handles, every counter and the basis are identical. The narrow controls never install it (32 variables or fewer) and read level. Peak RSS is unchanged: the basis still stores full-width terms. Development figures.

**Measured at:** Zeebra `e4fa659b` (tag `measured/1939-sparse-symbolic`). One `m34_matrix` binary for both arms (SHA-256 `2c4b540c6348de64…`), built `--release --locked`, thin LTO, 16 codegen units, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`. Threadripper PRO 5995WX, taskset to CPUs 56–63, no reservation, beside other sessions' builds at load average 3–17: **development figures**. Ratios are the result; seconds are context.

**Records:** [`research/1939-sparse-symbolic/`](../../research/1939-sparse-symbolic/README.md).

**Issue:** #1939, item (2) of its open list, the symbolic-preprocessing slice: rank 5 of [`2148-air-gap.md`](2148-air-gap.md) §4 ("monomial products and hash-key compares at full width, which #1939 addresses"), after the pair-update slice ([`1939-sparse-pair-leads.md`](1939-sparse-pair-leads.md)).

## 1. What changed

`MonicBasis::index_sparse_terms` (`src/grobner/f4/symbolic.rs`) keeps every element's terms, in the basis's term order, as `SparseKey`s: up to eight `variable << 16 | exponent` words, variables ascending, zero-padded, with each lead's support folded onto 128 bits as #1937's mask. It is built when the run starts and extended by every append, as the basis's other indexes. `src/grobner/f4/sparse_symbolic.rs` then runs `close_over_rows` on it:

- **Products** of a multiplier and a row term are a merge of two short lists, not an `N`-wide add.
- **The column interner** hashes and compares the 32-byte key, not `4N` bytes. Its queue is the arena itself: the full-width closure's queue holds exactly the admitted, unprocessed monomials in admission order, which is handle order, so it is `keys[next..]`.
- **The reducer search** keeps the first-applicable scan and its folded-mask test, and divides one support list by another where the full-width path writes an `N`-wide quotient.
- **The output** is the same `Preprocessed`: full-width monomials for the columns (one per distinct monomial, as before), the reducer multipliers and the covered leads, built at the end.

The closure processes the same monomials in the same order, so every row, handle, counter and refusal of the row budget is the full-width one. A monomial with more than eight variables or an exponent above `u16::MAX` abandons the attempt; the batch reruns at full width and the index stays off for the rest of the run. It serves only under first-applicable selection, with no divmask probe and no reducer cache: shipping F4's settings.

**The parallel closure.** The first read (`1c44fcfa`, kept as `first-1c44fcfa.jsonl.gz`) left `F4Parallel::symbolic`'s team serving the eight-worker cells, where it took 0.157 s and 0.657 s against the sparse closure's 0.040 s and 0.149 s on one thread. So where the sparse closure serves, the parallel hook now yields to it (`symbolic_intern::live`). The closure is the same either way.

`F4Reduction::sparse_symbolic` installs the index above 32 variables, off at every preset. `m34_matrix --sparse-symbolic` sets it.

## 2. AIR chain

`e4fa659b`, both arms with `--sparse-pair-leads`, five interleaved repetitions a cell. Seconds are medians; ratios are medians of the per-repetition off ÷ on ratios, with their range. Symbolic preprocessing is the `--stages` clock (`symbolic_ns`); the call is the unstaged run's `call_ns`.

| Row | Workers | Symbolic off → on (s) | Ratio (range) | Share of staged call, off | Call off → on (s) | Call ratio (range) |
|---|--:|---|---|--:|---|---|
| chain 1 (314 vars) | 1 | 0.199 → 0.041 | **4.84×** (4.67–4.94) | 14.7% | 1.345 → 1.225 | **1.098×** (1.094–1.130) |
| chain 1 | 8 | 0.158 → 0.041 | **3.83×** (3.66–3.95) | 11.8% | 1.339 → 1.232 | **1.085×** (1.079–1.098) |
| chain 2 (612 vars) | 1 | 0.950 → 0.146 | **6.56×** (6.37–6.83) | 16.5% | 5.683 → 5.069 | **1.128×** (1.023–1.241) |
| chain 2 | 8 | 0.713 → 0.161 | **4.41×** (4.12–4.67) | 12.1% | 5.568 → 5.019 | **1.114×** (1.011–1.133) |

- **The bases are identical**, `4e12d9b7…` and `fb8d35ab…` in every reply. So are the batches, pairs reduced, matrix shapes, reducer rows, initial nonzeros and the pair-update counts. At eight workers the elimination counters (row operations, pivot inversions, final nonzeros) vary from run to run within either arm, because the parallel forward pass discovers pivots in a scheduling-dependent order; they were excluded from the comparison for that reason, and the first read shows the same spread with both arms on one path.
- **The gain grows with width,** 4.8× to 6.6× at one worker, as the full-width path's cost per product and per hash is `N`.
- **Against the bound.** Symbolic preprocessing was 14.7% and 16.5% of the staged call, so removing it would give 1.17× and 1.20×. What is left, 0.041 s and 0.146 s, is 3% of the call: mostly the closure's hash probes and the full-width monomials written for the columns.
- **Eight workers.** The parallel closure had cut the stage to 0.158 s and 0.713 s; the sparse closure on one thread is under that by 3.8× and 4.4×.
- **Peak RSS** is unchanged, 2.52 GB and 9.39 GB. The index is a few bytes a term; the basis's full-width terms, the matrix columns and the pairs' lcms are still `4N` bytes each.

## 3. The narrow controls

Katsura-11, planted MQ-16 and Eco-12 over 2^31 − 1 and Cyclic-7 over 2^31 − 1, under `--engine f4`, one worker, three repetitions a cell, both arms with `--sparse-pair-leads`. At 7–16 variables the index is not installed, so both arms run the same code; the read checks that nothing else moved.

| Row | Symbolic off → on (s) | Ratio (range) | Call off → on (s) | Call ratio (range) |
|---|---|---|---|---|
| Katsura-11 | 0.329 → 0.330 | 1.00× (1.00–1.01) | 6.741 → 6.737 | 1.001× (1.000–1.115) |
| planted MQ-16 | 0.134 → 0.131 | 1.02× (1.01–1.10) | 22.700 → 22.582 | 1.005× (0.936–1.008) |
| Eco-12 | 0.450 → 0.440 | 1.02× (1.02–1.05) | 9.369 → 9.403 | 0.995× (0.985–0.996) |
| Cyclic-7 | 0.028 → 0.028 | 1.02× (0.96–1.03) | 0.205 → 0.212 | 0.962× (0.961–1.009) |

- **Bases and counters identical** on every control, and peak RSS unchanged (0.05–0.20 GB).
- **The arms execute the same code** here: the index is not built, and the closure's and the parallel hook's test (`sparse_closure_serves`) runs in both. So Cyclic-7's 0.96× on a 0.2 s call, with one repetition at 1.01×, is the host's and the arm order's, not the option's; the pinned 1.02× guards belong to the adoption read against Z0.

## 4. Tests

- `sparse_symbolic::tests`: a key round-trips to its monomial and refuses one too wide or too high; products, quotients and folded supports agree with full-width arithmetic on 2,000 random pairs in 140 variables; a product past the slots or past `u16::MAX` is refused.
- `f4::tests::symbolic::test_the_sparse_closure_matches_the_full_width_closure`: on every batch of two random systems (40 and 130 variables, all three orders) and the 40- and 140-variable chains (graded orders), the closure on an indexed copy of the batch's basis equals the full-width closure (rows, columns, handles, covered set, counters), and so does the refusal under a row budget one short.
- `test_the_sparse_closure_is_gated`: no index at 32 variables or fewer, and none usable for a basis with a nine-variable term.
- `f4::tests::options::test_sparse_symbolic_keeps_the_basis_and_the_counters`: the reduced basis and the whole `F4Statistics` are identical with the option on and off on Katsura-5, Cyclic-4 over 7, the 40-variable chain over 2^31 − 1 and 541, the 140-variable chain, and a 36-variable system whose terms overflow the slots (the fallback); and with a four-worker parallel closure the basis and the work counters match.
- `MonicBasis::check` (debug builds) asserts the index still matches every element's terms.

## 5. What is left

- **Adoption.** With `F4Pairs::sparse_leads`, after #2145 freezes Z0: read at 1, 8 and 32 workers on heights 1–3 with the narrow controls (plan §3 D). Height 3 (910 variables) was not run here.
- **The rest of #1939's item (2).** Basis term storage stays full-width: `MonicElement::terms`, the matrix's column monomials and their sort in construction, row extraction's hash-map polynomial (#2148's G) and interreduction all read `[u32; N]`, and peak RSS is theirs. A sparse term store for the basis would let the index replace `terms` instead of sitting beside it, and is the step that moves RSS.
- **The parallel closure** (`symbolic_intern.rs`) is still full-width. It no longer serves where the sparse closure does; a wide system whose monomials overflow the slots falls back to it.
