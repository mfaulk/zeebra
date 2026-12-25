# #1939: the pair update on sparse leads: 4.4× and 7.3× on the update, 1.29× and 1.60× on the AIR chain call

**Verdict:** adopted: `F4Pairs::sparse_leads` is on by default ([`2242-2244-default-flips.md`](2242-2244-default-flips.md), #2244). When written: kept opt-in until M44's frozen baseline (#2145), then read for adoption. With `F4Pairs::sparse_leads` the Gebauer–Möller update and the selection-time criteria read each lead as a support list and form a full-width lcm only for a pair they store: 9,230 and 18,786 lcms where the full-width update forms 996,166 and 3,980,431. On AIR chain 1 and 2 the pair update is 4.4× and 7.3× faster, the selection-time criteria 20× and 36×, and the call 1.29× and 1.60× at one worker (1.31× and 1.57–1.67× at eight). #2148 bounded removing those mechanisms at 1.36× and 1.91×; what is left of them is 8% and 9% of the call, mostly criterion B's scan of the pending heap. The pair set, every criterion count, the selection order and the basis are identical. Ungated, the sparse update made the update slower on Katsura-11 and Cyclic-7 (0.82–0.87×), so it is installed above 32 variables only, and those rows keep today's path. Development figures.

**Measured at:** Zeebra `e34bea9d` (the change without its width gate: the AIR rows and the ungated controls) and `bb97d745` (with it: a repeat of the AIR rows and the gated controls). Tags `measured/1939-sparse-pair-leads` and `measured/1939-sparse-pair-leads-gated` keep both reachable. One `m34_matrix` binary per commit, both arms from it, built `--release --locked` with thin LTO and 16 codegen units, rustc 1.99.1. Threadripper PRO 5995WX, taskset to CPUs 56–63, no reservation, beside other sessions' builds at load average 6–99: **development figures**.

**Records:** [`research/1939-sparse-pair-leads/`](../../research/1939-sparse-pair-leads/README.md).

**Issue:** #1939, its pair-update slice only, M44 package D (#2144). It is rank 1 of [`2148-air-gap.md`](2148-air-gap.md) §4 and builds on [`1936-pair-update-lcms.md`](1936-pair-update-lcms.md).

## 1. What changed

`PairQueue::with_sparse_leads(true)` (`src/grobner/pairs.rs`) keeps every lead the update has reached as its nonzero exponents and their variables, ascending, in one flat buffer, with its degree and #1936's 128-bit folded support mask. A lead is converted once, when an update first reaches it; F4's leads are append-only. The update keeps #1936's criteria B, M and F in their order and decides each test exactly as before:

- **The lcms of an update** are merges of two support lists, at most six entries on the AIR chain where the full-width lcm walks 314 or 612 exponents. The merge gives the degree (`deg h + deg g − Σ min`), the mask (the union) and coprimality (no common variable) as by-products.
- **Criterion B** tests `LM h | lcm(g1, g2)` on `h`'s support against the pair's stored full-width lcm. Once that holds, `lcm(g1, h)` divides `lcm(g1, g2)`, so the two are equal exactly when their degrees are: the two inequality tests become degree comparisons.
- **Criterion M** keeps #1936's degree and mask prefilters and tests divisibility of one support list by another.
- **F and the insert**: a stored pair is built as before, with its full-width lcm and multipliers. That is the only full-width lcm left.
- **Selection-time criteria**: the product criterion intersects two supports (after a mask test) and the chain criterion's witness test reads the witness's support against the pair's lcm.

`F4Pairs::sparse_leads` turns it on in conventional F4 above 32 variables, off at every preset. `m34_matrix --sparse-pair-leads` sets it.

## 2. AIR chain

`e34bea9d`, five interleaved repetitions a cell. Seconds are medians; ratios are medians of the per-repetition off ÷ on ratios, with their range. The pair update and the criteria are the `--stages` clocks (`pairs_ns`, `criteria_ns`); the call is the unstaged run's `call_ns`.

| Row | Workers | Pair update off → on (s) | Ratio | Criteria off → on (s) | Call off → on (s) | Call ratio (range) |
|---|--:|---|--:|---|---|---|
| chain 1 (314 vars) | 1 | 0.529 → 0.121 | 4.38× | 0.049 → 0.002 | 2.050 → 1.587 | **1.291×** (1.258–1.321) |
| chain 1 | 8 | 0.531 → 0.121 | 4.42× | 0.049 → 0.002 | 1.994 → 1.515 | **1.306×** (1.252–1.329) |
| chain 2 (612 vars) | 1 | 3.971 → 0.538 | 7.31× | 0.325 → 0.009 | 10.358 → 6.480 | **1.598×** (1.554–1.635) |
| chain 2 | 8 | 4.191 → 0.521 | 7.67× | 0.339 → 0.009 | 10.412 → 6.125 | **1.674×** (1.570–2.726) |

- **The bases are identical**, `4e12d9b7…` and `fb8d35ab…` on every attempt, as are batches, pairs reduced and the criterion counts.
- **Full-width lcms** fall from 996,166 to 9,230 and from 3,980,431 to 18,786, one per stored pair (`pair_lcms`).
- **Against the bound.** Pair update and criteria were 28.3% and 41.6% of the staged call off (median, one worker), so removing them entirely would give 1.39× and 1.71× here; #2148 read 26% and 48% and bounded 1.36× and 1.91×. They are 7.8% and 8.5% of the call on. The rest is criterion B's walk over the pending heap, one 3.8 KB and 7.4 KB `ScheduledPair` per entry and a `removed` probe, at every insert, and the pushes of the stored pairs. That is #1938's compact pair; at 8% of the call it is now a small target.
- **Workers.** The change is serial code and gains about the same at eight workers. At chain 2 and eight workers two of the five off arms met a load spike (ratios 2.39 and 2.73); the other three read 1.57–1.67, in line with one worker.
- **Peak RSS** is unchanged: 2.52 GB and 9.39 GB with the option on and off. The support lists are a few bytes a lead; the pairs still carry full-width lcms.
- **Repeat at `bb97d745`.** Two repetitions of both rows with the gated build ran at load average 60–99, two to four times the first read's seconds. They reproduce the counts and the bases exactly; their call ratios (1.39–5.15) are the load's, not the change's, and are recorded but not quoted.

## 3. The narrow controls, and the gate

Katsura-11 and planted MQ-16 over 2^31 − 1 and Cyclic-7 over 2^31 − 1, under `--engine f4` (conventional F4; `adaptive` routes the first two to signature F4, which has no pair queue). Three repetitions a cell.

**Ungated**, `e34bea9d`, the sparse update on at 7–16 variables:

| Row | Workers | Pair update off → on (s) | Ratio | Call off → on (s) | Call ratio (range) |
|---|--:|---|--:|---|---|
| Katsura-11 | 1 | 0.017 → 0.020 | 0.82× | 8.830 → 8.684 | 1.017× (1.001–1.032) |
| Katsura-11 | 8 | 0.017 → 0.020 | 0.81× | 1.776 → 1.630 | 0.991× (0.873–1.089) |
| planted MQ-16 | 1 | 0.244 → 0.204 | 1.20× | 28.315 → 27.953 | 0.974× (0.721–1.013) |
| planted MQ-16 | 8 | 0.250 → 0.213 | 1.16× | 4.183 → 4.045 | 1.030× (0.894–1.034) |
| Cyclic-7 | 1 | 0.036 → 0.041 | 0.86× | 0.262 → 0.245 | 0.978× (0.942–1.067) |
| Cyclic-7 | 8 | 0.031 → 0.036 | 0.87× | 0.130 → 0.135 | 0.965× (0.953–2.896) |

At 7 and 11 variables a lead is short already and the flat buffer's indirection costs more than the full-width loop: the update is 3–5 ms slower. On MQ-16 it is 40 ms faster. Either way the update is 0.2–1% of the call and the call ratios are noise at this load. The sparse update is therefore installed **above 32 variables only**, the same boundary as #1937's reducer mask, and narrow rows run today's code with the option on or off.

**Gated**, `bb97d745`: one repetition a cell, at the same load. Every control forms the same full-width lcms with the option on as off (144,991, 846,951 and 174,936), so it runs today's update, and the bases match. The timings at that load (Katsura-11's call from 8.8 s to 21–49 s) carry no information about a change that is not executed, and are recorded but not quoted. The pinned 1.02× guards belong to the adoption read against Z0.

## 4. Tests

- `pairs::tests::test_sparse_leads_keep_the_pair_sets_and_selection`: random leads in 4, 12, 40, 130 and 314 variables, all eight combinations of the three criteria, ten seeds. The pending set after every element, the criterion counts and every filtered batch in order are identical with the option on and off.
- `test_sparse_leads_form_full_lcms_only_for_kept_pairs`: full-width lcms equal stored pairs on, and one per older element off.
- `test_sparse_leads_tolerate_a_replayed_prefix`: re-running an earlier element's update matches the full-width queue.
- `f4::tests::options::test_sparse_pair_leads_keep_the_basis_and_the_pairs`: the reduced basis, batches, pairs reduced, criterion counts and pairs inserted are identical on Katsura-5 and Cyclic-5 over 2^31 − 1, Katsura-5 over 541, Cyclic-4 over 7, and a 40- and a 140-variable chain over 2^31 − 1 and 541; the option changes the update only above 32 variables.
- `PairQueue::check` (debug builds) asserts every converted lead still matches its leading monomial.

## 5. What is left

- **Adoption.** The option goes on at `recommended` after #2145 freezes Z0, read against it at 1, 8 and 32 workers on heights 1–3 with the narrow controls (plan §3 D). Height 3 (910 variables) was not run here; the gain grows from height 1 to 2 with the update's share.
- **The rest of #1939**, sparse terms beyond the pair queue (symbolic preprocessing's products and hash keys, the basis's term storage), is untouched and remains open on the issue.
- **Criterion B's heap walk** is most of the remaining 8–9%; #1938's compact pair addresses it.
