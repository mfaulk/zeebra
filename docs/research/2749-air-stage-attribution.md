# #2749: the AIR chain's gap to grobx by stage on 0.13.0, heights 1–4

**Verdict:** reference; nothing is built here. At every height the route is `Shipping(SparseCubic)`, the work is within 1.1× of grobx's plain F4 on columns and 1.4× on matrix entries, and the gap is spread over stages, not in one. Ranked at height 4 with 8 workers (1,796 ms, against grobx's default at 722 ms and its plain F4 at 392 ms), the stages are: **(1) the pair update, 434 ms (24%)**, **(2) symbolic preprocessing, 346 ms (19%)**, **(3) the final interreduction, 272 ms (15%)**, **(4) the dispatcher's feature scan, 234 ms (13%)** and **(5) elimination, 169 ms (9%)**. Construction and extraction are 168 ms together (9%) and everything else is under 11%. Three of these grow faster than the basis: pair candidates are exactly 996,166 × h², because each insert visits every older element, and Gebauer–Möller then discards 99.9% of them. Divisor scan steps per query are 733 × h, half the basis. The interreduction grows as h^2.6, and two thirds of it at height 4 is `minimize_grobner_basis` testing every lead against every other at full width (filed as #2769). grobx's work grows linearly: 48h + 1 rounds, about 1,195h pairs. The same five stages lead at every height; pairs and interreduction climb with h, so M49's count package should take them in the height-4 order. On this laptop Zeebra is 1.80–2.57× grobx's default at 8 workers and 2.27–2.62× at one worker; M48's bench read was 1.61–2.41×.

**Status:** laptop stage, 2027-01-01: **development figures**. Counts are machine-independent; shares are the result and seconds are context. The pinned attribution against grobx stays on the bench host (M49).

**Measured at:** Zeebra `b288d196` (tag `measured/2749-air-stage-attribution`): `main` at `1370c32f` plus this study's counters (`F4Statistics::total_columns`, and the existing symbolic and pair counters printed by `m34_matrix`). That is 0.13.0's engine (`v0.13.0` is M48's final tree `f68e790b`) plus #2642's one-pass dispatcher scan, so 0.13.0's own dispatch is slower than reported here. `m34_matrix` built `--release --locked`, thin LTO, 16 codegen units, rustc 1.95.0. grobx 0.202.2 at `4062aef6` through #1909's probe. Apple M4 Pro (48 GiB), macOS 15.7.3, unpinned; three interleaved repetitions a cell.

**Records:** [`research/2749-air-stage-attribution/`](../../research/2749-air-stage-attribution/README.md).

**Issue:** #2749, M49 laptop track. Follows [`1909-air-chain-attribution.md`](1909-air-chain-attribution.md), [`2148-air-gap.md`](2148-air-gap.md) and [`m48-w-air-small-heights.md`](m48-w-air-small-heights.md); reads against [`2750-grobx-structures.md`](2750-grobx-structures.md). Files #2769.

## 1. The call against grobx

Medians of three, in ms. Zeebra's figure is `call_ns` (`--engine adaptive --task gb`). grobx's is the probe's clock around `grobx::groebner`, which includes its parse of the input text. Every Zeebra attempt at a height returned one digest (`4e12d9b7…`, `fb8d35ab…`, `3c98edf3…`, `c6e78a0f…`), and the route was `Shipping(SparseCubic)` with a team of the requested size at every height.

| Height | Workers | Zeebra | grobx plain | grobx default | Zeebra ÷ plain | Zeebra ÷ default |
|--:|--:|--:|--:|--:|--:|--:|
| 1 | 1 | 149.3 | 25.7 | 65.9 | 5.81 | 2.27 |
| 1 | 8 | 118.5 | 26.9 | 66.0 | 4.40 | 1.80 |
| 2 | 1 | 523.5 | 85.3 | 201.6 | 6.14 | 2.60 |
| 2 | 8 | 445.1 | 84.6 | 189.5 | 5.26 | 2.35 |
| 3 | 1 | 1,179.1 | 199.8 | 450.5 | 5.90 | 2.62 |
| 3 | 8 | 1,001.3 | 193.2 | 390.2 | 5.18 | 2.57 |
| 4 | 1 | 2,084.3 | 404.8 | 877.1 | 5.15 | 2.38 |
| 4 | 8 | 1,807.7 | 391.5 | 722.1 | 4.62 | 2.50 |

grobx's plain F4 is still its fastest arm on this family, 2.2–2.6× faster than its default. Eight workers take 13–21% off Zeebra's call, almost all of it from setup and elimination; grobx's plain arm does not change.

## 2. Work, both engines

Zeebra's counters at one worker; grobx's are sums over the `round` lines of its plain report.

| | h1 | h2 | h3 | h4 |
|---|--:|--:|--:|--:|
| Batches, Zeebra / grobx | 49 / 49 | 97 / 97 | 145 / 145 | 193 / 193 |
| Pairs reduced, Zeebra / grobx | 1,225 / 1,185 | 2,464 / 2,384 | 3,703 / 3,583 | 4,942 / 4,782 |
| Zero rows, Zeebra / grobx | 127 / 87 | 254 / 174 | 381 / 261 | 508 / 348 |
| Columns over all batches, Zeebra / grobx | 25,027 / 22,987 | 51,294 / 47,212 | 77,561 / 71,437 | 103,828 / 95,662 |
| Initial nonzeros, Zeebra / grobx entries | 548,807 / 387,658 | 1,110,289 / 787,452 | 1,671,771 / 1,187,246 | 2,233,253 / 1,587,040 |
| Largest matrix (both) | 4,416 × 6,547 | 4,416 × 13,093 | 4,416 × 19,639 | 4,416 × 26,185 |
| Zeebra: pair candidates visited | 996,166 | 3,980,431 | 8,952,796 | 15,913,261 |
| Zeebra: Gebauer–Möller discards | 994,941 | 3,977,967 | 8,949,093 | 15,908,319 |
| Zeebra: divisor scan steps per query | 733 | 1,504 | 2,273 | 3,042 |

- **Both engines do linear work in h on every matrix count.** Columns are 1.09× grobx's at every height and entries 1.41×. That entry gap is #2750's rank 3: the first applicable reducer instead of the sparsest, and no tail reduction between rounds.
- **Two of Zeebra's counts are quadratic.** Each pair update visits every element ever added (`pair_candidates` = 996,166 × h² to four digits), and the reducer scan walks half the elements per query. grobx visits only the minimal elements that share a variable with the new lead (#2750, rank 1).
- grobx's default arm does less work than its plain one (1,021 pairs and 256,241 entries at height 1) and still takes longer. Its work counts stay linear as well.

## 3. Where Zeebra's call goes

`--stages` at 8 workers, medians in ms. "Dispatch" is call minus F4's total clock, which on this route is the adaptive dispatcher's `signature_route` scan (confirmed by `sample`, §4). The staged call is within 2.3% of the plain one at every cell.

| Stage | h1 | h2 | h3 | h4 | Share at h4 | Growth exponent, h1→h4 | Upper bound if removed, h4 |
|---|--:|--:|--:|--:|--:|--:|--:|
| Pair update | 19.1 | 93.8 | 223.5 | 433.9 | 24% | 2.25 | 1.32× |
| Symbolic preprocessing | 28.1 | 94.9 | 205.4 | 345.9 | 19% | 1.81 | 1.24× |
| Final interreduction | 7.6 | 42.4 | 125.6 | 271.5 | 15% | 2.58 | 1.18× |
| Dispatch | 17.8 | 67.9 | 152.9 | 234.2 | 13% | 1.86 | 1.15× |
| Elimination | 15.3 | 49.5 | 102.5 | 169.0 | 9% | 1.73 | 1.10× |
| Construction | 7.5 | 24.1 | 54.5 | 94.2 | 5% | 1.82 | 1.06× |
| Extraction | 6.0 | 20.7 | 44.4 | 73.9 | 4% | 1.81 | 1.04× |
| Setup | 7.4 | 20.0 | 38.0 | 60.0 | 3% | 1.51 | 1.03× |
| Other, criteria, selection, basis update | 8.5 | 28.0 | 61.4 | 109.7 | 6% | 1.85 | — |

At one worker the split is the same except for setup, which does not use a team there: 32, 101, 207 and 327 ms, or 16% at height 4. At height 1 the order is symbolic, pairs, dispatch, elimination, interreduction; pairs and interreduction overtake the rest as h grows.

Cost per unit of work, at 8 workers. Costs that rise with h come either from walking more of the basis or from walking exponent vectors whose width N = 16 + 298h grows with it:

| Unit | h1 | h2 | h3 | h4 | What grows it |
|---|--:|--:|--:|--:|---|
| Pair update, ns per candidate | 19.2 | 23.6 | 25.0 | 27.3 | flat: the count is what is quadratic |
| Symbolic, ns per column | 1,122 | 1,850 | 2,648 | 3,331 | scan length, 733h steps per query |
| Construction, ns per initial nonzero | 13.7 | 21.7 | 32.6 | 42.2 | full-width column hashing and copies (#2750, rank 2) |
| Extraction, ns per inserted term | 32.2 | 54.1 | 76.5 | 95.0 | `SparseKey::of` scans N exponents per column |
| Elimination, ns per coefficient product | 4.3 | 6.9 | 9.5 | 11.8 | accumulator width, proportional to the columns |
| Dispatch, ns per input term | 137 | 261 | 392 | 451 | a full-width walk of each dense input monomial, about 0.4 ns per term per variable |
| Whole call, ns per column: Zeebra / grobx plain | 4,700 / 1,170 | 8,614 / 1,792 | 13,020 / 2,704 | 17,296 / 4,093 | both rise with h |

grobx's cost per column also rises with h, 3.5× from height 1 to 4 against Zeebra's 3.7×. So the ratio to grobx holds roughly level with height. The two stages with a steeper exponent, pairs and interreduction, are why heights 2–4 sit above height 1.

## 4. What is inside the three largest stages

A macOS `sample` of one height-4 call at one worker (`sample-h4-w1.txt.gz`, 1 ms interval; the library call is 1,619 samples):

| Site | Samples | Stage |
|---|--:|---|
| `f4_run` → `reduce_batch_observed_in` (of which `build_batch_matrix_in` 340) | 561 | symbolic, construction, elimination |
| `PairQueue::push_pairs_from_leads` | 332 | pair update |
| `MonicBasis::from_generators_sparse` | 253 | setup |
| `minimal_basis_for_interreduction` → `minimize_grobner_basis` | 188 (184) | interreduction |
| `signature_route` | 187 | dispatch |
| `interreduce_by_matrix_with` | 22 | interreduction |

- **Interreduction is mostly minimization, not reduction.** `minimize_grobner_basis` (`src/grobner/buchberger.rs:252-263`) checks each of the 5,642 elements against every other with a full-width `divides`. Each of the 1,208 survivors scans the whole list. The matrix interreduction itself is 22 samples. This is the cheapest build on the list: a degree order and a support prefilter, or F4's own `undivided_leads`. It is filed as #2769.
- **The pair update** is the visit loop over every older element (#2750 rank 1's build). ns per candidate is flat, so the build has to cut the candidates, not make each one cheaper.
- **Dispatch after #2642** still walks each dense input monomial at full width: its cost per term grows with N. A scan over the import's sparse form, or features carried from the importer, would remove most of it. It is 13% at height 4, below the pair and symbolic stages, and it is not a grobx structure.

## 5. For M49's count package

In order of what each could return at height 4 with 8 workers (upper bounds from §3), with the count that should move before any timing:

1. **The pair update over minimal elements through a support index** (#2750 rank 1): up to 1.32×. Count: `pair_candidates` from 996,166 h² to something linear in h.
2. **Symbolic preprocessing**: up to 1.24×. Count: divisor scan steps per query from 733h to the size of the minimal list. Then #2750 rank 2 (keep the batch on sparse keys), which also acts on construction and extraction, another 9%.
3. **Minimization in the final interreduction** (#2769): most of 1.18×, for the smallest change. Count: `divides` calls from about n² to about n × survivors, or fewer.
4. **The dispatcher's scan on sparse input**: up to 1.15×.
5. **The reducer rule and tails** (#2750 rank 3): the 1.41× entry gap, which acts on every per-entry stage.

To be within 2× of grobx's default at height 4 on this laptop, the call has to lose about 350 ms. Items 1 and 3 together bound about 700 ms.

## 6. What this does not say

- These are laptop figures, unpinned. M48's bench read is 1.61, 2.11, 2.34 and 2.41 at 8 workers, against 1.80, 2.35, 2.57 and 2.50 here, so the gap is similar on both machines but not the same. Shares may move on the P620.
- The stage clocks cover the call. Zeebra's peak RSS (2.5–30.6 GB) is the harness's catalog parse: a `--route-only` run reaches the same peak (`runs.jsonl.gz`), which is #2751's business.
- grobx's stage split was not instrumented; its report gives per-round counts, not per-stage clocks.
- The `sample` shares come from one profiled run, and inlined callees fold into their callers.
