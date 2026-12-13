# #1936: one lcm per old element in the Gebauer–Möller update: 2.6× on the pair update, 1.27× on the AIR chain

**Verdict:** adopted. On both AIR chain rows the pair update now takes 0.37–0.38 of its time (2.61× and 2.68× faster), from 33% to 16% of the call, and the whole call is 1.27× and 1.28× faster. The pair set is identical: the bases match, and a new test holds the update to the published one after every element. The laptop guards, Katsura-11 and planted MQ-16, are 1.000× and 1.002×. The adoption rule asks for at most half on both chain rows and no guard slower than 1.02×, so the change is adopted. The pinned guards on the bench host remain. Development figures.

**Measured at:** Zeebra `1844c5e9` against `2e0c4a20` (#1935's build), `m34_matrix` built `--release --features research-sigf4` with thin LTO and 16 codegen units, rustc 1.95.0. Apple M4 Pro, macOS 15.7.3, unpinned, one worker: **development figures**.

**Records:** [`research/1936-pair-update-lcms/`](../../research/1936-pair-update-lcms/README.md).

**Issue:** #1936, part of #1925, after #1935's split ([`1935-f4-remainder-clocks.md`](1935-f4-remainder-clocks.md)).

## 1. What changed

`PairQueue::push_pairs_from_leads` (`src/grobner/pairs.rs`) kept the published criteria B, M and F in their order and changed how each test is computed:

- **One lcm per old element.** One pass over the exponents forms `lcm(LM h, LM g)` for every older `g`, with its degree and a 128-bit support mask, where criterion M used to form it again at every blocking test. Criterion B's two witness lcms and every inserted pair's lcm are the cached ones.
- **Coprimality off the degree.** Two leads are coprime exactly when `deg lcm = deg LM h + deg LM g`, so criteria M and F make no coprimality test.
- **Prefilters.** `a` divides `b` only if `deg a ≤ deg b` and the support of `a` lies inside the support of `b`. The second test runs on masks folded by variable index modulo 128, which is exact at most 128 variables and a necessary condition above that. Each check rejects only when divisibility is impossible, so no answer changes. Criterion B has only the degree prefilter, because a pending pair carries no mask.

## 2. Time

Medians of three interleaved runs. The pair update's time comes from the staged runs (`remainder_stages.pairs_ns`) and the call's from the unstaged ones.

| Row | Pair update before → after (s) | Ratio | Share of call | Call before → after (s) | Ratio |
|---|---|--:|---|---|--:|
| AIR chain 1, BabyBear (314 vars) | 0.684 → 0.262 | **2.61×** | 32.7% → 15.9% | 2.096 → 1.652 | **1.268×** |
| AIR chain 2, BabyBear (612 vars) | 4.971 → 1.852 | **2.68×** | 33.8% → 16.1% | 14.735 → 11.543 | **1.277×** |
| Katsura-11, 2³¹ − 1 | 0.007 → 0.010 | 0.67× | 0.2% → 0.2% | 4.132 → 4.131 | 1.000× |
| planted MQ-16, 2³¹ − 1 | 0.145 → 0.126 | 1.15× | 1.1% → 0.9% | 13.350 → 13.319 | 1.002× |

On Katsura-11 the update is 3 ms slower. Precomputing every lcm costs more there than the old early exits did, but the update is 0.2% of the call and the call is unchanged.

## 3. Counts

| Row | lcms before → after | Full divisibility tests before → after | Coprimality tests before → after | Decided by a prefilter |
|---|---|---|---|--:|
| AIR chain 1 | 8,444,922 → 996,166 | 8,833,230 → 530,785 | 1,975,510 → 0 | 8,302,445 |
| AIR chain 2 | 34,691,051 → 3,980,431 | 36,942,077 → 2,624,543 | 7,926,394 → 0 | 34,317,534 |
| Katsura-11 | 3,462,963 → 144,991 | 3,543,450 → 512,972 | 170,707 → 0 | 3,030,478 |
| planted MQ-16 | 59,402,894 → 846,951 | 63,056,149 → 5,572,586 | 1,275,875 → 0 | 57,483,563 |

On the chain rows the prefilters decide 94% of the divisibility tests, and the full-width lcms fall 8.5–8.7×. Both prefilters reduce the count they target on every row, so neither is removed. The degree check and the mask check are counted together.

## 4. What is left

- **The pinned guards** on the bench host: Katsura-7, Cyclic-5 and Cyclic-7, planted MQ-20 and M40's guard rows at the 1.02× bound.
- **The rest of the update** is now 16% of the chain call. It is criterion B's scan of the whole pending heap and the moves of full-width pairs, which #1938's compact pair (two indices and a degree) addresses.
- **The chain's next terms** in #1935's split are setup (7–12%) and the basis insert (7–12%), beside the reducer search inside symbolic preprocessing, which is #1937's.
