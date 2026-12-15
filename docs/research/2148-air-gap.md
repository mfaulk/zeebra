# #2148: where the AIR chain call goes, by mechanism, and which wide-N build to take first

**Verdict:** reference: build the pair update on sparse leads first (the pair-update slice of #1939), then the term-order work of #1941 with #2177; defer #1955, reject #1938 as a time or memory build, and close what is left of #1916 into those. A phase-marked profile charges every sample of the call to a stage clock and a mechanism. The pair update forms a full-width lcm with every older lead at every insert. That is 1.0 and 4.0 million lcms for 9,230 and 18,786 stored pairs. With the criteria that walk the same exponent vectors it takes 26% of chain 1's call and 48% of chain 2's. Sorting terms whose order is already known takes another 32% and 23%: the generators in setup, and each new row after a round trip through a hash map. Elimination is 0.7–1.4%. Removing the pair update alone bounds the call at 1.36× and 1.91×. Together with the sorts and the round trip, the bound is 4.7× and 6.1×.

**Status:** M44 package D, 2026-12-15. Laptop-class evidence taken on the bench host without a reservation: **development figures**. Shares are the result; seconds are context.

**Measured at:** Zeebra `b7ed49be` (`main`). `m34_matrix` was built `--release --locked`, and a copy with phase marks (`research/2148-air-gap/mark.py`) was built with line tables. grobx 0.202.1 at `0ac297af` was run through #1909's probe. Threadripper PRO 5995WX, taskset to CPUs 56–63, beside other sessions' builds at load average 15–85. rustc 1.99.1.

**Records:** [`research/2148-air-gap/`](../../research/2148-air-gap/README.md).

**Issue:** #2148, M44 package D (#2144). It extends [`m43-c-throughput.md`](m43-c-throughput.md) and [`1909-air-chain-attribution.md`](1909-air-chain-attribution.md). It ranks #1916, #1938, #1939, #1941 and #1955, and files #2177.

## 1. Method

- **Rows:** `poseidon2-air-chain-1@babybear` and `-2@babybear` (314 and 612 variables), task `T-GB`. They are run under `--engine adaptive`, which routes to conventional F4 (`Shipping(SparseCubic)`) at every count. The kept catalog records are the inputs. Every Zeebra attempt returned basis `4e12d9b7…` or `fb8d35ab…`, the digests #1909 matched against grobx.
- **grobx, two arms:** *default* (`echelon` and `signatures` on, as the driver runs it) and *plain F4* (both off), each with `exact_reduction`. Both read the same generators the driver receives.
- **Stage clocks:** `--stages`, three attempts a cell at 1 and 8 workers, interleaved with the unstaged call.
- **Phase-marked profile:** a scratch copy stamps `CLOCK_MONOTONIC` at every stage-clock boundary of conventional F4 (#1935's boundaries, 16 sites). `perf record -k mono -e cycles:u` samples the same call. Each sample is charged to the phase open at its time and to a symbol class: comparisons (`MonomialOrder::cmp`, out of line), copies (`memmove`), zeroing, allocation, hashing, `memcmp`, or the inlined body of the function sampled. The host allows no call stacks (`perf_event_paranoid` 2), and the phase join stands in for them. Two profiles of chain 1 and one of chain 2, at one worker.
- **Reconciliation:** the marked span is 95.6–97.9% of the call the reply reports; the rest is dispatch before F4's setup. On each profile the phases' marked time and their sample counts agree within 0.2 points, and the phase shares match the unmarked `--stages` shares within the load's spread (§2).

## 2. The call, against grobx

Interleaved repetitions. Seconds are medians of three; ratios are medians of the per-repetition ratios, with their range. These were taken at load average 70–80 and are about 2.3 times the quiet figures. The two engines' times rose together, so the quotients are the read.

| Row | Workers | Zeebra (s) | grobx plain (s) | grobx default (s) | Zeebra ÷ plain | Zeebra ÷ default |
|---|--:|--:|--:|--:|--:|--:|
| chain 1 | 1 | 4.89 | 0.125 | 0.305 | 38 (18–39) | 17.0 (16.0–17.8) |
| chain 1 | 8 | 4.63 | 0.201 | 0.482 | 23 (23–34) | 10.8 (8.1–16.0) |
| chain 2 | 1 | 24.4 | 0.419 | 0.933 | 58 (57–62) | 28.2 (23.2–28.2) |
| chain 2 | 8 | 25.5 | 0.481 | 0.674 | 53 (42–58) | 32.7 (17.2–37.9) |

- **Against grobx default the M43 read stands:** 17.0 and 28.2 here, 16.9 and 29.9 in M43 C at one worker.
- **Against grobx plain F4 the gap is twice as large.** Plain F4 is grobx's fastest arm on this family, 2.2–2.4 times faster than its default. Read at lower load earlier in the session, plain F4 took 0.051 s and 0.162 s and default 0.125 s and 0.379 s. Zeebra's unstaged call then took 2.24 s and 10.46 s (`staged.md`).
- **Workers do nothing for Zeebra.** The 8-worker call is within noise of the one-worker call, and the stage shares do not move (`staged.md`). The only stage with a team, symbolic preprocessing, is 8–11% of the call.
- **Peak RSS** is 2.52 GB and 9.39 GB, including the harness's parsed record.

## 3. Where the call goes

Share of the call by mechanism at one worker. Each column sums to 100%. Chain 1 is the mean of two profiles; their spread is in `buckets.md` and is at most ±3 points.

| Mechanism | Phase | chain 1 | chain 2 |
|---|---|--:|--:|
| **A.** A full-width lcm with every older lead, stored to scratch (`lcm_with_support`, its `memmove` and `memset`) | pairs | 18.9% | 28.7% |
| **B.** Criterion B against every pending pair (a full-width `divides` on the stored lcm, the `removed` set probe) | pairs | 5.1% | 13.3% |
| **C.** Product and chain criteria at selection (`discards`: a full-width test per lead) | criteria | 2.4% | 5.7% |
| Selection (heap pops moving 3-monomial pairs) | selection | 0.8% | 0.5% |
| **E.** Sorting the generators' terms (`MonicBasis::new`: `cmp` 51%, moves 38%) | setup | 15.5% | 10.6% |
| Setup, the rest (the 314 / 612 initial pair updates, normalization) | setup | 2.0% | 2.1% |
| **G.** A new row to a hash-map polynomial (`sparse_row_polynomial`: hashing 45%, moves 25%) | extraction | 13.6% | 10.0% |
| **F.** Re-sorting that row into the monic basis (`MonicBasis::push`: `cmp` 51%, moves 43–48%) | update | 16.5% | 12.3% |
| **H.** Symbolic preprocessing (`close_over_rows` 49–62%, key `memcmp`, the reducer search 6–7%) | symbolic | 11.9% | 9.4% |
| **I.** Interreduction (`cmp` 73–84%) | interreduction | 8.2% | 4.3% |
| Construction, elimination, other | | 5.1% | 3.0% |

Three mechanisms walk or move whole `[u32; N]` vectors where the information is three or six numbers:

- **The pair update forms 99% of its lcms for nothing.** It forms 996,166 lcms on chain 1 and 3,980,431 on chain 2. That is one per older lead per insert: 1,412 and 2,822 inserts, quadratic in the basis. It stores 9,230 and 18,786 of the pairs. Each lcm writes 4N bytes: 1.25 GB and 9.7 GB of scratch over the call. A lead here has at most three nonzero exponents, and an lcm of two leads at most six (#1939's census, [`f4-exponent-width.md`](f4-exponent-width.md)). Criterion B then reads the full stored lcm of every pending pair at every insert, and the chain criterion walks every lead. From chain 1 to chain 2 these three grow from 26% to 48% of the call: the count grows with the square of the basis and the width doubles.
- **Two sorts reproduce orders that are already known.** Setup sorts 130,243 and 260,455 generator terms. Each comparison sums 2N exponents for the degrees before it compares any, and each swap moves a 4N + 4-byte term. After elimination a new row's entries are in column order, and the columns descend under the order (`macaulay.rs`). The row is still put through a hash map keyed by full monomials (G), collected and sorted again (F): 186,033 and 383,327 terms. G and F together are 30% and 22% of the call.
- **Interreduction is comparisons**, `cmp` scans over hash-map polynomials. Its share falls with height.

### Counts (always-on and `--divmask` counters)

| | chain 1 | chain 2 |
|---|--:|--:|
| Batches; pairs reduced; reductions to zero | 49; 1,217; 120 | 97; 2,448; 240 |
| Elements inserted (generators + new) | 1,412 | 2,822 |
| Generator terms sorted in setup; new-row terms sorted on insert | 130,243; 186,033 | 260,455; 383,327 |
| Pair candidates (lcms formed); pairs stored; reduced | 996,166; 9,230; 1,217 | 3,980,431; 18,786; 2,448 |
| Pair-update divisibility tests, full width; decided by degree or mask first | 530,785; 8,302,445 | 2,624,543; 34,317,534 |
| Reducer-search tests; decided by the folded support mask | 17,148,562; 99.1% | 72,345,703; 99.2% |
| Normalizations: generators; pivot inversions | 314; 1,058 | 612; 2,152 |
| Largest matrix; initial nonzeros, all batches | 4,416 × 6,547; 539,516 | 4,416 × 13,093; 1,091,707 |
| Work before batch one (setup), share of the call | 17.5% | 12.7% |

**Not available as counters:** distinct monomials per batch (#1942 counted 24,630 and 50,500 batch keys at `fa68499c`, [`f4-hash-reuse.md`](f4-hash-reuse.md)), the number of sort calls and comparisons, and bytes copied. The profile's copy class stands in for bytes copied. The lcm scratch volume above is arithmetic on the counters.

## 4. The candidates, bounded

An upper bound removes every sample of the mechanisms a candidate acts on: speed-up ≤ 1 / (1 − share). Seconds are that share of the lower-load unstaged call, 2.24 s and 10.46 s.

| Rank | Candidate | Acts on | chain 1 | chain 2 | Bound at 1 worker | At 8 / 32 workers |
|--:|---|---|--:|--:|---|---|
| 1 | **#1939, pair-update slice:** leads and pair lcms as support lists (≤ 6 slots), the full lcm formed only for a stored pair | A + B + C | 26.4% (0.59 s) | 47.7% (4.99 s) | 1.36×, 1.91× | same |
| 2 | **#1941 with #2177:** insert rows in column order without a sort; index sorts on a cached degree for setup and interreduction | F + E + I's `cmp` | 38.8% (0.87 s) | 26.0% (2.72 s) | 1.63×, 1.35× | same |
| 3 | **#1955:** the pair update on a team against a frozen basis | A + B, × (1 − 1/W) | 0 | 0 | 1.00× | 8: 1.27×, 1.58×; 32: 1.30×, 1.68× |
| 4 | **#1938:** compact pairs | selection, and B's bytes at most | ≤ 5.9% (0.13 s) | ≤ 13.8% (1.44 s) | ≤ 1.06×, ≤ 1.16× | same |
| 5 | **#1916, what remains:** symbolic preprocessing | H | ≤ 11.9% (0.27 s) | ≤ 9.4% (0.98 s) | ≤ 1.14×, ≤ 1.10× | same |

- **#1939's slice leads on the larger row, and the lead grows with height.** It touches only the pair queue's private representation, not `Monomial<N>`. Like #1937's mask, it can be installed only above 32 variables, so narrow rows keep today's path. The rest of #1939 (sparse terms engine-wide) bounds at nearly the whole call, but it is the largest and riskiest build. Grobx's plain F4 at 1.7–2.6% of Zeebra's call is the floor it aims at. It should follow, not lead.
- **#1941 leads on chain 1.** #2177 is its cheapest part: F needs no sort at all, and G's hash map is only needed for the returned basis. #2177 alone bounds at 30.1% and 22.3% (1.43×, 1.29×). A degree cached beside each term and an index sort take the rest, E and I. #317 rejected a cached degree in the public type on narrow rows. This one lives in F4's internal storage and acts at N ≥ 300, where each comparison reads 2N exponents before it compares.
- **#1955 is voided by rank 1.** It parallelizes A and B, which rank 1 removes, and it gives nothing at one worker. A is memory-bound scratch writes, so the team bound is optimistic on a loaded host. Revisit only if the pair update is still 10% or more of a 32-worker call after rank 1 (its own gate).
- **#1938's premise does not hold here.** Pair records are 9,230 × 3.8 KB = 35 MB of 2.52 GB peak on chain 1, and 139 MB of 9.39 GB on chain 2. Its gate, chain 1's peak halved, cannot be met by the pairs. Peak memory is term storage at 4N bytes a monomial, which only #1939 reduces. Without a stored lcm, criterion B would have to re-derive it at full width, so the time bound is optimistic too.
- **#1916** has done its part: the reducer search is 0.6–0.8% of the call after #1937. Step 4, the pair update and the sorts, is ranks 1 and 2. What remains in symbolic preprocessing is monomial products and hash-key compares at full width, which #1939 addresses.
- **Combined ceiling.** Ranks 1 and 2 with G remove 78.8% and 83.7%: 4.7× and 6.1× on the call. Against grobx default that would be about 3.6 and 4.6, inside the plan's ≤ 5× stretch. Against plain F4 it would be about 8 and 9.5. Each bound is an upper bound. Test each change alone before combining them (plan §3 D).

## 5. Rejected work, checked

- **#1942** (run-wide interned ids) was rejected at its count gate: 43.5% of hash calls re-seen, against 50% ([`f4-hash-reuse.md`](f4-hash-reuse.md)). Nothing here revives it. #2177 removes the per-row hash map instead of interning its keys, and rank 1 never hashes.
- **#268**'s rejections hold. Packed interner keys missed the peak-RSS bar on the H6 corpus ([`monomial-representation.md`](monomial-representation.md)). The divisor index and the support mask lost at small N, where symbolic was 2–15% of a run. Rank 1 is neither: it is a sparse encoding inside the pair queue, gated above 32 variables, on rows where the pair update is a quarter to a half of the call.
- **#1411**'s vectorized full-width divisibility test stays the narrow-row path. The narrow-row guards of #1916 and #1939 (Katsura-11, Cyclic-7, planted MQ-16 within 1.02×) apply to every rank.

## 6. Limits

- Development figures: an unreserved host at load average 15–85. Pair-update shares move with load (chain 1: 21–27%), since that phase is memory-bound. The ranking does not change across the two chain 1 profiles.
- One worker for the profiles. 8 workers for the stage shares and the call. 32 workers was not read; M43 C read it as 1.00 of one worker.
- Height 3 and above were not run. The trend from height 1 to 2 (pairs 26% → 48%, sorts 32% → 23%) is the evidence that rank 1's lead grows.
- No call stacks. A sample's mechanism comes from its own symbol within the open phase. `memmove` in the pairs phase is charged to the lcm scratch: by volume, pair records are 3% of those bytes.
- grobx's times are the probe's clock around `groebner`, not the driver's `solve_ns`. The default-arm ratios agree with M43 C's driver read.
