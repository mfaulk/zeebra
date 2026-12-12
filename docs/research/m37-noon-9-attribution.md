# Noon-9 against Noon-10: where the reversal comes from (#1416)

**Verdict:** reference. Attributes Noon-9 to symbolic preprocessing and motivates the reducer-search follow-up.

**Status:** M37 package C. Attribution only, no source change. Follow-up: #1434.
**Measured at:** Zeebra `41a6f456` (`origin/main`), `sig_f4_study` built with
`--profile release-fat --features research-sigf4`; grobx 0.155.1 at `8005a2a1` through
`tools/external/grobx-driver`, stock and with the #1332 gates patch (identity `8f5391d9…`, a
*modified* build), the two binaries M36 measured with. One worker and one thread everywhere,
2⁶⁴ − 353, 2026-12-01.
**Across profiles:** every clock in §3 is from the `release-fat` build. §4's split of the symbolic
stage is from a second build of the same commit, `--release --features
research-sigf4-split,research-sigf4-usage`, whose instrumentation slows the stage it splits. Only
its counts and its shares within a stage are used. §4's prediction applies such a share to the
timed build's stage clock, and is stated as an upper bound for that reason.
**Clocks are unreserved.** Pinned to CPU 12 with the arms interleaved, load 5–12, other sessions
compiling, 4 minutes of bench time. Read the paired ratios and the shares, not the seconds: the
seconds run about 10% above M36's publication-mode read of the same binaries.
**Data:** [`research/1416-noon-9/`](../../research/1416-noon-9/README.md);
`summarize.py` there prints the counts and medians the tables are built from.

## 1. Result

1. **The reversal between the rungs is grobx's route, not Zeebra's.** Zeebra runs the signature
   engine on both rungs with no fallback. grobx runs its signature engine through Noon-9 and
   leaves it after one round on Noon-10, for a plain F4 run that does 22× the row operations of
   Zeebra's signature run.
2. **Noon-9 is the like-for-like row, and there Zeebra's signature engine is 1.87× slower at the
   same work.** Matrix rows, matrix entries, pairs considered and matrix sizes agree with grobx's
   to within 0.3%. No fixed cost is involved: Zeebra's time per coefficient product is no lower on
   Noon-10.
3. **The gap is a stage: symbolic preprocessing is 63% of it**, pair bookkeeping 22%, final
   interreduction 16%, elimination 5%.
4. **One part of that stage is removable: the reducer search.** It scans the basis linearly, 1,077
   lead masks per lookup on Noon-9 and 3,117 on Noon-10, and is 38% and 47% of the symbolic stage.
   Removing all of it would bring Noon-9 from 1.87 to about 1.58, not to parity.

So the M37 plan's bet B2, that Noon-9 has one cause, does not hold. The route is right, nothing is
amortized, and the largest single piece is about a third of the gap.

## 2. Routes

| Rung | Zeebra (`f4_signature`) | grobx default and gated |
|---|---|---|
| Noon-9 | `SignatureRoute::Signature`, serial cascade, no limit reached | signature run to the end, 16 rounds, every handover test `stay` |
| Noon-10 | `SignatureRoute::Signature`, serial cascade, no limit reached | signature run for 1 round, then `handover`, then a plain run of 28 rounds |

- **Zeebra.** The rule reads 9 or 10 variables, cubic generators, grevlex; no `ShippingReason`
  applies. Noon-10's largest batch is 526,074 × 563,373 against the signature engine's 2,000,000
  row limit, so the fallback #1186 reordered is not reached. Noon-11 is where it is (#1386).
- **grobx.** Its pair-work test reads a round whose update would form 1,000 S-pairs or more, and
  hands over when those pairs reach the entries the round subtracted (`f4.rs`, `pair-work-ratio.1`
  and `.2`). Noon-10's first round makes 37 elements: 1,036 pairs against 495 entries subtracted.
  Noon-9's first round makes 29 elements, under the 1,000-pair floor, and every later round
  subtracts more than it pairs (1,547 against 1,905 at round 3).
- **The routes not taken.** Zeebra's conventional F4 stops on `TooManyColumns` at 200,000 on both
  rungs, after 7.0 s and 13 batches on Noon-9 (24,306 zero rows of 28,822 pairs reduced). grobx
  with `signatures: false` finishes Noon-9 in 3.6 s, and 4.8 s gated (one unpinned run each),
  against 0.71 s on its signature route: 364,734,341 entries subtracted against 20,717,693.

## 3. Counts and clocks

Counts are deterministic. Clocks are medians of 5 paired runs on Noon-9 and 2 on Noon-10.

| | Noon-9, Zeebra | Noon-9, grobx | Noon-10, Zeebra | Noon-10, grobx (plain run) |
|---|---:|---:|---:|---:|
| Rounds | 17 | 16 | 19 | 1 + 28 |
| Rows reduced (targets; pairs) | 4,419 | 4,429 | 11,966 | 91,923 |
| Matrix rows, summed | 375,001 | 374,981 | 1,725,276 | 5,451,645 |
| Matrix entries, summed | 12,292,535 | 12,301,977 | 78,700,851 | 339,084,951 |
| Largest matrix | 110,547 × 123,343 | 110,562 × 123,358 | 526,074 × 563,373 | 1,058,493 × 1,107,015 |
| Zero reductions | 683 | 756 | 1,623 | 80,713 (81,660 gated) |
| Row operations (products; `subtracted`) | 17,448,049 | 20,717,693 (19,477,488 gated) | 128,471,069 | 2,866,177,141 (4,624,740,095 gated) |
| Pairs considered | 6,976,980 | 6,976,980 | 53,483,653 | — |
| Interreduction row operations | 5,858,777 | 5,864,564 | 57,053,870 | 8,052 |
| Call | 1.34 s | 0.71 s (0.69 s gated) | 10.75 s | 23.19 s (32.44 s gated) |
| Zeebra ÷ grobx, paired | | 1.87 (1.91 gated) | | 0.46 (0.33 gated) |

M36 read 1.86 and 1.92 on Noon-9 and 0.49 and 0.35 on Noon-10 in publication mode, so the paired
ratios carry over.

**Noon-9 by stage.** grobx's per-round clocks are grouped as Zeebra's stage clocks group the same
work; its `text` is the rendering of the basis, which is inside its timed call.

| Stage | Zeebra | grobx default | Difference | Share of the gap |
|---|---:|---:|---:|---:|
| Symbolic preprocessing | 0.580 s | 0.197 s | 0.383 s | 63% |
| Pairs (bookkeeping; `select` + `update`) | 0.311 s | 0.176 s | 0.135 s | 22% |
| Elimination | 0.207 s | 0.179 s | 0.028 s | 5% |
| Final interreduction | 0.161 s | 0.064 s | 0.097 s | 16% |
| Output and the rest (polynomials; text) | 0.054 s | 0.087 s | −0.033 s | −5% |
| Total | 1.316 s | 0.706 s | 0.610 s | |

- Symbolic preprocessing costs Zeebra 47 ns per matrix entry and grobx 16 ns. Elimination costs
  11.9 ns and 8.6 ns per row operation.
- Interreduction does the same 5.86 M row operations in both. In the split build the
  minimal-basis selection is 39% of Zeebra's stage.
- Bookkeeping makes 238,590,231 mask tests for 6,808,850 syzygy-criterion queries at pair
  creation.

**No fixed cost.** Zeebra's stage shares on Noon-10 are 53% symbolic, 22% bookkeeping, 13%
elimination, 10% interreduction and 3% the rest, against 44%, 24%, 16%, 12% and 4% on Noon-9.
Time per coefficient product is 77 ns on Noon-9 and 84 ns on Noon-10. A cost Noon-10 amortized
would make the second number smaller.

## 4. Inside the symbolic stage

Shares of the stage in the split build, with the counts that build keeps.

| | Noon-9 | Noon-10 |
|---|---:|---:|
| Reducer search | 37.7% | 47.5% |
| Monomial products | 21.9% | 17.3% |
| Interning (`MonomialTable::find_or_insert`) | 23.6% | 24.5% |
| Column sort | 11.3% | 7.5% |
| Terms multiplied and interned | 11,921,953 | 76,987,541 |
| Reducer lookups | 533,195 | 2,237,515 |
| Lead masks scanned | 574,541,119 | 6,976,115,664 |
| Masks per lookup | 1,077 | 3,117 |
| Signature basis at the end | 3,736 | 10,343 |

**Correction (#1576).** The split build of this read fed its product buffer through an iterator
the shipping path does not have, which inflated the products share. With that removed, a laptop
re-read moves products down by 1.3 points on Noon-9 and 3.1 on Noon-10 and every other part by at
most 2.1; the reducer search moves up. The table above is the original read and was not re-taken
on the bench host. This section's conclusion is unchanged
([`split-instrument-per-row-vector.md`](split-instrument-per-row-vector.md) §3).

`least_ratio` (`src/grobner/sigf4/engine.rs`) finds a column's reducer by testing the lead mask of
every basis element added since the column's cached scan. The scan is 33× the elimination's
coefficient products on Noon-9 and 54× on Noon-10, and it grows with the basis, which is why its
share rises with the rung. M32 left a divisibility index out of the design on purpose
([`m32-parallel-symbolic.md`](m32-parallel-symbolic.md) §2, H3), pending a row where the search
dominated. Noon is that row.

**Predicted effect of an index.** At most 38% of 0.580 s, 0.22 s, on Noon-9: 1.87 to about 1.58
against grobx's default. At most 47% of 5.68 s, 2.7 s of 10.75 s, on Noon-10. Both are upper
bounds, because the split build clocks each lookup. The CPU review's profile agrees in size:
`Engine::reducer` is 12.6% of the process's cycles on `noon-9@m31`, about 20% of the call
([`cpu-performance-review.md`](cpu-performance-review.md) §4.1).

The rest of the stage is monomial products and interning, 46% and 42% of it, which #1411 and
#1410 already own.

## 5. What this decides

| Question (#1416) | Answer |
|---|---|
| Route choice | No, on Zeebra's side. The rungs differ because grobx hands over on Noon-10 |
| A fixed cost Noon-10 amortizes | No |
| A stage | Yes: symbolic preprocessing, 63% of the gap, then pair bookkeeping and interreduction |
| Removable | In part. The reducer search (#1434) is at most 0.22 s of the 0.61 s |

- **Noon-10's 0.46 is not a margin to count on.** It is the cost of grobx's plain run. If grobx
  stayed on its signature engine there, the Noon-9 ratio is the better guide to what Noon-10
  would read. That was not measured: the driver exposes no handover switch.
- **E64 on Noon-9 needs more than the index.** Parity needs 0.61 s. The index removes at most
  0.22 s. Monomial products and interning cost 0.26 s in all, which #1410 and #1411 can shrink but
  not remove. Bookkeeping and interreduction are 0.23 s behind grobx between them, with no issue
  yet.

## 6. Limits

- One prime, 2⁶⁴ − 353. M36 read the same reversal at Goldilocks and 2³¹ − 1; the counts were not
  repeated there.
- Clocks are unreserved and pinned, so only ratios and shares are stated as findings.
- The conventional route was not run to completion on Zeebra's side: it stops on its default
  column limit on both rungs, and no raised-limit read was taken.
- grobx reports no reducer-search count, so §4 is one-sided.

## Instrument retired

The research features this note names (`research-sigf4-split`, `research-sigf4-usage`) left the tree
in #1303. `6f22e1e7` is the last commit that carried them; build from there to rerun a figure that
needs one.
