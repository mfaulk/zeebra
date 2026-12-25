# Stopping once the minimal leads are pairwise coprime (#1538)

**Verdict:** rejected as a default: `coprime_stop` stays opt-in after M45's pinned read ([`m45-s-signature.md`](m45-s-signature.md) §4; final table in [`m45-s-combined.md`](m45-s-combined.md) §5). Blocking row: against Z0 only, BabyBear Chandrasekhar-H 13 at one worker, 1.026, and Katsura-12 at 8, 1.023. When written: Exact and as large as #946 counted; a pinned bench-host read decides the default

**Status:** laptop prototype, 2026-12-09. `SignatureTuning::coprime_stop`, off at every preset.
With it on, the basis digest is unchanged on all 14 rows. The stop fires on all 8 planted
overdetermined rows and on none of the 6 controls. The elimination products it removes match #946's
census to the tenth of a percent, and the check costs exactly the products the census counted.
**Measured at:** `8028075b`, `sig_f4_study --release --features research-sigf4`, one worker, macOS
arm64 laptop, unpinned. Products are deterministic counts. Clocks are development figures.
**Evidence:** [`research/1538-coprime-stop/`](../../research/1538-coprime-stop/README.md).

## 1. What the switch does

After a batch finishes a signature degree and more work is queued, the engine checks whether a lead
that no earlier lead divides has arrived since the last check. Only such a lead can change the
minimal leads. If one has, the engine scans the leads in the order, smallest first, keeping the
minimal ones. It gives up at the first minimal lead that shares a variable with another, so it
keeps at most one lead per variable. If the scan finishes, every input is top-reduced by the elements
at those leads. The reducer chosen is #946's: among the elements that divide, the one with the
fewest terms. If every input reduces to zero, the loop ends and the usual interreduction runs.

Why it is sound, with no signature argument
([census §5](sigf4-early-stop-census.md#5-the-case-that-pays-pairwise-coprime-leads)):

1. Pairwise coprime leads make those elements a Gröbner basis of the ideal they generate, by the
   product criterion.
2. The elements lie in the input ideal, and inputs that reduce to zero put it inside theirs.
3. So the engine's whole basis is a Gröbner basis of the input ideal, and interreduction returns
   the unique reduced basis.

The check stops reducing, and does not stop the run, once it would spend more products than
elimination has so far. Its products are reported in `coprime_stop_products`, apart from
`coefficient_products`.

## 2. Counts and development clocks

"Products" means elimination's `coefficient_products`. "Saved" is `1 − (on + check) / off`.
"Fired (n)" says whether the stop fired, and n counts the checks that got past the lead scan to
the reduction. Clocks are the median `call_ns` of three runs, off and on interleaved.

| Row | Field | Batches off/on | Products off | Products on | Check | Saved | Digest equal | Fired (n) | Call off ms | Call on ms | Off ÷ on |
|---|---|--:|--:|--:|--:|--:|---|---|--:|--:|--:|
| planted 10×20 | GF(32003) | 4/3 | 6,201,053 | 5,024,804 | 5,500 | 18.9% | yes | yes (1) | 8.0 | 10.5 | 0.76 |
| planted 11×22 | GF(32003) | 4/3 | 19,665,601 | 12,381,103 | 7,744 | 37.0% | yes | yes (1) | 29.8 | 19.9 | 1.49 |
| planted 12×24 | GF(32003) | 4/3 | 67,308,406 | 28,943,295 | 10,608 | 57.0% | yes | yes (1) | 66.1 | 37.7 | 1.75 |
| planted 12×24 | GF(31) | 4/3 | 63,006,844 | 27,133,357 | 10,062 | 56.9% | yes | yes (1) | 90.7 | 37.3 | 2.43 |
| planted 13×26 | GF(32003) | 4/3 | 228,096,688 | 61,983,656 | 14,196 | 72.8% | yes | yes (1) | 218.2 | 59.2 | 3.68 |
| planted 14×28 | GF(32003) | 5/4 | 727,886,176 | 727,391,867 | 18,620 | 0.1% | yes | yes (1) | 1,222.9 | 1,163.4 | 1.05 |
| planted 15×30 | GF(32003) | 5/4 | 2,140,333,822 | 2,125,660,650 | 24,000 | 0.7% | yes | yes (1) | 3,573.3 | 3,575.4 | 1.00 |
| planted 16×29 | GF(31) | 5/4 | 10,228,240,148 | 7,069,476,887 | 26,393 | 30.9% | yes | yes (1) | 16,629.6 | 10,821.0 | 1.54 |
| Katsura-9 | GF(32003) | 9/9 | 3,749,641 | 3,749,641 | 0 | 0 | yes | no (1) | 10.4 | 10.4 | 1.00 |
| Katsura-10 | GF(32003) | 10/10 | 26,461,326 | 26,461,326 | 0 | 0 | yes | no (1) | 36.1 | 35.4 | 1.02 |
| Eco-10 | GF(32003) | 19/19 | 9,511,520 | 9,511,520 | 0 | 0 | yes | no (2) | 26.9 | 26.4 | 1.02 |
| Eco-11 | GF(32003) | 22/22 | 74,339,065 | 74,339,065 | 0 | 0 | yes | no (2) | 130.8 | 124.8 | 1.05 |
| square dense 10×10 | GF(32003) | 10/10 | 270,050,314 | 270,050,314 | 0 | 0 | yes | no (0) | 243.5 | 288.2 | 0.85 |
| square dense 11×11 | GF(32003) | 11/11 | 1,744,752,119 | 1,744,752,119 | 0 | 0 | yes | no (0) | 2,964.5 | 3,088.9 | 0.96 |

Planted rows are `mq-dense-N-s1 --generate --m M`, the generator of #946's and #1030's rows. Square
dense rows are the same generator with `m = n`.

- **The counts are the census's.** The saved shares (18.9%, 37.0%, 57.0%, 56.9%, 72.8%, 0.1%,
  0.7%) and check costs (5,500 to 24,000 products) equal
  [the census §5 table](sigf4-early-stop-census.md#5-the-case-that-pays-pairwise-coprime-leads).
  At 16×29 over GF(31), the stop removes the degree-6 round, 30.9% of the products, for the 26,393
  products of
  [the M4GB reference §10.2](m4gb-m5gb-reference.md#102-zeebras-work-by-round-item-1). The run
  then ends at the round where M4GB ends.
- **The check fires once, at the right degree, on every planted row.** It never stops a control.
  On Katsura and Eco the minimal leads after the first batch are briefly pairwise coprime, so one
  or two checks reach the reduction. Each fails on the first input's lead at zero products. On
  square dense MQ, no check gets past the lead scan.
- **Clocks follow the products where the products move.** On the planted rows with a tail, off ÷ on
  is 1.49–3.68, and 1.54 at 16×29. The 10×20 row (8 ms) and the square-dense controls are noise. In
  a ten-run repeat of square dense 10×10, the minima were 240 ms off and 243 ms on, and the medians
  287 and 308 ms with the ranges overlapping. Nothing there runs past the lead scan, which sorts
  the leads once per degree that adds a new one.

## 3. What is left for the bench host

- A pinned read on the M35 panel's `mq-dense-*` rows (`mq-dense-15-s15`, `mq-dense-18-s18`), with
  Katsura, Eco and square dense MQ as controls. On those controls the lead scan is the only added
  work, and it should be below the clock's resolution.
- Whether to turn it on by default, under `GradedEngine::Adaptive` too, once M42 package A's
  baseline is frozen.
- Above one worker the stop is the same loop decision. The parallel runs here were not timed.

**Measured:** every count, and the development clocks. **Inferred:** that the square-dense clock
difference is noise, from the repeat's spread and from the check never reaching a reduction.
