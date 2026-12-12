# The signature-basis elements Eco's reduced basis drops: a census (#1292)

**Verdict:** reference. Eco's dropped-element census, with the blocked-lead question resolved in the [follow-up](blocked-lead-census.md).

**Measured at:** `b0fd8628` (tag `measured/1292-dropped-census`), `examples/sig_f4_study.rs` with
`--release --features research-sigf4-usage,research-sigf4-split` (binary sha256 prefix
`bb38b831c8b416ae`), one worker, on a macOS/arm64 laptop on 2026-11-29. **Every figure is a count**,
so none depends on the machine. No clock is reported. **Evidence:**
[`research/1292-dropped-census/`](../../research/1292-dropped-census/README.md).

## Summary

#1272 found that a third of Eco's coefficient products go to rows that become signature-basis
elements the reduced basis does not keep (`m35-gap-profile.md` §2). This census asks when those
elements arrive and whether the run uses them afterwards. The question behind it is whether a route
could skip building them.

1. **They are not a tail.** Dropped products sit in a band of three middle degrees: 9–11 on Eco-12
   and Eco-13 (76% and 78% of the dropped products) and 10–12 on Eco-14 (73%). Kept elements keep
   arriving for 7–9 degrees after the last degree with more than 1% of the call in dropped
   elements. Stopping early once the polynomial
   basis is complete, #946's mechanism, cannot reach them.
2. **About two thirds of the cost is in elements dominated at birth:** 24.2%, 24.1% and 23.4% of
   the call's products. When such a row stopped reducing, its lead was already a multiple of an
   earlier element's lead. The signature engine could not reduce further because no reducer with
   that lead had a smaller signature. The rest, 11–14% of the call, are dominated 1.9–2.5 batches
   after they arrive.
3. **They are used.** Dropped elements supply 39–42% of the run's reducer rows. Only 33, 41 and 51
   of them are never a reducer (2.3%, 1.2% and 0.7% of the call), and three per row are never
   consulted at all. 94–96% of the rows built from them come after they are dominated.

**Answer to the issue's question, as bounds.**

- **Not building the unused ones:** 0.01% at most. Closed.
- **Not using them as reducers:** at most 2.3%. Closed.
- **The at-birth rows:** about 24% of the call. Saving that needs a reduction past the blocked lead,
  by the element whose lead divides it. That reduction is not signature-safe, so the row would no
  longer record what the engine records today. Keeping the signature engine's zero-row count
  therefore excludes the largest share by construction. Whether these rows would reduce to zero or
  to new leads under plain reduction is not counted here; §4 proposes that count as the next step.

## 1. Method

- **Rows.** Eco-12 and Eco-13 at 2⁶⁴ − 353 (`wide64`), and Eco-14 at 2⁶⁴ − 59 under
  `--live-gib 48 --matrix-side 20000000`, as #1272 ran them, generated with `--generate`. **Each
  reproduces #1272's split record exactly:** the same `basis_m33` digest, the same dropped count
  (1,141; 2,255; 4,608), and the same products on dropped and kept elements to the unit.
- **Instrument.** `sig_f4_study`'s new `dropped_census` section needs both research features. It
  joins #936's usage log (`sigf4::usage`, per element: the batch it arrived in, the batch a lead
  first divided its own, and the rows built from it) to #970's per-element products in the split
  log, by insertion index.
  - **The join is checked.** Its dropped count and dropped products must equal the split log's own
    totals, or the section reports `aligned: false` and no census. All three rows are aligned.
  - **The two logs define "dropped" the same way:** a lead another element divides, with the
    earlier element winning on equal leads. That is exactly the set the reduced basis drops (the
    usage log's own test asserts it).
- **Terms.**
  - *Degree:* the selection degree of the batch an element arrived in.
  - *Dominated at birth:* an earlier element's lead already divided this element's lead when it was
    inserted.
  - *Reducer rows:* reducer rows built from the element over the whole run. They are filed under the
    element's arrival degree, not the degree of the batch that used them.
  - *Consulted:* a reducer, target, pair-partner or rewriter role.

## 2. Totals

Shares are of the call's coefficient products, final interreduction excluded, as in #1272.

| Row | Products | Zero rows | Dropped | at birth | later | Kept | Dropped elements (at birth) | Never a reducer | Never consulted | Reducer rows from dropped | Mean lag, batches |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Eco-12 | 585.6 M | 55.3% | 35.1% | 24.2% | 10.9% | 9.6% | 1,141 (860) | 33 (2.3%) | 3 (0.0%) | 38.8% | 1.93 |
| Eco-13 | 4,320.1 M | 55.9% | 35.2% | 24.1% | 11.1% | 8.9% | 2,255 (1,686) | 41 (1.2%) | 3 (0.0%) | 39.0% | 2.52 |
| Eco-14 | 35,753.0 M | 52.5% | 37.0% | 23.4% | 13.6% | 10.5% | 4,608 (3,395) | 51 (0.7%) | 3 (0.0%) | 41.8% | 2.36 |

The profile is the same at every rung. Three in four dropped elements are dominated at birth, and
that share of the dropped *products* falls slightly with n: 69%, 68%, 63%.

## 3. By degree (Eco-13; Eco-12 and Eco-14 are in `tables.md`)

| Degree | Elements | Dropped (at birth) | Dropped products, of the call | at birth | Share of all dropped products | Reducer rows: dropped / kept |
|--:|--:|--:|--:|--:|--:|--:|
| 4 | 66 | 54 (26) | 0.0% | 0.0% | 0.0% | 25,525 / 860 |
| 5 | 183 | 129 (73) | 0.0% | 0.0% | 0.1% | 8,165 / 9,360 |
| 6 | 404 | 246 (176) | 0.2% | 0.1% | 0.4% | 7,529 / 14,297 |
| 7 | 645 | 363 (300) | 0.7% | 0.7% | 2.1% | 6,353 / 16,581 |
| 8 | 763 | 418 (369) | 2.5% | 2.2% | 7.1% | 5,889 / 12,825 |
| 9 | 675 | 403 (344) | 6.4% | 5.3% | 18.2% | 4,761 / 6,103 |
| 10 | 449 | 358 (239) | 11.0% | 7.8% | 31.2% | 3,762 / 1,245 |
| 11 | 233 | 185 (113) | 10.2% | 6.1% | 29.1% | 1,180 / 480 |
| 12 | 117 | 60 (32) | 3.7% | 1.8% | 10.4% | 264 / 450 |
| 13 | 65 | 13 (2) | 0.4% | 0.1% | 1.1% | 14 / 291 |
| 14–20 | 96 | 5 (0) | 0.1% | 0.0% | 0.3% | 2 / 499 |

**Reading.**

- **The count and the cost do not peak together.** Dropped elements are most numerous at degrees
  7–9 and most expensive at 10–11, where rows are longest.
- **Early dropped elements are the busiest reducers.** The 54 dropped elements of degree 4 supply
  25,525 reducer rows, 30 times what that degree's 12 kept elements supply. Their leads are
  multiples of smaller leads, and the signature engine builds its reducers from them because their
  signatures are small. A plain F4 reducer search could take the dividing element instead.
- **Above degree 12 almost every new element is kept.** The run's last seven degrees add 96
  elements and drop 5.

## 4. What this leaves open

- **Plain reduction of the at-birth rows.** For each row dominated at birth, reduce it on past its
  blocked lead by the dividing element and count the outcome: zero, a new lead, or a lead another
  element already has. If most reach zero, the at-birth band is zero-row work a probabilistic test
  could screen, and the M36 signature package (#1309, #1184) is the route. If most reach new leads,
  it is the signature engine's price for its zero-row count, and only a handover such as grobx's
  after round two removes it, as #1076's carry tried. This needs the reducer rows, so it is an
  engine instrument, not a reading of the existing logs. **Done:**
  [`blocked-lead-census.md`](blocked-lead-census.md). About 2–4% of the call reaches zero, 9–10%
  reaches zero only against earlier remainders, and 11.5–12.3% reaches a lead the run finds about
  two batches later. Neither route removes the band.
- **Chandrasekhar-H and Katsura** were not rerun: #1272 counted 0 and 0.2% dropped products there.

## Instrument retired

The research features this note names (`research-sigf4-split`, `research-sigf4-usage`) left the tree
in #1303. `6f22e1e7` is the last commit that carried them; build from there to rerun a figure that
needs one.
