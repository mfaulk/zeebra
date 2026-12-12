# Eco's rows dominated at birth, reduced past their blocked lead (#1292)

**Verdict:** rejected. Reducing past the blocked lead does not expose enough zeros to justify this zero-test route.

**Measured at:** `b1911718` (tag `measured/1292-blocked-lead`), `examples/sig_f4_study.rs` with
`--release --features research-sigf4-usage,research-sigf4-split` and `--past-lead 100000000000`
(binary sha256 prefix `8eb84a8761d5c50b`), rustc 1.95.0, one worker, on a macOS/arm64 laptop on
2026-12-03. **Every figure is a count**, so none depends on the machine. No clock is reported.
**Evidence:** [`research/1292-blocked-lead/`](../../research/1292-blocked-lead/README.md).

## Summary

The dropped-element census ([`dropped-element-census.md`](dropped-element-census.md) §4) left one
question open. About 24% of Eco's coefficient products go to rows that stop at a lead an earlier
element's lead already divides. No reducer with a smaller signature has that lead. What would plain
reduction past that lead make of them? Mostly zero would point to a zero test (#1309, #1184). Mostly
new leads would make them the signature engine's price, which only a handover removes.

1. **Neither, and the zero part is the smaller.** Of the 24% of the call, about 2–4% reduce to zero by the
   elements alone and about 9–10% reduce to zero only once earlier rows' remainders may reduce too. The
   other 11.5–12.3% reach a lead nothing available divides.

   | Row | At birth | Zero | Zero with earlier remainders | New lead |
   |---|--:|--:|--:|--:|
   | Eco-12 | 24.2% (860 rows) | 3.7% (277) | 9.1% (165) | 11.5% (418) |
   | Eco-13 | 24.1% (1,686) | 2.6% (501) | 10.0% (355) | 11.5% (830) |
   | Eco-14 | 23.4% (3,395) | 1.9% (898) | 9.2% (773) | 12.3% (1,724) |

   Shares are of the call's coefficient products, as the engine spent them on those rows.
2. **The new leads are ones the engine finds later.** 96–98% of them equal the lead of an element
   the run makes later, and 67–71% are minimal leads of the final basis. Plain reduction reaches them
   2.0–2.3 batches early. These rows are the signature engine reaching leads late, not extra work
   that no route needs.
3. **The rows that are zero by the elements alone are the busiest reducers.** They supply 18%, 17%
   and 16% of all the run's reducer rows. At degree 4 on Eco-12, 8 of them supply 8,460. They are
   signature-safe multiples of elements whose own multiples would have a larger signature. Screening
   them out as zero rows takes those reducers away.
4. **Proving zero by plain reduction is not cheap.** Top-reduction past the lead, by the fewest-terms
   divisor, takes 27%, 38% and 49% of the call's products over the three rows. That is more than
   the engine spent on the rows themselves. The redundant class alone takes 16–28%. A product here
   is not one of the engine's matrix products, so this is a scale, not a price.

**Answer to the issue's question.** No route found. The largest piece a zero test could reach is the
2–4% of the call that reduces to zero by the elements alone. Those rows supply a sixth of the run's
reducer rows, and a test inside the signature engine would have to keep them as reducers anyway.
The 9–10% that are redundant are zero only against remainders the signature engine never holds, so
they are a plain-F4 notion. The new-lead half is the price of signature order, and the handover
that would avoid it was rejected at both field sizes (#1324 at 2³¹ − 1, #1417 at 2⁶⁴ − 59). Together
with the dropped-element census's bounds on the rest, every part of the issue's third of the products
now has a reading, and none leaves a route to prototype.

## 1. Method

- **Rows.** Eco-12 and Eco-13 at 2⁶⁴ − 353 (`wide64`). Eco-14 at 2⁶⁴ − 59 under `--live-gib 48
  --matrix-side 20000000`. The rows and options are the dropped-element census's. **Each reproduces
  that census exactly:** the same `basis_m33` digest (`d4afa8a5`, `31b6887b`, `4de99ed7`), the same
  call, the same at-birth count, and the same products on those rows to the unit. `census.py tables`
  asserts the last two against the run's own `dropped_census`.
- **The rows.** An element is *at birth* if a lead dominated it by the end of the batch that made it
  (`ElementUse::dominated_from == born`, the dropped-element census's definition). That includes
  domination by a sibling inserted later in the same batch.
- **Instrument.** `sigf4::past_lead` runs after the solve and reads only the finished elements, so
  the run is unchanged (its test compares the basis with and without the census). Rows are taken
  batch by batch, smallest lead first. Each row is top-reduced, regardless of signature, by every
  element of its own batch or an earlier one, the divisor with the fewest terms each time. Between
  equal leads only the earlier element reduces the later one.
  - **Zero:** the remainder is zero.
  - **Zero with earlier remainders** (`redundant` in the records): otherwise the remainder is
    reduced again with the nonzero remainders of the rows before it also admitted, and reaches zero.
  - **New lead:** neither reaches zero. Its lead is then compared with every later element's: equal to one
    (*repeated*), equal to a final minimal lead (*essential*), and the number of batches until the
    run has an element whose lead divides it (*ahead*; always at least 1).
- **Limits of the reading.** Top-reduction by a set that is not yet a Gröbner basis is not confluent,
  so a different divisor choice could move rows between the classes. The plain remainders reduce
  only the at-birth rows, not the elements the engine made normally, so this is not a replay of
  plain F4 from the same point. No row reached the product cap.

## 2. By degree (Eco-13; Eco-12 and Eco-14 are in `tables.md`)

| Degree | Zero | Zero with remainders | New (essential) | Engine products of the call: zero / with remainders / new | Plain products |
|--:|--:|--:|--:|--:|--:|
| 4 | 9 | 2 | 15 (15) | 0.0% / 0.0% / 0.0% | 0.0% |
| 5 | 9 | 7 | 57 (55) | 0.0% / 0.0% / 0.0% | 0.0% |
| 6 | 36 | 17 | 123 (103) | 0.0% / 0.0% / 0.1% | 0.1% |
| 7 | 91 | 29 | 180 (145) | 0.1% / 0.1% / 0.4% | 0.7% |
| 8 | 123 | 52 | 194 (155) | 0.3% / 0.5% / 1.4% | 2.8% |
| 9 | 101 | 101 | 142 (44) | 0.3% / 1.9% / 3.0% | 6.6% |
| 10 | 76 | 90 | 73 (24) | 0.8% / 3.6% / 3.3% | 12.9% |
| 11 | 33 | 48 | 32 (18) | 0.6% / 3.3% / 2.1% | 12.1% |
| 12 | 14 | 7 | 11 (5) | 0.3% / 0.5% / 1.0% | 3.1% |

- **New leads come early in the run, redundancy in the expensive band.** Below degree 9 most rows
  reach a new lead, most of those essential. At degrees 10 and 11, where the dropped products peak,
  rows that are zero with earlier remainders take the largest share of products.
- **Zero rows are cheap in the engine and numerous early.** Their products are at most 0.8% of the
  call in any one degree.

## 3. What this closes and what it leaves

- **Closed:** the zero-test route for this band (§Answer), and with the earlier bounds, the
  dropped-element question on Eco at these field sizes.
- **Not done:** Chandrasekhar-H and Katsura, where #1272 counted 0 and 0.2% dropped products.
  Another selection rule for the plain reduction, such as an F4 matrix over the whole batch, which
  could move rows between the zero and redundant classes but not, by the run's own later leads,
  make the new-lead class small.

## Instrument retired

The research features this note names (`research-sigf4-split`, `research-sigf4-usage`) left the tree
in #1303. `6f22e1e7` is the last commit that carried them; build from there to rerun a figure that
needs one.
