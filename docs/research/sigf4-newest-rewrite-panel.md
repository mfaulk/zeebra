# Newest-element rewriting on the signature route: panel count read (#1248)

**Verdict:** rejected — newest-element rewriting missed the stop rule

**Measured at:** `c5fd7eff`, tag `measured/1248-newest-rewrite` (the #1194 engine and switch of PR #1247, plus `sig_f4_study` reading
the M35 panel's other primes). Release build with `lto=thin`, `codegen-units=16`, feature
`research-sigf4-variants`, on a macOS M-series laptop, one worker. Only operation counts are used,
and they do not depend on the machine, the build profile or the load. No clock is read here, and
none would decide anything. Data and script:
[`research/1248-newest-rewrite/`](../../research/1248-newest-rewrite/README.md).
**Background:** [`signature-variants.md`](signature-variants.md) §3.1 and §5 (#1194, the
recommendation and the predeclared stop rule), [`m35-baseline.md`](m35-baseline.md) §4 (the panel).

## Summary

- **The stop rule fires. `⊴_add` is dropped, and the bench-host timing (item 2) is not run.** The
  rule, fixed in #1194 before this read, drops the idea if any signature-routed panel row's
  coefficient products rise under `⊴_add`. They rise on 18 of the 38 rows.
- **The regressions include the application family.** Chandrasekhar-H 11–13 is the R1 regime and
  the only public development target in the 1–300 s band. Its products rise by 8.6–9.2% at all
  four primes. They also rise on sparse MQ n = 10 (+8.9% at 2³¹ − 1, +15.7% over GF(2)),
  phosphorylation-7 (+14.0%), grid-5×5 (+6.5%), grid-4×5 (+2.4%) and Noon-9 (+1.3%).
- **#1194's saving holds where it was measured.** Eco 8, 12 and 13 fall 15.7–18.6%, Katsura 9 and
  12 fall 5.9% and 18.2%, and every one of those rows has the same count at every prime it is
  declared at. Dense MQ (n = 15, 18) is unchanged in every count, as MQ11 was, and the Segre slice
  falls 0.6%.
- **The gate #1194 proposed would not have caught these rows.** It predicted regressions on rows
  with singular rows under `⊴_rat`. Seventeen of the 18 regressing rows have none. Chandrasekhar-H
  keeps the same elements, pairs and reducer rows under both orders, yet its products rise. The
  extra products are on rows that reduce to zero: 78% of the 25.3 M added on Chandrasekhar-H 11.
  On the other regressing rows the basis grows (Noon-9 3,736 → 4,096 elements, grid-5×5 958 →
  1,140, phosphorylation-7 186 → 344).
- **Both orders return the same reduced basis on every row** (equal `m33-basis-v1` digests), and
  it is shipping F4's on the 32 rows where shipping F4 completes. Shipping F4 stops at its
  default limits on the other 6: Chandrasekhar-H 13 at four primes, Noon-9 and grid-5×5.

## 1. Rows

The panel is #1162's declaration (`research/1162-m35-baseline/panel.json`) with #1200's
Amendment 1 rows. A row is **signature-routed** when `GradedEngine::Adaptive` took the signature
route on it in #1200's publication records. That gives 38 rows. The other 16 declared rows go to
shipping F4: Cyclic, the Runge–Kutta rows and Ellipsoid by `DegreeSpread`, and sparse MQ
n ≥ 11, GF(2) n ≥ 12, dense MQ n = 20 and Noon-10 by fallback after the signature attempt stops.
`research/1248-newest-rewrite/rows.txt` lists both sets. No M34 validation or confirmation cohort
row is read.

Each row ran three fresh processes, one worker: shipping F4 for the reference digest, then the
signature engine under Schreyer / `⊴_rat` (today's default) and Schreyer / `⊴_add`, chosen before
the run (`sig_f4_study --module schreyer --rewrite ratio|newest`). The signature runs had a 6 GiB
live budget, as in #1194. A budget decides only whether a run finishes, and none stopped. Inputs
are the panel's `corpus-instance-v1` records, rebuilt by `catalog.py`. The rebuild reproduced
`catalog-digests.json` byte for byte. Reaching the rows at 2⁶⁴ − 59, BabyBear, KoalaBear and GF(2)
needed `sig_f4_study` to accept those fields through `--catalog`. That is the only code change, and
it is in the example.

## 2. Panel table

Coefficient products are the batch-elimination multiply-accumulates. Rows that differ only in
the prime are merged where every count is identical across them. That holds for every family except
dense MQ, whose instances are generated separately at each prime.

| row | primes | products ⊴_rat | products ⊴_add | add / rat | reducer rows rat → add | singular rows rat → add | elements rat → add |
|---|---|---:|---:|---:|---:|---:|---:|
| Dense MQ n = 15 | 2³¹ − 1 | 2,140,471,005 | 2,140,471,005 | 1.000 | 5,490 → 5,490 | 0 → 0 | 930 → 930 |
| Dense MQ n = 15 | 32003 | 2,140,320,792 | 2,140,320,792 | 1.000 | 5,490 → 5,490 | 0 → 0 | 930 → 930 |
| Dense MQ n = 18 | 2³¹ − 1 | 39,196,982,191 | 39,196,982,191 | 1.000 | 14,598 → 14,598 | 0 → 0 | 2,593 → 2,593 |
| **Chandrasekhar-H 11** | p31, p64, BabyBear, KoalaBear | 274,396,332 | 299,657,694 | **1.092** | 31,889 → 31,889 | 0 → 0 | 2,047 → 2,047 |
| **Chandrasekhar-H 12** | p31, p64, BabyBear, KoalaBear | 1,489,616,166 | 1,622,349,838 | **1.089** | 70,001 → 70,001 | 0 → 0 | 4,095 → 4,095 |
| **Chandrasekhar-H 13** | p31, p64, BabyBear, KoalaBear | 8,094,607,283 | 8,793,327,709 | **1.086** | 152,562 → 152,562 | 0 → 0 | 8,191 → 8,191 |
| **Noon-9** | 2³¹ − 1 | 17,448,049 | 17,670,054 | **1.013** | 370,582 → 381,930 | 0 → 0 | 3,736 → 4,096 |
| **Sparse MQ n = 10** | 2³¹ − 1 | 80,993,184 | 88,221,861 | **1.089** | 46,443 → 53,750 | 0 → 0 | 402 → 464 |
| **Sparse MQ n = 10** | GF(2) | 13,336,597 | 15,426,181 | **1.157** | 39,309 → 42,904 | 0 → 0 | 380 → 405 |
| Katsura-9 | 2³¹ − 1, 2⁶⁴ − 59 | 3,749,815 | 3,527,822 | 0.941 | 2,254 → 1,932 | 0 → 0 | 151 → 151 |
| Katsura-12 | 2³¹ − 1, 2⁶⁴ − 59, BabyBear, KoalaBear | 1,460,142,845 | 1,194,323,352 | 0.818 | 35,569 → 19,751 | 0 → 0 | 1,078 → 1,078 |
| Eco-8 | 2³¹ − 1, 2⁶⁴ − 59 | 198,035 | 161,133 | 0.814 | 1,281 → 1,085 | 0 → 0 | 128 → 128 |
| Eco-12 | 2³¹ − 1, 2⁶⁴ − 59, BabyBear, KoalaBear | 585,565,039 | 493,649,471 | 0.843 | 67,359 → 53,277 | 0 → 0 | 1,884 → 1,884 |
| Eco-13 | 2³¹ − 1, 2⁶⁴ − 59, BabyBear, KoalaBear | 4,320,103,539 | 3,638,756,463 | 0.842 | 160,630 → 121,666 | 0 → 0 | 3,720 → 3,720 |
| **Grid 3-colouring 4×5** | p31 | 864,330 | 884,915 | **1.024** | 44,295 → 46,772 | 0 → 0 | 266 → 299 |
| **Grid 3-colouring 5×5** | p31 | 11,816,826 | 12,590,376 | **1.065** | 398,987 → 433,031 | 0 → 0 | 958 → 1,140 |
| **Phosphorylation-7** | p31 | 289,610 | 330,147 | **1.140** | 2,226 → 3,664 | 1 → 0 | 186 → 344 |
| Segre-4×4 slice | p31 | 268,839 | 267,233 | 0.994 | 600 → 595 | 0 → 0 | 97 → 97 |

Bold rows rise under `⊴_add`. Per-record rows, digests included:
[`table.md`](../../research/1248-newest-rewrite/table.md). Eco-12 reproduces #1194's counts
exactly: 585.6 M → 493.6 M, and reducer rows 67,359 → 53,277.

## 3. What the counts say

- **Two ways to regress.** On Chandrasekhar-H the elements, pairs created, targets, reducer rows
  and zero reductions are identical under both orders. Only which multiple is reduced changes, as
  on Eco and Katsura, but here the newest element's multiple is denser. The rise is mostly on
  rows that reduce to zero: 210.9 M → 230.6 M of the 274.4 M → 299.7 M on Chandrasekhar-H 11.
  On Noon-9, sparse MQ, the grids and phosphorylation-7 the signature basis itself grows by
  7–85%. Different rewriters are chosen, so different elements are inserted.
- **No pre-run gate is in hand.** EF Theorem 7.6 fixes `⊴` for the run, so a gate must be
  decided before the solve. #1194 proposed singular rows under `⊴_rat` as the signal, but only
  phosphorylation-7 has one (and only one), so that signal misses 17 of the 18 regressing rows.
  The dispatcher's route does not separate them either: all 38 rows are signature-routed. The rows
  that gain are exactly the Eco and Katsura families, and a family name is not an input feature.
- **#1194's prediction rested on two rows of the families that gain.** It counted Eco-12 and
  Katsura-11 and predicted 13–16% on Eco and Katsura rows without singular rows. The panel gives
  15.7–18.6% on Eco and 5.9–18.2% on Katsura, so the prediction held for those families. It did
  not extend beyond them.

## 4. Disposition

**Dropped under the predeclared stop rule.** Item 2 (bench-host timing of Eco-12 and Katsura-12)
is not run: the count read stops the idea, as #1248's done-when allows. Nothing changes in the
library. `⊴_rat` stays the default, and `⊴_add` stays behind `research-sigf4-variants` for study.

## 5. What this did not do

- No timing of any kind. The clocks in the records are one unpinned laptop solve each and are not
  evidence.
- No gate design was attempted beyond checking the two #1194 proposed (singular rows and the
  route). A feature that separates Eco and Katsura from Chandrasekhar-H before the solve would be a
  new question, and an Eco/Katsura-only saving of 6–19% in products is a narrow target for one.
- The research-envelope frontier rows were not read. None of them is signature-routed under
  default limits.

## Instrument retired

The research features this note names (`research-sigf4-variants`) left the tree in #1303. `6f22e1e7`
is the last commit that carried it; build from there to rerun a figure that needs one.
