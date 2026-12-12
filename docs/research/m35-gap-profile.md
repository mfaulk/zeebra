# M35's remaining gap to grobx: Eco, Chandrasekhar-H 14 and resident memory (#1272)

**Verdict:** reference. Counts the M35 work and memory gap and bounds candidate gains.

**Measured at:** `28b86c21` (tag `measured/1272-harness`), `examples/sig_f4_study.rs` built from
`git archive` with `--release --features research-sigf4` (sha256 `550d50bf8929773c…`); the per-batch
and by-destination counts come from the same commit with `research-sigf4-split` added. grobx
0.155.1 at `8005a2a1` (`grobx-driver` sha256 `9dcb4f14c92feb8a…`), default route. The #1163 harness
probe in §4.1 is `m34_matrix` at `3ac06442` (tag `measured/1163-zf`), #1163's own binary.
**Modes.** Counts (rows, products, entries, bytes) are deterministic and do not depend on the
machine; they are what every conclusion rests on. Every clock and every resident-memory reading
taken here is **development mode**: one process pinned to one unreserved CPU (44–52) of the bench
host on 2026-11-29, with other agents' builds and a CCD 1–2 reservation running. Totals marked
*#1163* are that report's **publication-mode** medians at `3ac06442`, quoted and not re-measured.
**Not done:** the `tools/bench-job` stage read (§6). Its two jobs were submitted and cancelled
unrun; another issue's job held the CCD lock for the whole session.
**Plan:** [`MILESTONE-FINITE-FIELD-COMPETITIVENESS.md`](../MILESTONE-FINITE-FIELD-COMPETITIVENESS.md)
§18.5. **Evidence:** [`research/1272-m35-gap-profile/`](../../research/1272-m35-gap-profile/README.md).

## Summary

1. **Eco-13.** Elimination is 80.9% of the call and 55.9% of its coefficient products land on rows
   that reduce to zero, so zero rows are 45% of the wall. If every zero row cost nothing in
   elimination, Eco-13 would take **6.4 s against grobx's 8.47 s** (0.76). A further 35.2% of the
   products go to signature-basis elements that the reduced basis drops; only 8.9% go to elements
   it keeps. The ratio grows from Eco-12 to Eco-13 because grobx's work grows 5.7× on that rung and
   Zeebra's 7.4×. On the next rung it is the other way round (9.1× against 8.3×), so 1.39 is not a
   trend: the work ratio is 1.11, 1.43, 1.30 over n = 12–14.
2. **Chandrasekhar-H 14.** The break is a budget fallback, not a scaling defect. The signature
   phase ends at 144 s. Final interreduction then finds its matrix (82.2 M entries) over F4's
   default 32 M allowance, which that stage applies whatever the run's own limits are, and falls
   back to polynomial division: 14 elements of 16,383 in the next 160 s. With the stage's budget
   raised the run **completes in 150.2 s** (development mode; grobx 161.3 s on a neighbouring CPU,
   143.3 s in #1163), and the stage is 6.0 s, 4.0% of the call. Its cost per element doubles per
   rung, as the basis' mean length does.
3. **Memory.** Of #1163's 3,415 MiB on Chandrasekhar-H 13, 1,095 MiB is the harness building the
   digest's text after the library returns. The library's own peak is 2,309 MiB (3.0× grobx's
   773), and it is set inside final interreduction, where three copies of the basis coexist: the
   signature basis (72 bytes per term), the interreduction matrix (16 bytes per entry, every
   element twice) and the output polynomials (64 bytes per term). The signature phase alone peaks
   at 1,300 MiB. Every component grows with basis terms, 3.5× per rung; none outgrows the others.
4. **Mechanisms** are ranked in §5. Zero rows are the largest ceiling on every row (0.50–0.76 of
   grobx's time). grobx's own probabilistic route realizes little of it on these rows: its work is
   within 5–43% of Zeebra's exact route.

## 1. Method

- **Rows.** #1163's confirmation inputs, byte for byte
  (`research/1163-m35-confirmation/confirm.py inputs`): Eco-12/13, Chandrasekhar-H 11–13 and
  Katsura-12 at 2⁶⁴ − 353 (`wide64`); Eco-14, Chandrasekhar-H 14 and Katsura-13 at 2⁶⁴ − 59.
- **Zeebra.** `sig_f4_study --engine sigf4`, one worker: the signature engine, which is the route
  `GradedEngine::Adaptive` takes on every one of these rows. Eco-14 and Chandrasekhar-H 14 ran with
  `--live-gib 48 --matrix-side 20000000`, the batch limits of `m34_matrix --research-envelope`.
- **Harness additions (no default behaviour changes).**
  - `SigF4Statistics::interreduction_rows` and `interreduction_products` count the final sweep.
  - `SigF4Options::interreduction_live_entries` is public under `research-sigf4`; it was a
    test-only field. Set, it replaces F4's default live-entry allowance in the column-space
    interreduction and takes the row and column limits from the run. `sig_f4_study
    --interreduction-live-gib` sets it and `--matrix-side` sets the batch limits.
  - `sig_f4_study` instantiates 14 variables at 2⁶⁴ − 59.
- **grobx.** One default-route run per row. Its stock report gives, per round, the rows given, the
  reductions, the zero reductions and `subtracted`, its budget charge of one per entry of each row
  subtracted. #713 found that charge within 2% of executed products on MQ10; it is used here as
  grobx's product count and is a proxy.
- **Resident memory.** `profile.py` reads the solver's `VmRSS` every 20–250 ms, from the pid in
  the wrapper's child list. Final interreduction is the call's last stage, so its clock places the
  window in the series.
- **Digests.** Every completed Zeebra run reports the same `basis_m33` digest per row in every
  arm, the raised-budget Chandrasekhar-H 14 run included.

## 2. Work: both solvers, counted

"Dropped" is the share of products on rows that became signature-basis elements the reduced basis
does not keep. "Work ratio" is Zeebra's products ÷ grobx's charges over the whole call, final
interreduction included. `R` is #1163's timed ratio.

| Row | Zeebra targets (zero) | Products | On zero rows | Dropped | Kept | grobx route | grobx reductions (zero) | grobx charges | Work ratio | R (#1163) |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|
| Eco-12 | 2,897 (1,013) | 585.6 M | 55.3% | 35.1% | 9.6% | plain, combinations | 1,381 (384) | 526.3 M | 1.11 | 1.119 |
| Eco-13 | 5,756 (2,036) | 4,320 M | 55.9% | 35.2% | 8.9% | plain, combinations | 4,345 (2,006) | 3,017 M | 1.43 | 1.387 |
| Eco-14 | 11,543 (4,083) | 35,753 M | 52.5% | 37.0% | 10.5% | plain, combinations | 10,175 (5,157) | 27,510 M | 1.30 | 1.14, raised limits |
| Chandrasekhar-H 11 | 4,028 (1,981) | 274.4 M | 76.9% | 0 | 23.1% | signature, tests | 3,977 (1,743) | 262.2 M | 1.05 | 1.095 |
| Chandrasekhar-H 12 | 8,112 (4,017) | 1,490 M | 76.9% | 0 | 23.1% | signature, tests | 8,000 (3,503) | 1,373 M | 1.08 | 1.045 |
| Chandrasekhar-H 13 | 16,291 (8,100) | 8,095 M | 76.9% | 0 | 23.1% | signature, tests | 15,991 (6,986) | 7,217 M | 1.12 | 1.006 |
| Chandrasekhar-H 14 | 32,661 (16,278) | 44,067 M | 76.9% | not run | not run | signature, tests | 31,869 (13,888) | 38,185 M | 1.15 | incomplete |
| Katsura-12 | 1,351 (273) | 1,460 M | 39.1% | 0.2% | 60.7% | signature, tests | 1,320 (223) | 1,235 M | 1.18 | 0.999 |
| Katsura-13 | 2,695 (552) | 11,430 M | 38.8% | not run | not run | signature, tests | 2,482 (331) | 9,116 M | 1.25 | 0.999 |

**Reading.**

- **The two solvers do nearly the same number of row reductions.** On Chandrasekhar-H and Katsura
  grobx stays on its signature engine, and its randomized zero tests (`reduce=tests`) remove 1–8%
  of the reductions Zeebra performs. It still reduces 85–88% of Chandrasekhar-H's zero rows in
  full (6,986 against 8,100 at n = 13).
- **On Eco grobx leaves signatures after two rounds** and finishes with plain F4 and random
  combinations. That removes the dropped elements, since a plain run has no signature basis, but
  not the zero reductions: 384, 2,006 and 5,157 against Zeebra's 1,013, 2,036 and 4,083.
- **`R` is the work ratio times the cost ratio.** Whole-call time per product, from #1163's
  medians over these counts, is 2.96, 2.72 and 2.55 ns on Eco-12, 13 and 14 for Zeebra against
  2.94, 2.81 and 2.91 ns per charge for grobx; 3.91, 3.44 and 3.23 against 3.73, 3.57 and 3.60 on
  Chandrasekhar-H 11–13; 2.46 and 2.32 against 2.91 and 2.91 on Katsura. Zeebra does 5–43% more
  arithmetic and, past the smallest rung, pays 3–20% less for each product. Katsura's parity is a
  1.18–1.25× work excess cancelled by a cheaper kernel, not equal work.
- **Zeebra's per-product elimination cost is flat across batches**: 2.2–2.6 ns in every batch that
  holds over 3% of Eco-13's or Chandrasekhar-H 13's products (development mode). A product share
  is therefore an elimination-time share.

### 2.1 Eco-13 by stage, and the zero-row bound

Stage shares are development mode, one unreserved CPU, one run; the seconds apply them to #1163's
11.74 s.

| Stage | Share of the call | Of 11.74 s |
|---|---:|---:|
| Pair bookkeeping | 6.1% | 0.72 s |
| Symbolic preprocessing | 8.8% | 1.03 s |
| Elimination | 80.9% | 9.50 s |
| … on rows that reduce to zero (55.9% of products) | 45.2% | 5.31 s |
| … on elements the reduced basis drops (35.2%) | 28.5% | 3.34 s |
| … on elements it keeps (8.9%) | 7.2% | 0.85 s |
| Final interreduction | 3.5% | 0.41 s |
| Other | 0.7% | 0.08 s |

- **If every zero row cost nothing, Eco-13 would be 6.43 s against grobx's 8.47 s**, a ratio of
  0.76. The same bound is 1.02 s against 1.55 s on Eco-12 (0.66) and 50.3 s against 80.0 s on
  Eco-14 (0.63). It is an upper bound on what zero skipping can recover in elimination. It leaves
  out the symbolic work done only for zero rows, which no counter separates, and it charges
  nothing for the test that would replace the reduction.
- **Row counts against grobx's.** Zeebra reduces 5,756 rows: 2,036 to zero, 2,255 to elements the
  reduced basis drops and 1,465 to elements it keeps. grobx's plain rounds are given 26,869 rows
  and perform 4,345 reductions, 2,006 of them to zero, for 1,684 pivots. The mean reduction costs
  about the same in both (751 k products against 687 k charges). Zeebra's excess is the 2,255
  dropped elements.
- **Why the ratio grows from Eco-12 to Eco-13.** Zeebra's profile is the same at every rung: zero
  rows 55%, 56%, 53% of products; dropped elements 35%, 35%, 37%; 3.9, 3.9, 4.0 targets per
  reduced-basis element. Its products grow 7.4× and then 8.3×. grobx's grow 5.7× and then 9.1×.
  Its reductions per reduced-basis element are 1.9, 3.0 and 3.6, and its final interreduction is
  10% of its charges at n = 12, 1% at n = 13 (1,466 rows for 1,465 elements) and 12% at n = 14.
  Eco-13 is a rung where grobx's randomized plain route is cheap, and the ratio follows:
  1.11, 1.43, 1.30 in work and 1.12, 1.39, 1.14 in time.

### 2.2 What the existing Monte Carlo mode does on Eco-12

`f4_monte_carlo` (#1184, merged in #1230) screens conventional F4's matrices and does not cover
the signature engine. One run of `examples/monte_carlo_zeros.rs --target eco12-wide64`, development
mode, same build:

| Route on Eco-12 at 2⁶⁴ − 353 | Wall | Products |
|---|---:|---:|
| Conventional F4, exact | 15.2 s | 5,924 M ([`m33-grobx-attribution.md`](m33-grobx-attribution.md)) |
| Conventional F4, Monte Carlo screen | 15.9 s | 7,638 M in the screen alone |
| Signature engine, exact (the shipping route) | 1.85 s | 585.6 M |
| grobx default | 1.55 s (#1163) | 526.3 M charges |

The screen rules out all 6,331 zero rows with 696 zero combinations, and it costs more products
than the exact conventional run it replaces. It takes 6,659 pivots out of 12,990 screened rows,
where grobx's plain rounds take 941 out of 12,820. As built, this mode is 8.6× slower than the
exact signature route on the Eco regime.

## 3. Chandrasekhar-H 14: a budget fallback in final interreduction

| | Default interreduction budget | Budget raised (`--interreduction-live-gib 48`) | grobx |
|---|---|---|---|
| Outcome | stopped at the 300 s budget: 14 of 16,383 elements reduced | **complete, 150.2 s**, digest reported | complete, 161.3 s here; 143.3 s in #1163 |
| Signature phase (bookkeeping + symbolic + elimination) | 26.1 + 13.4 + 104.8 = 144.3 s | 25.5 + 13.2 + 104.5 = 143.1 s | — |
| Final interreduction | division route, 160 s for 14 elements | in columns, 5.97 s | 0.95 s |
| Peak RSS | 11.1 GiB | 9.2 GiB | 2.7 GiB |

All three are development mode on unreserved CPUs, one run each.

**The mechanism of the stop.** `engine::run` gives `interreduce_in_columns` F4's default limits
(200,000 rows, 200,000 columns, 32 M live entries over a 64-bit field), not the run's. At n = 14
the closure holds 82.2 M entries, so the stage is refused. The polynomial route is then tried
under the same limits and refused too, which leaves `reduce_grobner_basis_until`, the division
route. Before any of that the fallback materializes the signature basis as polynomials, which is
the step from 4.5 GiB to 11.1 GiB. At about 11 s per element, 16,383 elements would take about two
days; that figure is an extrapolation from 14 elements.

**The stage does not scale badly.** Columns 2–8 are counts. The clock is development mode.

| n | Elements | Rows | Entries | Of the 32 M allowance | Products | Per element | Stage | Of the call | grobx: entries, charges |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 11 | 2,047 | 4,094 | 1.88 M | 6% | 2.18 M | 1,066 | 0.12 s | 10.0% | 0.94 M, 2.19 M |
| 12 | 4,095 | 8,190 | 6.64 M | 21% | 8.54 M | 2,085 | 0.42 s | 7.6% | 3.32 M, 8.55 M |
| 13 | 8,191 | 16,382 | 23.37 M | 73% | 32.84 M | 4,010 | 1.69 s | 5.7% | 11.68 M, 32.86 M |
| 14 | 16,383 | 32,766 | 82.24 M | 257% | 124.5 M | 7,600 | 5.97 s | 4.0% | 41.12 M, 124.6 M |

- Products per element double per rung and the element count doubles, so the stage's work grows
  3.8–3.9× per rung against the call's 5.4–5.5×. Its share falls.
- Zeebra's sweep does exactly grobx's work: 32.84 M products against 32.86 M charges at n = 13.
- On this family the signature basis is already the minimal basis: 8,191 elements in, 8,191 out,
  and the same 11.68 M terms that grobx's matrix holds. Zeebra's matrix is twice that because the
  closure adds one reducer row per reducible column, and each of those is a second copy of a seed.
- Even without the duplicate, 41.1 M entries is over the 32 M allowance. Chandrasekhar-H 13 sits
  at 73% of it.
- **`F4Options::tail_only_interreduction` (#877) is not the missing piece.** The signature route's
  final stage is already tails-only on both paths: the column-space sweep (#879, #971) and the
  polynomial fallback, which calls `interreduce_by_matrix_with` with
  `MatrixInterreductionMethod::TailsOnly`. What fails is admission.
- **The stage has a constant-factor cost of its own.** It spends 51 ns per product at n = 13 where
  elimination spends 2.4 ns, so its time is in building the closure, sorting columns and
  constructing the output polynomials, not in arithmetic. grobx's stage takes 0.24 s there against
  1.69 s (both development mode). The difference is larger than the whole timed gap on
  Chandrasekhar-H 11 (0.10 s against 0.09 s) and on Chandrasekhar-H 12 and 13.

**What remains at n = 14 under shipping limits.** The largest batch charges 1,449 MiB against the
512 MiB live budget (406 MiB at n = 13). grobx's largest round holds 91.2 M entries there, so it
holds a matrix of the same order. The shipping budget cannot admit this rung in either stage;
that is #1186's question, not an algorithmic gap. With both limits raised the rung is at parity:
the work ratio is 1.15 and the development-mode walls are 150 s and 161 s.

## 4. Resident memory

### 4.1 The recorded peak includes the harness

`harness_rss.py` runs #1163's own `m34_matrix` binary and splits the sampled peak at the end of
the library call.

| Row | Peak through the call | Process peak | The harness's digest text | grobx (#1163) | Library ÷ grobx |
|---|---:|---:|---:|---:|---:|
| Eco-12 | 119 MiB | 161–167 MiB | 27–29% | 66 MiB | 1.8 |
| Eco-13 | 517 MiB | 674–679 MiB | 23–24% | 114 MiB | 4.5 |
| Chandrasekhar-H 12 | 609 MiB | 911–916 MiB | 33–34% | 219 MiB | 2.8 |
| Chandrasekhar-H 13 | 2,309 MiB | 3,404–3,419 MiB | 32% | 773 MiB | 3.0 |
| Katsura-12 | 276 MiB | 437–441 MiB | 37% | 114 MiB | 2.4 |

`m34_matrix` renders the whole reduced basis as text to hash it (`reduced_basis_digest`), after
the call and before the process's high-water mark is read. #1163's 2.5–5.9× is therefore 1.8–4.5×
for the library. grobx's figure needs no such correction: its driver's own reading at the end of
the solve (772 MiB on Chandrasekhar-H 13) equals its process peak.

### 4.2 What the library's peak is made of

`sig_f4_study` at `28b86c21`. "Sampled" columns are resident MiB; the rest are counted bytes.
Metadata excludes the term hashes, which the statistics count in both of its byte fields.

| Row | Basis terms | Term bytes (per term) | Metadata | Largest batch's charge | **Sampled: end of the signature phase** | Interreduction matrix (16 B per entry) | Output polynomials (56 B per term to 12 variables, 64 above) | **Sampled: peak inside interreduction** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Eco-12 | 1.05 M | 64 MiB (64) | 7 MiB | 31 MiB | **101** | 12 MiB | not counted | **129** |
| Eco-13 | 3.99 M | 274 MiB (72) | 27 MiB | 143 MiB | **413** | 48 MiB | about 88 MiB | **520** |
| Eco-14 | 15.69 M | 1,077 MiB (72) | 107 MiB | 622 MiB | **1,675** | 191 MiB | not counted | **1,966** |
| Chandrasekhar-H 11 | 0.94 M | 57 MiB (64) | 11 MiB | 33 MiB | **105** | 29 MiB | 50 MiB | **182** |
| Chandrasekhar-H 12 | 3.32 M | 203 MiB (64) | 38 MiB | 114 MiB | **354** | 101 MiB | 177 MiB | **609** |
| Chandrasekhar-H 13 | 11.68 M | 802 MiB (72) | 137 MiB | 406 MiB | **1,300** | 357 MiB | 713 MiB | **2,309** |
| Chandrasekhar-H 14 | 41.12 M | 2,824 MiB (72) | 513 MiB | 1,449 MiB | **4,520** | 1,255 MiB | 2,510 MiB | **7,997** |

- **Bytes per term.** A stored term is the monomial, an 8-byte coefficient and an 8-byte additive
  hash: 64 bytes at 11 and 12 variables and 72 at 13 and 14, where `Monomial<N>` pads to 56. This
  is #1240's 60–84 bytes.
- **The signature phase's peak is its last sample on every row**, so the largest batch's transient
  does not set it. The basis' terms are 54–66% of it. On Chandrasekhar-H 13, terms and metadata are
  939 of 1,300 MiB; the other 361 MiB is not attributed (batch memory the allocator has not
  returned is the likely holder; no counter says so).
- **Final interreduction adds 72–78% on Chandrasekhar-H and 17–28% on Eco.** On Chandrasekhar-H 13
  the added 1,009 MiB is the matrix (357 MiB, half of it the duplicated seeds) plus the output
  polynomials (713 MiB), while the signature basis is still held. The output is the return value;
  the overlap with the other two copies is not required by it.
- **Eco stores terms the output never holds.** Eco-13's signature basis has 3,720 elements and
  3.99 M terms. Its reduced basis has 1,465 elements and about 1.44 M terms (grobx's
  interreduction matrix, which is that basis). The 2,255 dropped elements account for the rest.
- **What grows fastest with n.** Nothing does. Per rung on Chandrasekhar-H, basis terms grow
  3.52×, 3.52×, 3.52×; the signature-phase peak 3.4×, 3.7×, 3.5×; the interreduction increment
  3.3×, 4.0×, 3.4×; the largest batch's charge 3.5×, 3.6×, 3.6×. The one step is 64 → 72 bytes per
  term at 13 variables. The library's peak is 192–207 bytes per basis term at n = 12–14, against
  69–71 for grobx's whole process.

### 4.3 `id_terms` (#1240) on these rows

One run per arm, development mode; the digest is unchanged.

| Row | Term bytes | End of the signature phase | Peak inside interreduction | Call time |
|---|---|---|---|---|
| Eco-13 | 274 → 46 MiB (12 per term) | 413 → 226 MiB | 520 → 292 MiB | 12.67 → 13.16 s |
| Eco-14 | 1,077 → 180 MiB | 1,675 → 919 MiB | 1,966 → 1,069 MiB | 103.2 → 102.4 s |
| Chandrasekhar-H 13 | 802 → 134 MiB | 1,300 → 674 MiB | 2,309 → 1,641 MiB | 29.87 → 29.14 s |

The call times are single unreserved runs and decide nothing.

## 5. Mechanisms, ranked by measured ceiling

A ceiling is what the row would gain if the mechanism's whole target vanished at no cost. Time
ceilings apply this note's development-mode stage shares to #1163's publication totals. None is a
predicted speedup.

| # | Mechanism | Ceiling (counted share → time or memory) | What exists today | Issue |
|---:|---|---|---|---|
| 1 | **Zero rows in the signature engine**, by a probabilistic test in place of the reduction | 55.9% of Eco-13's products, 76.9% of Chandrasekhar-H 13's, 38.8% of Katsura-13's. Eco-13 11.74 → 6.4 s (0.76 of grobx), Chandrasekhar-H 13 26.1 → 12.9 s (0.50), Katsura-13 26.5 → 17.3 s (0.65) | `f4_monte_carlo` covers conventional F4 only and costs more than it saves on Eco-12 (§2.2). grobx's signature-route tests remove 1–8% of reductions on these rows | #1184 (its item 2, the signature engine) |
| 2 | **Final interreduction admission** | Chandrasekhar-H 14 goes from not finishing to 150 s (development mode), parity with grobx. No other measured row is affected; Chandrasekhar-H 13 is at 73% of the allowance | The limits are F4's defaults whatever the run's are; the fallback is division | #1291 (new); #1186 for the shipping budget itself |
| 3 | **Elements the reduced basis drops** | 35–37% of Eco's products: Eco-13 11.74 → 8.4 s (0.99 of grobx). Zero on Chandrasekhar-H, 0.2% on Katsura-12 | grobx avoids it on Eco by leaving signatures after two rounds. Zeebra's conventional route is 8× slower there, and carry (C, #1076) was rejected on other rows | #1292 (new); #946 is the same question on MQ10 |
| 4 | **Final interreduction's footprint and constant factor** | Memory: 1,009 of 2,309 MiB on Chandrasekhar-H 13 (3.0× → 1.7× grobx), 107 of 520 MiB on Eco-13. Time: 3.5–10% of the call, 0.12–1.7 s against grobx's 0.02–0.24 s, more than the whole timed gap on Chandrasekhar-H 11–13 | Three copies of the basis coexist; every seed is also built as a reducer row | #1293 (new) |
| 5 | **Id-backed basis terms** | Measured, not a ceiling: the signature-phase peak falls 45–48% and the library peak 29–46% (§4.3). With mechanism 4, Chandrasekhar-H 13 would hold about 674 MiB before its output, against grobx's 773 | Prototype behind `SigF4Options::id_terms` | #1240 |
| 6 | **Pair bookkeeping** | 14–17% of the call on Chandrasekhar-H (25.5 s of 150 at n = 14), 6–8% on Eco, 1% on Katsura | H delivered 1.031× | #1185 (closed); no new issue |
| 7 | **The recorded RSS itself** | 23–37% of every #1163 Zeebra figure is harness text | `m34_matrix` hashes a rendered string | #1294 (new) |
| — | Kernel throughput: blocked dense elimination, multirow bands, SIMD | Not measured here. Zeebra's whole-call cost per product is 3–20% below grobx's on 6 of the 8 timed rows, so the gap on these rows is work, not throughput | — | #1193, #1196 |

**Reading for the next milestone.**

- **Zero rows are the only mechanism whose ceiling puts every regime under grobx**, and the family
  where the ceiling is largest, Chandrasekhar-H, is the one where grobx's own randomization
  captures least. A signature-safe test that grouped zero rows would be new work, not a port:
  grobx reduces 6,986 of that family's 8,100 zero rows in full at n = 13.
- **The opt-in mode as built does not reach these rows.** It screens conventional F4, which is 8×
  behind the signature route on Eco-12 before and after screening. #1184's open item 2, the
  signature engine, is the part these regimes need.
- **Mechanisms 2, 4, 5 and 7 are the memory-footprint milestone** and none needs a research
  result. Together they account for the difference between #1163's 3,415 MiB and about 700 MiB
  before output on Chandrasekhar-H 13, and they are what stands between Chandrasekhar-H 14 and
  completion once its budget admits it.

## 6. Not measured, and uncertain

- **No `tools/bench-job` stage read.** Jobs `f24ed7171452` (Eco-12/13 and Chandrasekhar-H 11–13,
  both solvers, 5 repetitions) and `13e55d96df2a` (the n = 14 arms, 1 repetition) were submitted
  in development mode, waited for the CCD 1–2 lock behind another issue's 1,269-cell job, and
  were cancelled unrun. Every stage share above is therefore one unreserved development run. The shares feed the time ceilings; the counted shares do not depend on them.
- **The 150.2 s Chandrasekhar-H 14 completion is one development-mode run.** The claim it supports
  is completion and the stage's 4% share, not a ratio to grobx.
- **grobx's `subtracted` is a proxy** for products, validated to 2% on MQ10 only (#713).
- **The zero-row bound leaves out** symbolic work done only for zero rows and the cost of any
  test. It also assumes elimination time follows products, which the per-batch clocks support.
- **Dropped-element shares for Chandrasekhar-H 14 and Katsura-13** were not run on the
  instrumented build.
- **The 361 MiB unattributed** at the end of Chandrasekhar-H 13's signature phase, and its
  equivalents on other rows, are sampled and not counted.
- **Eco-14's and Chandrasekhar-H 14's `R`** stay as #1163 left them: 1.14 under raised limits and
  incomplete.

## Instrument retired

The research features this note names (`research-sigf4-split`) left the tree in #1303. `6f22e1e7` is
the last commit that carried it; build from there to rerun a figure that needs one.
