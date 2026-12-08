# `Adaptive` against conventional F4: equality corpus, limit behaviour and routing audit (#1656)

**Verdict:** reference. The equality corpus and limit audit support the default-engine decision.

**Status:** done, 2026-12-05. M40 package D's laptop half; it feeds #1354. **No digest differs.**
On 1,188 rows (162 cases, five orders, 1 and 4 workers) `GradedEngine::Adaptive` returns
conventional F4's reduced basis wherever both return one. A size limit never produced a wrong
answer, and no row completes under conventional F4 and stops under `Adaptive`. The reverse
happens, on Noon-9 and Noon-10 at the default limits (§4). No default changed here.

**Measured at:** `d0d52c44` (tag `measured/1656-equality-corpus`: `main` at `4851f729` plus the
test). The lib test
binary, `cargo test --release --lib` (thin LTO, 16 codegen units), `CARGO_INCREMENTAL=0`, rustc
1.99.1, x86-64; SHA-256 `820d04d549a326a3…`. **Mode:** digests, limit stops, routes and work
counters; nothing here is a timing. Digests, stops and routes are deterministic, and two runs of
the sweep agreed on every one. Conventional F4's work counters above one worker move by about
0.1% from run to run. The bench host, unpinned and unreserved, six solves at a time with at most
four workers each. The one machine-dependent quantity is which rows pass the 120 s wall budget
(§3).

**Data:** [`research/1656-adaptive-equality/`](../../research/1656-adaptive-equality/README.md);
every table below is cut from its [`tables.md`](../../research/1656-adaptive-equality/tables.md).
**Test:** `src/grobner/sigf4/equality_corpus.rs` (§7).

## 1. Result

| Question | Answer |
|---|---|
| Digests | **All equal.** 1,089 rows equal, element for element; 0 differ |
| Rows that are not a comparison | 89 where both engines stop on the same size limit, 2 past the wall budget |
| A stop under one engine, a completion under the other | 8 rows: Noon-9 at three fields and Noon-10 at 2³¹ − 1, grevlex, 1 and 4 workers. Conventional F4 stops on `TooManyColumns`; `Adaptive` completes on the signature route |
| A completion under conventional F4, a stop under `Adaptive` | None, in the sweep or in 11 limit ladders |
| A wrong answer under a limit | None: every basis returned under a tightened limit is the unlimited one |
| The recorded oracle | All 320 differential fixtures agree with Singular's recorded answers under `Adaptive` |
| Routing | Of 162 cases under grevlex: 87 take the signature engine at every worker count, 40 are `Small`, 20 `DegreeSpread`, 3 `Linear`, 12 cross to conventional F4 on the worker count. Six exceptions for #1354 are in §6 |

No bug was found, so no issue was filed.

## 2. The corpus

**Instances** (44, as 162 instance-and-field cases):

- `benchmark_systems`: Katsura 3–12, Cyclic 4–8, Eco 5–13, Noon 4–10, Reimer 4–6.
- The comparison ladder's seeded quadratics, `mq-random-6` and `mq-random-10` (the generator and
  seeds of `external::corpus::random_mq_instance`).
- RFC §10.1's constructions from `sigf4::corpus`: Katsura-4 without its last generator, Katsura-4
  squared, Cyclic-4, and the overdetermined `mq-random-10`.
- Dense quadratics in 6, 8 and 10 variables, one with a square removed so its top forms share a
  zero at infinity (the `WorkerCrossover` shape), and a linear system (the `Linear` rule).
- The 320 differential fixtures (2–5 variables; GF(2), GF(3), GF(7), GF(13), GF(65537),
  GF(2³¹ − 1) and two GF(2⁸)), through `verify_recorded_with` and not through the sweep.

**Fields.** GF(32003), 2³¹ − 1 and 2⁶⁴ − 59 on every family; GF(65521), BabyBear, Goldilocks and
GF(2) on Katsura-4, -6, -7 and -8, Cyclic-6 and -7, Eco-6 and -8 and the seeded quadratics
(Goldilocks on the RFC constructions, GF(2) on Cyclic-4). The
largest rows (Katsura-12, Eco-12, Eco-13, Noon-10) run at 2³¹ − 1 only.

**Orders.** Grevlex and graded-lex on every case. Lex, a two-block order (grevlex on each half of
the variables) and a weighted order (weights 1, 2, 1, 2, …, reverse-lex ties) where conventional
F4 finishes or stops on a limit inside the budget: every case under six variables and most with
six to eight, at fewer fields as the cases grow, since `Adaptive` runs the same conventional
code on a non-graded order at every field. From nine variables up, the graded orders only.
**Workers:** 1 and 4.

**Not in it.** The `m34_matrix` record catalogs (Chandrasekhar-H, `sd-fee-2`, the M39 panel's
13-variable rows other than Eco-13) are not reachable from a library test. Noon-11, dense MQ-20
and GF(2) MQ-14 take 100–340 s an attempt in #1386's table, Noon-11 at 9 GiB or more, past a
laptop budget; §4 quotes that table for them and does not re-run it.

## 3. Digests

| order | equal | one stops on a size limit, one completes | both stop on a size limit | past the wall budget | rows |
|---|---|---|---|---|---|
| grevlex | 316 | 8 | 0 | 0 | 324 |
| grlex | 315 | 0 | 8 | 1 | 324 |
| lex | 110 | 0 | 69 | 1 | 180 |
| block | 168 | 0 | 12 | 0 | 180 |
| weighted | 180 | 0 | 0 | 0 | 180 |
| **all** | 1089 | 8 | 89 | 2 | 1188 |

A row is one instance, field, order and worker count, solved by both engines. *Equal* means the
two bases are the same vector of polynomials and carry the same `m33-basis-v1` digest. The table
of every instance is [`tables.md` §2](../../research/1656-adaptive-equality/tables.md), and the
rows that are not equal are its §3.

- **Lex, block and weighted rows are equal by construction today.** `adaptive_f4` returns `None`
  for a non-graded order and the call runs conventional F4, so the two columns ran the same code.
  They are in the corpus so that the equality is still asserted after #1354 moves the default.
- **Both stop** (89 rows): the same limit under both engines. All but eight are lex or block
  rows, where both ran conventional F4. The eight are Noon-9 and Noon-10 under graded-lex, which
  the dispatch sends to conventional F4 (`Order`).
- **Past the wall budget** (2 rows): Katsura-7 at GF(32003) under lex and Katsura-12 at
  2³¹ − 1 under graded-lex, both at one worker and both conventional F4 under either option.
  They are outside the laptop budget on this machine under this load, and say nothing about
  equality. An earlier run of the same sweep had Eco-13 at one worker past it too.

## 4. Limit behaviour

### 4.1 At the default limits

| Row | Conventional F4 | `Adaptive` |
|---|---|---|
| Noon-9, grevlex, GF(32003), 2³¹ − 1 and 2⁶⁴ − 59, 1 and 4 workers | `TooManyColumns` (200,000) | completes on the signature route: 3,682 elements |
| Noon-10, grevlex, 2³¹ − 1, 1 and 4 workers | `TooManyColumns` | completes on the signature route: 10,273 elements |
| Noon-9 and Noon-10, graded-lex | `TooManyColumns` | `TooManyColumns` (route `Order`: conventional F4) |

This is #1386's ×10: `signature_options` gives the signature engine the caller's matrix limits
scaled by ten, so it runs to 2,000,000 columns where conventional F4 stops at 200,000. Making
`Adaptive` the default turns these stops into completions. Nothing in the corpus goes the other
way. No row took the `Fallback` route at the default limits.

Not re-run, from #1386's table: Noon-11 stops on `TooManyRows` under both engines; `sd-fee-2`
routes `Small` and stops on conventional F4's 200,000 rows under either; GF(2) MQ-14 stops under
both. Each of those is a stop under both, which D's rule allows.

### 4.2 Tightened limits

One limit at a time is set to every power of two from 1 until both engines complete twice running,
the others at their defaults, under grevlex at 1 and 4 workers: 11 instance-and-field pairs, five
limits, 294 runs of values ([`tables.md` §5](../../research/1656-adaptive-equality/tables.md)).

| Outcome (conventional F4, `Adaptive`) | Where |
|---|---|
| stop, stop | The low end of every ladder. On a signature-route input `Adaptive` reports `Fallback(limit)` and returns conventional F4's own typed error |
| stop, **complete** | A window on every signature-route input for rows, columns, live bytes and live nonzeros: the next table |
| complete, complete, by fallback | `max_basis_elements` at 64 on Eco-7 and at 512 on Noon-7: the signature basis passes the cap, the call falls back, and conventional F4 completes inside it |
| stop, **complete** on `max_basis_elements` | Dense MQ-8 at 128: conventional F4's working basis passes the cap and the signature engine's does not |
| complete, stop | **Never** |
| a basis that is not the unlimited one | **Never** (asserted on every value) |

The windows where conventional F4 stops and `Adaptive` completes, at one worker (four workers
give the same windows):

| Instance | Field | Rows | Columns | Live bytes | Live nonzeros |
|---|---|---|---|---|---|
| Katsura-6 | GF(32003) | 8–128 | 16–128 | 16–32 KiB | 1,024–2,048 |
| Katsura-8 | GF(32003) | 32–512 | 64–512 | 256–512 KiB | 16,384–32,768 |
| Katsura-8 | 2³¹ − 1, 2⁶⁴ − 59 | 32–512 | 64–512 | 512 KiB | 32,768 |
| Eco-7 | 2³¹ − 1 | 16–128 | 16–128 | 64 KiB | 4,096 |
| Eco-8 | 2³¹ − 1 | 32–256 | 32–512 | none | none |
| Noon-6 | 2⁶⁴ − 59 | 128–2,048 | 256–4,096 | 0.5–1 MiB | 32,768–65,536 |
| Noon-7 | 2³¹ − 1 | 512–16,384 | 1,024–16,384 | 2–8 MiB | 131,072–524,288 |
| Dense MQ-8 | 2³¹ − 1 | 64–512 | 64–1,024 | 1 MiB | 65,536 |

Read with care: values are powers of two, so a window's edges are within a factor of two.

- **Rows and columns.** The window is the ×10 again. A caller who set `max_matrix_rows` to bound
  memory gets up to ten times the rows under `Adaptive`. That is #1386's open question, and it
  becomes every default caller's when the default changes.
- **Live bytes and nonzeros.** The signature engine needs less live memory than conventional F4
  on these inputs, so it completes under a budget conventional F4 crosses. The budget itself
  binds on the signature route at one worker as at four (`Fallback(TooManyLiveBytes)` at both),
  which is #962's fix holding. A `max_live_nonzeros` stop is reported on the signature route as
  `TooManyLiveBytes`, since `signature_options` folds the two into one byte budget; the error the
  caller receives after the fallback is conventional F4's `TooManyNonzeros`.
- **Basis elements.** `max_basis_elements` counts a different thing in each engine: the
  signature basis is larger than the reduced one (883 elements against 209 on Cyclic-7), so the
  cap can refuse the signature engine first (Eco-7, Noon-7) or conventional F4 first (dense MQ-8).
  Either way the fallback leaves the caller with a completion or conventional F4's own error.

Inputs the dispatch keeps on conventional F4 (Katsura-5, `Small`; Cyclic-7, `DegreeSpread`) have
no window: both columns are the same engine.

## 5. Routing audit

`signature_route` on every case, by the caller's worker cap
([`tables.md` §4](../../research/1656-adaptive-equality/tables.md) has every case with the
features the rule read):

| order | workers | DegreeSpread | Linear | Order | Signature | Small | WorkerCrossover |
|---|---|---|---|---|---|---|---|
| grevlex | 1 | 20 | 3 | 0 | 99 | 40 | 0 |
| grevlex | 4 | 20 | 3 | 0 | 92 | 40 | 7 |
| grevlex | 8 | 20 | 3 | 0 | 92 | 40 | 7 |
| grevlex | 16 | 20 | 3 | 0 | 87 | 40 | 12 |
| grlex | 1 | 20 | 3 | 99 | 0 | 40 | 0 |
| grlex | 4 | 20 | 3 | 99 | 0 | 40 | 0 |
| grlex | 8 | 20 | 3 | 99 | 0 | 40 | 0 |
| grlex | 16 | 20 | 3 | 99 | 0 | 40 | 0 |

- **`Small`** (40 cases): everything under six appearing variables, which includes Katsura-6 at
  GF(2), where the generators' coefficients of 2 vanish and five variables are left.
- **`DegreeSpread`** (20): Cyclic-6, -7 and -8 and Reimer-6 at every field.
- **`Linear`** (3): the linear system.
- **`WorkerCrossover`**: `mq-random-10` from 4 workers at all seven fields (95 terms, 79 at
  GF(2)); the overdetermined `mq-random-10` (192 terms) and the dense quadratic with a square
  removed (650 terms) only at 16.
- **`Order`**: under graded-lex, every case grevlex sends to the signature engine or the
  crossover.
- **`Signature`**: the rest, GF(2) included. The dispatch reads `field_bits` and has no rule on it.
- Lex, block and weighted orders are never dispatched.

### Work under each route

For the rows the dispatch keeps from the signature engine, conventional F4 against the forced
signature engine configured as the dispatch would configure it (`signature_options`, the same
team). Both bases are equal on every row (asserted). 2³¹ − 1 unless named; the other fields and
8 and 16 workers are in [`tables.md` §6](../../research/1656-adaptive-equality/tables.md).

| instance | field | workers | `Adaptive`'s rule | engine | batches | products | largest matrix | basis |
|---|---|---|---|---|---|---|---|---|
| cyclic-7 | 2^31-1 | 1 | DegreeSpread | conventional | 26 | 558,884 + 6,064,187 | 1119 × 1087 | 209 |
| cyclic-7 | 2^31-1 | 1 | DegreeSpread | signature | 21 | 18,249,646 + 379,596 | 1008 × 1347 | 209 (883 signature elements) |
| cyclic-8 | 2^31-1 | 1 | DegreeSpread | conventional | 38 | 5,961,265 + 198,975,883 | 5888 × 6530 | 372 |
| cyclic-8 | 2^31-1 | 1 | DegreeSpread | signature | 37 | 1,064,528,263 + 4,763,908 | 10327 × 11081 | 372 (4019 signature elements) |
| cyclic-7 | 2^31-1 | 4 | DegreeSpread | conventional | 26 | 558,529 + 6,043,271 | 1119 × 1087 | 209 |
| cyclic-7 | 2^31-1 | 4 | DegreeSpread | signature | 21 | 18,762,332 + 379,596 | 1008 × 1347 | 209 (883 signature elements) |
| cyclic-8 | 2^31-1 | 4 | DegreeSpread | conventional | 38 | 5,956,018 + 198,473,950 | 5888 × 6530 | 372 |
| cyclic-8 | 2^31-1 | 4 | DegreeSpread | signature | 37 | 1,188,996,953 + 4,763,908 | 10327 × 11081 | 372 (4019 signature elements) |
| mq-random-10 | 2^31-1 | 1 | Signature | conventional | 10 | 7,428,169 + 23,567,093 | 12391 × 12020 | 247 |
| mq-random-10 | 2^31-1 | 1 | Signature | signature | 11 | 80,993,184 + 754,146 | 20086 × 20438 | 247 (402 signature elements) |
| mq-witnessed-10 | 2^31-1 | 1 | Signature | conventional | 11 | 16,954,545 + 314,860,702 | 29880 × 30894 | 427 |
| mq-witnessed-10 | 2^31-1 | 1 | Signature | signature | 10 | 532,208,132 + 12,094,693 | 13225 × 14240 | 427 (428 signature elements) |
| mq-random-10 | 2^31-1 | 4 | WorkerCrossover | conventional | 10 | 7,423,749 + 23,570,055 | 12391 × 12020 | 247 |
| mq-random-10 | 2^31-1 | 4 | WorkerCrossover | signature | 11 | 85,507,551 + 754,146 | 20086 × 20438 | 247 (402 signature elements) |
| mq-witnessed-10 | 2^31-1 | 4 | Signature | conventional | 11 | 16,953,058 + 314,821,524 | 29880 × 30894 | 427 |
| mq-witnessed-10 | 2^31-1 | 4 | Signature | signature | 10 | 532,208,132 + 12,094,693 | 13225 × 14240 | 427 (428 signature elements) |
| mq-witnessed-10 | 2^31-1 | 16 | WorkerCrossover | conventional | 11 | 17,017,715 + 308,488,149 | 29880 × 30894 | 427 |
| mq-witnessed-10 | 2^31-1 | 16 | WorkerCrossover | signature | 10 | 532,208,132 + 12,094,693 | 13225 × 14240 | 427 (428 signature elements) |

The engines do not count in one unit: conventional F4's first figure is forward **row
operations** and its second backward coefficient products, and the signature engine's are
coefficient products in elimination and in final interreduction. Batches and matrix sizes
compare; the product columns size each engine's own work and say which rows are worth a clock.

- **Cyclic-7 and Cyclic-8 (#1249).** The signature engine runs fewer batches (21 against 26, 37
  against 38) on a wider matrix on Cyclic-8 (10,327 × 11,081 against 5,888 × 6,530), and its
  signature basis is 4.2× and 10.8× the reduced one. #1249 timed it at 0.37× and 0.55× of
  conventional F4 at one worker; D's read should time both rows on both routes at 1 and 8.
- **`mq-random-10`.** The crossover moves it to conventional F4 from four workers. The signature
  engine's count is the same at 4, 8 and 16 workers (85.5 M products) and 5.6% above its
  one-worker count; conventional F4's matrix is the smaller one here (12,391 × 12,020 against
  20,086 × 20,438).
- **The dense quadratic with a square removed** crosses only at 16 workers, and there
  conventional F4 builds the larger matrix (29,880 × 30,894 against 13,225 × 14,240). It is the
  row most likely to show the 16-worker rule sending an input the wrong way, as #1141's addenda
  found on 11 of 20 held-out cells.
- **GF(2).** Three GF(2) rows were counted (Eco-8, `mq-random-6`, `mq-random-10`) and both engines
  return the same basis on each. On `mq-random-10` the matrices are the same size (10,528 ×
  10,460 against 10,655 × 10,964, in 10 and 13 batches) and the signature engine makes 13.3 M
  coefficient products in field arithmetic. Whether conventional F4 packed those batches was
  not recorded; the signature engine cannot (§6, item 4).

## 6. For #1354: the exceptions to settle

1. **`DegreeSpread` (#1249).** Cyclic-6, -7, -8 and Reimer-6 stay on conventional F4. D's rule
   lets a row stay there "by a rule that names no benchmark"; the rule is by degree spread, so it
   qualifies, but #1249's forced-signature times say it costs Cyclic-7 and -8 about half.
2. **`WorkerCrossover`.** Fitted to one row (#927). It fires on `mq-random-10` from 4 workers and
   on two more 10-variable quadratics at 16. Time the three at 8 and 16 on both routes.
3. **`Order`.** Graded-lex always runs conventional F4, so the default changes nothing there,
   including the Noon-9 and Noon-10 stops that grevlex no longer has.
4. **GF(2) has no rule.** A GF(2) input with six or more variables takes the signature engine and
   leaves `Gf2Elimination::Auto`, conventional F4's packed elimination, unused. Digests are equal
   on all 22 GF(2) cases; whether it is slower is a bench read, and D's panel has no GF(2) row.
5. **The ×10 on matrix limits (#1386).** Under the new default Noon-9 and Noon-10 complete where
   they stopped, and a caller's `max_matrix_rows` or `max_matrix_columns` admits ten times the
   matrix on the signature route. D's RSS clause (1.10×) should read Noon-9 and Noon-10 as listed
   rows: they have no conventional completion to compare with.
6. **`max_basis_elements` means two things** (§4.2). Document it on the guide page or scale it.

Non-graded orders need nothing: `Adaptive` does not dispatch them.

**Settled** in [`default-engine-inventory.md`](default-engine-inventory.md) §3b (#1354). Item 4
became a rule, `ShippingReason::Packed`: a characteristic-two input with unit coefficients runs
conventional F4, so the GF(2) rows §5 counts under `Signature` and `WorkerCrossover` are `Packed`
from that change on. The test's quick tier has a `Packed` row and its nightly tier forces the
signature engine on Eco-8 at GF(2).

## 7. The test

`src/grobner/sigf4/equality_corpus.rs`, three tiers of one corpus:

| Test | Runs | Rows |
|---|---|---|
| `test_adaptive_equals_conventional_on_the_quick_corpus` | default test run | every pre-solve rule, five orders, three fields; all equal |
| `test_a_tightened_limit_is_a_stop_or_the_same_basis` | default test run | Katsura-6's five ladders at one worker |
| `test_adaptive_equals_conventional_on_the_nightly_corpus` | nightly optimized job (`rust.yml`), `#[ignore]` | every row that completes in seconds; three instances' ladders at 1 and 4 workers; forced signature against conventional F4 on Cyclic-7 |
| `test_the_laptop_sweep_finds_no_difference` | by hand, `#[ignore]` | everything above; writes the TSV files |
| `differential::tests::test_adaptive_agrees_with_the_recorded_oracle` | nightly and local `ci` profile | the 320 fixtures under `Adaptive` |

The nightly tier asserts every row equal, so it holds after the default changes: its
"conventional" arm sets `GradedEngine::Conventional` explicitly and does not read the default.

## 8. Limits

- Equality is shown on this corpus, not proved. The largest signature-route rows are Katsura-12,
  Eco-13 and Noon-10; the M39 panel's Chandrasekhar-H and dense MQ-12 rows are not in it. D's
  bench read runs both engines on those rows and should compare their digests there.
- Worker counts are 1 and 4. The routing is audited at 8 and 16, and the work counts run there
  with their bases compared, but the 1,188-row sweep does not.
- The limit ladders step by powers of two and tighten one limit at a time.
- `F4Options` beyond the engine, the worker caps and the limits are at their defaults.
  Certification, checkpoints and the column-basis entry point are covered by
  `graded_engine_tests.rs` on small inputs, not by this sweep.
