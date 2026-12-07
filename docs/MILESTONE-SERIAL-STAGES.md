# M40 — The Serial Stages: Parallel Symbolic Preprocessing, a Banded Cascade, and One Default

**Status:** reported 2026-12-06 as *X31 narrowed*: S, P, E, N and D adopted, workers pay and X31
narrowed met, X31 met missed (§13). Accepted 2026-12-05 with the default in each of §11's decisions.
**Tracking issue:** #1650.
**Predecessor:** M39 — Bands, Row Reuse, and Where the Workers Stall
([`MILESTONE-BAND-ELIMINATION.md`](MILESTONE-BAND-ELIMINATION.md); tracker #1611, report §13):
scored *band*.
**Planning base:** `main` at `889780bc` (2026-12-05), release 0.5.0. Z0 is frozen by package A
after the prerequisites of §4 have merged.
**Competitor:** grobx v0.202.1 (`0ac297af76c594162e0de80578be9a84e0d3d795`), M38's pin, unchanged.
msolve 0.11.0 is read once, at integration.
**Measured at:** `55320494` (M39 §13.3 and §13.4: BabyBear, publication mode), `33d3a80a` (the
stage attribution at 2³¹ − 1, before the band) and `9e28075f` (the symbolic census, laptop
counts), all built with `--release`. This plan measures nothing: every figure is quoted from the
note, issue or report named beside it and keeps that source's commit and mode.
**Project:** [Zeebra #7](https://github.com/users/mfaulk/projects/7); label `M40`.

**Focus.** M39 took the one-worker exact gap at 31 bits from 1.43–2.16 to 1.02–1.66 and left the
multicore gap where it was: with each engine at its fastest count Zeebra is 2.0–3.0× behind grobx
on twelve of thirteen rows. Package T said why. At 8 workers 62–83% of Zeebra's call runs on one
thread, and symbolic preprocessing is the first or second serial stage on every row. M40 builds
against those serial stages, counts first, and carries the band into the parallel cascade, where
it does not yet run. It also makes the adaptive route the default engine, so that a default call
takes the route every figure since M36 was measured on.

## 1. Objective

Cut X31 by putting the serial stages of the signature engine on the team, without giving back
what M39 gained at one worker; and make the measured route the default route.

| Score | Zeebra arm | grobx arm |
|---|---|---|
| X31: exact, multicore, at 2³¹ − 1 and BabyBear | dispatcher at the fastest of 1, 4, 8 and 16 workers | `exact_reduction` at the fastest of 1, 4 and 8 threads |
| E31 (guard, reported) | dispatcher, 1 worker | `exact_reduction`, 1 thread |
| E64 (guard) | dispatcher, 1 worker | as E31 |
| X64 (reported) | as X31, at 2⁶⁴ − 59 | as X31 |
| D31, and D31 at the fastest counts (reported) | as E31, as X31 | default route |

M37's definitions carry over: guarantee matched to guarantee, medians with a paired bootstrap,
publication mode, `--release` on both sides of every ratio (#1459). X31 was reported in M39 and is
scored here. "The dispatcher" is `GradedEngine::Adaptive`, which is opt-in today
(`F4Options::default()` runs conventional F4); package D is what makes it the default.

## 2. Where it stands

| Fact | Figure | Source |
|---|---|---|
| X31 on the untouched BabyBear rows | 2.00–3.00 on twelve of thirteen rows, Noon-10 0.39. Regime means 2.19 (Chandrasekhar-H), 2.36 (Katsura and Eco), 2.88 (dense MQ) | M39 §13.4 |
| E31 on the same rows | 1.02–1.66 on twelve rows. Regime means 1.25, 1.15, 1.58; Noon-9 1.62 | M39 §13.3 |
| Serial share of the 8-worker call | 62% Katsura-13, 69% Eco-13, 73% dense MQ-12, 83% Chandrasekhar-H 13, 96% Noon-9. Those serial seconds alone are 1.48–2.35× grobx's whole 8-thread call | [`m39-t-scaling-attribution.md`](research/m39-t-scaling-attribution.md) §3 |
| The two largest serial stages | Eco-13: elimination's serial parts and symbolic, 68% of serial seconds. Dense MQ-12: interreduction and symbolic, 85%. Chandrasekhar-H 13: bookkeeping and symbolic, 84%. Katsura-13: symbolic and elimination's serial parts, 77% | same, §3, §5 |
| The same stages in grobx, 1 to 8 threads | symbolic 1.7–3.9×, interreduction 1.1–5.0×, bookkeeping 1.0–2.4×. Zeebra's read 0.85–1.04× | same, §6 |
| The team's own passes | 3.5–6.3× on equal work on dense MQ, Katsura and Chandrasekhar-H, 88–97% occupied. Not the deficit | same, §4 |
| Symbolic preprocessing's dependency chain | 2 to 8 rounds a batch on four rows, 19 on Noon-9. Round 1 holds 33–74% of the terms | [`1636-symbolic-census.md`](research/1636-symbolic-census.md) §3 |
| Its table traffic | 0.020–0.046% of lookups insert (1.36% on Noon-9); 99.65–99.91% repeat a column the batch already holds | same, §5 |
| Its bound at 8 workers, from counts | 4.7–5.7× on four rows with each round's units on the team, 2.2× on Noon-9. A bound across two machines, not a read | same, §7 |
| A design of that shape, built | M32's level-synchronous closure replayed at 2.70× at 8 workers on Eco-12 at 2⁶⁴ − 353; its build failed Gate S on Noon-7 (1.057 against 1.05). Its port to today's engine is 1,461 lines against a bound of about 600 | same, Outcome; #1040 |
| The band above one worker | It does not run there. Eco-13 takes 3.72 s at one worker and 5.61, 4.96 and 4.68 s at 4, 8 and 16; Katsura-13's best count is 0.61 of its one-worker time where M38 read 0.31 | #1641 |
| Eco's parallel cascade | 9 of Eco-13's 27 batches are abandoned at a promotion and finished on one thread: 26% of the 8-worker call. Any count above one makes 23.3% more products | T §4; [`m39-band-census.md`](research/m39-band-census.md) |
| What the abandonment redoes | The cascade finishes an abandoned batch whole before the promotion is looked for, so it is done twice: the uncounted products are 81.4% of the counted on Eco-13 and 73.2% on Eco-12. In 7 of Eco-13's 9 abandoned batches and 6 of Eco-12's 8 every promoted row reduces to zero and the redo makes the cascade's own rows. A split at the promoting row by signature alone would keep 42–45% | #1637's count (PR #1648, laptop counts at `3c2dab93`) |
| The default engine | `F4Options::default()` and the CLI run conventional F4. The signature engine, its 31-bit lane and the band reach a caller only through `GradedEngine::Adaptive` or `f4_signature` | #1354; `src/grobner/f4/options/reduction.rs` |
| msolve 0.11.0 | Zeebra's exact arm takes 0.10–0.35 of its exact mode's time at BabyBear and 0.14–0.22 at GF(65521), one worker, on one or two attempts. Nothing since the band, and #1351's panel has not been run | M37 §13.5; [`m38-g-reads.md`](research/m38-g-reads.md) §7 |

**T's attribution is of Z0, before the band.** The band shortened elimination at one worker
only, so at 8 workers the serial shares above should stand. Package A re-reads them at M40's Z0
and every gate below reads A's table, not this one.

**The one-worker gap that is left** is dense MQ (1.50, 1.66) and Noon-9 (1.62), which the band
does not move. Symbolic preprocessing costs 2.4–4.3× grobx's at one worker on every row
([`m38-stage-attribution.md`](research/m38-stage-attribution.md) §7). Package S is entered for
its 8-worker effect, and its one-worker cost is held by a guard, not scored.

## 3. Central bets

- **B1, a round of symbolic preprocessing splits across the team.** The bet is that products and
  lookups, 86–93% of the stage on four rows, run on 8 workers at half the census's bound or
  better: at least 2.5× on the stage. The census counts order, not memory. A lookup is a cache
  miss (#1410) and eight workers share one memory system, which is where M32's build fell short
  of its replay.
- **B2, the band survives the cascade.** At one worker it gave 1.26–1.75×. The bet is that the
  parallel cascade's claims share reducer reads as the serial pass's targets do, and that a
  banded cascade is at least 1.10× on the 8-worker call on two families.
- **B3, Eco's abandoned batches are a restart policy.** #1637 has counted it: on Eco the redo
  reproduces the cascade's rows whenever the promoted rows reduce to zero, which is most of the
  abandoned work. The bet left is that keeping those rows (#1649) removes most of the 26%, and
  that reducing the promoted rows first costs the about 1% the count gives it.
- **B4, the second serial stage has independent units.** Final interreduction on dense MQ and
  bookkeeping on Chandrasekhar-H. #1638 counts both.
- **B5, the adaptive route can be the default.** M34 found no selection headroom, so one default
  that is good everywhere is the practical reading. The bet is that no panel row is slower under
  `Adaptive` than under conventional F4 once the known routing exceptions are settled.

**Not a bet:** a probabilistic route (M36 found none that beats the exact one, and the sketch
prototype refuses more than one worker); another one-row kernel variant; row reuse or packed
keys, both read and rejected in M39.

## 4. Work packages

| WP | Issue | Work | Depends on | Bench host |
|---|---|---|---|---|
| 0 | #1629, #1623, #1630 | Prerequisites, before Z0. The build stamp records `CARGO_INCREMENTAL` and `bench-job` refuses mismatched arms. The drain retries a held job. #1630's inlining is decided at this boundary: merged if it passes the off-arm rule against M39's Z0 on every row, left out otherwise | — | #1630's read only |
| A | #1651 | Freeze Z0. Re-read E31 and the E64 guard, X31 and X64 at 1, 4, 8 and 16 workers, and T's stage table at 1 and 8 workers with the band on, on the development rows | 0 | yes |
| S | #1652, #1653 | Parallel symbolic preprocessing. Step 1: a concurrent read-mostly monomial table, tested and replayed (#1653, laptop), and a standalone replay of a batch's rounds at 8 workers on the bench host. Step 2, on a pass: the stage on the team behind `SigF4Options`, off by default, digests and counters equal. Step 3: pinned read | A's Z0 | steps 1 and 3 |
| P | #1641, #1654 | The band in the parallel cascade. Counts first (#1654, laptop): how many of the cascade's products fall in claims two or more lanes share. On a pass: sweep the cascade's passes four targets to a claim, behind the existing switch's cascade arm; pinned read | #1654's go rule; A's Z0 | the pinned read |
| E | #1637, #1649 | Eco's abandoned batches. #1637's count is in and is E's go: keep the cascade's rows when every promoted row of the batch reduces to zero, and fall back as today otherwise (#1649), behind a switch; pinned read | P merged, or P rejected | the pinned read |
| N | #1638, #1655 | The second serial stage. #1638 counts independent units in final interreduction and bookkeeping. On a pass, one build, whichever stage has the larger bound | #1638's go rule | the pinned read |
| D | #1354, #1656 | One default engine. An equality corpus first (#1656, laptop): `Adaptive` against conventional F4, digest for digest, across the corpus, with the routing audit. Then the deciding read and the default | A's Z0 | the read |
| I | #1657 | Integrate, confirm on the untouched BabyBear rows with every score of §1, read msolve once (#1351's rows that fit), write §13 | all | yes |

**Counts first.** #1654 and #1638 each decide whether a build is entered, and #1637 already has
for E. None needs a
bench hour.

**Laptop track (`laptop-dev`).**

| Issue | On the laptop | On the bench host |
|---|---|---|
| #1629, #1623 | All of it | Nothing |
| #1653 | The table, its tests under contention, a one-thread replay | Nothing |
| #1652 | The stage behind its switch, the equality tests | The replay screen and the pinned read |
| #1654, #1638 | All of it | Nothing |
| #1641, #1649, #1655 | The build behind its switch, the equality tests | The pinned read |
| #1656 | All of it | Nothing |
| #1354 | The inventory, the routing changes, the guide page | The deciding read |
| #1630 | The Noon-9 placement study | The off-arm read |
| #1651, #1657 | Nothing | All of it |

**Complements**, labelled `laptop-dev`, counted toward no score and touching none of the files
of §4's builds:

| Issue | What | Why it is here |
|---|---|---|
| #1639, #1643 | Dense MQ's 1–2% with the band on: count where | The one row the band reads slower on |
| #1634 | Charge the row-reuse buffer to `max_live_bytes` | M39 left it capped, not charged |
| #1646 | A test that asserts `call_cpu_ns` off Linux | Red on the laptop |
| #1658 | Stale standing statements in the guide | `status.md` calls M33 the latest report and cites a comparison M38 voided |
| #1496 | The sketch zero test's timing gate, one worker | The only cheap step in the probabilistic quadrants |
| #1308, #1409 | Conventional F4's 31-bit lane rule and 64-bit accumulator | Where D leaves conventional F4 in charge |

**Writers are sequential** where they share a function:

- `Engine::symbolic` and `table.rs`: S only. #1653 lands before S's step 2.
- The parallel cascade and `lane.rs`: P, then E. One owner at a time.
- Final interreduction and bookkeeping: N only.
- `options/` and `dispatch.rs`: D only. S, P, E and N each add one option field; D rebases last.

S, P, N and D share no function and can run beside each other.

**Outside the milestone:** any probabilistic route beyond #1496's read; Noon-9 (its symbolic
chain is 19 rounds and its bound 2.2×; it is a row that must not move); a one-row kernel
variant; row reuse and packed keys; 16-worker-specific work (16 is read, not built for); FGLM and
lex; AVX-512; the Cargo workspace split (#1302).

## 5. Panel

M39's, unchanged, so Z0 and the report compare row for row.

- **Fields.** Scored: 2³¹ − 1 (development) and BabyBear (untouched). Guard: 2⁶⁴ − 59.
  KoalaBear is a development field: M39's package B read its kernel rows.
- **Regimes.** R1 Chandrasekhar-H, R2 Katsura and Eco, R3 dense MQ, R4 Noon.
- **Kernel rows** for S, P, E and N: Eco-13, Katsura-13, Chandrasekhar-H 13 and dense MQ-12 at
  2³¹ − 1, with Noon-9 as the row that must not move. These are T's and the census's rows.
- **D's panel** adds what a default has to hold on: GF(65521) and GF(32003), a lex and a block
  order, Cyclic-7 and Cyclic-8 (#1249), and inputs under 6 variables.
- BabyBear's untouched rows are read a fourth time. Nothing is tuned on them.

## 6. Gates (pre-declared)

- **A family passes a rule** when the geometric mean of its read rows meets the bar and no read
  row is below 1.00× (M39 §6).
- **X31 is met** under M36's rule applied to X31: the regime geometric mean is at most 1.00 with
  an upper 95% bound at most 1.05, and no row's median exceeds 1.10.
- **The build rule (new, from #1626).** Every measured arm is built from a `git archive` of one
  commit in an empty target directory with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, and its
  SHA-256 is recorded. After #1629 the stamp carries the setting and `bench-job` refuses a
  mismatch.
- **The off-arm rule** (M39 §6). A change that merges behind a switch is read with the switch
  off against Z0 first, on the six rows of `research/1602-main-vs-z0/chain.py`. It merges only
  if no row's interval lies wholly above 1.01.
- **The one-worker guard (new).** No change is adopted if it leaves any kernel row, Noon-9
  included, slower than 1.02× of Z0 at one worker. M39's gain is not spent on scaling.
- **The 64-bit guard.** No change is adopted if it leaves any E64 row slower than 1.02× of Z0. A
  miss is re-read from one binary with a switch before it counts (#1488).
- **S's step 1.** On the bench host, a replay of the stage's rounds at 8 workers is at least 2.5×
  the one-thread replay on two of Eco-13, Katsura-13, Chandrasekhar-H 13 and dense MQ-12; the
  one-thread replay of the new table reads within 1.03× of the shipped table's; stable across
  five processes.
- **S's adoption.** On a pinned read: at least 1.15× on the 8-worker call on two families at
  2³¹ − 1 and at KoalaBear; no kernel row slower than 1.02× of Z0 at 1, 8 or 16 workers; peak
  RSS within 1.10× of Z0; every basis digest equal.
- **P's go rule.** On two of Eco-13, Katsura-13 and Chandrasekhar-H 13 at 8 workers, claims
  that two or more lanes of a band share hold at least 50% of the cascade's sparse-arm products.
- **P's adoption.** At least 1.10× on the 8-worker call on two families at 2³¹ − 1 and at
  KoalaBear; no kernel row slower than 1.02× of Z0 at 1, 8 or 16 workers; digests equal.
- **E's go rule** is met by #1637's count: on Eco-12 and Eco-13 the batches whose promoted rows
  all reduce to zero hold all but 0.01% of the abandoned products. **Adoption:** at least 1.10×
  on the 8-worker call on both Eco rows at 2³¹ − 1; no other kernel row slower than 1.02× of Z0
  at 1 or 8 workers; the basis and the work counters equal to the serial pass's.
- **N's go rule.** #1638's bound, applied to A's stage table, is at least 1.10× on the 8-worker
  call on its family's kernel row. **Adoption:** at least 1.05× on the 8-worker call on that
  family; no kernel row slower than 1.02× of Z0 at 1 or 8 workers.
- **D's adoption.** `Adaptive` as the default: every digest in #1656's corpus equal to
  conventional F4's; on D's panel no row slower than 1.02× of the conventional default at 1 or 8
  workers, or the row is routed to conventional F4 by a rule that names no benchmark; peak RSS
  within 1.10× or the row listed with its reason; a limit stop under one engine is a limit stop
  or a completion under the other, never a wrong answer.
- **A failed go rule is a reject**, recorded, and its hours are not spent.

## 7. Success tiers

- **Research delivered:** A and I complete; every package has an adopt, defer or reject; T's
  table re-read with the band on.
- **Symbolic:** S adopted.
- **Cascade:** P adopted.
- **Default:** D adopted.
- **Workers pay:** on no untouched BabyBear row is the dispatcher's time at 8 workers above
  1.02× of its one-worker time. Eco fails this today (#1641).
- **X31 narrowed:** no untouched BabyBear row above 2.00, Noon aside, and every regime mean at
  or under 1.75. Today the rows are 2.00–3.00 and the means 2.19, 2.36 and 2.88.
- **X31 met:** stretch. The serial seconds alone are 1.48–2.35× grobx's 8-thread call, so it
  needs S, P, E and N all, and more.

## 8. Budget and stopping

20 bench-session hours: A 3.5, S 4 (1 for the screen, 0.5 for the off arm, 2.5 for the pinned
read), P 3, E 1.5, N 1.5, D 2.5, I 4. The counts have none. A go rule that fails returns its
package's hours; they are not reassigned without an owner decision. One initial experiment and
one corrective iteration per package. Insufficient evidence at the cap is *defer*. A void session
is re-run once and reported.

M39 spent 13.41 of its 16, and 1.38 more on two jobs for #1626 outside any package. Package 0 is
there so that the second figure is not repeated.

Every build is `--release` and is expected to finish inside ten minutes (#1462).

## 9. Order

```
0 (#1629, #1623, #1630) ─► A ─┬─► S (table ─► screen ─► build? ─► pinned) ─────┐
                              ├─► D (corpus ─► read ─► default) ───────────────┤
#1654 (laptop) ───────────────┴─► P (build? ─► pinned) ─► E (#1649: build) ────┼─► I
#1638 (laptop) ─────────────────► N (build? ─► pinned) ────────────────────────┘
```

#1653, #1654, #1638 and #1656 start now and do not wait for A. So does #1649's laptop half once
P's count is in, since the two write the same cascade.

## 10. Risks

- **Memory, not order, may bound the symbolic stage.** M32's build of this shape read 2.70× in
  replay and failed its gate on Noon-7. S's step 1 is a bench-host replay for that reason, and a
  fail there is a reject before any engine code is written.
- **A concurrent table may cost one worker.** The table is on the one-worker path of every row.
  The one-worker guard and the off-arm rule both read it, and #1653 reads it first on a replay.
- **The cascade may have few band-able claims.** Workers claim targets as they come free, so
  four adjacent targets may not sit with one worker. #1654 counts it for no bench hours.
- **Eco has a second deficit E does not touch.** #1637 found the 1.22–1.23× more counted
  products Eco makes above one worker is separate from the abandonment and unexplained. P alone
  may still leave Eco's best count at one worker, and the *workers pay* tier is missed.
- **The default changes what every caller runs.** D's corpus is digest equality across the whole
  corpus before any timing. The adaptive route reads matrix limits at 10× F4's (#1386) and holds
  a different one-worker live budget (#962), so a row may stop on a limit under one engine and
  not the other.
- **Five builds share one engine.** §4's writer order is the mitigation; a claim covers an issue
  number and not its files, so each package comments its files on the tracker before it starts.
- **Queue starvation and mismatched builds** cost M39 about a day between them. Package 0 lands
  first, and A does not start without it.
- **BabyBear is read a fourth time.** It is still untuned-on, but it is not fresh. KoalaBear was
  the alternative until M39 read its kernel rows as development rows.

## 11. Owner decisions (2026-12-05)

The owner accepted the plan with the default in every decision. Each alternative named is the
one not taken.

1. **Multicore first.** M40 scores X31 and holds E31 with a guard. The alternative is another
   one-worker milestone on dense MQ and Noon-9, where the band did nothing; nothing open targets
   them yet.
2. **Package D in this milestone.** It changes what a default call runs, so the release after
   M40 is a `0.y` bump. The alternative is a milestone of its own, with the measured route left
   opt-in until then.
3. **#1630's inlining at the boundary.** Merged before Z0 if it passes the off-arm rule on every
   row; left out otherwise. The alternative is to leave it out whatever it reads.
4. **The confirmation split:** BabyBear a fourth time. The alternative is a field no milestone
   has read on these rows; none of the 31-bit fields is one.
5. **The budget:** 20 bench-session hours, with a failed go rule's hours returned.
6. **The tiers of §7**, in particular *X31 narrowed* at 2.00 a row and 1.75 a regime, and
   *workers pay* at 1.02×.
7. **The probabilistic quadrants stay out,** #1496's read aside.
8. **msolve is read once, at integration,** on the rows of #1351 that fit an hour, and reported,
   not scored.

## 12. Report

Written by I as §13 of this file, in M39 §13's form: header, status per tier, package
dispositions, the scoreboard, X31 and X64, the stage table at Z0 and at F, the msolve read,
remaining gap, negative results, budget.

## 13. Integration report (#1657)

**All five builds were adopted, and the adaptive route is the default engine.** On the untouched
BabyBear rows, with each engine at its fastest count, the exact dispatcher is now 1.01–1.57×
behind grobx 0.202.1's `exact_reduction` on ten rows, ahead on Katsura-13 (0.87) and Noon-10
(0.27), and 1.66× behind on Noon-9. M39 read 2.00–3.00 on twelve rows. The regime means are 1.48,
1.14 and 1.10, against 2.19, 2.36 and 2.88. *X31 narrowed* and *workers pay* are met, and *X31
met* is missed. At one worker nothing moved by more than 2.4%, as the plan intended: E31 is
0.96–1.60.
**This is the first read of the five changes together.** No two of the adopted defaults were ever
timed together before it.

### 13.0 Header

- **F:** `origin/main` at `420b39ee` (tag `measured/1657-f`), the merge of #1683 that made
  `GradedEngine::Adaptive` the default. The scored arm is `m34_matrix --engine adaptive` with
  default arguments. The four M40 switches (`parallel_symbolic`, `band_cascade`, `keep_cascade`,
  `interreduction_team`) are on because they are the defaults; `--engine adaptive` and
  `F4Options::default()` now name the same route. Every measured arm is built under plan §6's
  build rule: one `git archive` of F, an empty target directory per binary,
  `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked`, and every target
  directory's `release/incremental` is empty. The binaries are `m34_matrix` (sha256 `8450f544…`), `sig/m34_matrix`
  (`research-sigf4`, `83af9a8c…`) and the `zeebra` command line (`external-runners`,
  `cdccb0f0…`).
- **Z0:** `ddee8418` (tag `measured/1651-z0`), package A's binary (sha256 `e8119a51…`), used by
  verified copy in every job that pairs against it.
- **Between Z0 and F**, `src/` gained S, P, E and N (each on by default), D's routing and
  default, and three changes outside the packages: #1677 (the row-reuse buffer is charged to
  `max_live_bytes`, and the switch stays off), #1691 (the randomized output check, probabilistic
  route only), an opt-in M4GB lane (#1689) and research instruments behind features.
- **grobx:** 0.202.1 at `0ac297af` through `tools/external/grobx-driver`, package A's `--release`
  build (sha256 `9d23bd71…`), unmodified. **msolve:** 0.11.0 as provisioned (sha256
  `557470de…`).
- **Builds, both sides:** rustc 1.99.1, `opt-level=3`, thin LTO, 16 codegen units,
  `-C target-cpu=x86-64-v3` (#1459), never `release-fat`.
- **Host:** the bench host (Threadripper PRO 5995WX), publication mode through `tools/bench-job`
  and the unattended drain: CCDs reserved, solver CPUs 8–23, four jobs run back to back
  from 2026-12-06 20:48 to 2026-12-07 00:15 UTC.
- **Repetitions: 3**, where M39's scored read had 5. That was the price of reading Z0 at every count, grobx's
  default at 4 and 8 threads, X64, the stage table and msolve inside 4 hours. Every interval below
  rests on 2–3 clean values a cell, and a bootstrap over three values understates the spread.
- **Measured at:** `420b39ee` (§13.3–§13.6). Every other figure is quoted from the note named beside it
  and keeps that note's commit and mode.
- **Evidence:** [`research/1657-m40-integration/`](../research/1657-m40-integration/README.md).
  Every figure of §13.3 and §13.4 is in its generated `tables.md`, §13.5's in `stage-tables.md`
  and §13.6's in `msolve.md`.

### 13.1 Status

| Tier (§7) | Status | Evidence |
|---|---|---|
| **Research delivered** | **met** | A and I complete; every package has a disposition (§13.2); T's table re-read with the band on by A and at F here (§13.5) |
| **Symbolic** (S adopted) | **met** | Adopted after one corrective iteration on its pinned read (memory), and one owner-approved corrective iteration on its step-1 screen (§13.2) |
| **Cascade** (P adopted) | **met, on the corrective iteration** | Rejected on its first read against Z0 (Katsura alone at 1.23×). Re-read on top of E and S with the owner's approval, off ÷ on: Eco 1.17×, Katsura 1.41× (§13.2) |
| **Default** (D adopted) | **met** | Merged last as `420b39ee`. Its read measured the route before the four switches were on, and 42 of its cells were stopped or inconclusive (§13.2) |
| **Workers pay** (no untouched BabyBear row at 8 workers above 1.02× its one-worker time) | **met** | F at 8 ÷ F at 1 is 0.197–0.779 on all thirteen rows. Eco-13 is 0.561 and Eco-14 0.489, where Z0 reads 1.341 on Eco-13 (§13.4) |
| **X31 narrowed** (no row above 2.00, Noon aside; every regime mean at or under 1.75) | **met** | Rows 1.01–1.57 Noon aside; regime means 1.483 (Chandrasekhar-H), 1.136 (Katsura, Eco), 1.099 (dense MQ) (§13.4) |
| **X31 met** (stretch: parity with grobx's `exact_reduction`) | **missed** | Every regime mean but Noon's is above 1.00: dense MQ 1.099 (1.094–1.107) is the closest; eight of eleven rows are above 1.10, Noon aside (§13.4) |
| **One-worker guard** (§6), for the combined default | **holds** | Z0 ÷ F at one worker is 1.001–1.024 on the eleven BabyBear control rows: F is not slower on any (§13.3) |
| **The 64-bit guard** (§6), for the combined default | **holds** | Z0 ÷ F at 2⁶⁴ − 59 is 0.987–1.030; Katsura-12 is the lowest, at 0.987 (0.979–0.994): its median is above the rule's 0.980 and its interval touches it. The all-off arm of the same binary reads level with F (§13.3) |

**M40 is scored _X31 narrowed_**: research delivered, S, P and D adopted, workers pay and X31
narrowed met; X31 met is missed. The scaling deficit that M39 left (1.38–2.64 on the twelve rows
where Zeebra was behind) is now 0.63–1.64. The one-worker gap is where it was (1.0–1.6), and it is
again the larger factor on eight of twelve rows, Noon-10 aside.

### 13.2 Package dispositions

Every corrective iteration and every change made after a read saw data is listed here.

| Package | Disposition | Gate figures, and what changed along the way | PR |
|---|---|---|---|
| 0 #1629, #1623, #1630 | **done** | The stamp records `CARGO_INCREMENTAL` and `bench-job` refuses a mismatch; the drain retries a held job first. #1630's inlining passed the off-arm rule against M39's Z0 at `ddee8418` and went into Z0. About 1 bench hour of reads, outside the budget | #1661, #1664, #1668 |
| A #1651 | **done**: Z0 frozen at `ddee8418` | E31 1.02–1.60 on ten development rows; X31 1.87–2.70; stage table at 8 workers, band on: serial share 60–96% ([`m40-a-z0.md`](research/m40-a-z0.md)). 3.56 of 3.5 hours | #1678 |
| S #1652, #1653 | **adopt**: `parallel_symbolic`, on by default | Step 1's screen **failed** its reader clause (1.048 and 1.039 against 1.03). On the owner's decision, a corrective iteration changed the screened path itself (at one worker the replay takes the shipped lookups), after which the clause passed at 0.994–1.000. The clause then reads the dispatch, not the concurrent reader it was written to bound. Off arm 0.989–1.003 of Z0. The first pinned read failed peak RSS (1.106 against 1.10); the corrective iteration allocates rows on the calling thread and passed: three families 1.20–1.27× at 8 workers, slowest row 1.019×, RSS ≤ 1.084×. 2⁶⁴ − 59 not read by S ([`1652-parallel-symbolic.md`](research/1652-parallel-symbolic.md), [`1653-round-table.md`](research/1653-round-table.md) §8–§9) | #1682, #1686, #1690 |
| P #1641, #1654 | **adopt, on the corrective iteration**: `band_cascade`, on by default | The count passed. First pinned read against Z0: Katsura 1.232 / 1.254, Eco 1.085 / 1.087: one family of two, **reject**, merged behind its switch. The corrective iteration re-read it on top of E and S, with the owner's approval because the base had changed, **and changed the ratio from Z0 ÷ on to off ÷ on**, which credits the band alone: Eco 1.170 / 1.159, Katsura 1.412 / 1.394, guard (on ÷ Z0) 0.998–1.000 ([`1641-cascade-band.md`](research/1641-cascade-band.md) §6–§7) | #1662, #1676, #1693 |
| E #1637, #1649 | **adopt**: `keep_cascade`, on by default | Z0 ÷ E at 8 workers: Eco-12 1.388, Eco-13 1.489; guard 0.993–1.010. Its first off-arm session was void (27 of 84 flagged) and was re-run once (0.983–1.000). **The 64-bit guard was argued and not read** (the cascade runs only above one worker). §13.3 reads it now, for the combined default ([`1649-keep-cascade.md`](research/1649-keep-cascade.md)) | #1685 |
| N #1638, #1655 | **adopt**: `interreduction_team`, on by default since #1694 | Go rule 1.48× (interreduction) and 1.34–1.41× (bookkeeping) on A's table. Dense MQ at 8 workers 1.423×; guard at one worker 1.000–1.009. Read **in dev mode**, not publication. A corrective iteration re-read the one-worker guard cells to the script's own nine-pair floor. **After the read the agent changed the script's pair-floor accounting** (it had counted the off arm's cells), which turned its verdict from "not met" to "met"; the threshold did not move and the note discloses it. Peak RSS at 8 workers 1.03–1.17× Z0's; N's gate has no memory bar ([`m40-n-interreduction-team.md`](research/m40-n-interreduction-team.md)) | #1666, #1687, #1694 |
| D #1354, #1656 | **adopt**: `GradedEngine::Adaptive` is the default | Corpus digests equal (#1656). No panel row slower than 1.02× of the conventional default except Cyclic-5 at 8 workers (1.036 on 7.7 ms), routed to conventional F4 by `Small`; five 8–9 MiB cells listed for RSS; Noon-9 completes where conventional F4 stops. **The read measured the route at `394835f7`, before any of the four switches was on**, with kernel rows one rung down. bench-job's own verdict settled 8 of 50 rows; 24 are `stopped` (fewer than nine clean repetitions) and 18 `inconclusive` (imprecise) ([`m40-d-default-engine.md`](research/m40-d-default-engine.md)) | #1663, #1679, #1683 |
| I #1657 | **done**: this report; F read with every score of §1 | §13.3–§13.6 | this PR |

**No read before this one timed the adopted defaults together.** S's pinned read predates E's
merge; P's corrective read had E and S but N off; N's read had none of the others on; D's had
none. The combined default's one-worker and 64-bit guards and its 8-worker figures are first
read in §13.3–§13.5.

### 13.3 Scoreboard: the untouched BabyBear rows at F

Job `ea5082dc7f6f` (`m40-i-confirm`): the 13 rows M37, M38 and M39 read at BabyBear, from the same
request files (SHA-256 equal to M39's job `278737b15162`), 3 repetitions, arm order rotated. 9 of
its 522 attempts (1.7%) were flagged, all by the clock rule, and are excluded. The session is not
void. Every arm returns one basis digest per row. Seconds are medians of the in-process call. A
ratio is the median of the per-repetition ratios, with a paired-bootstrap 95% interval when both
arms hold the same clean repetitions, and a ratio of medians otherwise.

| Row | F, 1 | grobx default | grobx exact | D31 | E31 | 95% | E31 at Z0 | M39 E31 |
|---|--:|--:|--:|--:|--:|---|--:|--:|
| eco-12 | 0.636 | 0.343 | 0.525 | 1.856 | 1.211 | 1.196–1.235 | 1.229 | 1.329 |
| eco-13 | 3.466 | 1.677 | 3.157 | 2.072 | 1.097 | 1.091–1.102 | 1.107 | 1.182 |
| eco-14 | 24.343 | 14.118 | 24.726 | 1.732 | 0.985 | 0.984–0.990 | – | 1.023 |
| gen-chandrasekhar-h-11 | 0.543 | 0.383 | 0.386 | 1.410 | 1.401 | 1.400–1.429 | 1.409 | 1.410 |
| gen-chandrasekhar-h-12 | 2.234 | 1.808 | 1.792 | 1.236 | 1.247 | 1.234–1.261 | 1.261 | 1.379 |
| gen-chandrasekhar-h-13 | 10.652 | 9.562 | 9.629 | 1.112 | 1.105 | 1.103–1.108 | 1.119 | 1.242 |
| gen-chandrasekhar-h-14 | 55.394 | 57.520 | 57.898 | 0.962 | 0.957 | 0.956–0.958 | – | 1.022 |
| katsura-12 | 0.947 | 0.703 | 0.819 | 1.346 | 1.151 | 1.151–1.162 | 1.164 | 1.209 |
| katsura-13 | 5.544 | 4.805 | 5.512 | 1.160 | 1.006 | 1.000–1.015 | 1.015 | 1.058 |
| mq-full-11-s0 | 0.914 | 0.399 | 0.612 | 2.289 | 1.488 | 1.480–1.492 | 1.524 | 1.501 |
| mq-full-12-s0 | 6.283 | 2.408 | 3.920 | 2.612 | 1.601 | 1.599–1.612 | 1.628 | 1.662 |
| noon-10 | 5.927 | 15.534 | 19.345 | 0.383 | 0.309 | 0.306–0.309 | 0.310 | 0.327 |
| noon-9 | 0.833 | 0.545 | 0.548 | 1.523 | 1.518 | 1.510–1.528 | 1.525 | 1.616 |

| Score | R1 Chandrasekhar-H | R2 Katsura, Eco | R3 dense MQ | R4 Noon |
|---|---|---|---|---|
| E31 at F | 1.166 (1.162–1.175) | 1.085 (1.081–1.092) | 1.543 (1.538–1.551) | 0.685 (0.680–0.687) |
| E31 at F, the 11 control rows | 1.245 | 1.114 | 1.543 | 0.685 |
| E31 at Z0, the same 11 rows | 1.257 | 1.126 | 1.575 | 0.687 |
| E31 at M39 (`55320494`, 5 repetitions) | 1.253 | 1.151 | 1.580 | 0.727 |
| D31 at F | 1.168 (1.164–1.176) | 1.533 (1.505–1.540) | 2.445 (2.416–2.460) | 0.764 (0.762–0.766) |
| D31 at M39 | 1.257 | 1.624 | 2.478 | 0.812 |

- **E31 is 0.96–1.60, Noon-10 aside (0.31).** Eco-14 (0.985) and Chandrasekhar-H 14 (0.957) are
  ahead of grobx's exact arm at one worker; Katsura-13 is level (1.006). Dense MQ (1.49, 1.60) and
  Noon-9 (1.52) are the widest, as at M39.
- **Most of the move from M39's published E31 is already in Z0.** E31 is lower than M39's on all
  13 rows. Package A read Z0 at 0.906–0.995 of M39's F at one worker (#1630's inlining is in Z0),
  and E31 at Z0 here is below M39's published figure on ten of eleven control rows. Against its own
  paired control F gains a further 0.1–2.4% at one worker (below). It is not attributed: the
  all-off arm at 2⁶⁴ − 59 reads the four switches as idle at one worker (§13.3, off ÷ F
  0.992–1.019), so it is the other code between Z0 and F, or the session.
- **D31 is 0.96–2.61, Noon-10 aside (0.38)**; dense MQ is still 2.29–2.61.

**F against Z0, paired, at every count** (`zeebra-z0` ÷ `zeebra-exact`, above 1 F is faster; the
11 control rows):

| Row | @1 | 95% | @4 | @8 | 95% | @16 | Peak RSS F ÷ Z0, @1 | @8 |
|---|--:|---|--:|--:|---|--:|--:|--:|
| eco-12 | 1.005 | 0.995–1.029 | 2.010 | 1.975 | 1.966–1.979 | 1.856 | 0.989 | 1.103 |
| eco-13 | 1.009 | 1.006–1.022 | 2.590 | 2.407 | 2.405–2.409 | 2.344 | 1.000 | **1.218** |
| gen-chandrasekhar-h-11 | 1.005 | 0.985–1.007 | 1.286 | 1.388 | 1.385–1.389 | 1.469 | 0.982 | 0.999 |
| gen-chandrasekhar-h-12 | 1.015 | 1.005–1.022 | 1.332 | 1.318 | 1.308–1.318 | 1.405 | 0.996 | 1.014 |
| gen-chandrasekhar-h-13 | 1.011 | 1.009–1.015 | 1.359 | 1.328 | 1.312–1.353 | 1.350 | 0.999 | 1.098 |
| katsura-12 | 1.008 | 1.007–1.011 | 1.684 | 1.799 | 1.781–1.857 | 1.875 | 1.000 | **1.164** |
| katsura-13 | 1.001 | 1.001–1.014 | 2.241 | 2.337 | 2.273–2.359 | 2.323 | 0.997 | **1.153** |
| mq-full-11-s0 | 1.024 | 1.022–1.035 | 1.717 | 2.257 | 2.245–2.280 | 2.643 | 0.987 | 1.090 |
| mq-full-12-s0 | 1.017 | 1.010–1.021 | 1.693 | 2.218 | 2.195–2.234 | 2.839 | 0.999 | 1.065 |
| noon-10 | 1.011 | 1.001–1.017 | 1.306 | 1.347 | 1.345–1.351 | 1.350 | 0.999 | 1.051 |
| noon-9 | 1.004 | 0.999–1.004 | 1.279 | 1.288 | 1.277–1.290 | 1.229 | 1.000 | 1.098 |

- **At 8 workers F is 1.29–2.41× Z0 on every row.** By family: Eco 2.18, Katsura 2.05, dense MQ
  2.24, Chandrasekhar-H 1.34, Noon 1.32. At 16 workers: 1.23–2.84, dense MQ 2.74.
- **The packages' own reads, on the development rows, would predict less than this on Eco and
  Katsura.** S, E, P and N each read 1.04–1.49× alone on those rows at 8 workers. Here
  their product reads 2.4× on Eco-13 and 2.3× on Katsura-13. The changes compound: E keeps the
  rows that P's band sweeps, and the shorter elimination raises S's and N's shares of what is
  left.
- **No row is slower than Z0 at one worker**: 1.001–1.024. The one-worker guard holds for the
  combined default.
- **Peak RSS at 8 workers is 0.999–1.218× Z0's.** Eco-13 (1.218), Katsura-12 (1.164) and
  Katsura-13 (1.153) are above S's 1.10 bar. No gate of the plan reads the combined default's
  memory, and no single package's read had it this high. S held 1.084 and N 1.03–1.17. At one
  worker it is 0.982–1.000.
- **Noon gains 1.29–1.35× at 4 to 16 workers** with S and N on. Noon was the row M40 was to leave
  alone, and it is not slower anywhere.

**The 64-bit guard, every guard row.** Job `489668c04572` (`m40-i-guard`): the eleven development
rows at 2⁶⁴ − 59, 3 repetitions. Arms: F; Z0; `off`, F's binary with
`--no-parallel-symbolic --no-band-cascade --no-keep-cascade --no-interreduction-team`, the
one-binary read #1488 asks for before a miss counts. 2 of 297 attempts flagged (clock rule), not
void, one digest per row.

| Row | Z0 (s) | F (s) | Z0 ÷ F | 95% | Z0 ÷ off | off ÷ F | E64 at F | E64 at Z0 |
|---|--:|--:|--:|---|--:|--:|--:|--:|
| gen-chandrasekhar-h-11 | 0.788 | 0.782 | 1.008 | 1.000–1.016 | 1.002 | 1.006 | 0.762 | 0.764 |
| gen-chandrasekhar-h-12 | 3.687 | 3.704 | 0.995 | 0.980–1.002 | 0.999 | 1.003 | 0.699 | 0.696 |
| gen-chandrasekhar-h-13 | 19.496 | 19.506 | 0.999 | 0.998–1.004 | 0.997 | 1.001 | 0.678 | 0.677 |
| katsura-12 | 2.411 | 2.438 | 0.987 | 0.979–0.994 | 0.996 | 0.992 | 0.484 | 0.478 |
| katsura-13 | 18.640 | 18.649 | 1.000 | 0.998–1.013 | 1.003 | 0.998 | 0.521 | 0.521 |
| eco-12 | 1.254 | 1.263 | 0.993 | 0.987–1.003 | 0.997 | 0.995 | 0.791 | 0.782 |
| eco-13 | 8.425 | 8.386 | 1.000 | 0.998–1.008 | 1.002 | 1.001 | 0.771 | 0.770 |
| mq-full-11-s0 | 2.776 | 2.776 | 0.998 | 0.997–1.001 | 0.993 | 1.005 | 0.535 | 0.534 |
| mq-full-12-s0 | 18.927 | 18.978 | 0.997 | 0.995–1.000 | 0.993 | 1.005 | 0.527 | 0.525 |
| noon-9 | 0.881 | 0.859 | 1.030 | 1.003–1.035 | 0.992 | 1.019 | 1.388 | 1.433 |
| noon-10 | 6.210 | 6.178 | 1.005 | 1.002–1.006 | 1.010 | 0.995 | 0.232 | 0.233 |

- **The guard holds on all eleven rows**: Z0 ÷ F is 0.987–1.030, geometric mean 1.001. No median
  is below 0.980, and no interval lies wholly below it. Katsura-12 is the lowest, at 0.987
  (0.979–0.994). Its interval touches 0.979, so it is the row to watch. The all-off arm reads it
  at 0.996 against Z0 and 0.992 against F, so what there is of it is neither the build nor
  clearly a switch.
- **E's argument holds as measured**: at one worker the four switches do nothing at 64 bits
  (`off` ÷ F 0.992–1.019).
- **E64 is 0.48–0.79 on nine rows, Noon-10 0.23, Noon-9 1.39**, as at Z0.

### 13.4 X31 and X64: each engine at its fastest count

The confirmation job: F and Z0 at 1, 4, 8 and 16 workers, grobx's `exact_reduction` and its
default at 1, 4 and 8 threads, so no ratio here crosses two sessions. Median seconds:

| Row | F, 1 | 4 | 8 | 16 | Z0 best | grobx exact, 1 | 4 | 8 | grobx default, 8 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| eco-12 | 0.636 | 0.441 | 0.404 | 0.444 | 0.643 (1) | 0.525 | 0.313 | 0.363 | 0.134 |
| eco-13 | 3.466 | 2.095 | 1.945 | 1.884 | 3.488 (1) | 3.157 | 1.545 | 1.408 | 0.548 |
| eco-14 | 24.343 | 13.483 | 11.909 | 11.015 | – | 24.726 | 10.879 | 9.315 | 3.563 |
| gen-chandrasekhar-h-11 | 0.543 | 0.378 | 0.339 | 0.346 | 0.471 (8) | 0.386 | 0.257 | 0.243 | 0.267 |
| gen-chandrasekhar-h-12 | 2.234 | 1.487 | 1.430 | 1.335 | 1.874 (16) | 1.792 | 0.999 | 0.922 | 1.067 |
| gen-chandrasekhar-h-13 | 10.652 | 6.873 | 6.535 | 6.166 | 8.320 (16) | 9.629 | 4.709 | 4.058 | 5.021 |
| gen-chandrasekhar-h-14 | 55.394 | 36.181 | 34.432 | 32.862 | – | 57.898 | 25.825 | 20.891 | 27.155 |
| katsura-12 | 0.947 | 0.454 | 0.367 | 0.368 | 0.659 (8) | 0.819 | 0.379 | 0.307 | 0.373 |
| katsura-13 | 5.544 | 2.152 | 1.630 | 1.434 | 3.323 (16) | 5.512 | 2.190 | 1.657 | 1.987 |
| mq-full-11-s0 | 0.914 | 0.340 | 0.232 | 0.228 | 0.526 (8) | 0.612 | 0.246 | 0.190 | 0.177 |
| mq-full-12-s0 | 6.283 | 1.879 | 1.236 | 0.923 | 2.628 (16) | 3.920 | 1.310 | 0.918 | 0.763 |
| noon-10 | 5.927 | 4.404 | 4.259 | 4.289 | 5.748 (8) | 19.345 | 16.285 | 15.742 | 6.386 |
| noon-9 | 0.833 | 0.647 | 0.649 | 0.721 | 0.827 (4) | 0.548 | 0.412 | 0.390 | 0.399 |

| Row | X31 at F (counts) | 95% | X31 at Z0 | One-worker gap | Scaling deficit | F@8 ÷ F@1 | Z0@8 ÷ Z0@1 | D31 at fastest | M39 X31 |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|
| eco-12 | 1.29 (8, 4) | 1.280–1.320 | 2.05 | 1.21 | 1.06 | 0.635 | 1.243 | 3.01 | 2.26 |
| eco-13 | 1.34 (16, 8) | 1.331–1.347 | 2.48 | 1.10 | 1.22 | 0.561 | 1.341 | 3.44 | 2.62 |
| eco-14 | 1.18 (16, 8) | 1.180–1.191 | – | 0.98 | 1.20 | 0.489 | – | 3.09 | 2.71 |
| gen-chandrasekhar-h-11 | 1.40 (8, 8) | 1.384–1.406 | 1.94 | 1.41 | 0.99 | 0.625 | 0.868 | 1.27 | 2.00 |
| gen-chandrasekhar-h-12 | 1.45 (16, 8) | 1.445–1.452 | 2.03 | 1.25 | 1.16 | 0.640 | 0.830 | 1.25 | 2.30 |
| gen-chandrasekhar-h-13 | 1.52 (16, 8) | 1.518–1.526 | 2.05 | 1.11 | 1.37 | 0.613 | 0.811 | 1.23 | 2.34 |
| gen-chandrasekhar-h-14 | 1.57 (16, 8) | 1.567–1.582 | – | 0.96 | 1.64 | 0.622 | – | 1.21 | 2.15 |
| katsura-12 | 1.19 (8, 8) | 1.176–1.206 | 2.15 | 1.16 | 1.03 | 0.387 | 0.688 | 0.98 | 2.28 |
| katsura-13 | **0.87** (16, 8) | 0.863–0.878 | 2.01 | 1.01 | 0.86 | 0.294 | 0.681 | 0.72 | 2.13 |
| mq-full-11-s0 | 1.20 (16, 8) | 1.189–1.208 | 2.77 | 1.49 | 0.80 | 0.254 | 0.562 | 1.29 | 2.77 |
| mq-full-12-s0 | 1.01 (16, 8) | 1.005–1.015 | 2.86 | 1.60 | 0.63 | 0.197 | 0.430 | 1.21 | 3.00 |
| noon-10 | 0.27 (8, 8) | 0.269–0.272 | 0.37 | 0.31 | 0.88 | 0.719 | 0.959 | 0.67 | 0.39 |
| noon-9 | 1.66 (4, 8) | 1.641–1.682 | 2.12 | 1.52 | 1.09 | 0.779 | 1.005 | 1.62 | 2.23 |

Regime means of X31, a bootstrap over every row's two fastest cells at once:

| Arms | R1 Chandrasekhar-H | R2 Katsura, Eco | R3 dense MQ | R4 Noon |
|---|---|---|---|---|
| X31 at F, 13 rows | **1.483** (1.479–1.487) | **1.136** (1.130–1.144) | **1.099** (1.094–1.107) | 0.670 (0.666–0.675) |
| X31 at F, the 11 control rows | 1.454 | 1.156 | 1.099 | 0.670 |
| X31 at Z0, the same 11 rows | 2.007 | 2.164 | 2.816 | 0.880 |
| D31 at the fastest counts, F | 1.239 | 1.635 | 1.248 | 1.039 |
| X31 at M39 (`55320494`) | 2.19 | 2.36 | 2.88 | – |

- **X31 is 1.01–1.57 on ten rows, Noon aside; Katsura-13 is ahead (0.87).** M39 read 2.00–3.00 on
  twelve rows. Z0 in this job reads 1.94–2.86, so the move is F's, paired in one session.
- **X31 narrowed is met.** No row is above 2.00 with Noon aside (the highest is Chandrasekhar-H 14 at 1.57),
  and every regime mean is under 1.75: 1.48, 1.14 and 1.10.
- **X31 met is missed.** Dense MQ's mean is 1.099 with an upper bound of 1.107, and Katsura and
  Eco's is 1.136. Each needs a mean at or under 1.00. Eight of eleven non-Noon rows are above
  1.10.
- **Workers pay on every row.** F at 8 workers takes 0.20–0.78 of its one-worker time. At Z0 Eco-12 and Eco-13 were
  slower at 8 than at 1 (1.24, 1.34), and so was Noon-9 (1.005). Eco's fastest count is now 8 or 16 workers, not 1.
- **The scaling deficit is now the smaller factor on most rows.** It is 0.63–1.64 (M39 1.38–2.64).
  Zeebra scales better than grobx on dense MQ (0.63, 0.80), Katsura-13 (0.86) and Noon-10 (0.88).
  The one-worker gap is the larger factor on eight of twelve rows, Noon-10 aside: Eco-12,
  Chandrasekhar-H 11 and 12, Katsura-12 and 13, both dense MQ rows and Noon-9. Eco-13 and 14
  (1.22, 1.20) and Chandrasekhar-H 13 and 14 (1.37, 1.64) still lose more to scaling.
- **Chandrasekhar-H is the widest regime** (1.48). Its 8-worker call is 56% bookkeeping, which
  runs on one thread (§13.5).
- **grobx's default route at 8 threads is the hard comparand on Eco.** D31 at the fastest counts
  is 3.0–3.4 on Eco, where grobx's default takes 0.13–3.56 s; everywhere else it is 0.67–1.62.
  grobx's default is probabilistic, so this is reported, not scored.
- **The intervals are narrow because each cell has three values.** A 1–2% interval on X31 is a
  bootstrap over three repetitions, not a measured precision of 1–2%.

**X64 (reported)**, the guard job: F at 1, 4, 8 and 16, grobx `exact_reduction` at 1, 4 and 8.

| Row | X64 (counts) | F@8 ÷ F@1 | Row | X64 (counts) | F@8 ÷ F@1 |
|---|--:|--:|---|--:|--:|
| gen-chandrasekhar-h-11 | 0.78 (8, 8) | 0.454 | eco-12 | 0.62 (8, 4) | 0.406 |
| gen-chandrasekhar-h-12 | 0.71 (16, 8) | 0.404 | eco-13 | 0.66 (16, 8) | 0.353 |
| gen-chandrasekhar-h-13 | 0.68 (16, 8) | 0.370 | mq-full-11-s0 | 0.31 (16, 8) | 0.166 |
| katsura-12 | 0.37 (16, 8) | 0.223 | mq-full-12-s0 | 0.24 (16, 8) | 0.148 |
| katsura-13 | 0.27 (16, 8) | 0.170 | noon-9 | 1.46 (8, 8) | 0.766 |
| | | | noon-10 | 0.19 (8, 8) | 0.715 |

- **At 2⁶⁴ − 59 Zeebra is ahead on ten of eleven rows (0.19–0.78), behind on Noon-9 (1.46).**
  Package A read Z0 behind on four (1.07–1.93) in another session, Eco-13 at 1.48 and Noon-9 at
  1.93.

### 13.5 The stage table at Z0 and at F

Job `1876a1938934` (`m40-i-stages`): package T's table (`research/1609-m39-t/table.py`, through
package A's `tables.py stages`) on the five kernel rows at 2³¹ − 1, `sig/m34_matrix --engine sig
--stages` at 1, 4 and 8 workers beside `zeebra-exact` and grobx's exact arm at 1 and 8 threads, 3
repetitions, 120 attempts, none flagged. The forced signature arm reads 0.988–1.010 of the scored
arm at each count. The Z0 columns are package A's (job `b4dc57804ec3`, another session, the same
host and mode). Call and call 1→8 are the forced signature arm's, whose stage clocks the other
columns read; gap@8 is the scored arm's.

| Row | call@8, Z0 → F | call 1→8, Z0 → F | gap@8 to grobx, Z0 → F | outside the team passes, Z0 → F | one thread at F | symbolic@8, Z0 → F | interreduction@8, Z0 → F |
|---|---|---|---|---|--:|---|---|
| Eco-13 | 4.69 → 1.95 s | 0.74 → 1.77 | 3.25 → 1.39 | 68% → 62% | 47% | 0.793 → 0.242 | 0.261 → 0.055 |
| Katsura-13 | 3.82 → 1.67 s | 1.49 → 3.37 | 2.33 → 1.01 | 60% → 53% | 29% | 1.428 → 0.299 | 0.370 → 0.086 |
| Chandrasekhar-H 13 | 8.90 → 6.51 s | 1.23 → 1.67 | 2.15 → 1.62 | 81% → 76% | 66% | 2.218 → 0.491 | 0.667 → 0.167 |
| dense MQ-12 | 2.59 → 1.25 s | 2.38 → 4.96 | 2.86 → 1.37 | 72% → 42% | 20% | 0.616 → 0.120 | 0.972 → 0.162 |
| Noon-9 | 0.86 → 0.66 s | 1.02 → 1.31 | 2.22 → 1.71 | 96% → 95% | 38% | 0.434 → 0.327 | 0.142 → 0.045 |

- **T's "serial" column no longer means one thread.** Its table counts every part outside phase A,
  the cascade and the redo pass as serial. At F, symbolic preprocessing and final interreduction
  run on the team too, so that column (62%, 53%, 76%, 42%, 95%) overstates the serial part, and
  its team occupancy reads 112–239%. *One thread at F* is the parts that still run on the calling
  thread: bookkeeping, elimination's setup and settle, the serial pass and the rest. That is 20–66% of the 8-worker call.
- **Symbolic preprocessing at 8 workers is 3.3–5.1× shorter than at Z0 on four rows** (Noon-9
  1.3×: its rounds fall under the 16,384-term floor). Final interreduction is 3.2–6.0× shorter.
- **Bookkeeping is now the largest one-thread part on three rows**: Chandrasekhar-H 13 3.63 s (56%
  of the call), Eco-13 0.63 s (32%), Noon-9 0.19 s (29%). It is unchanged from Z0 (3.68, 0.63,
  0.19 s), because nothing in M40 touched it. #1638 bounded it at 1.34–1.41× on Chandrasekhar-H 13's
  call on A's table.
- **Elimination's setup** is now 13–18% of the call on Katsura-13 and dense MQ-12 (0.30 and 0.16 s),
  and does not shrink with workers.
- **Eco's abandoned batches are gone as a cost**: 9 batches were redone at Z0 and 2 at F, and the
  serial pass at 8 workers is 1.276 s → 0.046 s. Eco-13 still makes 23.3% more products above one
  worker than at one (§10's second Eco deficit), and E does not touch that.

### 13.6 msolve 0.11.0 (reported, not scored)

Job `5edaf7a5341e` (`m40-i-msolve-t1`): T1 (the reduced basis) of #1351's panel at GF(65521), the
twelve rows that fit an hour, exact against exact. F's command line (`zeebra --engine adaptive`,
the `external-runners` build) runs against `msolve -l 2` at 1, 4, 8 and 16 each, 3 repetitions.
2 of 288 attempts were flagged, and every answer has one basis digest per row. The score is
#1351's: process wall, one clock on both sides, startup and printing included. Below 1, Zeebra is
faster.

| Row | Zeebra 1 (s) | msolve 1 (s) | @1 | best ÷ best (counts) | engine clocks, best ÷ best |
|---|--:|--:|--:|---|--:|
| Chandrasekhar-H 11 | 1.461 | 2.632 | 0.55 | 0.82 (4, 8) | 0.32 |
| Chandrasekhar-H 12 | 5.521 | 14.496 | 0.38 | 0.69 (4, 16) | 0.27 |
| Katsura-11 | 0.581 | 1.447 | 0.40 | 0.87 (4, 8) | 0.26 |
| Katsura-12 | 2.485 | 10.445 | 0.24 | 0.67 (8, 16) | 0.16 |
| Eco-12 | 1.111 | 2.672 | 0.42 | 0.69 (8, 8) | 0.40 |
| Eco-13 | 5.429 | 20.938 | 0.26 | 0.60 (16, 16) | 0.36 |
| Cyclic-7 | 0.580 | 0.093 | **6.21** | **2.57** (16, 8) | 2.49 |
| Cyclic-8 | 15.512 | 1.081 | **14.36** | **3.77** (16, 8) | 3.82 |
| dense MQ-11 | 2.290 | 6.345 | 0.36 | 0.79 (8, 16) | 0.17 |
| dense MQ-12 | 12.386 | 53.612 | 0.23 | 0.63 (16, 16) | 0.14 |
| Noon-8 | 0.572 | 0.811 | 0.70 | 0.80 (8, 4) | 0.21 |
| Noon-9 | 3.592 | 6.775 | 0.53 | 0.65 (8, 8) | 0.15 |

- **At one worker Zeebra is faster than msolve on ten of twelve rows (0.23–0.70)**, and 6.2× and
  14.4× slower on Cyclic-7 and Cyclic-8. Geometric mean 0.65.
- **Each at its fastest count, ten rows read 0.60–0.87** and Cyclic 2.6–3.8; geometric mean 0.92.
  msolve gains more from threads than Zeebra's command line does on every row but Cyclic.
- **Much of Zeebra's process wall is outside its engine.** On Chandrasekhar-H 12 it is 5.5 s
  against an engine clock of 2.3 s, and on dense MQ-12 12.4 against 7.5: parsing, the conversion
  to msolve's layout and printing the basis. On its engine clock Zeebra is 0.14–0.40 of msolve's
  at the fastest counts, Cyclic aside. Both processes print the basis in msolve's layout, so the
  process wall is the like-for-like clock; the engine clocks are reported beside it.
- **Cyclic is the gap, on either clock.** msolve takes 0.07–1.1 s, and Zeebra's one-worker call
  is 15.4 s on Cyclic-8. This read does not attribute it.
- M38's package G read msolve 4.5–7.1× behind Zeebra on four rows (`e1afad9d`) by the in-process
  clocks, the CLI's `basis` stage against msolve's F4 time. This read scores process wall on #1351's
  twelve rows, so the two are not one series.
- `panel.py extract` parses every printed basis in one Python process, and took over 20 minutes
  without finishing here. The committed records were written by `pextract.py` beside it, which
  runs the same `parse_reply` on each attempt over a process pool and writes the same fields in
  the same order.

### 13.7 Remaining gap

| Gap | Size | Where the evidence is |
|---|---|---|
| Multicore at 31 bits, Chandrasekhar-H | X31 1.40–1.57; regime mean 1.48 | §13.4. Bookkeeping is 56% of Chandrasekhar-H 13's 8-worker call, on one thread (§13.5); #1638 bounds a team bookkeeping at 1.34–1.41× of the call |
| Multicore at 31 bits, Eco | X31 1.18–1.34 | §13.4. The 23.3% extra products above one worker (#1637), and bookkeeping 32% of Eco-13's call |
| The 31-bit field, exact, one worker | E31 0.96–1.60, Noon-10 aside; dense MQ 1.49 and 1.60, Noon-9 1.52, Chandrasekhar-H 11 1.40 | §13.3. M40 did not build for one worker |
| Dense MQ at one worker | 1.49, 1.60 against grobx; it scales past grobx (deficit 0.63–0.80), so X31 is 1.01–1.20 | §13.3, §13.4 |
| Noon-9 | 1.52 at one worker, 1.66 at the fastest counts, 1.46 at 2⁶⁴ − 59 | §13.3, §13.4; #1416 |
| Cyclic against msolve at GF(65521) | 6.2–14.4× at one worker, 2.6–3.8× at the fastest counts | §13.6, not attributed |
| The command line's work outside the engine | Chandrasekhar-H 12: 5.5 s process wall on a 2.3 s engine clock | §13.6 |
| grobx's default route | D31 0.96–2.61 at one thread; 3.0–3.4 on Eco at the fastest counts | §13.3, §13.4; #1496 |
| Peak memory above one worker | 1.10–1.22× Z0 on Eco and Katsura at 8 workers | §13.3 |
| Elimination's setup at 8 workers | 13–18% of the call on Katsura-13 and dense MQ-12, unshrunk | §13.5 |

### 13.8 Negative results, caveats and follow-ups

- **X31 met is missed**: no regime mean is at 1.00 (§13.4).
- **The combined default holds more memory above one worker than any package read**: 1.218× Z0
  on Eco-13 at 8 workers, 1.15–1.16× on Katsura. No gate of the plan reads the combination.
- **Four packages were adopted on terms that changed after a first read**, and the report records
  them as that. S's step-1 screen failed its reader clause, and its corrective iteration changed
  what the clause measures; its pinned read failed memory and passed after a fix. P was rejected
  against Z0, then adopted on a re-read on a new base that also changed the ratio from Z0 ÷ on to
  off ÷ on. N changed its script's pair-floor accounting after seeing the data, which turned the
  script's verdict to "met", and its read was in dev mode. D measured the route, not the four
  switches, and settled 8 of 50 cells by bench-job's own verdict. This read is what confirms the
  outcome: every adopted change sits inside a default that is 1.3–2.4× Z0 at 8 workers and no
  slower than Z0 at one worker, at 31 or 64 bits.
- **E's 64-bit guard was argued, not read**, and S never read 2⁶⁴ − 59. §13.3 reads the combined
  default there for the first time, and it holds.
- **The figures are 3 repetitions a cell** (§13.0). The paired one-worker and 64-bit guard
  ratios rest on three pairs; Katsura-12 at 2⁶⁴ − 59 (0.987, 0.979–0.994) is the closest to the
  guard's line and would deserve more pairs before anything is built on it.
- **E31's move against M39's published figures is mostly Z0's**, which package A read at 0.906–0.995
  of M39's F. Only the paired Z0 ÷ F column is M40's, and at one worker it is 1.001–1.024.
- **Not done:** grobx's default route at 16 threads; KoalaBear, Singular or Groebner.jl on the
  untouched rows; the stage table at BabyBear; the competitive board (`research/competitive/`)
  was not appended, as M38 and M39 did not append it.

**Follow-ups.**

| Follow-up | Where |
|---|---|
| Bookkeeping on the team, the next serial stage (Chandrasekhar-H 13: 56% of the 8-worker call) | #1638's count; to be filed by the next plan |
| The combined default's memory above one worker (Eco-13 1.22×) | filed with this report |
| Eco's 23.3% extra products above one worker | #1637 |
| Dense MQ and Noon-9 at one worker | #1643, #1416 |

**Release.** Prepared and not published: 0.6.0, cut from this report's commit. D changes what
`F4Options::default()` and the command line run, and S, P, E and N add public fields, so the
version is a new `y`. Publishing is the owner's decision.

### 13.9 Budget

Bench-session hours against §8 (20).

| Package | Spent | Budget | Sessions |
|---|--:|--:|---|
| 0 | about 1 | – | #1630's off-arm reads, outside the budget (§8) |
| A | 3.56 | 3.5 | two publication jobs, 94 and 119 minutes, neither void |
| S | 2.50 | 4 | screen 7.8 + corrective screen 7.2; off arm 12.1; pinned 69.1; corrective pinned 53.7 minutes |
| P | 2.32 | 3 | off arm, pinned read, corrective read |
| E | 0.92 | 1.5 | a void off-arm session, its one re-run, the adoption read |
| N | 1.15 | 1.5 | the read 52.1 (dev mode), the corrective 17.0 minutes |
| D | 1.83 | 2.5 | kernel 36, panel 74 minutes |
| I | 3.43 | 4 | confirmation 105.2, guard 54.5, stages 16.7, msolve 29.5 minutes (205.9); none void, no corrective iteration |
| **Total** | **15.72** | **20** | plus about 1 hour for package 0 |

No package went over its budget except A, by about 4 minutes. M40 used 15.72 of its 20 hours,
and about 1 more on package 0. I's minutes are each job's span from start to finish on the drain,
with about 2 s of overhead per attempt.

### 13.10 What the next plan stands on

- **The one-worker gap is again the larger factor on eight of twelve rows.** With X31 at 1.0–1.6
  and E31 at 1.0–1.6 on the same rows, a one-worker gain now moves X31 almost one for one.
- **Bookkeeping is the remaining serial stage**: 56% of Chandrasekhar-H 13's 8-worker call, 32% of
  Eco-13's, unchanged by M40 and counted by #1638.
- **Dense MQ scales past grobx** (deficit 0.63–0.80) and loses at one worker (1.49–1.60): its gap
  is a one-worker gap now.
- **Memory above one worker** rose with the combined default and has no gate.
