# M40 — The Serial Stages: Parallel Symbolic Preprocessing, a Banded Cascade, and One Default

**Status:** proposed 2026-12-05. Not accepted: §11 lists the owner decisions, each with a default.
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

## 11. Owner decisions (open)

Each has a default, which is what the plan above assumes. The alternative named is the one not
taken.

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
