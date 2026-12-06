# M36 — Probabilistic Solving and Four-Quadrant Competitiveness with grobx

**Status:** closed 2026-12-01 as *research delivered, probabilistic target missed* (report: §13).
§§1–12 are the plan as fixed on 2026-11-29, before any deciding measurement.
**Tracking issue:** [#1329](https://github.com/mfaulk/zeebra/issues/1329).
**Predecessor:** M35 — Exact Finite-Field Competitiveness at One Worker
([`MILESTONE-FINITE-FIELD-COMPETITIVENESS.md`](MILESTONE-FINITE-FIELD-COMPETITIVENESS.md); tracker
#1161, report §18): *research delivered, competitive target missed*.
**Planning base:** `main` at `b97fdfe7` (2026-11-29).
**Competitor:** grobx v0.155.1, `8005a2a1670a7264617a6f49eeb2618d7fa21701`.
**Measured at:** `4ab1027c` (Z0, tag `measured/1321-z0`) and `c1dc7157` (ZF, tag
`measured/1328-zf`) for §13, bench host, publication mode. §§1–12 measure nothing: every figure
there is quoted from the note, issue or PR named beside it and keeps that source's commit and mode.
**Project:** [Zeebra #7](https://github.com/users/mfaulk/projects/7); label `M36`.

**Focus.** M35 compared exact Zeebra with probabilistic grobx and ended 1.00–1.39× behind, with the
residual gap in rows that reduce to zero. M36 builds probabilistic routes with a stated error bound
into Zeebra and scores every comparison guarantee against guarantee.

## 1. Objective

Zeebra meets or exceeds grobx on complete reduced grevlex bases over large prime fields in four
regimes, and on one verified solution point:

| Score | Zeebra arm | grobx arm |
|---|---|---|
| Q1: one worker, probabilistic | probabilistic route, 1 worker | default route (random tests on) |
| Q2: one worker, exact | exact route, 1 worker | (a) `grobx-certified`, unmodified; (b) grobx with its random tests gated off by the #714 source patches, labelled *modified* |
| Q3: N workers, probabilistic | probabilistic route, 16 workers | default route (it computes on one thread, [`grobx-comparand.md`](research/grobx-comparand.md)) |
| Q4: N workers, exact | exact route, 16 workers | as Q2, on one thread |
| P: one point | randomized pipeline, point verified by substitution | default basis plus a fully charged extraction step (#1188) |

Owner decisions taken on 2026-11-29: the exact quadrants are scored against both grobx exact arms;
the parallel bar is grobx on one thread; probabilistic routes are opt-in for bases and may be the
default for point solving, where substitution makes the answer certain; point solving is scored.

## 2. Where each score stands

| Score | Standing | Source |
|---|---|---|
| Q1 | Not met. Exact Zeebra ÷ grobx default: Katsura 0.999, Chandrasekhar-H 1.006–1.095, Eco 1.12–1.39. Eco-14 and Chandrasekhar-H 14 stop on a budget. 2.58× behind at 2³¹ − 1 on the untouched cohort; 2.35× on a held-out MQ row | M35 §18.3–18.4; `status.md` (M33) |
| Q2a | Met where measured: under 0.09 of `grobx-certified` on every completed row | M35 §18.3 |
| Q2b | Unmeasured on the M35 panel. grobx without plain combinations is 2.64× slower on MQ10 at 2³¹ − 1 | [`grobx-randomization.md`](research/grobx-randomization.md) |
| Q3 | Exact Zeebra at 16 workers is 0.215–0.936 of grobx on completed rows. The probabilistic route is unmeasured above one worker | M35 §18.4; #1289 |
| Q4 | Follows from Q2 on completed rows; the stops are the gap | M35 §18.3 |
| P | Laptop-stage contract and screen only | #1188, #1290 |

Three things stand between this and five met scores:

1. **Zero rows.** They take 39–77% of the signature route's coefficient products. A free test would
   put Eco-13 at 0.76, Chandrasekhar-H 13 at 0.50 and Katsura-13 at 0.65 of grobx
   ([`m35-gap-profile.md`](research/m35-gap-profile.md) §5, ceilings).
2. **Neither existing mechanism reaches them.** `f4_monte_carlo` (#1184) screens conventional F4,
   which is 8× behind the signature route on Eco-12. grobx's run test, counted on Zeebra's batches,
   skips 58–67% on Katsura but 1–25% elsewhere, because 48–77% of Zeebra's runs hold one target
   (PR #1317). The signature Monte Carlo mode is deferred by its own rule.
3. **The completion frontier.** Shipping budgets stop Zeebra on Eco-14 and Chandrasekhar-H 14, which
   grobx completes. An incomplete row misses every score it is in.

## 3. Central bets

- **B1, the plain route.** grobx's default on Eco is two signature rounds, then plain F4 with block
  combinations. Zeebra's conventional Monte Carlo route should match grobx's plain-only route
  (`Params.signatures=false`), which is a like-for-like control M35 never ran. The known cost is
  screening: rank × block, 11.9 G products on MQ11 against 20.4 G for the whole exact run
  ([`monte-carlo-zero-skipping.md`](research/monte-carlo-zero-skipping.md) §6).
- **B2, the handover.** A signature prefix followed by the Monte Carlo conventional route removes
  both zero rows and the 35% of Eco's products that go to elements the reduced basis drops (#1292).
  The exact carry (#1076) was rejected, but its economics change once zero rows are skipped.
- **B3, a signature test that crosses reducer signatures** (#1319). It decides whether the
  signature engine gets a probabilistic mode at all. Count first; prototype only on a pass.
- **B4, parallel screening.** Blocks screened concurrently with atomically published pivots, as
  msolve and Groebner.jl do, under a schedule that keeps the draws independent of the rows tested.
- **B5, a bound nobody else states.** No comparand states a failure probability
  ([`probabilistic-mechanisms-survey.md`](research/probabilistic-mechanisms-survey.md) §1). Zeebra's
  probabilistic result carries a whole-call bound, for both engines.

## 4. Work packages

| WP | Issue | Work | Depends on | Bench host |
|---|---|---|---|---|
| A | #1321 | Freeze Z0. Declare the panel (§5). Add the two grobx control arms to the driver: plain-only, and random tests gated off. Read all five scores at Z0, with stage attribution of Zeebra conventional + Monte Carlo against grobx plain-only | — | yes |
| B | #1322 (continues #1184) | Cheaper screening in `src/grobner/f4/monte_carlo.rs`: combinations formed from rows already reduced against the reducer block; block policy (√N, √(3N), 64 doubling); stop rule (1 or 2 zeros); the 31-bit lane under the mode | A's attribution | deciding read |
| C | #1319, then #1323 | Count the cross-reducer test and its divergences. On a pass (§6), prototype `f4_signature` Monte Carlo behind a distinct entry point | #1317 merged; #1309 Q1–Q2 | prototype read only |
| D | #1324 (uses #1076, #1292) | Probabilistic handover: signature prefix, then B's route. One handover rule, declared before its deciding read | B | yes |
| E | #1289, then #1325 | Measure the route at 1–16 workers, then block-parallel screening with a bound-preserving schedule | B; #1309 Q6 | yes |
| F | #1309, #1326 | Per-test and whole-call theorems, failure model, fault injection, threat model. One result type and contract for both engines. The randomized output check as an option (1.3–22% of elimination products, PR #1317) | — | no |
| G | #1291, #1186, #1240 | Completion frontier for the exact arms and for every probabilistic arm: final-interreduction admission and footprint, id-backed terms, the shipping budget | — | deciding reads |
| H | #1290, #1188, then #1327 | One randomized point pipeline: probabilistic basis, conversion or guessing as #1290 selects, substitution check, retry on a failed check. Default for `solve` and the `zeebra` CLI | #1290's recommendation; B | yes |
| I | #1328 | Integrate, confirm on untouched rows, write the report. Publish the scoreboard with msolve (exact and `-l 42/44`), Groebner.jl and Singular as unscored columns (#1222, #1201, #1216) | all | yes |

Laptop-doable stages (`laptop-dev`): all of F, C's count, B and D implementation and counts, H's
route work, G's implementation. Deciding timings and every grobx ratio stay on the bench host.

**Writers are sequential where files overlap:** B then E then D in `src/grobner/f4/`; C and G in
`src/grobner/sigf4/`.

## 5. Panel (declared by A before any read)

- **Fields.** 2⁶⁴ − 59 and 2⁶⁴ − 353 as in M35; Goldilocks; and one 31-bit field (2³¹ − 1), where
  grobx's lane is furthest ahead. Every prime is above 46341, grobx's threshold for plain
  combinations, so its default route is probabilistic on every scored row.
- **Regimes.** R1 Chandrasekhar-H 11–14; R2 Katsura 12–13 and Eco 12–14; R3 dense random MQ (MQ11
  and two larger rungs chosen by A); R4 one public application-derived family from the AO-field
  panel (#1189).
- **Splits.** Development rows and untouched confirmation rows are fixed by A. Tuning touches only
  development rows.
- **Out.** GF(2) and its sketches (#1156), primes below 46341, tracing for repeated shapes (#1190),
  Magma and Macaulay 2.

## 6. Gates (pre-declared)

`R` is Zeebra ÷ grobx complete-task time, medians with a paired bootstrap, publication mode.

- **A score is met** when every regime completes on both sides, the geometric-mean `R` is at most
  1.00 with an upper 95% bound at most 1.05, and no row's median `R` exceeds 1.10. An incomplete
  row is a miss.
- **Strict dominance (stretch)** is every row's upper 95% bound below 1.00.
- **Q3 carries a second condition:** the probabilistic route at 16 workers is at most 0.87 of
  Zeebra's exact route at 16 workers on two families. Otherwise Q3 is reported as met by the exact
  engine.
- **Probabilistic arms.** Whole-call failure bound at most 2⁻³² at 64-bit primes and at most 2⁻³⁰
  at the 31-bit field, stated beside every ratio; grobx states none. Every probabilistic basis in
  the campaign equals the exact basis by digest at three seeds.
- **Default adoption for `solve`.** The randomized pipeline is at most 1.00 of the exact pipeline
  on every panel row, with every returned point verified, and no row slower than 1.10 on controls.
- **C's go rule.** #1296's rule unchanged: the cross-reducer test skips at least half of zero-row
  products on two families, net of its cost, with the divergences in #1319 item 2 shown safe.
- **B's go rule.** After A, conventional + Monte Carlo within 1.25× of grobx plain-only on two
  regimes at the development read, or D is rescoped to a route-selection study.

## 7. Success tiers

- **Research delivered:** A, F and I complete; every package has an adopt, defer or reject.
- **Probabilistic target:** Q1 and Q3 met.
- **Four quadrants:** Q1–Q4 met, Q2 and Q4 against both grobx exact arms.
- **Solving target:** P met and the randomized pipeline adopted as `solve`'s default.
- **Stretch:** strict dominance on any quadrant.

## 8. Budget and stopping

30 bench-session hours: A 5, B 3, C 2, D 3, E 4, G 2, H 3, I 8. One initial experiment and one
corrective iteration per package. Insufficient evidence at the cap is *defer*. C's and D's hours
are spent only if their go rules pass. M35 spent 20.8 of its 40.

The budget rests on these rules:

1. **grobx is read twice, by A and by I.** B–H gate on Zeebra ÷ Z0 in paired development reads,
   which hold beside other agents' builds and need no reservation. A fixes, per row, the Zeebra
   time that a grobx ratio of 1.00 corresponds to.
2. **Go rules read counts where they can.** Coefficient products are deterministic and
   machine-independent, and Zeebra's cost per product is within 3–20% of grobx's on 6 of 8 timed
   rows ([`m35-gap-profile.md`](research/m35-gap-profile.md) §5). B's and C's go rules are decided
   on the laptop from counts; the bench host confirms once.
3. **`grobx-certified` runs to a truncated deadline:** twice Zeebra's median on the row. Still
   running at that point is `R < 0.5`, which is all the score needs. M35 let it run out 300 s on
   seven rows.
4. **Each arm is measured once per session.** Seven arms serve all five scores: Zeebra exact and
   probabilistic at 1 and 16 workers, and the three grobx routes.
5. **Repetitions follow the gate, not a fixed 9.** Three on rows over 60 s, five elsewhere, and
   more only where the interval straddles a gate. M35's intervals were ±0.5% against gates 5% wide.
6. **The worker ladder is 1, 4 and 16.** The full 1–16 ladder runs on two rows, for #1289's
   scaling statement.
7. **The 31-bit field, R4 and the unscored comparand columns are read by A and I only.**
8. **Seed and digest agreement runs off the bench host.** It is a correctness check with no clock.

## 9. Order

```
A ─┬─► B ─┬─► D ─────────┐
   │      ├─► E ─────────┤
   │      └─► H ─────────┼─► I
F ─┼─► (contract for B, C, E)
#1319 ─► C (conditional) ┤
G ───────────────────────┘
```

## 10. Risks

- **The plain route may not close on structured rows.** Then Q1 rests on C, whose first count
  failed. The fallback is a narrower claim: Q1 on the regimes B and D reach.
- **Parallel screening and the bound.** A schedule that publishes pivots while rows are being
  tested can break the independence the proof needs (#1309 Q6). E does not ship a schedule F has
  not covered.
- **The modified grobx arm** is a patched build. It is labelled, its patch is recorded, and Q2a
  stays beside it.
- **Bench-host contention.** The comparand cohort exits when any compiler runs on the machine.

## 11. Open for the owner

Whether the 31-bit field is scored or reported only. Scoring it makes the 31-bit lane (#1183,
opt-in after M35) part of the critical path. The failure-bound targets (§6) and the budget (§8) were
accepted on 2026-11-29.

## 12. Report

Written by I as §13 of this file, in M35 §18's form: header, status per tier, package dispositions,
one scoreboard per score, remaining gap, negative results.

## 13. Integration report (#1328)

### 13.0 Header

- **ZF:** `origin/main` at `c1dc7157` (tag `measured/1328-zf`): the shipping dispatcher
  (`--engine adaptive`) as the exact arm and Monte Carlo conventional F4 (`--engine mc`, whole-call
  bound 2⁻³²) as the probabilistic arm, default limits, `m34_matrix` built from `git archive` of
  the tag with `--profile release-fat --features research-sigf4`.
- **Correction (2026-12-05, #1658):** "shipping" names the route this report measured, not
  the default. `GradedEngine::Adaptive` is opt-in: `F4Options::default()` and the command line
  run conventional F4 ([F4 guide](guide/f4.md#through-the-conventional-entry-points)).
- **Z0:** `4ab1027c` (tag `measured/1321-z0`), the same harness and build.
- **grobx:** 0.155.1 at `8005a2a1` through `tools/external/grobx-driver`, one thread in every arm:
  default (probabilistic, no bound stated), `grobx-certified`, and `grobx-gated`, a *modified*
  build with every random test closed (#1332, identity `8f5391d9…`).
- **Builds, both sides:** rustc 1.99.1, `opt-level=3`, fat LTO, one codegen unit,
  `-C target-cpu=x86-64-v3`, the system allocator. The grobx arms' manifests label the profile
  `release`; the binaries were built at the fat settings. The driver's identity string at the time
  said mimalloc, which was wrong at this pin and is corrected from #1403.
- **Host:** the bench host, publication mode through `tools/bench-job`: CCDs 1–2 reserved, solver
  CPUs 8–23, 300 s in-solver cap, 16 GiB RSS guard.
- **Measured at:** `4ab1027c` (Z0, development rows, 2026-11-30) and `c1dc7157` (ZF, untouched
  rows, 2026-11-30 to 2026-12-01).
- **Evidence:** [`research/1321-m36-a/`](../research/1321-m36-a/README.md) and
  [`research/m36-z0-scores.md`](research/m36-z0-scores.md) for Z0;
  [`research/1328-m36-i/`](../research/1328-m36-i/README.md) for ZF. Every range in this section
  is printed by `research/1328-m36-i/ranges.py` or read off the tables it cites.

### 13.1 Status

| Tier (§7) | Status | Evidence |
|---|---|---|
| **Research delivered** | **met** | A, F and I are complete. Every package has an adopt, defer or reject (§13.2) |
| **Probabilistic target** (Q1 and Q3) | **missed** | The probabilistic arm is 1.34–2.46× behind grobx's default at one worker on the untouched rows and stops on 4 of 16. At 16 workers it is slower than Zeebra's own exact arm on every row both complete (1.14–6.97×), so Q3's second condition fails |
| **Four quadrants** | **missed** | Q2a and Q4a are met on the untouched rows. Q2b and Q4b miss on one row, Noon-9 (1.92 and 2.02). Q1 and Q3 miss |
| **Solving target** (P) | **not read** | No grobx point arm with a charged extraction exists. The randomized pipeline is opt-in: it is 1.40–1.80× slower than the exact pipeline on the development rows (#1327) |
| **Stretch** | **met on Q2a and Q4a only**, in the truncated sense of §8 rule 3 | `grobx-certified` was still running at twice Zeebra's median on all 16 untouched rows |

**M36 is scored _research delivered, probabilistic target missed_.** The milestone's central bet
failed: no probabilistic route in Zeebra is faster than its exact signature route, at one worker
or at 16.

### 13.2 Package dispositions

Hours are solver hours summed over a job's attempts.

| Package | Disposition | Gate figures | Bench hours | Budget |
|---|---|---|---:|---:|
| A #1321 | **done**: Z0, the panel, the grobx control arms (#1332, #1333), the five-score read | All five scores missed or unread at Z0 on the development rows | 4.47 | 5 |
| B #1322 | **reject**; the laptop stage (#1375) stays | Go rule: within 1.25× of grobx plain-only on one regime (dense MQ at 64 bits, 0.76–0.93); it needs two. 4.5–6.9× at 2³¹ − 1 | 0 (read in A's session) | 3 |
| C #1319, #1323 | **reject** | The cross-reducer test meets its rule on Katsura only; zero tests pass on Eco. No divergence (PR #1383) | 0 | 2 |
| D #1324 | **reject**; the entry point stays research-only | No boundary beats the exact signature engine: best handover ÷ signature 1.20–3.65 (PR #1382) | 0 | 3 |
| E #1289, #1325 | **reject** | Probabilistic ÷ exact at 16 workers 1.14–5.50 at Z0, against the 0.87 condition | 0 (read in A's session) | 4 |
| F #1309, #1326 | **adopt** | One result type and guarantee record for every probabilistic route; whole-call bound 2⁻³²; the randomized output check as an option (#1373) | 0 | 0 |
| G #1291 | **adopt** | Final interreduction answers to the run's limits (PR #1385) | 0 | 2 |
| G #1186 | **adopt** | The default live budget is 3 GB (PR #1381). At ZF the exact arm completes Eco-14 and Chandrasekhar-H 14, which stopped at Z0 | not tracked here | |
| G #1240 | **defer** | The laptop stage holds (basis-term bytes down 75–91%); the pinned bench read was not run | 0 | |
| H #1327 | **opt-in**, not the default | Randomized ÷ exact pipeline 1.40–1.80 against the 1.00 adoption rule (PR #1387). #1290 and #1188 stay open | 0 | 3 |
| I #1328 | **done**: this report | §13.3–13.5 | 6.42 | 8 |

10.89 of the 30 budgeted bench hours were spent by A and I; #1186's are not counted.

### 13.3 Scoreboard: untouched rows at ZF

Median seconds of the call, 5 repetitions; the four Eco-14 and Chandrasekhar-H 14 rows have one.
13 of 360 timed attempts were flagged contaminated and are excluded. Every completed arm on a row
returns the same basis digest. Exact and probabilistic results keep separate columns: Zeebra's
probabilistic arm states its bound (2⁻³²), grobx's default states none, grobx gated is exact.
`@w59` is 2⁶⁴ − 59 and `@wide64` is 2⁶⁴ − 353.

| Row | Exact, 1 | Prob., 1 | Exact, 16 | Prob., 16 | grobx default | grobx gated | Exact ÷ default | Exact ÷ gated | Exact@16 ÷ default | Prob. ÷ exact @16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-12@wide64 | 1.70 | 2.64 | 1.33 | 1.99 | 1.53 | 1.62 | 1.11 | 1.05 | 0.87 | 1.50 |
| eco-13@wide64 | 11.75 | 12.93 | 7.88 | 8.99 | 8.37 | 11.08 | 1.40 | 1.06 | 0.94 | 1.14 |
| eco-14@w59 | 91.53 | 120.73 | 57.57 | 100.11 | 79.19 | 95.41 | 1.16 | 0.96 | 0.73 | 1.74 |
| eco-14@wide64 | 91.32 | 122.11 | 57.42 | 101.03 | 79.31 | 94.64 | 1.15 | 0.96 | 0.72 | 1.76 |
| gen-chandrasekhar-h-11@wide64 | 1.02 | 2.44 | 0.66 | 1.67 | 0.99 | 1.02 | 1.03 | 1.00 | 0.66 | 2.55 |
| gen-chandrasekhar-h-12@wide64 | 4.92 | 11.23 | 2.57 | 6.71 | 4.95 | 5.25 | 0.99 | 0.94 | 0.52 | 2.61 |
| gen-chandrasekhar-h-13@wide64 | 25.64 | 51.86 | 11.54 | 30.41 | 26.31 | 28.65 | 0.97 | 0.90 | 0.44 | 2.64 |
| gen-chandrasekhar-h-14@w59 | 132.04 | stop | 54.68 | stop | 142.07 | 159.42 | 0.93 | 0.83 | 0.38 | — |
| gen-chandrasekhar-h-14@wide64 | 131.92 | stop | 54.44 | stop | 142.73 | 159.92 | 0.92 | 0.82 | 0.38 | — |
| katsura-12@wide64 | 3.51 | 7.09 | 1.07 | 5.56 | 3.60 | 5.00 | 0.98 | 0.70 | 0.30 | 5.20 |
| katsura-13@w59 | 26.14 | 45.64 | 5.33 | 36.86 | 26.61 | 35.90 | 0.98 | 0.73 | 0.20 | 6.92 |
| katsura-13@wide64 | 26.15 | 45.75 | 5.32 | 37.07 | 26.56 | 35.90 | 0.98 | 0.73 | 0.20 | 6.97 |
| mq-full-11-s0@wide64 | 3.85 | 4.49 | 0.89 | 3.36 | 2.79 | 5.18 | 1.38 | 0.74 | 0.32 | 3.75 |
| mq-full-12-s0@wide64 | 26.23 | 26.23 | 4.48 | 20.39 | 19.54 | 36.04 | 1.34 | 0.73 | 0.23 | 4.56 |
| noon-10@wide64 | 9.44 | stop | 9.24 | stop | 19.26 | 27.13 | 0.49 | 0.35 | 0.48 | — |
| noon-9@wide64 | 1.19 | stop | 1.25 | stop | 0.64 | 0.62 | 1.86 | 1.92 | 1.95 | — |

The scores, from [`score.md`](../research/1328-m36-i/score.md) (regime geometric means with
paired-bootstrap 95% intervals):

| Score | Arms | R1 Chandrasekhar-H | R2 Katsura, Eco | R3 dense MQ | R4 Noon | Verdict |
|---|---|---|---|---|---|---|
| Q1 | probabilistic, 1 ÷ grobx default | 2.227, completed rows only | 1.686 | 1.471 | stops | missed |
| Q2a | exact, 1 ÷ `grobx-certified` | < 0.5 | < 0.5 | < 0.5 | < 0.5 | met; strict dominance |
| Q2b | exact, 1 ÷ grobx gated | 0.895 (0.892–0.899) | 0.852 (0.850–0.856) | 0.733 (0.732–0.739) | 0.818 (0.810–0.824) | missed: Noon-9 at 1.92 |
| Q3 | probabilistic, 16 ÷ grobx default | 1.384, completed rows only | 1.328 | 1.122 | stops | missed; second condition fails |
| Q4a | exact, 16 ÷ `grobx-certified` | < 0.5 | < 0.5 | < 0.5 | < 0.5 | met; strict dominance |
| Q4b | exact, 16 ÷ grobx gated | 0.431 (0.429–0.433) | 0.338 (0.337–0.340) | 0.146 (0.145–0.148) | 0.827 (0.819–0.833) | missed: Noon-9 at 2.02 |
| P | point pipelines | | | | | not read |

- The untouched rows confirm the development read: each ratio is within a few percent of its
  development counterpart at the other 64-bit primes.
- Q2a and Q4a are met only in the sense of §8 rule 3. `grobx-certified` was stopped at twice
  Zeebra's median on every row and never finished, so its true time is unknown.
- Q3 and Q4 put Zeebra at 16 workers against grobx at one thread, as §6 defines them.
- No untouched row is at 2³¹ − 1. On the development rows at Z0 the exact arm is 1.79–3.76×
  behind grobx's default there and 1.70–2.28× behind grobx gated, Noon-10 aside (§13.5).

### 13.4 Unscored comparand columns

One repetition per cell (budget), so no interval. No comparand cell disagrees with the scored
arms' digest. The tables are [`comparands.md`](../research/1328-m36-i/comparands.md) and
[`comparands-msolve.md`](../research/1328-m36-i/comparands-msolve.md).

**Groebner.jl 0.10.11 on the untouched rows** (ZF session; the call timed inside Julia after a
warm-up, so compilation is excluded).

| Class | Finding |
|---|---|
| Exact (`certify=true`) | 11–32× slower than Zeebra's exact arm at one worker on the 7 rows it finishes; it times out at 300 s on the other 9. It gains under 1.4× from 16 threads |
| Probabilistic, no bound stated (default) | 1.8–22× slower than grobx's default at one thread on the 14 rows it finishes. At 16 threads it takes 0.46–0.84 of grobx's one-thread time on 8 rows (Katsura, dense MQ, Eco-13, Eco-14) |

**msolve 0.11.0 on the 31-bit development rows** (msolve reads primes below 2³¹; process wall,
startup and printing included; the Zeebra and grobx columns are the Z0 read's). The job stopped
after its first repetition when publication mode refused on machine load; Noon-9 was not reached.

| Class | Finding |
|---|---|
| Exact (`-l 2`) | 2.7–8.8× slower than Zeebra's exact arm at one worker on the 11 rows both finish |
| Probabilistic, no bound stated (`-l 44`, `-l 42`) | `-l 44` is 2.8–4.8× slower than grobx's default at one thread; `-l 42` 3.6–11.8× |

Singular was not run: the M36 scoreboard has no arm for it.

### 13.5 Remaining gap

| Gap | Size | Where the evidence is |
|---|---|---|
| The 31-bit field | Exact ÷ grobx default 1.79–3.76 on the Z0 development rows, Noon-10 aside. Off Noon, grobx is 2.6–8.2× faster at 2³¹ − 1 than at 2⁶⁴ − 59 on the same system; Zeebra's dispatcher 1.4–3.8× | Z0 note §2. M35's 31-bit lane (#1183) is opt-in |
| Eco and dense MQ against grobx's default, one worker | 1.11–1.40 and 1.34–1.38 | §13.3. Against grobx with its random tests closed the same rows are 0.96–1.06 and 0.73–0.74: the gap is what grobx's randomization buys |
| Noon-9 | 1.86–2.02 on every score | §13.3. Noon-10 is 0.35–0.49 |
| Scaling of the exact arm on Eco and Noon | 1.3–1.6× from 16 workers on Eco, none on Noon | §13.3 |

The gap to grobx's default on Eco and dense MQ is the size of grobx's own gain from
randomization. Zeebra's randomized route does not capture it, because the route is conventional F4
and Zeebra's fast route is the signature engine. A Monte Carlo test inside the signature engine was
the alternative (C), and its count failed on Eco.

### 13.6 Negative results and follow-ups

- **Monte Carlo conventional F4 is slower than the exact signature engine** on every panel family,
  at 1 and at 16 workers (Z0 note §2, §13.3).
- **Handover from a signature prefix does not help** (D, [`m36-handover.md`](research/m36-handover.md)).
- **The cross-reducer run test does not meet its rule** (C,
  [`cross-reducer-run-test.md`](research/cross-reducer-run-test.md)).
- **The randomized point pipeline is slower than the exact one** (H,
  [`m36-point-solving.md`](research/m36-point-solving.md)).
- **Cheaper screening cannot reach grobx plain-only**: symbolic preprocessing is 34–45% of the
  route where it trails, and it has no 31-bit lane (Z0 note §4).
- **Tooling:** `scoreboard.py extract` digests every basis in single-threaded Python and ran
  inside the reservation, for 30 minutes or more per timed job. It should run after release.
- **Not done:** score P; the 1, 4, 16 worker ladder (#1216); the pinned read for #1240; a Singular
  column; any read of the untouched rows at Z0, so ZF ÷ Z0 is not stated.
- **Release:** 0.3.0, for the breaking change to `f4_monte_carlo`'s return type (#1326).
