# M36 — Probabilistic Solving and Four-Quadrant Competitiveness with grobx

**Status:** planned 2026-11-29. §§1–12 are fixed before any deciding measurement; the gates in §6
may be revised on the tracker only before the reading they govern.
**Tracking issue:** [#1329](https://github.com/mfaulk/zeebra/issues/1329).
**Predecessor:** M35 — Exact Finite-Field Competitiveness at One Worker
([`MILESTONE-FINITE-FIELD-COMPETITIVENESS.md`](MILESTONE-FINITE-FIELD-COMPETITIVENESS.md); tracker
#1161, report §18): *research delivered, competitive target missed*.
**Planning base:** `main` at `b97fdfe7` (2026-11-29).
**Competitor:** grobx v0.155.1, `8005a2a1670a7264617a6f49eeb2618d7fa21701`.
**Measured at:** nothing is measured here. Every figure is quoted from the note, issue or PR named
beside it, keeps that source's commit and mode, and is evidence for a hypothesis, not an M36 finding.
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
