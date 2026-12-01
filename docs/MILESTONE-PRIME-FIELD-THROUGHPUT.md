# M37 — Prime-Field Throughput and the Exact Quadrants against grobx

**Status:** accepted 2026-12-01, with the owner's decisions in §11.
**Tracking issue:** [#1426](https://github.com/mfaulk/zeebra/issues/1426).
**Predecessor:** M36 — Probabilistic Solving and Four-Quadrant Competitiveness with grobx
([`MILESTONE-PROBABILISTIC-SOLVING.md`](MILESTONE-PROBABILISTIC-SOLVING.md); tracker #1329, report
§13): *research delivered, probabilistic target missed*.
**Planning base:** `main` at `40340ba8` (2026-12-01).
**Competitor:** grobx v0.155.1, `8005a2a1670a7264617a6f49eeb2618d7fa21701`.
**Measured at:** nothing is measured here. Every figure is quoted from the note, issue or PR named
beside it and keeps that source's commit and mode.
**Project:** [Zeebra #7](https://github.com/users/mfaulk/projects/7); label `M37`.

**Focus.** M36 ended with the exact dispatcher level with grobx at 64-bit primes on every row but
one, and 1.7–3.8× behind at the 31-bit field. M37 lands the two measured 64-bit kernel changes of
the CPU review (#1406), goes after the 31-bit field, finishes the exact quadrants at 64 bits, and
re-bases memory. The probabilistic gap stays a capped research track.

## 1. Objective

Zeebra meets or exceeds grobx on complete reduced grevlex bases at one worker, exact arm against
exact arm, at 31-bit and 64-bit primes.

| Score | Zeebra arm | grobx arm |
|---|---|---|
| E31: exact, at 2³¹ − 1 and BabyBear | dispatcher, 1 worker | random tests gated off (`grobx-gated`, *modified*, #1332) |
| E64: exact, 64-bit primes | dispatcher, 1 worker | as E31 |
| M: memory | library peak resident memory | whole process |
| D31, D64 (reported, stretch) | dispatcher, 1 worker | default route (probabilistic, no bound stated) |
| Q4b (reported) | dispatcher, 16 workers | `grobx-gated`, one thread |
| msolve, Singular (reported) | dispatcher | read by A and by I, unscored |

The owner's 2026-11-29 decisions carry over: comparisons are guarantee matched to guarantee, so
exact Zeebra against grobx's probabilistic default is a stretch score and not the target;
probabilistic routes stay opt-in for bases.

## 2. Where each score stands

| Score | Standing | Source |
|---|---|---|
| E31 | Not met: 1.70–2.28 behind, Noon-10 aside. Development rows only; no untouched row is at a 31-bit field | [`m36-z0-scores.md`](research/m36-z0-scores.md) §2, at `4ab1027c` |
| E64 | Met on every untouched row but Noon-9 (1.92). Regime means 0.73–0.90 | M36 §13.3, at `c1dc7157` |
| M | Unknown. The library's peak was 1.8–4.5× grobx's before #1310 and #1341; no figure after them exists | [`m35-gap-profile.md`](research/m35-gap-profile.md) §4.1, at `28b86c21` |
| D31 | 1.79–3.76 behind, Noon-10 aside | Z0 note §2 |
| D64 | 0.92–1.03 on Chandrasekhar-H and Katsura, 1.11–1.40 on Eco, 1.34–1.38 on dense MQ, 1.86 on Noon-9 | M36 §13.3 |

**One result postdates M36's read.** The CPU review
([`cpu-performance-review.md`](research/cpu-performance-review.md), at `3176a60e`, development
mode, Thin LTO) found one scalar loop in the signature engine's reducer to be 50–83% of
single-worker cycles on 64-bit fields. A column scan in place of its per-entry bitset, plus 128-bit
delayed-reduction cells, took whole solves to 0.59–0.78× at one worker with identical digests
(MQ-12 at Goldilocks 27.4 → 16.2 s, Eco-13 12.2 → 8.6 s), and Noon-9 to 1.07×. Neither change is in
any figure above. Applied to D64 they would put Eco and dense MQ near or under 1.00, but that is a
product of ratios from two modes and two builds, not a measurement.

Five things stand between this and the scores:

0. **The 64-bit reducer loop** is instruction-bound, and a third of its instructions are
   bookkeeping (CPU review §4.1). This is the best-evidenced gain available and it is not landed:
   #1407 is in progress and #1408 is open.
1. **The 31-bit field.** Off Noon, grobx is 2.6–8.2× faster at 2³¹ − 1 than at 2⁶⁴ − 59 on the
   same system; the dispatcher is 1.4–3.8× (M36 §13.5). The lane (#1183) is a per-batch view: rows
   live as field elements and convert to words and back, under a reuse rule (#1273). grobx stores
   `u32` coefficients for the whole run. On 31-bit rows the lane kernel is only 36–47% of cycles,
   its dense arm is already 4-lane AVX2, and on Katsura and Eco 71–95% of lane time is the scalar
   sparse arm (CPU review §4.1, §5). So the gap is not a missing SIMD kernel.
2. **Noon-9.** It is 1.9× behind on every M36 score while Noon-10 is 2× ahead. It alone keeps E64
   from being met, and no note explains it. The reducer kernel is under 10% of its cycles (CPU
   review §4.1), so no kernel change helps it, and both 64-bit kernel changes cost it 5–7% without
   a guard.
3. **Memory has no current baseline.** Every published figure predates the interreduction fixes.
4. **grobx's randomization.** On Eco and dense MQ the D64 gap is the size of grobx's own gain from
   its random tests (M36 §13.5). Zero rows are 39–77% of the signature route's products
   (`m35-gap-profile.md` §5), and nothing tried in M36 reached them.

## 3. Central bets

- **B0, the measured kernel changes hold in publication mode.** The column scan with a sparsity
  guard (#1407) and a 128-bit lane for primes in [2³², 2⁶⁴) (#1408) were measured in development
  mode on a Thin-LTO build. The bet is that 0.59–0.78× survives fat LTO, a pinned read and the
  guard Noon needs.
- **B1, storage chosen once.** Choosing the coefficient storage per call, words for a field with a
  lane and field elements otherwise, removes the per-batch conversion and puts basis storage, the
  cascade and interreduction on words (#1414). The existing lane gave 1.3–1.9× in the signature
  engine ([`31-bit-lane.md`](research/31-bit-lane.md)). How much of the rest is conversion is not
  measured; #1414's first step counts it. The same count should split the lane's time by arm: if
  the sparse arm dominates, segmented pivots (CPU review O7, a hypothesis) are the next candidate.
- **B2, Noon-9 has one cause.** A route choice, a fixed cost or a stage (#1416). The bet is that it
  is found by attribution and removed without a new mechanism.
  **Read (#1416):** it does not have one.
  [`m37-noon-9-attribution.md`](research/m37-noon-9-attribution.md), at `41a6f456`: the route is
  right and nothing is amortized; symbolic preprocessing is 63% of the gap and its linear reducer
  search is the one removable part (#1434). Noon-10 is ahead because grobx hands over to its
  plain run there.
- **B3, representation.** Id-backed terms (#1240, prototype: term bytes 72 → 12), rows that read
  coefficients from their element (#1415), and a leaner output type (#1342) bring the library's
  peak within 1.5× of grobx's.
- **B4, the handover was read at the wrong primes.** #1324 rejected it almost entirely at 2³¹ − 1.
  Dense MQ at 64 bits is where Monte Carlo F4 beats grobx's plain-only route (0.76–0.93) and where
  the exact arm trails grobx's default most (#1417). This is a read, not a build.

## 4. Work packages

| WP | Issue | Work | Depends on | Bench host |
|---|---|---|---|---|
| A | #1424 | Freeze Z0. Declare the panel with untouched 31-bit rows (§5). Read every score. Re-measure memory | K landed or rejected | yes |
| K | #1407, #1408 | The column scan with a sparsity guard, then a 128-bit lane for 64-bit primes, in the signature engine | #1407 before #1408 | deciding reads |
| B | #1414; #1308 conditional | Count the conversion share and the lane's time by arm; on a pass, prototype per-call storage in the signature engine. The conventional-F4 lane rule only if conversion remains | A's Z0 for deciding reads | deciding reads |
| C | #1416, #1421 | Attribute Noon-9. Count linear generators across the corpus and decide on input preprocessing | — | #1416's clocks |
| D | #1240, #1415, #1342, #1410, #1411 | Pinned read and default decision for id-backed terms. Re-count duplicated coefficients on current `main`, then coefficient-free rows. Output type. Table lookups. Vectorizable monomial product | A's memory baseline | deciding reads |
| E | #1417, #1184 (item 2), #1292 | The 64-bit dense MQ handover read. A count for a zero test that does not depend on run length. Elements the reduced basis drops | — | #1417's pinned read only |
| I | #1425 | Integrate, confirm on untouched rows, write §13 | all | yes |

**Counts first.** Five counts decide what is built: #1414 step 1, #1415 step 1, #1416, #1417
step 1 and #1421. Each is deterministic or reuses an existing harness, and none needs a prototype.

**Laptop-doable stages (`laptop-dev`):** all five counts; the implementation and bit-identical
tests of B, D and C's preprocessing harness; E's product counts. Deciding timings, every grobx
ratio and the memory reads stay on the bench host. K's arithmetic, proof and bit-identical tests
are laptop work; its gains are x86 instruction counts and are read on the bench host.

**Writers are sequential where files overlap.** In `src/grobner/sigf4/` and `src/linalg/lane.rs`:
#1407, then #1408, then #1240, #1415 and #1414, with #1410 in the same engine. K goes first: it is
measured, and it moves the baseline every later package gates against. In `src/grobner/f4/`: #1308 and anything #1417
reopens.

**Outside the milestone unless #1417 passes:** #1419, #1420, #1422 and #1423, the conventional-F4
studies, and #1409, the same kernel changes in conventional F4's accumulator. Also out: #1196
(the CPU review recommends against retrying the 4-lane band and finds little left for explicit
AVX2 in the lane), pair bookkeeping (the last round gave 1.031×, #1185), parallel scaling on Eco
and Noon (#1216), GF(2), and primes below 46341.

## 5. Panel (declared by A before any read)

- **Fields.** Scored: 2³¹ − 1 and BabyBear; 2⁶⁴ − 59 and 2⁶⁴ − 353. Reported: KoalaBear.
  2³¹ − 1 is stored as a canonical residue and BabyBear in Montgomery form, so the two exercise
  different representations through the lane; KoalaBear takes BabyBear's path. A laptop read has
  grobx 2–9× faster on the grevlex basis at the three 31-bit fields
  ([`ao-field-panel.md`](research/ao-field-panel.md)).
- **Regimes.** M36's: R1 Chandrasekhar-H, R2 Katsura and Eco, R3 dense MQ, R4 Noon.
- **Splits.** M36's development and untouched rows, plus untouched rows at the 31-bit fields,
  fixed by A. Tuning touches only development rows.
- **Memory rows.** Eco-13, Chandrasekhar-H 12–13, Katsura-12.

## 6. Gates (pre-declared)

`R` is Zeebra ÷ grobx complete-task time, medians with a paired bootstrap, publication mode.

- **A score is met** under M36's rule: every regime completes on both sides, the geometric-mean
  `R` is at most 1.00 with an upper 95% bound at most 1.05, and no row's median `R` exceeds 1.10.
- **M is met** when the library's peak is at most 1.5× grobx's process peak on every memory row,
  with the call no slower than 1.02× of Z0. The 1.5× is provisional: no figure postdates #1310 and
  #1341, so A reads the ratio and fixes the gate in its note before any package D read, tighter if
  the baseline is already under 1.5×.
- **K's rule.** Each change is adopted on a pinned read of at least 1.10× at one worker on two
  families at a 64-bit prime, with no panel row above 1.02× of Z0, Noon included, and the basis
  digest unchanged.
- **B's go rule (#1414).** The counted conversion and off-lane share is at least 15% of the call on
  two families. Adoption: at least 1.2× at one worker on two families at 2³¹ − 1, no row slower at
  a 64-bit prime, the basis digest and work counters unchanged.
- **D's rule (#1415).** A cut of at least 20% in the library's peak on two of three rows.
- **E's rule (#1417).** A boundary within 1.05× of the exact engine on products earns a pinned
  read; at least 1.10× faster there reopens the handover, and with it #1419–#1423.
- **C's rule (#1421).** At least a tenth of corpus rows have a variable to substitute.
- **A failed go rule is a reject**, recorded, and its hours are not spent.

## 7. Success tiers

- **Research delivered:** A and I complete; every package has an adopt, defer or reject.
- **64-bit kernel:** K adopted, and D64 at or under 1.00 on Eco and dense MQ.
- **64-bit exact:** E64 met, Noon-9 included.
- **31-bit exact:** E31 met.
- **Memory:** M met.
- **Stretch:** D64 met on every regime, or D31 on any.

## 8. Budget and stopping

26 bench-session hours: A 4, K 3, B 6, C 1, D 3, E 3, I 6. One initial experiment and one corrective
iteration per package. Insufficient evidence at the cap is *defer*. M36 spent 10.89 of its 30.

M36's rules hold: grobx is read twice, by A and by I; go rules read counts where they can;
`grobx-certified` runs to a truncated deadline; repetitions follow the gate.

## 9. Order

```
counts (#1414.1, #1415.1, #1416, #1417.1, #1421) ─┐
K (#1407 ─► #1408) ─► A ─┬─► B (#1414, #1308?) ───┤
   ├─► D (#1240 ─► #1415; #1342; #1410; #1411) ───┼─► I
   C (#1416, #1421) ──────────────────────────────┤
   E (#1417 ─► #1419–#1423 if it passes) ─────────┘
```

## 10. Risks

- **K may shrink under fat LTO or behind its guard.** The review's build was Thin LTO and its
  reads were unreserved. A is read after K lands, so Z0 already contains whatever K is worth.
- **The conversion share may be small.** Then B1 fails its go rule and the 31-bit gap needs a
  different explanation. The lane's sparse arm and the stage attribution in A are the fallback,
  and E31 is reported as missed.
- **Two storage implementations** must stay bit-identical. The lane's equality tests are the
  pattern; the cost is permanent.
- **Noon-9 may be a fixed cost that Noon-10 amortizes**, with no rule to change.
- **No untouched 31-bit row exists yet.** A row tuned on cannot confirm, so A fixes the split
  before B reads anything.
- **Three writers in one engine.** #1240, #1415 and #1414 all change the signature engine's
  storage and must land in order.

## 11. Owner decisions (2026-12-01)

1. **The small-prime candidate (#1358) is not merged.** msolve and Singular are unscored columns,
   read by A and by I as in M36. Package B's engineering serves both, and those two reads give
   #1358 current figures to plan from.
2. **The budget is 26 bench-session hours. The memory gate is provisional at 1.5×** and is fixed
   by A once the baseline reads (§6).
3. **E31 is scored at 2³¹ − 1 and BabyBear.** KoalaBear is reported.
4. **D31 and D64 stay reported.** The one tier that reads them is *64-bit kernel*: D64 at or under
   1.00 on Eco and dense MQ.

## 12. Report

Written by I as §13 of this file, in M36 §13's form: header, status per tier, package
dispositions, one scoreboard per score, remaining gap, negative results.
