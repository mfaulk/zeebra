# M37 — Prime-Field Throughput and the Exact Quadrants against grobx

**Status:** closed 2026-12-03 as *research delivered*; the report is §13. Accepted 2026-12-01,
with the owner's decisions in §11.
**Tracking issue:** [#1426](https://github.com/mfaulk/zeebra/issues/1426).
**Predecessor:** M36 — Probabilistic Solving and Four-Quadrant Competitiveness with grobx
([`MILESTONE-PROBABILISTIC-SOLVING.md`](MILESTONE-PROBABILISTIC-SOLVING.md); tracker #1329, report
§13): *research delivered, probabilistic target missed*.
**Planning base:** `main` at `40340ba8` (2026-12-01).
**Competitor:** grobx v0.155.1, `8005a2a1670a7264617a6f49eeb2618d7fa21701`.
**Measured at:** §13 only: Zeebra `66549b26` (tag `measured/1425-zf`) and, for one memory arm,
`3778ffd4` (tag `measured/1424-z0`), in publication mode; §13.0 has the builds. Every figure in
§1–§12 is quoted from the note, issue or PR named beside it and keeps that source's commit and
mode.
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

## 13. Integration report (#1425)

### 13.0 Header

- **ZF:** `origin/main` at `66549b26` (tag `measured/1425-zf`): the shipping dispatcher
  (`--engine adaptive`) with default arguments, `m34_matrix` built from `git archive` of the tag
  with `--release` (sha256 `d7e914c53463e02e…`).
- **Correction (2026-12-05, #1658):** "shipping" names the route this report measured, not
  the default. `GradedEngine::Adaptive` is opt-in: `F4Options::default()` and the command line
  run conventional F4 ([F4 guide](guide/f4.md#through-the-conventional-entry-points)).
- **Z0:** `3778ffd4` (tag `measured/1424-z0`), the same harness and build
  ([`research/m37-z0-scores.md`](research/m37-z0-scores.md)).
- **grobx:** 0.155.1 at `8005a2a1` through `tools/external/grobx-driver`, one thread in every arm,
  built with `--release` from `main` at `5f4a6201`: default (probabilistic, no bound stated,
  sha256 `e4e954164d380f47…`), `grobx-certified`, and `grobx-gated`, a *modified* build with every
  random test closed (#1332, patch `e565321f…`, sha256 `b831630b18593b2f…`).
- **Builds, both sides:** rustc 1.99.1, `opt-level=3`, thin LTO, 16 codegen units,
  `-C target-cpu=x86-64-v3` (#1459). M36's figures were built with fat LTO; a Zeebra figure here is
  not comparable with an M36 figure as a measure of what changed in the code.
- **Host:** the bench host, publication mode through `tools/bench-job`: CCDs 1–2 reserved, solver
  CPUs 8–23, 300 s in-solver cap, 16 GiB RSS guard.
- **Measured at:** `66549b26` (ZF, untouched rows and the memory rows, 2026-12-02 to 2026-12-03)
  and `3778ffd4` (Z0, as the `z0` arm of the memory job).
- **Evidence:** [`research/1425-m37-i/`](../research/1425-m37-i/README.md). Every range in this
  section is printed by `tables.py` there or read off the tables it cites.

### 13.1 Status

| Tier (§7) | Status | Evidence |
|---|---|---|
| **Research delivered** | **met** | A and I are complete. Every package has an adopt, defer or reject (§13.2) |
| **64-bit kernel** | **missed, by two rows** | K's column scan is adopted and its 128-bit lane rejected. D64 on Eco is 0.88–0.90 on three rows and 1.05 on Eco-13; on dense MQ it is 0.99 and 1.01 |
| **64-bit exact** (E64) | **missed on one row** | Every untouched row is at 0.28–0.84 but Noon-9, at 1.56 |
| **31-bit exact** (E31) | **missed** | 1.29–2.07 behind on every BabyBear row but Noon-10 (0.38) |
| **Memory** (M) | **missed on Eco-13** | Returning the basis as rows over shared columns, six of eight cells are inside 1.5× and Eco-13 is at 2.63 and 1.58. With the default output every cell is at 2.05–3.67 |
| **Stretch** | **missed** | D64 misses on Noon-9 (1.55) and D31 on every regime but Noon |

**M37 is scored _research delivered_.** At 64-bit primes the exact dispatcher is now ahead of grobx
with its random tests closed on every panel row but Noon-9, at one worker, by 1.2–3.6×. At the
31-bit field it is still 1.3–2.1× behind, and no package found a change that closes it.

### 13.2 Package dispositions

Hours are solver hours summed over a job's attempts.

| Package | Disposition | Gate figures | Bench hours | Budget |
|---|---|---|---:|---:|
| K #1407 | **adopt** | The column scan, on by default ([`reducer-column-scan.md`](research/reducer-column-scan.md)) | 1.31 for both | 3 |
| K #1408 | **reject**; stays off | Beside the column scan the 128-bit lane is 1.09–1.16× slower on Katsura, Eco and Chandrasekhar-H and 1.69–1.82× on dense MQ, against a rule of 1.10× faster (same note, §6) | | |
| A #1424 | **done**: Z0, the panel with untouched 31-bit rows, every score, the memory baseline and the fixed gate | E64 missed on Noon-9 only; E31 and M missed ([`m37-z0-scores.md`](research/m37-z0-scores.md)) | 3.99 | 4 |
| B #1414 | **reject** | The counted conversion and off-lane share is 3.6–7.7% of the call, against 15% on two families ([`m37-lane-conversion-count.md`](research/m37-lane-conversion-count.md)) | 0 | 6 |
| B #1438, #1486 | **reject**; not built | The sparse-arm census meets its rule to the letter on Katsura and dense MQ, but the arm is 3% of dense MQ's call, so only Katsura could reach 1.2× ([`m37-sparse-arm-runs.md`](research/m37-sparse-arm-runs.md)) | 0 | |
| B #1308 | **defer** | The laptop stage merged a per-batch rule for conventional F4's lanes, off by default (PR #1480). The bench-host read was not taken | 0 | |
| C #1416, #1434 | **adopt** | Noon-9 attributed to the reducer search; the lead index is on by default. Switched inside one binary, Noon-9 runs 1.11–1.14× faster and no other row is above 1.017. A two-commit A/B has Katsura-12 and MQ-12 at 1.041 at 2⁶⁴ − 59, a code-placement effect that is not the index (#1488) ([`m37-reducer-index.md`](research/m37-reducer-index.md)) | 0 (development mode) | 1 |
| C #1421 | **done; no change** | The rule is met (36.8% of corpus rows have a linear generator that leads a variable), but a substitute is taken on 4.6% of rows and on no panel row ([`m37-linear-generator-count.md`](research/m37-linear-generator-count.md)). The preprocessing is #1431, open | 0 | |
| D #1342 | **adopt** | `ColumnBasis`, a second return type ([`m37-output-type.md`](research/m37-output-type.md)) | 0 | 3 |
| D #1240 | **adopt** | Id-backed terms on by default: on ÷ off 0.963–0.992 at one worker, peaks down 38–50% on the memory rows with the column basis ([`m37-id-terms-default.md`](research/m37-id-terms-default.md) §8) | 0.80 | |
| D #1415 | **adopt**, steps 1 and 2 on reducer rows | Shared reducer-row coefficients on by default: peak down 18.6–51.9%, on ÷ off 0.940–1.002 ([`m37-reducer-row-coefficients.md`](research/m37-reducer-row-coefficients.md) §6). Step 3, 2-byte columns, was not built | 0.87 | |
| D #1410 | **defer** | The laptop prototypes were 1.00–1.17× slower; the bench-host read was not taken ([`monomial-table-probes.md`](research/monomial-table-probes.md)) | 0 | |
| D #1411 | **merged** (PR #1429) | No bench-host read was taken in this milestone | 0 | |
| E #1417 | **reject** | The handover at its best boundary is 1.21–1.53× slower than the exact signature engine at 2⁶⁴ − 59 ([`m37-handover-64-bit.md`](research/m37-handover-64-bit.md) §5). #1419–#1423 stay out | 0.76 | 3 |
| E #1184 item 2 | **reject as built**; follow-up #1496 | The count was a go. The prototype passes its gate at 2⁶⁴ − 59 (1.43× and 1.57×) and fails at 2³¹ − 1 (best 1.18×); it loses at 16 workers ([`m37-row-zero-test.md`](research/m37-row-zero-test.md)). The code is at tag `measured/1184-row-zero-test-prototype`, not on `main` | 0 (development mode) | |
| E #1292 | **defer** | No route found once #1417 was rejected | 0 | |
| I #1425 | **done**: this report | §13.3–13.7 | 4.62 | 6 |

12.35 of the 26 budgeted bench hours were spent.

### 13.3 Scoreboard: untouched rows at ZF

Median seconds of the call, 5 repetitions. The five rows over 60 s have 2 or 3: their job stopped
at 44 of 60 attempts when publication mode refused on machine load, and a refused job cannot be
resumed. 1 of 524 timed attempts was flagged contaminated and is excluded. Every completed arm on
a row returns the same basis digest. grobx's default states no bound; grobx gated is exact.
`@w59` is 2⁶⁴ − 59 and `@wide64` is 2⁶⁴ − 353.

| Row | Exact, 1 | Exact, 16 | grobx default | grobx gated | Exact ÷ default | Exact ÷ gated | Exact@16 ÷ gated |
|---|--:|--:|--:|--:|--:|--:|--:|
| eco-12@babybear | 0.99 | 0.90 | 0.35 | 0.52 | 2.82 | 1.89 | 1.72 |
| eco-13@babybear | 6.11 | 4.63 | 1.71 | 3.16 | 3.58 | 1.93 | 1.46 |
| eco-14@babybear | 48.76 | 31.66 | 15.35 | 25.75 | 3.18 | 1.89 | 1.23 |
| gen-chandrasekhar-h-11@babybear | 0.70 | 0.59 | 0.38 | 0.38 | 1.83 | 1.83 | 1.52 |
| gen-chandrasekhar-h-12@babybear | 3.15 | 2.18 | 1.81 | 1.82 | 1.74 | 1.73 | 1.20 |
| gen-chandrasekhar-h-13@babybear | 15.61 | 9.43 | 9.97 | 10.05 | 1.57 | 1.55 | 0.94 |
| gen-chandrasekhar-h-14@babybear | 81.59 | 45.84 | 62.04 | 63.03 | 1.32 | 1.29 | 0.73 |
| katsura-12@babybear | 1.49 | 0.73 | 0.71 | 0.82 | 2.11 | 1.82 | 0.89 |
| katsura-13@babybear | 11.77 | 3.37 | 4.86 | 5.69 | 2.42 | 2.07 | 0.59 |
| mq-full-11-s0@babybear | 0.95 | 0.63 | 0.40 | 0.61 | 2.39 | 1.55 | 1.03 |
| mq-full-12-s0@babybear | 6.35 | 2.70 | 2.37 | 3.96 | 2.68 | 1.60 | 0.68 |
| noon-10@babybear | 7.71 | 7.56 | 16.12 | 20.26 | 0.48 | 0.38 | 0.37 |
| noon-9@babybear | 0.94 | 1.00 | 0.55 | 0.56 | 1.71 | 1.70 | 1.80 |
| eco-12@wide64 | 1.34 | 1.07 | 1.53 | 1.61 | 0.88 | 0.83 | 0.67 |
| eco-13@wide64 | 8.73 | 6.12 | 8.33 | 11.09 | 1.05 | 0.79 | 0.55 |
| eco-14@w59 | 70.15 | 43.88 | 78.90 | 96.88 | 0.89 | 0.72 | 0.45 |
| eco-14@wide64 | 71.31 | 44.48 | 79.09 | 97.46 | 0.90 | 0.73 | 0.46 |
| gen-chandrasekhar-h-11@wide64 | 0.86 | 0.60 | 0.98 | 1.02 | 0.88 | 0.84 | 0.59 |
| gen-chandrasekhar-h-12@wide64 | 3.98 | 2.21 | 4.93 | 5.29 | 0.81 | 0.75 | 0.42 |
| gen-chandrasekhar-h-13@wide64 | 20.58 | 9.86 | 26.35 | 28.96 | 0.78 | 0.71 | 0.34 |
| gen-chandrasekhar-h-14@w59 | 108.70 | 48.47 | 148.92 | 166.41 | 0.73 | 0.65 | 0.29 |
| gen-chandrasekhar-h-14@wide64 | 107.87 | 48.66 | 147.34 | 164.87 | 0.73 | 0.65 | 0.30 |
| katsura-12@wide64 | 2.46 | 0.78 | 3.59 | 5.00 | 0.69 | 0.49 | 0.16 |
| katsura-13@w59 | 18.88 | 3.82 | 26.36 | 35.72 | 0.72 | 0.53 | 0.11 |
| katsura-13@wide64 | 18.82 | 3.82 | 26.35 | 35.73 | 0.71 | 0.53 | 0.11 |
| mq-full-11-s0@wide64 | 2.82 | 0.75 | 2.78 | 5.14 | 1.01 | 0.55 | 0.15 |
| mq-full-12-s0@wide64 | 19.18 | 3.42 | 19.41 | 36.01 | 0.99 | 0.53 | 0.09 |
| noon-10@wide64 | 7.73 | 7.47 | 19.15 | 27.84 | 0.40 | 0.28 | 0.27 |
| noon-9@wide64 | 0.98 | 1.03 | 0.63 | 0.63 | 1.55 | 1.56 | 1.63 |

The scores, from [`score.md`](../research/1425-m37-i/score.md) (regime geometric means with
paired-bootstrap 95% intervals):

| Score | Arms | R1 Chandrasekhar-H | R2 Katsura, Eco | R3 dense MQ | R4 Noon | Verdict |
|---|---|---|---|---|---|---|
| E31 | exact, 1 ÷ grobx gated, BabyBear | 1.592 (1.581–1.605) | 1.921 (1.909–1.928) | 1.577 (1.550–1.587) | 0.803 (0.796–0.858) | missed on every row but Noon-10 |
| E64 | exact, 1 ÷ grobx gated, 64-bit | 0.720 (0.716–0.723) | 0.629 (0.627–0.635) | 0.540 (0.538–0.547) | 0.656 (0.653–0.661) | missed: Noon-9 at 1.56 |
| D31 | exact, 1 ÷ grobx default | 1.604 (1.593–1.620) | 2.681 (2.644–2.691) | 2.531 (2.478–2.567) | 0.906 (0.892–0.961) | reported; missed |
| D64 | exact, 1 ÷ grobx default | 0.784 (0.781–0.787) | 0.808 (0.806–0.815) | 0.999 (0.998–1.011) | 0.790 (0.783–0.795) | reported; missed: Noon-9 at 1.55 |
| Q4b31 | exact, 16 ÷ grobx gated | 1.057 (1.052–1.064) | 1.029 (1.019–1.041) | 0.837 (0.821–0.841) | 0.819 (0.816–0.824) | reported; missed |
| Q4b64 | exact, 16 ÷ grobx gated | 0.374 (0.372–0.375) | 0.252 (0.251–0.262) | 0.118 (0.115–0.128) | 0.660 (0.656–0.684) | reported; missed: Noon-9 at 1.63 |
| C31, C64 | exact, 1 ÷ `grobx-certified` | < 0.5 | < 0.5 | < 0.5 | < 0.5 | met; strict dominance |

- Z0 was read on the development rows, so ZF ÷ Z0 is stated only on the memory rows (§13.4):
  0.895–0.974 there.
- C31 and C64 are met only in the sense of §8: `grobx-certified` was stopped at twice Zeebra's
  probe time on every row and never finished, so its true time is unknown.
- Q4b puts Zeebra at 16 workers against grobx at one thread, as §6 defines it.
- **Correction (2026-12-05, #1658):** Q4b is not a standing. grobx 0.202.1 is multi-threaded,
  and M38 voided the comparison
  ([M38 §2a](MILESTONE-SPARSE-LANE.md#2a-grobx-02021)); M38 and M39 read Zeebra's workers
  against grobx's threads.
- No untouched row is at KoalaBear or 2³¹ − 1; the 31-bit confirmation is at BabyBear.

### 13.4 Memory

The library's peak against grobx's at the call's return, both `call_peak_rss_bytes`, on package
A's rows: job `d5e55f705997`, three arms, five repetitions, one worker, no attempt flagged. The
grobx column is Z0's read; the pin has not changed. MiB.

| Row | grobx at return | Z0 | ZF | ZF, column basis | M at Z0 | M at ZF | M, column basis | Call, ZF ÷ Z0 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| `eco-13@m31` | 60 | 393 | 222 | 159 | 6.50 | 3.67 | 2.63 | 0.956 |
| `gen-chandrasekhar-h-12@m31` | 107 | 350 | 308 | 156 | 3.28 | 2.88 | 1.46 | 0.969 |
| `gen-chandrasekhar-h-13@m31` | 366 | 1304 | 1143 | 525 | 3.56 | 3.12 | 1.44 | 0.962 |
| `katsura-12@m31` | 55 | 182 | 163 | 77 | 3.31 | 2.97 | 1.41 | 0.943 |
| `eco-13@w59` | 80 | 413 | 206 | 126 | 5.17 | 2.58 | 1.58 | 0.920 |
| `gen-chandrasekhar-h-12@w59` | 147 | 355 | 301 | 135 | 2.41 | 2.05 | 0.91 | 0.950 |
| `gen-chandrasekhar-h-13@w59` | 507 | 1303 | 1133 | 449 | 2.57 | 2.24 | 0.89 | 0.974 |
| `katsura-12@w59` | 72 | 186 | 155 | 54 | 2.57 | 2.15 | 0.75 | 0.895 |

- The gate's time clause holds: no row is slower than at Z0, with either output.
- The default output is the hash-map polynomial type; the column basis (`f4_columns_reported`,
  #1342) is what brings a row inside the gate.
- Eco-13 is the one row outside 1.5× with the column basis. Step 3 of #1415 was not built.

### 13.5 Unscored comparand column

**msolve 0.11.0 on the untouched BabyBear rows**, one attempt a cell, by process wall (startup and
printing included). Job `e1d9d68d9af1` stopped at 70 of 78 attempts on machine load; Noon-9 and
two Noon-10 cells were not reached. The table is
[`msolve.md`](../research/1425-m37-i/msolve.md); msolve's bases were not digested for it.

| Class | Finding |
|---|---|
| Exact (`-l 2`) | Zeebra's exact arm takes 0.10–0.35 of msolve's time at one worker on the 11 rows both finish, and 0.05–0.55 at 16. msolve times out on Chandrasekhar-H 14 at one worker |
| Probabilistic, no bound stated (`-l 44`) | Zeebra's exact arm takes 0.13–1.14 of msolve's time at one worker: slower on Eco-14 only (1.14), level on Eco-13 (1.00) |

Singular and Groebner.jl were not run.

### 13.6 Remaining gap

| Gap | Size | Where the evidence is |
|---|---|---|
| The 31-bit field | Exact ÷ grobx gated 1.29–2.07 on BabyBear, Noon-10 aside; against grobx's default 1.32–3.58 | §13.3. The conversion share is 3.6–7.7% of the call (B), so storage is not the cause. The lane's sparse arm is where the 31-bit rows spend their time |
| Noon-9 | 1.55–1.80 on every score, down from 1.86–2.02 at M36 | §13.3. Noon-10 is 0.27–0.48 |
| Eco-13 and dense MQ against grobx's default at 64 bits | 1.05 and 0.99–1.01 | §13.3. Against grobx gated the same rows are 0.79 and 0.53–0.55 |
| Memory on Eco-13 | 2.63 and 1.58 against a gate of 1.5, with the column basis | §13.4 |
| Scaling of the exact arm on Eco and Noon | 16 workers take 0.62–0.91 of the one-worker time on Eco and 0.97–1.06 on Noon | §13.3 |

### 13.7 Negative results and follow-ups

- **The 128-bit lane for 64-bit primes is slower on the bench host**, the opposite of the laptop's
  reading (K, #1408).
- **Per-call coefficient storage has no ceiling worth building for** (B, #1414).
- **Handover from a signature prefix does not help at 64 bits either** (E, #1417).
- **A sketch zero test pays at 64 bits and not at 31**, and not under the parallel schedule
  (E, #1184; follow-up #1496, whose laptop stage has merged).
- **Substituting linear generators changes almost nothing on the panel** (C, #1421).
- **The pivot loop's speed depends on code placement.** One loop read from 0.93 to 1.33 of the
  call across four forms of its source (#1415), and a two-commit A/B moved Katsura-12 and MQ-12 by
  4% with no change to their code (#1488). A pinned read should follow any edit near it.
- **`m34_matrix`'s process peak is above the library's on some rows.** It is 735 MiB on
  Chandrasekhar-H 13 at 2⁶⁴ − 59 where the library's is 449 (#1415's note, §6); where in the
  harness was not traced.
- **Tooling:** a job stopped by `mode-refused` cannot be resumed, so a long job loses its tail to
  one loaded minute. `m37_scoreboard.py extract` on msolve output did not finish in useful time,
  and the msolve table was read from the journal's walls.
- **Not done:** the pinned publication read of #1434's index; #1415 step 3; #1410's and #1308's
  bench reads; a Singular or Groebner.jl column; a 2³¹ − 1 or KoalaBear untouched row.
- **Release:** a minor version, for the `F4Options` sub-structs (#1304) and the new default
  fields.
