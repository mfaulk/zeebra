# M44 — Breaking the Four-Hour Barrier

**Status:** integrated 2026-12-23 at `7c194615`; scored **Minimum** (§6). Planned 2026-12-15. Tracker [#2144](https://github.com/mfaulk/zeebra/issues/2144).

**Measured at:** `b49e7e85` for the [M43 frontier runs](research/m43-f-frontier.md),
`21b3fe57` for the [AIR comparison](research/m43-c-throughput.md), and
`9b61b171` and `6c1e9ad3` for the [baseline and integration sessions](research/m43-i-integration.md)
with grobx `0ac297af`. All measurements quoted here come from M43. The M44 figures are targets and budgets.

## 1. Objective

Complete a verified exact grevlex basis within four hours and 256 GiB on a public instance where every applicable pinned competitor hits a resource limit. The first targets are Goldilocks Poseidon2 with two full and four partial rounds and BabyBear bilinear 9×9. Measure time to one verified point separately.

[The M43 report](MILESTONE-PARALLEL-FRONTIER.md#13-integration-report-1911) establishes three advances shared with grobx and msolve. Neither four-hour stop exhausted memory. A stack sample identifies a place to measure, but cannot tell us how much work remains or how much can run concurrently.

| M43 observation | Decision for M44 |
|---|---|
| Poseidon2 stopped at 53.4 GiB. Elimination took 12,261 of 12,316 staged seconds. | Separate pivot discovery from reductions against existing pivots. |
| Bilinear 9×9 reached 104.8 GiB in a flagged run. Batch 9 spent about an hour on one thread. Batch 10 spent 9,440 seconds with 32 workers busy. | Measure both stages and repeat cleanly. The previous grobx run ended on campaign budget. |
| AIR heights 1 and 2 took 15.1× and 27.6× grobx default time at 32 workers. | Measure work across the whole call. Elimination accounted for less than 2%. |
| The same grobx binary varied by 1.7–1.9× at 32 workers across sessions. | Pair within reservations and disclose between-session spread. |

## Phase 0 — Stabilization

Start laptop work in B–H immediately. Keep prototypes opt-in until the baseline (Z0) is frozen. Phase 0 shares A’s five P620 hours. Record any shortfall and reallocate from optional runs before dropping a required check.

**First P620 action · [#2139](https://github.com/mfaulk/zeebra/issues/2139).** Check the cache-sweeper warning on [#2135](https://github.com/mfaulk/zeebra/issues/2135). If `/buildcache/cargo-target/zeebra-1855-driver` still contains the pinned M43 binaries, preserve them with the directory’s `.sweep-keep` marker and record hashes before running comparisons. If missing, record the loss and identify any rebuild separately. Do not silently substitute a new binary in the historical comparison.

**Before freezing Z0**, close these four issues and link the evidence in [#2145](https://github.com/mfaulk/zeebra/issues/2145).

| Issue | Evidence required |
|---|---|
| [#2027](https://github.com/mfaulk/zeebra/issues/2027) | Separate engine solve time from process wall. Demonstrate how a timeout during driver output is classified. |
| [#1953](https://github.com/mfaulk/zeebra/issues/1953) | Report per-stage thread-seconds alongside wall in both engines. Document overhead and sampled counters so waiting workers can be distinguished from serial work. |
| [#2018](https://github.com/mfaulk/zeebra/issues/2018) | Run pinned before/after guards for [#1936](https://github.com/mfaulk/zeebra/issues/1936) at one and eight workers, including AIR heights 1 and 2 with pair-update clocks. Resolve any regression over 1.02× before choosing Z0. |
| [#2139](https://github.com/mfaulk/zeebra/issues/2139) | Repeat matched MQ-20 sessions on both fields. Document the scoring protocol, disclose spread and withhold unstable rankings. A defensible comparison rule suffices. Track any remaining hardware diagnosis separately. |

**Before broad parallel integration**, stabilize the scheduling-sensitive F4 test ([#1887](https://github.com/mfaulk/zeebra/issues/1887)) and confirm that the nightly all-targets build fits runner memory ([#2065](https://github.com/mfaulk/zeebra/issues/2065)). Respect existing claims. These CI checks can run alongside the four baseline tasks.

## 2. Work and budget

| Package | Priority | P620 hours | Laptop development | P620 validation |
|---|---|---:|---|---|
| 0 + A · Stabilization and baseline | P0 | 5 | [#1953](https://github.com/mfaulk/zeebra/issues/1953), [#2027](https://github.com/mfaulk/zeebra/issues/2027) | [#2145](https://github.com/mfaulk/zeebra/issues/2145), [#2139](https://github.com/mfaulk/zeebra/issues/2139), [#2018](https://github.com/mfaulk/zeebra/issues/2018) |
| B · Conventional F4 | P0 | 8 | [#2146](https://github.com/mfaulk/zeebra/issues/2146), [#2155](https://github.com/mfaulk/zeebra/issues/2155) | [#2136](https://github.com/mfaulk/zeebra/issues/2136) |
| C · Signature F4 | P0 | 8 | [#1952](https://github.com/mfaulk/zeebra/issues/1952), [#2147](https://github.com/mfaulk/zeebra/issues/2147), [#2156](https://github.com/mfaulk/zeebra/issues/2156) | [#2137](https://github.com/mfaulk/zeebra/issues/2137) |
| D · Wide AIR systems | P0 | 6 | [#2148](https://github.com/mfaulk/zeebra/issues/2148), [#1916](https://github.com/mfaulk/zeebra/issues/1916), [#1938](https://github.com/mfaulk/zeebra/issues/1938), [#1939](https://github.com/mfaulk/zeebra/issues/1939), [#1941](https://github.com/mfaulk/zeebra/issues/1941), [#1955](https://github.com/mfaulk/zeebra/issues/1955) | [#2157](https://github.com/mfaulk/zeebra/issues/2157) |
| E · Avoid redundant elimination | P1 | 5 | [#2149](https://github.com/mfaulk/zeebra/issues/2149), [#2150](https://github.com/mfaulk/zeebra/issues/2150) | [#2158](https://github.com/mfaulk/zeebra/issues/2158) |
| F · Frontier campaign | P0 | 26 | [#2151](https://github.com/mfaulk/zeebra/issues/2151), [#1593](https://github.com/mfaulk/zeebra/issues/1593) | [#2159](https://github.com/mfaulk/zeebra/issues/2159), [#2138](https://github.com/mfaulk/zeebra/issues/2138) |
| G · One verified point | P1 | 6 | [#2154](https://github.com/mfaulk/zeebra/issues/2154), [#1966](https://github.com/mfaulk/zeebra/issues/1966) | [#2160](https://github.com/mfaulk/zeebra/issues/2160), [#1778](https://github.com/mfaulk/zeebra/issues/1778) |
| H · Peak memory and output | P1 | 3 | [#2152](https://github.com/mfaulk/zeebra/issues/2152), [#2153](https://github.com/mfaulk/zeebra/issues/2153), [#1759](https://github.com/mfaulk/zeebra/issues/1759), [#1228](https://github.com/mfaulk/zeebra/issues/1228) | [#2133](https://github.com/mfaulk/zeebra/issues/2133) |
| I · Integration and report | P0 | 5 | — | [#2161](https://github.com/mfaulk/zeebra/issues/2161) |

The 72 hours count P620 child wall across all solvers, including concurrent queues. This is a ceiling. Return unused time to F and record reallocations. A laptop issue can advance without the P620. Existing issues retain their own final validation requirements. The linked host issue owns the scored measurement. Respect existing claims.

Complete the Phase 0 measurement checks before freezing Z0 in A. Change defaults only after the freeze. Run B and C independently, then E against the best accepted path. D can proceed in parallel. F needs A, B and C verdicts for its primary cases. G needs the B verdict. I closes the measured tree after the package decisions.

## 3. Experiments and decisions

### A · Comparable measurements

Check current stable releases, then pin all three revisions, build flags, drivers, inputs, routes, order, seed, CPU masks and resource limits. Use release builds and the repository benchmark runner in publication mode. Reproduce the M43 guards and reference rows. Alternate matched arms in the same reservation. Repeat unstable MQ cells across sessions. Record frequency, background load, thread-seconds, stage wall, engine time, process wall and both peaks. Distinguish a returned solve from a driver still serializing the result. Withhold rankings that change sign across sessions until explained.

### B · Conventional F4

Use [#2146](https://github.com/mfaulk/zeebra/issues/2146) on small cases, then sample Rₚ=3 and a bounded Rₚ=4 run in [#2136](https://github.com/mfaulk/zeebra/issues/2136). Count independent rows, new pivots, reuse, density, memory traffic and scratch by batch. In [#2155](https://github.com/mfaulk/zeebra/issues/2155) schedule independent targets by estimated work with private accumulators and shared immutable pivots. If pivot creation imposes order, test panels with deterministic barriers. Keep a serial fallback. Require replay equality before testing on the P620. Target 2× faster elimination on preselected large batches, confirm whole-call improvement, and aim for a two-hour Rₚ=4 completion as a stretch.

### C · Signature F4

Capture representative small and wide-field cases with the available replay tools and [#1952](https://github.com/mfaulk/zeebra/issues/1952). Preserve row provenance, pivot dependencies and signatures when reducing a capture. Use [#2147](https://github.com/mfaulk/zeebra/issues/2147) to identify legal pivot prefixes. In [#2156](https://github.com/mfaulk/zeebra/issues/2156) divide work within the dominant bidegree class. The previous split across classes left 96% of work together. Verify signature admissibility and deterministic publication. Profile band workers separately. Target T32/T8 ≤ 0.60 on 4×12 and at least 25% less wall on Goldilocks 8×8 relative to Z0. If 9×9 still stops, quantify the ordered work and the unfinished parallel batch.

### D · AIR chains

Extend the [M43 attribution](research/m43-c-throughput.md) with [#2148](https://github.com/mfaulk/zeebra/issues/2148). Measure setup, basis insertion, monomial creation, pair updates, divisibility tests, sorts, copies and allocations. Eliminating a 39% stage alone gives at most 1.64×. Rank compact pairs, cached degrees, sparse exponents and parallel updates by total recoverable time. Check #268 and [#1942](https://github.com/mfaulk/zeebra/issues/1942) before repeating rejected work. Test individual changes before combining. Compare heights 1–3 at 1, 8 and 32 workers with narrow controls. Report grobx default and plain F4 independently. Target 2× faster calls than Z0 at each height, with ≤5× grobx default as a stretch. Report whether workers help.

### E · Reduce work before adding workers

Replay block triangular solves for D − CA⁻¹B, selective interreduction and bounded reuse across batches. Measure fill, invalidations, redundant operations and storage. Preserve signature constraints. Build at most one candidate if projected net whole-call savings reach 20% and its original gates hold. For M5GB-style reuse consult [#1031](https://github.com/mfaulk/zeebra/issues/1031) and [#1032](https://github.com/mfaulk/zeebra/issues/1032). Otherwise report the bound and release the budget.

### F · Campaign order

**Before the campaign**, record four checks in [#2159](https://github.com/mfaulk/zeebra/issues/2159). Start them alongside the early solver work.

- [#1952](https://github.com/mfaulk/zeebra/issues/1952) · Demonstrate a deterministic capture and replay with matching pivots and output before reserving long elimination runs.
- [#2133](https://github.com/mfaulk/zeebra/issues/2133) · Verify bounded postprocessing and separate solver and process peaks on representative dense MQ output.
- [#1759](https://github.com/mfaulk/zeebra/issues/1759) · Validate the derived limits in H. Reproduce the 64 GiB MQ-15 case and check Noon-11 and sd-fee-2. A premature internal refusal must be reported separately from actual resource exhaustion.
- [#1593](https://github.com/mfaulk/zeebra/issues/1593) · At GF(2³¹ − 1), verify msolve’s `-l 42` result on the pinned build or exclude that configuration and use a verified alternative. Record the choice before entering affected rows. Unrelated fields can proceed.

Reserve equal 32-worker arms at four hours and 256 GiB per process. A full reservation for Poseidon2 costs eight hours if msolve still refuses Goldilocks. Bilinear costs twelve hours for three engines. Confirm capabilities before allocating. With 26 hours, the remaining six hours alone cannot fund another full three-engine comparison. Reuse qualifying final-tree measurements once, and spend returned hours in order.

1. Goldilocks Poseidon2 Rₚ=4 and BabyBear bilinear 9×9. Preserve the M43 fixtures and seeds.
2. Close [#2138](https://github.com/mfaulk/zeebra/issues/2138) gaps on AIR heights 3–4, Goldilocks bilinear 8×8, dense MQ-16 over M31 and Goldilocks, and Feistel-MiMC r10. Historical backfills remain separate if revisions or worker counts differ.
3. Attempt KoalaBear Rₚ=4, the next AIR height, planted MQ-24 over M31, planted MQ-26 over GF(31), and MinRank d=2 q=12 over GF(32003), subject to fixture checks and budget.
4. An optional eight-hour, 384 GiB experiment uses only remaining hours and has its own table. It cannot earn a selected-tier score.

Record completion, time limit, memory limit, unsupported input, driver failure, invalid output, contamination, budget stop or unattempted for every arm. A lead requires a verified completion and actual time or memory stops for all applicable competitors, with at least one applicable rival. A driver digest timeout after solving cannot establish a solver lead. Count distinct system types separately from field ladders.

### G · Verified points

Measure Goldilocks Rₚ=3 at 16 and 32 workers. Separate basis, operator construction, conversion, root recovery and substitution into original equations. Target 20% less total time at 32 workers versus Z0. M43's 325.4 seconds was one observation. Model D=117,649 only if the degree pattern persists. One dense eight-byte matrix would consume about 103 GiB. Calibrate sparse, matrix-free and Wiedemann estimates against D=16,807, including live temporaries, certificates and verification. Give a feasibility verdict before attempting conversion.

### H · Memory

Run the limit checks in [#1759](https://github.com/mfaulk/zeebra/issues/1759) before F. Separate library and process peaks on dense MQ-16. Confirm streaming output preserves canonical digests. Calibrate batch forecasts against observed storage, per-worker scratch and retained allocations. Track checkpoint/resume [#1228](https://github.com/mfaulk/zeebra/issues/1228) independently as a complement. A resumed run cannot substitute for a fresh timed attempt. Defer disk-backed elimination, GPU work and learned dispatch.

### Scope decisions

For M44, count distinct system types as families and report field ladders separately ([#2140](https://github.com/mfaulk/zeebra/issues/2140)). This leaves M43’s historical score unchanged. Keep 32 workers as the primary comparison. Defer 56-worker qualification ([#2130](https://github.com/mfaulk/zeebra/issues/2130)), 64-worker runner contamination ([#1762](https://github.com/mfaulk/zeebra/issues/1762)) and moving measurement records ([#1301](https://github.com/mfaulk/zeebra/issues/1301)) to later work.

## 4. Adoption and scoring

Carry forward [M43 §6](MILESTONE-PARALLEL-FRONTIER.md#6-gates-pre-declared), including route regret and conversion equality. Freeze the guard list, representative batches and held-out seeds in A. Require exact canonical basis agreement or independent exact verification when no reference exists. Verify recovered points against original equations. Keep failed candidates disabled and document why.

- No guard slower than 1.02× Z0. No previously completed rung may regress to a stop.
- Per matched cell, median paired peak ratio ≤ 1.10 and every attempt ≤ 1.25. Compare like-for-like peaks. Report harness costs separately.
- A single clean completion establishes reach. A published speed claim requires nine clean pairs on a held-out row, matched worker counts, spread and the M43 statistical checks. Mark smaller samples descriptive. Never infer a speedup from a timeout.
- Report targets independently. Missing evidence earns no credit. A package can close with a measured rejection.

| Tier | Required evidence with all guards passing |
|---|---|
| Minimum | B reaches 2× on selected elimination batches with a faster call, or C cuts 8×8 wall by 25%. |
| Successful | At least one primary completion and 2× faster AIR calls at heights 1–3. |
| Strong | A matched competitive frontier lead and bilinear 4×12 T32/T8 ≤ 0.60. |
| Exceptional | Both primary completions and 20% lower verified point time at D=16,807. |

## 5. Integration report

[#2161](https://github.com/mfaulk/zeebra/issues/2161) will append the frozen revisions, benchmark commands, raw record links, package verdicts, matched competitor table, verified point breakdown, guard and memory results, held-out evidence, budget ledger and unresolved rows. Record the highest supported tier and any missed lower criteria. Update the research index and guide at integration. Keep public performance comparisons scoped to measured current versions and equivalent tasks.

## 6. Integration report (#2161)

**M44 scores Minimum, on descriptive evidence. The four-hour barrier stands:** neither Goldilocks
Poseidon2 R_P = 4 nor BabyBear bilinear 9×9 completes for Zeebra, grobx or msolve under four
hours and 256 GiB at 32 workers. The final tree is `7c194615` (`m34_matrix` `15273c65…`), read beside
Z0 `9b61b171` on reserved CCDs 1–4 in publication mode. The full read is
[`m44-i-integration.md`](research/m44-i-integration.md); the records are
[`research/2161-integration/`](../research/2161-integration/README.md).

| Tier | Status | Evidence |
|---|---|---|
| Minimum | **met**, descriptive, with the opt-in ranked cascade | C cuts bilinear 8×8 wall at 32 workers to 0.461× Z0 at Goldilocks and 0.284× at BabyBear, one attempt per arm ([`2137-ranked-cascade-p620.md`](research/2137-ranked-cascade-p620.md)) |
| Successful | missed | D's AIR target is met (2.48–5.90× Z0 at heights 1–3, on by default), but there is no primary completion ([`m44-f-frontier.md`](research/m44-f-frontier.md)) |
| Strong | missed | Held-out bilinear 4×12 T32/T8 is 0.554 with the ranked cascade (0.731 on the default route), but there is no matched frontier lead |
| Exceptional | missed | No primary completion; G's point certificate reads 0.773× Z0, three pairs, descriptive |

- **Guards:** 48 of 48 cells within 1.02 of Z0 on the call clock (worst 1.011), with peaks within
  1.10 by median (worst 1.092, largest attempt 1.102), and one digest a row. The `m34_matrix`
  process spends longer outside the call on Noon than Z0's does (#2266).
- **Held out, nine or more pairs a cell, every cell faster than Z0:** bilinear 4×12 s8014 0.822× at
  8 workers and 0.752× at 32 (0.690× and 0.479× with the ranked cascade); Poseidon2 R_P = 3 s8014
  0.960× (basis) and 0.982× (point task) at 32; MQ-20 s1020 at GF(31) 0.271× at 32.
- **Adopted:** package D's four F4 options, on by default (#2244). The ranked cascade and the
  eight-row band stay opt-in (#2254, #2250); B's fitted teams stay opt-in; E is rejected.
- **The frontier:** grobx completes AIR heights 3 and 4 and MQ-16 Goldilocks; it stops on
  Feistel-MiMC r10 at 8 workers, where Zeebra completed at 32 in M43, so it is not a matched lead.
  Bilinear 8×8 Goldilocks and MQ-16 at 2³¹ − 1 have no grobx outcome (#2138).
- **Unresolved:** #2136, #2137 (the primary rows), #2138, #2254, #2266.
