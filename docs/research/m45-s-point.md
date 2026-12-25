# M45 S: the pinned adoption read of the conversion and point-task switches, P1–P5 (#2276, #1981, #1895)

**Verdict:** adopted as candidates for #2277: four of the five switches pass every gate of plan §4 and one is removed; no default changes here. **P1**, the first-point orchestrator, is **default**: 0.176–0.177 of the complete route's call on AIR chain height 1 and 0.136–0.140 on height 2 (nine pairs, every point verified, found by propagation), and on six controls at worst 1.011× on ÷ off and 1.020× on ÷ Z0. **P2**, the fill-gated projection as an entry of its own, is **removed**: it is 1.18–1.29× slower than the complete route on the AIR rows it was written for and gains on no row. **P3**, the moment certificate, is **default**: 0.774 [0.774, 0.780] of the off call at D = 16,807 at 32 workers and 0.78–0.80 at D = 2,401. **P4**, parked products, is **default**: 0.68–0.71 alone at D = 2,401 and 0.959 [0.936, 0.987] on top of P3 at D = 16,807; with both on the call is 0.742 of off at 16 and at 32 workers. **P5**, the dependence team of 16, is **default**: 0.363 and 0.409 of the forced classical walk on Katsura-13 and 1.000–1.003 on its default route. Package P's target is not met: the orchestrated point costs 1.09–1.41× grobx's lex basis on the AIR rows. **Changed by the combined read:** P5 went back to opt-in (#2376); with the team of 16 the two KoalaBear Poseidon2 R_P = 2 point rows read 1.067–1.092 of Z0 at 8 and 32 workers on nine pairs ([`m45-s-combined.md`](m45-s-combined.md) §2.3). P1, P3 and P4 stand.
**Status:** M45 package S, conversion and point tasks, with package P's adoption read. Jobs declared in `research/2276-point-switches/plan.py` and pushed in PR #2303 before any attempt; read 2026-12-24. No default was changed and no code deleted here: that is #2277's, after all four S reads.
**Measured at:** S tree `dc6cdf8892a8ada8ceb8f403dddd7a98cdca1bd0` (tag `measured/m45-s-tree`), `m34_matrix` SHA-256 `e252f5efbadf732d6206c0e29b7c3227f347fec58f2b16eadb46883db9fe2b2c`; Z0 `7c194615dbc4f5d875fb2a78a1a71ddc3fdb3922` (tag `measured/2161-final`), `m34_matrix` SHA-256 `15273c653ba9271fd4b7ece9b631dfbfdee45973d9f70e471308a4885489aa5a`. Both are `--release` builds from a `git archive` of the commit into an empty target directory (`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`), taken from the pinned store and not rebuilt. The AIR comparand is grobx 0.202.1 through #2168's driver (`0ac297af`, SHA-256 `2258840b3910cc08f684cd8623183edee5c96f29ad29a76fc3d8b05f2e456caa`).
**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), CCDs 1–4 reserved (CPUs 8–39, `placement: whole-ccd`), `tools/bench-job` **publication mode**, attended, arms rotated one place a repetition, no retries.
**Records:** [`research/2276-point-switches/`](../../research/2276-point-switches/README.md): `plan.py`, the manifests, `inputs.json`, `records.jsonl.gz` (897 attempts) and every table in [`tables.md`](../../research/2276-point-switches/tables.md).
**Issues:** #2276, with #1981 (the orchestrator) and #1895 (the AIR chain's point). Rule: [`MILESTONE-DEFAULTS-AND-LEADS.md`](../MILESTONE-DEFAULTS-AND-LEADS.md) §3 S, §3 P and §4. Slice: [`m45-a-baseline.md`](m45-a-baseline.md) §3.4.

## 1. What was read

| Job | Rows, workers | Arms | Reps | Attempts | Child wall |
|---|---|---|--:|--:|--:|
| `585dfc905a3f` | AIR chain heights 1 and 2 at BabyBear (314 and 612 variables, one point); 8 and 32 | `z0`, `complete`, `orchestrated`, `orchestrated-unprojected`, `projected`, grobx's lex basis | 9 | 216 | 0.355 h |
| `ed8c29982a9d` | six controls; 8 and 32 | `z0`, `complete`, `orchestrated`, `orchestrated-unprojected`, `projected` | 9 | 540 | 0.234 h |
| `e043d40a527f` | Poseidon2 R_F = 2, R_P = 3 at Goldilocks, seed 8014 (D = 16,807); 16 and 32 | `off`, `p3p4` at both; `z0`, `p3`, `p3p4-ww32` at 32 | 3 | 21 | 1.693 h |
| `1faacfb62313` | Poseidon2 R_P = 2 at Goldilocks (D = 2,401); 16 and 32 | `z0`, `off`, `p3`, `p4`, `p3p4` | 9 | 90 | 0.089 h |
| `d401827fe7a8` | Katsura-13 at 2⁶⁴ − 353 (D = 4,096), lex task; 16 and 32 | `z0`, `off`, `p5`, `walk-off`, `walk-p5` | 3 | 30 | 0.367 h |

Every arm but `z0` and grobx is the S tree's one binary, so on ÷ off is two launches of one file.
The switches as flags:

- **P1** `--point-route orchestrated` (`first_point::solve`: propagation, the fill-gated
  projection, then the complete route). `orchestrated-unprojected` is P1 with
  `Options::projection = None`.
- **P2** `--point-route projected` (`solve_one_projected` alone, `FillGate::default()`).
- `complete` is today's entry and the `off` arm of P1 and P2. All three routes ran
  `SolveStrategy::GrevlexF4ThenFglm` under the arm's F4 and FGLM options.
- **P3** `--moment-certificate`; **P4** `--parked-products 25000`; `p3p4-ww32` adds
  `--wiedemann-workers 32`.
- **P5** `--dependence-workers 16` against `off`'s `--dependence-workers 1`, on the default route
  and under `--conversion classical --border-ceiling 64G` (`walk-`).

The controls are the Goldilocks and KoalaBear Poseidon2 R_P = 2 point rows, the KoalaBear seed with
no base-field point, planted MQ at GF(31) (18 variables) and 2³¹ − 1 (14 variables), and M40's
dense square MQ guard row at BabyBear (D = 2,048). The AIR job ran every arm under `--wall-s 120`,
so each probe of the orchestrator had 2.4 s; the controls ran under `--wall-s 1740`, where a probe
may take 34.8 s.

All 897 attempts completed, in 2.737 h of child wall, and 895 were clean. Two were flagged and are left
out of the pairs: a `complete` attempt on AIR height 1 at 32 workers (an SMT sibling 19% busy) and
a `walk-off` attempt on Katsura-13 at 16 workers (three compiler processes on the box), which
leaves that cell two pairs. Ratios are per-repetition pairs, the median with a
bootstrap interval; three pairs are descriptive.

**The outcome rule holds on every attempt.** Every *found* carries `point_verified: true` from the
harness's own substitution into the equations; the orchestrated arms returned *found* or, on the
KoalaBear seed that has no base-field point, *none* from their complete step
(`NoBaseFieldPoint`); no probe returned *none*, and no attempt returned *unknown*. Each row has one
point digest across its arms and each conversion row one lex digest.

## 2. Verdicts

One verdict a switch, by §3 S's rule. *Default* here means every gate of §4 passed on the rows
read; the flip is #2277's.

| | Switch | Verdict | Claimed rows, on ÷ off | Guards and controls | What #2277 needs to know |
|---|---|---|---|---|---|
| P1 | `first_point::solve` as the point entry | **default** | AIR height 1: 0.177, 0.176 (8, 32 workers); height 2: 0.140, 0.136 | six controls: on ÷ off 0.992–1.011, on ÷ Z0 1.001–1.020; peak at most 1.012 at the median, 1.042 on a pair | the library work of §6; nothing above height 2 was read |
| P2 | `solve_one_projected`, and the projection probe inside P1 | **removed** | AIR: 1.289, 1.264, 1.182, 1.186 (slower) | controls 0.988–1.005; inside P1 0.975–1.006 and never the returning route | no row here has a system where propagation fails and elimination applies; §7 |
| P3 | `FglmControl::with_moment_certificate` | **default** | D = 16,807 at 32: 0.774 (÷ Z0 0.776); D = 2,401: 0.800, 0.782 | peak 0.997–1.008; one lex digest and point a row | not read at 1 or 8 workers |
| P4 | `FglmControl::with_parked_products(25000)` | **default** | D = 2,401 alone: 0.677, 0.711; on top of P3: 0.740, 0.764 there and 0.959 at D = 16,807 at 32 | peak 0.987–1.004, at most 1.022 on a pair | `wiedemann_workers` stays 16: 32 is 1.034× on the call; alone at D = 16,807 unread |
| P5 | `FglmOptions::dependence_workers = 16` | **default** | Katsura-13 forced walk: 0.363 (two pairs), 0.409 | Katsura-13 default route (Wiedemann): 1.003, 1.000; peak 1.000–1.006, at most 1.024 on a pair | no row whose default route is the classical walk was read; #2134 reproduces (§5) |
| P6 | `with_border_ceiling`, `ClosureRows::Multipliers` | kept opt-in (cited) | — | — | blocked by Katsura-14's peak, #1778; `m45-a-baseline.md` §3.4, not read here |
| P7 | `SolveOptions::root_extraction` | cited, unread | — | — | nothing claims a gain |
| P8 | `SolveOptions::monte_carlo` | kept opt-in (cited) | — | — | `m36-point-solving.md` |

## 3. P1 and P2: the point by route

### 3.1 AIR chain heights 1 and 2

Median call of nine, seconds, at 8 / 32 workers:

| Route | Height 1 | Height 2 | Outcome, nine of nine |
|---|--:|--:|---|
| `z0` (complete) | 0.807 / 0.810 | 3.428 / 3.463 | found |
| `complete` | 0.809 / 0.820 | 3.452 / 3.463 | found, `Shipping(SparseCubic)` |
| `orchestrated` (P1) | 0.143 / 0.145 | 0.481 / 0.470 | found by propagation, verified |
| `orchestrated-unprojected` | 0.143 / 0.145 | 0.482 / 0.492 | found by propagation, verified |
| `projected` (P2) | 1.037 / 1.036 | 4.073 / 4.100 | found by projection, verified |
| grobx, lex basis (`solve_ns`) | 0.121 / 0.132 | 0.344 / 0.365 | a lex basis, not a point |

No arm reached the 120 s cap. #1895 was filed on a tree whose complete route was stopped at
1,771 s on height 1; at this tree it ships the sparse-cubic route and finishes in 0.8 and 3.5 s.

| Ratio (call) | Height 1, 8 | Height 1, 32 | Height 2, 8 | Height 2, 32 |
|---|--:|--:|--:|--:|
| `orchestrated` ÷ `complete` | 0.177 [0.174, 0.178] | 0.176 [0.173, 0.180] | 0.140 [0.133, 0.142] | 0.136 [0.133, 0.142] |
| `orchestrated` ÷ `z0` | 0.177 | 0.178 | 0.139 | 0.135 |
| `complete` ÷ `z0` | 1.004 | 1.011 | 1.004 | 1.002 |
| `projected` ÷ `complete` | 1.289 [1.273, 1.293] | 1.264 [1.263, 1.274] | 1.182 [1.174, 1.187] | 1.186 [1.169, 1.189] |
| `orchestrated` ÷ `orchestrated-unprojected` | 1.004 | 1.006 | 0.999 | 0.975 [0.941, 1.013] |
| `orchestrated` ÷ grobx | 1.184 [1.162, 1.200] | 1.087 [1.059, 1.139] | 1.409 [1.322, 1.433] | 1.281 [1.249, 1.355] |
| `complete` ÷ grobx | 6.70 | 6.16 | 10.07 | 9.50 |

P1 is 5.6–5.7× faster than the complete route at height 1 and 7.1–7.4× at height 2, and its
process peak is 0.954 and 0.911 of the complete route's. P2 alone is 1.18–1.29× **slower** than
the complete route on the rows it was written for: the gate admits the whole chain (314 and 612
variables eliminated, no term left), and the elimination costs more than the sparse-cubic basis it
replaces. Inside P1 the projection never ran, because propagation returned first.

**Package P's target is not met.** P1's point costs 1.09–1.18× grobx's lex basis at height 1 and
1.28–1.41× at height 2. The two are not the same task (a verified point against a lex basis), and
the comparison flatters neither side: grobx's figure is its solver clock, and `m34_matrix`'s
process around the call takes 2.6 s and 9.1 s and peaks at 2.2 and 7.7 GiB against grobx's 0.31 s,
0.79 s and 0.05–0.11 GiB, nearly all of it loading a 314- or 612-variable system before the call.
That is #2279's to take on; the route is no longer where the time is.

### 3.2 Controls

On all six controls both probes return `Inapplicable` before doing work: over the 216
orchestrated attempts the longest propagation probe took 13 µs and the longest projection probe
7 µs. So P1 and P2 there are the complete
route plus the entry's own bookkeeping, and the ratios are the noise of the pair.

| Ratio, over 12 cells (6 rows × 2 worker counts) | Call, range of medians | Peak RSS, largest median | Peak RSS, largest pair |
|---|---|--:|--:|
| `orchestrated` ÷ `complete` | 0.992–1.011 (planted MQ at GF(31), 8 workers: 1.011 [0.999, 1.015]) | 1.012 | 1.042 |
| `orchestrated` ÷ `z0` | 1.001–1.020 (KoalaBear seed 0, 32 workers: 1.020 [1.001, 1.023]) | 1.009 | 1.067 |
| `projected` ÷ `complete` | 0.988–1.005 | 1.018 | 1.054 |
| `projected` ÷ `z0` | 1.002–1.018 | 1.008 | 1.070 |
| `orchestrated-unprojected` ÷ `complete` | 0.989–1.005 | 1.009 | 3.291 |
| `complete` ÷ `z0` (the tree, no switch) | 0.999–1.024 (KoalaBear seed 0, 32 workers: 1.024 [1.010, 1.034]) | 1.006 | 1.101 |

P1 passes every gate of §4: no control is slower than 1.02× on ÷ off (worst 1.011) or on ÷ Z0
(worst 1.0195), the peak is inside 1.10 at the median and 1.25 on every attempt, and the point is
the same. Two things sit next to that result and are not P1's:

- **The S tree itself is 1.019–1.024× Z0 on the two KoalaBear R_P = 2 rows at 32 workers**
  (`complete` ÷ `z0` 1.024 [1.010, 1.034] and 1.019 [1.015, 1.031], on 0.54 s calls, about 12 ms).
  P1's on ÷ Z0 edge is that drift, since P1 ÷ `complete` on those cells is 0.993–0.996. #2277's
  combined read meets it with or without P1.
- **One attempt of `orchestrated-unprojected` peaked at 161 MiB against 49 MiB** (planted MQ at
  2³¹ − 1, 8 workers, repetition 0: 3.29× its pair). The other eight repetitions of that cell, and
  all eighteen of `orchestrated` on that row, are at 49–51 MiB. It is unexplained; the arm is not
  the candidate default, and a 50 MiB process is where one late allocation shows.

## 4. P3 and P4: the Wiedemann route's certificate and parked products

### 4.1 D = 16,807, three pairs

Median seconds; every arm returns the same verified point and lex digest `65d78c83f8da`, and every
peak is 7.53–7.58 GiB.

| Workers | Arm | Call | Basis | Sequence | Dependence | Certificate | Conversion |
|--:|---|--:|--:|--:|--:|--:|--:|
| 16 | `off` | 372.7 | 165.5 | 131.6 | 71.3 | 70.4 | 204.9 |
| 16 | `p3p4` | 276.7 | 166.0 | 104.9 | 0.98 | 0.06 | 107.6 |
| 32 | `z0` | 319.3 | 107.2 | 135.1 | 72.4 | 71.5 | 209.2 |
| 32 | `off` | 322.1 | 108.0 | 135.8 | 73.4 | 72.5 | 211.1 |
| 32 | `p3` | 249.3 | 108.5 | 135.0 | 0.98 | 0.06 | 137.7 |
| 32 | `p3p4` | 237.5 | 107.5 | 124.2 | 0.98 | 0.06 | 127.0 |
| 32 | `p3p4-ww32` | 248.7 | 108.2 | 134.7 | 0.98 | 0.06 | 137.4 |

| Workers | Ratio | Call | Conversion |
|--:|---|---|---|
| 16 | `p3p4` ÷ `off` | 0.742 [0.740, 0.746] | 0.525 [0.523, 0.540] |
| 32 | `off` ÷ `z0` | 1.003 [1.002, 1.012] | 1.000 |
| 32 | `p3` ÷ `off` | 0.774 [0.774, 0.780] | 0.659 |
| 32 | `p3` ÷ `z0` | 0.776 [0.776, 0.789] | 0.659 |
| 32 | `p3p4` ÷ `off` | 0.742 [0.730, 0.764] | 0.608 |
| 32 | `p3p4` ÷ `z0` | 0.744 [0.738, 0.766] | 0.607 |
| 32 | `p3p4` ÷ `p3` (P4 on top of P3) | 0.959 [0.936, 0.987] | 0.922 [0.895, 0.978] |
| 32 | `p3p4-ww32` ÷ `p3p4` | 1.034 [1.020, 1.055] | 1.070 [1.038, 1.098] |

The moment certificate removes the 70–72 s certificate at either count and reproduces M44 G's
0.773 (`m44-g-point.md`) on the held-out seed. Parked products take the sequence stage from 131.6
to 104.9 s at 16 workers and from 135.0 to 124.2 s at 32. With both on, **the conversion is faster
at 16 workers than at 32** (107.6 against 127.0 s, 1.18× unpaired), and a Wiedemann team of 32 is
slower again (1.07× on the conversion): `wiedemann_workers = 16` stays, and #1969's own bar, 32
members at 0.75 of 16, fails. The call is still faster at 32 because the basis is (107.5 against
166.0 s). P4 alone was not read at this degree (the declared reduction).

### 4.2 D = 2,401, nine pairs

| Ratio (call) | 16 workers | 32 workers |
|---|---|---|
| `off` ÷ `z0` | 1.007 [1.000, 1.014] | 1.008 [0.998, 1.015] |
| `p3` ÷ `off` | 0.800 [0.793, 0.803] | 0.782 [0.775, 0.786] |
| `p3` ÷ `z0` | 0.804 [0.800, 0.809] | 0.789 [0.783, 0.795] |
| `p4` ÷ `off` | 0.677 [0.582, 0.682] | 0.711 [0.693, 0.728] |
| `p4` ÷ `z0` | 0.681 [0.595, 0.684] | 0.719 [0.702, 0.736] |
| `p3p4` ÷ `off` | 0.592 [0.515, 0.606] | 0.598 [0.478, 0.604] |
| `p3p4` ÷ `z0` | 0.591 [0.519, 0.608] | 0.601 [0.495, 0.611] |
| `p3p4` ÷ `p3` | 0.740 [0.644, 0.754] | 0.764 [0.617, 0.777] |

The call is 4.29 s off and 2.53 s with both at 16 workers (4.44 and 2.66 s at 32); the conversion
goes from 2.70 to 0.95 s. Peak RSS ratios are 0.99–1.01 at the median and at most 1.024 on a pair.
One lex digest, `c0479e569253`, and one point.

Both switches pass every gate on every row read and gain on both claimed rows. What this read does
not carry is a row at 1 or 8 workers under either switch, or a row off the Wiedemann route, where
neither switch has anything to act on.

## 5. P5: the dependence team on Katsura-13

Median seconds of three; one lex digest, `0db8cc0c4398`, on every arm.

| Workers | Arm | Conversion route | Call | Construction | Dependence | Peak RSS (GiB) |
|--:|---|---|--:|--:|--:|--:|
| 16 | `z0` | Wiedemann | 14.2 | 0.25 | 11.7 | 0.75 |
| 16 | `off` | Wiedemann | 14.2 | 0.25 | 11.7 | 0.75 |
| 16 | `p5` | Wiedemann | 14.2 | 0.25 | 11.7 | 0.75 |
| 16 | `walk-off` (two clean) | Classical | 128.1 | 25.1 | 100.5 | 8.44 |
| 16 | `walk-p5` | Classical | 46.4 | 25.0 | 19.0 | 8.45 |
| 32 | `z0` | Wiedemann | 14.5 | 0.24 | 12.5 | 0.75 |
| 32 | `off` | Wiedemann | 14.6 | 0.24 | 12.5 | 0.74 |
| 32 | `p5` | Wiedemann | 14.6 | 0.25 | 12.5 | 0.76 |
| 32 | `walk-off` | Classical | 126.1 | 23.2 | 100.7 | 8.36 |
| 32 | `walk-p5` | Classical | 51.6 | 23.6 | 25.8 | 8.45 |

| Ratio | 16 workers | 32 workers |
|---|---|---|
| `off` ÷ `z0`, call | 1.002 [0.994, 1.004] | 1.000 [0.991, 1.002] |
| `p5` ÷ `off`, call | 1.003 [0.999, 1.004] | 1.000 [0.998, 1.019] |
| `p5` ÷ `z0`, call | 1.002 [0.997, 1.006] | 1.000 [1.000, 1.009] |
| `walk-p5` ÷ `walk-off`, call | 0.363 (two pairs) | 0.409 [0.383, 0.412] |
| `walk-p5` ÷ `walk-off`, dependence stage | 0.189 | 0.257 [0.229, 0.257] |
| `walk-p5` ÷ `walk-off`, peak RSS (median / largest) | 1.006 / 1.010 | 1.004 / 1.024 |

On Katsura-13's default route, Wiedemann, the option changes nothing: the first pinned read of P5
there. On the forced classical walk the team takes the dependence stage from 100.5 to 19.0 s at 16
workers and the call to 0.363 of the serial walk's, at the same peak. #2134 reproduces: the team of
16 is 1.36× slower in the stage with 32 CPUs than with 16 (25.8 against 19.0 s), so the walk is
faster at 16 workers than at 32 (46.4 against 51.6 s). That is a loss of the 32-worker arm against
the 16-worker arm, not of on against off, which is 0.409 at 32; the gates pass. The walk is still
3.3× the default route's call here, so P5 moves no default-route time on this row. It is a default
for the callers who force the walk and for the rows the classical route is chosen on, none of which
this read has; M43 V's pinned Katsura-10 (0.92× Z0, `m43-v-adoption.md`) is the nearest.

## 6. What making the orchestrator the default point entry requires

`solve_one` and its `_with_options`, `_with_outcome` and `_reported` forms run `solve_one_into`
(`src/grobner/solve_zero_dimensional.rs`): an optional Monte Carlo screen, `lex_basis`, then
`solve_from_lex_basis_into`. `solve_one_planned` (`src/grobner/planning/policy.rs`) wraps the same
call in a `SolvePlan`. Neither calls `first_point::solve`, and the orchestrator cannot be dropped
in under either as it stands. #2277's flip needs these, in the library:

1. **A probe limit that does not come from a wall.** `Options::new(wall)` sets
   `probe_limit = wall / 50`, and `solve_one` has no wall. With `Duration::MAX` the probes are
   unbounded. The default entry needs an absolute or work-based limit; this read supports 2.4 s
   (the AIR job's) as enough for heights 1 and 2, where propagation took 0.14 and 0.48 s, and
   says nothing above height 2. On every control the probes cost microseconds, so the limit only
   matters on a row where a probe applies and fails.
2. **One complete route, not two.** The orchestrator's private `exact` duplicates `solve_one_into`
   with `SolveOptions::default()`, `FglmControl::unlimited()` and no statistics. As the default it
   would drop the caller's `max_branches`, `max_solutions`, `root_extraction`,
   `max_split_attempts`, `monte_carlo` and `measure_stages`, and it cannot carry P3 or P4, which
   are `FglmControl` settings: making the orchestrator the entry as written would turn the moment
   certificate off on the rows §4 gains on. The complete step should call `solve_one_reported`
   (or `solve_one_into`) with the caller's options and a deadline.
3. **Errors kept.** `exact` folds every F4 and FGLM error into `Unknown(Stop::Budget)`.
   `solve_one` returns `SolveError::{PositiveDimensional, Grobner, Fglm}` and its callers match on
   them. The mapping the flip needs: `Found` → `Ok(Some(point))`,
   `NoneCertified(NoBaseFieldPoint | Inconsistent)` → the matching `SolveOutcome`, and an
   `Unknown` from the complete step → the `SolveError` that step actually returned.
4. **Statistics.** `solve_one_with_options` and `solve_one_reported` return `SolveStatistics`, and
   `solve_one_planned` a `SolvePlan`. A point found by a probe has neither an F4 nor an FGLM
   record; the types need a place for the returning route and the probe attempts
   (`Report::attempts`), and the planner needs the probes as an opening step charged to
   `PlanBudget`. `SolvePolicy`'s default is `ConservativeAuto` (the comment on `Explicit` still
   calls that variant the default), so the planned entry runs conversion as this read did, while
   `SolveOptions::default()` is `DirectLexF4`, which this read did not time under P1.
5. **A changed answer on positive-dimensional input.** Propagation can return a verified point of
   a system whose ideal is not zero-dimensional, where `solve_one` returns
   `Err(PositiveDimensional)` today. That is a behaviour change to document and test, with a
   changelog fragment, not a silent gain.
6. **Which point.** Every row here has one point. Where there are several, a probe may return a
   different one than the complete route's seeded search, and the probes are handed the caller's
   RNG before that search is. Callers that pin a seed and compare points need the `--no-…` form §3 S
   asks for; `probe_limit = 0` already is one.
7. **The projection probe goes or stays first.** §2 removes P2. If #2277 deletes it, `Options::
   projection` and the second probe go with it and the orchestrator is propagation, then the
   complete route.
8. **Tests.** The outcome rule this read checked per attempt (a *found* is verified against the
   original generators; only the complete step returns *none*) belongs in the library's tests
   for the new entry, on the AIR chain, on a row with no base-field point and on an inconsistent
   one.

`m34_matrix`'s `--point-route` default follows the library's. The `zeebra` adapter has no point
task (`src/grobner/external/zeebra.rs`), so nothing changes there.

## 7. Budget, cuts and what is uncertain

**Budget.** 2.737 h of child wall of the 3.8 h #2276 has (`m45-a-baseline.md` §5): AIR 0.355,
controls 0.234, D = 16,807 1.693, D = 2,401 0.089, Katsura-13 0.367. No retry was run and nothing
was cut: every declared attempt ran, the optional `p3p4-ww32` arm included. The 1.06 h left
returns to L.

**Uncertain, and where it matters.**

- **P1 above height 2, and a probe that applies and fails.** Every control here refuses both
  probes in microseconds and both AIR rows are solved by the first. No row makes propagation run
  to its limit and lose, so the 2% regret the baseline names was not exercised; the probe limit
  of §6 item 1 is where it would show.
- **P2's removal rests on the rows read.** It loses on the AIR chain against today's complete
  route and is inert on the controls. `1978-fill-gated-projection.md`'s 1.8–2.9× is a
  development read at `7a38a346`, whose planted rows ran direct lex F4; every route here ran
  `GrevlexF4ThenFglm`, and P1 and P2 were not timed under `DirectLexF4`. A system with affine rows that propagation
  cannot finish is the row that could reverse it, and this read has none.
- **P3 and P4 were read on two rows at 16 and 32 workers**, three pairs at D = 16,807. Neither was
  read at 1 or 8 workers, and P4 alone was not read at D = 16,807.
- **P5 has two pairs at 16 workers** on the walk, after the flagged attempt.
- **The S tree is 1.019–1.024× Z0 on the two KoalaBear R_P = 2 point rows at 32 workers** with no
  switch on (§3.2). No switch of this read causes it.
- **One 161 MiB peak** on `orchestrated-unprojected` (§3.2), unexplained.

The pending notes this read answers, `1981-first-point.md`, `transpose-certificate.md`,
`parked-wiedemann.md` and `m42-s-dependence-stage.md`, keep their headers here; #2277 updates them
with the flips.
