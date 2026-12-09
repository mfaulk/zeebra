# Lex and point-solving route selection against grobx's faster lex route (#1188, laptop stage)

**Verdict:** pending. The candidate rule and task contract await the pinned read.

**Status:** Laptop stage only. This is a development probe and decides nothing. It gives a
candidate routing rule, makes no routing change, and declares the point-solving contract. The
pinned paired read and any default change belong to the bench host.
**Measured at:** `7ff7f7bb` (tag `measured/1188-lex-route`; `src/` as `15a70eb8`).
`examples/lex_pipeline`, release with thin LTO and 16 codegen units (`CARGO_PROFILE_RELEASE_LTO=thin
CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`), binary SHA-256 `1220166ef930e09d…`. grobx 0.155.1 through
`tools/external/grobx-driver` at its locked pin, built natively (no `target-cpu`), driver SHA-256
`ec84c2b9ac7da404…`. **Host:** Apple M4 Pro laptop, 14 cores. Runs were unpinned, RSS was not
recorded, n = 3, and each arm ran at one worker.
**Data:** [`research/1188-lex-route/`](../../research/1188-lex-route/). `mac_probe.py` runs the
probe, `mac-probe.jsonl.gz` holds the records, and `summarize.py` regenerates `tables.md` from them.

## 1. What was run

The rows are #1039's panel at current `main`. Every arm runs on every row, interleaved within each
repetition, with a 300 s cap. An arm that stops is not repeated on that row.

| Arm | What it is |
|---|---|
| `direct-lex` | Conventional F4 in lex at the library's default `F4Options` limits. |
| `adaptive` | Grevlex F4, then `ConversionStrategy::Adaptive` with the lifted FGLM budget. |
| `planned` | **The default planner:** `solve_one_planned` with `PlannedSolveOptions::default()` (`ConservativeAuto`, recommended FGLM budget). It returns one point, not a basis. |
| `grobx` | grobx's own `lex`: FGLM when zero-dimensional with D ≤ 65535, otherwise F4 in lex. |
| `grobx-f4lex` | grobx forced to F4 in a lex-equal block order (#1127). |

Every attempt that completed on a row gave the same `m33-basis-v1` digest.

## 2. Best route per row (median process wall, ms)

| Row | D | direct-lex | adaptive | planned (point) | grobx auto | grobx F4-lex | Zeebra best ÷ grobx best |
|---|--:|--:|--:|--:|--:|--:|--:|
| `wd-4-10` | 10 000 | **7** | 321 | 374 | 1 298 | **5** | 1.4 |
| `wd-3-30` | 27 000 | **8** | 1 500 | 1 647 | 4 493 | **6** | 1.3 |
| `wd-4-12` /2³¹−1 | 20 736 | **13** | 1 251 | 2 631 | 8 374 | **9** | 1.4 |
| `wd-6-6` | 46 656 | **208** | 5 251 | 5 538 | 299 756 (n = 1, at the cap) | **176** | 1.2 |
| `wd-4-6` | 1 296 | **3** | 15 | 21 | 14 | **3** | 1.0 |
| `wdns-4-10` (non-shape) | 20 000 | **7** | 118 229 | refused | 2 803 | **6** | 1.2 |
| `wdnr-4-10` (nonradical non-shape) | 20 000 | **7** | 118 213 | refused | 2 793 | **6** | 1.2 |
| `wdsq-4-10` (nonradical) | 20 000 | 2 132 | **1 236** | 1 346 | **11 375** | memory stop | **0.11** |
| `wdsq-5-6` (nonradical) | 15 552 | 4 130 | **947** | 1 021 | **12 344** | memory stop | **0.08** |
| `wd-5-10` | 100 000 | `TooManyNonzeros` | **19 098** | 19 516 | 289 | **277** | 69 |
| `cyclic-7` | 924 | `TooManyNonzeros` | **307** | 240 | **49** | memory stop | 6.3 |
| `katsura-11` | 1 024 | `TooManyNonzeros` | **1 242** | 1 593 | **587** | memory stop | 2.1 |
| `pquad-10-1` | 1 024 | `TooManyNonzeros` | **1 384** | 1 285 | **423** | memory stop | 3.3 |

These rows give three regimes.

- **Chain rows, radical or non-shape: direct lex wins by 5–17 000×.** On these rows Zeebra's
  direct F4-lex is within 1.0–1.4× of grobx's forced F4-lex. The pipeline is 5–190× slower than
  direct lex on the shape rows. On `wdns`/`wdnr` it is 17 000× slower: Wiedemann declines with
  `NonCyclicProjection` after 1.8 s, then the classical walk takes 116 s.
- **Nonradical shape rows: the pipeline wins.** It beats Zeebra's direct lex by 1.7× and 4.4×.
  grobx's F4-lex exhausts 16 GiB there, and the pipeline beats grobx's FGLM by about 10×. This
  confirms #1127's reading at current `main`.
- **Dense and large-D rows: the pipeline is Zeebra's only completing route.** Direct lex stops on
  F4's default 32 M live-nonzero limit, and grobx is 2.1–69× faster. On `wd-5-10` (D = 10⁵) grobx's
  `lex` already runs F4-lex in 0.28 s, while Zeebra's direct lex stops at 45 M nonzeros.

## 3. The default planner on D > 4096 after #1126

`ConservativeAuto` opens on grevlex then conversion and makes no second attempt.

- **Every shape row with D > 4096 completes** through the Wiedemann route. Before #1126 every one
  of them was refused. The planner's point solve costs 1.0–2.1× the `adaptive` basis on these rows.
  The difference is root extraction plus the recommended rather than lifted FGLM budget. It was not attributed, and `wd-4-12` over 2³¹−1 is the 2.1× case.
- **Both non-shape rows are refused.** The result is inconclusive with
  `Fglm(QuotientDimensionExceeded { limit: 4096 })`: Wiedemann declines, and the classical walk is
  over the recommended budget. Under the lifted budget that walk takes 116 s. On these same rows
  direct lex takes 7 ms. `AutoWithFallback` should switch to direct lex here, as its fallback does
  on planted-12. Neither claim was measured in this probe.

## 4. Stage split on the control rows (median ms)

| Row | Zeebra grevlex F4 | grobx grevlex | Zeebra conversion | of which operators | grobx FGLM | conversion route |
|---|--:|--:|--:|--:|--:|---|
| `cyclic-7` | 133 | 32 | 170 | 5 | 13 | Wiedemann retries 125, then classical walk 39 (`NonCyclicProjection`) |
| `katsura-11` | 425 | 140 | 798 | 227 | 440 | classical (`DenseOperator`) |
| `pquad-10-1` | 531 | 97 | 845 | 8 | 321 | Wiedemann 827 |

The 2.1–6.3× gap splits as follows:

- **Grevlex F4 is 3.0–5.5× grobx's.** That is the M35 one-worker gap, already tracked by #1161, and
  nothing in it is specific to lex.
- **Conversion is 1.8–13× grobx's FGLM**, for a different reason on each row:
  - `cyclic-7` pays 125 ms for Wiedemann projections that cannot succeed on a non-shape ideal.
    That is 74% of its conversion, and grobx's whole FGLM takes 13 ms.
  - `katsura-11` still routes to the classical walk through the `DenseOperator` rule and builds
    every operator (227 ms). #1233 cut the operator build for the Wiedemann route only. Its item 4,
    re-deriving `D² / 4`, is what would let this row reach that route.
  - `pquad-10-1` reaches Wiedemann, and its Wiedemann stages alone are 2.6× grobx's dense FGLM at
    D = 1024.

## 5. Candidate routing rule (not adopted)

This is a statement for the bench host to test. The Mac figures cannot set a default
(`docs/guide/benchmarking.md`).

1. **Fall back to direct lex when the conversion declines.** Under `ConservativeAuto`, a
   non-shape quotient that Wiedemann declines and the classical walk cannot afford ends the solve
   as inconclusive, even though direct lex solves it in milliseconds. Making the fallback
   (`AutoWithFallback`) the default policy would recover both refused rows. It costs nothing on
   rows the opening route completes.
2. **Do not open on direct lex unconditionally.** That would win the chain rows by 5–190×, but it
   loses 1.7–4.4× on the nonradical rows and stops on every dense row. No input feature computed
   before solving separated these regimes on this panel. The chain rows are artificial (#1039 §9),
   so a rule tuned to them would be tuned to the generator.
3. **Skip Wiedemann attempts on a known non-shape quotient.** On `cyclic-7` the failed projections
   are 74% of the conversion. That is #1017's territory (cyclicity evidence before choosing the
   route).

## 6. Point-solving contract against grobx (declared)

grobx returns a basis, and Zeebra's solvers return points. An equal-task comparison therefore
charges point extraction on both sides:

- **Input.** The row's generators exactly as `lex_pipeline --input-only` emits them, over GF(p).
  **No field equations are added.** `x^p − x` would change the ideal and its D, and neither engine
  needs them for zero-dimensional input. Points are restricted to the base field by root finding
  over GF(p), not by the ideal.
- **One-point task.** Return one point of V(I) over GF(p), verified against the original
  generators, or a proof that there is none: `NoBaseFieldPoint` or `Inconsistent`.
  - **Zeebra:** `solve_one_planned` at the policy under test, timed from parse to verified point.
  - **grobx:** its faster lex route (§2), then Zeebra's `solve_from_lex_basis` on grobx's lex
    basis, parsed from the driver's output. Both segments are timed and reported separately, and
    the sum is scored. The extraction is the same code on both sides, so the comparison isolates
    the route to the lex basis.
- **All-points task.** Every point of V(I) over GF(p): Zeebra's `solve` against grobx's basis
  through `solve_zero_dimensional` on the same terms. Each point is verified, and the sorted list's
  SHA-256 must match on both sides. Multiplicity is not part of the output.
- **Guarantee.** Both sides use the same randomized root finding (Las Vegas, verified output). A
  grobx route run in a Monte Carlo mode, for example uncertified zero tests, is reported apart
  from this, as `external-comparison-protocol.md` classes it.

## 7. What is left for the bench host

- A pinned paired read (`tools/bench-job`, n = 9) of `direct-lex`, `adaptive`, `planned` and
  `AutoWithFallback` against both grobx routes on this panel. That read should decide item 1 of §5.
- The one-point task of §6 run end to end, which needs a driver step that hands grobx's basis to
  `solve_from_lex_basis`.
