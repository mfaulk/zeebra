# M44 G: time to one verified Goldilocks point, and the border ceiling on Katsura (#2160, #1778)

**Verdict:** reference: the moment certificate meets G's target, 0.773 of Z0's point task at 32 workers (three pairs, descriptive), and no default changes; the border ceiling stays opt-in because Katsura-14 under it peaks at 7.7× its operators at 16 workers.

**Status:** M44 package G, jobs staged in PR #2239 before any attempt and read 2026-12-17.
**Measured at:** Zeebra `7e10f19d` (`main`, tag `measured/2160-point`), built from `git archive`
into an empty target directory with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release
--locked -j24 --example m34_matrix` (SHA-256 `1ce0fd33…`), beside Z0 `9b61b171`'s pinned
`m34_matrix` (`61f7bcd6…`, tag `measured/1908-z0`). Threadripper PRO 5995WX (64 cores in 8 CCDs,
502 GB), publication mode, `tools/bench-reserve.sh reserve 1,2,3,4`, CPUs 8–39 with SMT siblings
idle, `interleave: rotate`.
**Records:** [`research/2160-point/`](../../research/2160-point/README.md): manifests, `plan.py`,
`records.jsonl.gz` (42 attempts) and `tables.md`.
**Issues:** #2160 (M44 G, [plan](../MILESTONE-FOUR-HOUR-BARRIER.md)), #1778, with #2154's forecast
([`quotient-117649-forecast.md`](quotient-117649-forecast.md)) and #1965 (the moment certificate).

## 1. What was read

| Job | Row, workers | Arms | Attempts | Child wall |
|---|---|---|--:|--:|
| `b14a7d1ff2f7` | Poseidon2 R_F = 2, R_P = 3 at Goldilocks, point task, 16 and 32 | `z0`, `main`, `main-moments` | 18 | 1.64 h |
| `4d1502c809bf` | Katsura-13 at 2⁶⁴ − 353, lex task, 8 and 16 | `z0`, `main`, `main-ceilings` | 18 | 0.09 h |
| `969785e60447` | Katsura-14, lex task, 8 and 16 | `main-ceilings-team` | 6 | 1.34 h |

`main-moments` adds `--moment-certificate`. `ceilings` is `--memory-ceiling 64G --border-ceiling
64G`, and `-team` adds `--conversion classical --dependence-workers {workers}`. Three repetitions a
cell. All 42 attempts completed and none was flagged: no compiler on the bench and no other work on
its CPUs. Each row has one lex digest across all its arms. The two optional jobs (`a7aa91244b3b`,
a Katsura-14 construction denominator, and `ff15b00f2109`, a second point session) were not run;
§4 says why neither is needed. Clocks are `m34_matrix`'s `call_ns` and stage fields. Ratios are
medians of per-repetition ratios inside one job, with `tools/bench_stats.py`'s bootstrap.

## 2. The point task (#2160)

Seconds, medians of three. *Basis* is the grevlex basis, *operators* the multiplication matrices,
*sequence* and *dependence* the conversion (*dependence* includes the certificate), *extraction*
root recovery, and *check* substitution of the point into the original equations.

| Workers | Arm | Call | basis | operators | sequence | dependence | of which certificate | extraction | check | Process RSS (GiB) |
|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 16 | `z0` | 378.1 | 170.5 | 1.8 | 130.4 | 71.6 | 70.7 | 2.6 | 0.0 | 7.56 |
| 16 | `main` | 376.1 | 169.8 | 1.8 | 131.3 | 71.0 | 70.1 | 2.6 | 0.0 | 7.57 |
| 16 | `main-moments` | 306.5 | 170.0 | 1.8 | 131.0 | 1.0 | 0.1 | 2.6 | 0.0 | 7.56 |
| 32 | `z0` | 323.9 | 110.9 | 1.8 | 134.7 | 73.5 | 72.6 | 2.6 | 0.0 | 7.60 |
| 32 | `main` | 323.1 | 111.4 | 1.8 | 134.2 | 72.6 | 71.7 | 2.6 | 0.0 | 7.61 |
| 32 | `main-moments` | 250.5 | 111.3 | 1.8 | 133.7 | 1.0 | 0.1 | 2.6 | 0.0 | 7.60 |

| Workers | Ratio | Call | Conversion |
|--:|---|---|---|
| 16 | `main-moments` ÷ `z0` | 0.813 [0.810, 0.814] | 0.656 [0.655, 0.657] |
| 32 | `main-moments` ÷ `z0` | **0.773** [0.772, 0.776] | 0.649 [0.646, 0.657] |
| 16 | `main` ÷ `z0` | 0.997 [0.994, 0.999] | 0.999 [0.996, 1.001] |
| 32 | `main` ÷ `z0` | 0.994 [0.993, 1.002] | 0.989 [0.989, 1.004] |

- **Target met, descriptively.** At 32 workers the point task takes 250.5 s with the moment
  certificate against Z0's 323.9 s, 0.773 of it, inside the 0.80 the plan asks. Three pairs a cell
  is under the nine a speed claim needs (plan §4). The cell stays descriptive until integration
  (#2161) reads it on the held-out seed.
- **Every arm found and verified the same point.** All 18 attempts report `point: found`, the
  check stage passes against the original equations, and the lex digest `5a19eea5…` is the same
  across arms and worker counts. The certificate is skipped, not weakened: the moment test checks
  the emitted relation against all D transpose moments (#1965).
- **Where the saving comes from.** The forward certificate takes 70–73 s on Z0 and on `main`, and
  0.1 s as moments. #2154 forecast 66–73 s and a dev probe took 0.1 s, so the forecast holds.
  Everything else since Z0 is worth 0.3–0.6% (`main` ÷ `z0`).
- **What is left.** At 32 workers the basis is 44% of the task (111 s) and the sequence 53%
  (134 s). The sequence does not scale: 131 s at 16 workers and 134 s at 32. Neither does
  operator construction (1.8 s) or extraction (2.6 s). M43 V found `--wiedemann-workers 32` no
  help at this D. A further cut at 32 workers comes from the sequence's products (fewer passes or
  fewer bytes a pass, #2154 §7) or from the basis.
- **Memory.** Process RSS is 7.6 GiB in every arm. The F4 basis sets it, so neither #2181's
  borrowed basis nor the certificate moves it. Conversion heap has no counter in `m34_matrix` and
  was not re-read here. The figure on record is #2181's tracking-allocator reading at D = 16,807:
  0.66 GB with the borrowed basis (3.52 GB before), a development figure taken with the forward
  certificate. The moment certificate keeps D moments per variable, about 1.5 MB here.
  Katsura-13 confirms #2181 on the bench: process RSS is 1.36 GiB at Z0 and 0.75 GiB on `main`.

### 2.1 R_P = 4, conditionally

Not attempted, by #2154's forecast: at the conjectured D = 117,649 the conversion with moments needs
9.2 h (6.8–11.5 h) and 296 GiB with the basis copied, 164 GiB borrowed. Today's figures agree with
the forecast's inputs: the certificate removal is what it priced, and the sequence's per-product
time at R_P = 3 is 3.9–4.0 ms (2D − 1 = 33,613 products), under the 6.5–8.4 ms synthetic figures it
scaled from. The verdict is conditional on a basis. M43's campaign did not complete the R_P = 4
basis in four hours. A completed basis is not a point: if one ever completes, apply §6 of the
forecast (read D, k and E from the operator read-off, then convert only if both the time and the
memory condition hold).

## 3. The border ceiling (#1778)

| Row | Workers | Arm | Route | Operators built | Call (s) | Construction (s) | Operators (GiB) | Process RSS (GiB) | RSS ÷ operators |
|---|--:|---|---|--:|--:|--:|--:|---|--:|
| Katsura-13 | 8 | `main` | Wiedemann | 1 | 20.1 | 0.3 | 0.04 | 0.75 | 19.2 |
| Katsura-13 | 8 | `main-ceilings` | Wiedemann | 1 | 20.1 | 0.3 | 0.04 | 0.75 | 19.2 |
| Katsura-13 | 16 | `main-ceilings` | Wiedemann | 1 | 14.3 | 0.3 | 0.04 | 0.75 | 19.2 |
| Katsura-14 | 8 | `main-ceilings-team` | Classical | 14 | 864.7 | 645.6 | 4.50 | 26.94 (25.16–27.23) | 5.99 (max 6.05) |
| Katsura-14 | 16 | `main-ceilings-team` | Classical | 14 | 728.5 | 581.4 | 4.50 | 34.66 (34.32–34.69) | 7.70 (max 7.71) |

- **Katsura-13 does not test the ceiling.** On `main` and Z0 the default route converts Katsura-13
  by Wiedemann, with one operator read off the basis and no border closure. The ceilings change
  nothing (construction 0.999 [0.996, 1.012] of `main` at 8 workers, 0.990 [0.960, 1.006] at 16), and
  RSS over a 0.04 GiB operator measures the basis, not the closure. The staging should have forced
  the walk on it. M43 V's read of the forced walk under the ceiling at Z0 stands for this row:
  5.2–5.3× at 8 workers, 8.0–8.1× at 16 and 32 ([`m43-v-adoption.md`](m43-v-adoption.md) §3).
- **Katsura-14 completes in the discovery tier** under the ceilings: 865 s at 8 workers and 729 s
  at 16, peaks 27 and 35 GiB, inside 30 minutes and 64 GiB on all six attempts. Without them the
  same walk is stopped at the 64 GiB limit within a minute (M42 O, M43 V).
- **The 6× bound holds at 8 workers only, and only just.** The median is 5.99× and the highest
  attempt 6.05×. At 16 workers every attempt is 7.6–7.7×. That is above M43 V's 6.08× and 6.62× at
  Z0 (one development attempt each, 8 and 16 dependence members). This read has no Z0 arm on the row,
  so whether `main` itself moved this peak is unread. Together with M43 V's 8× on Katsura-13 at
  16 and 32, the bytes held still grow with the worker count under a ceiling far above the peak:
  the ceiling bounds a batch's closure, not how many are live. That is item 2 of #1778.
- **Construction has no denominator on Katsura-14.** Without the ceilings the walk does not finish
  in the tier, so the 1.0× clause is unread there; on Katsura-13 the route does not build a closure.

**Decision:** the ceiling stays opt-in. Two of #1778's clauses are met (Katsura-14 completes, digests
unchanged), the 6× clause fails at 16 workers, and the construction clause has no reading. #1778
stays open for item 2: admit closures by the bytes available rather than one per worker.

## 4. The optional jobs

Neither is needed, and both can be cancelled.

- `a7aa91244b3b` (Katsura-14 without the ceilings, 160 GiB) would give the construction clause its
  denominator. It cannot change the decision, since the 6× clause already fails at 16 workers. It
  becomes useful once item 2 lands, as the denominator of that read.
- `ff15b00f2109` (a second point session) would give six pairs, still under nine. The interval at
  32 workers is [0.772, 0.776], so a second session would not move the reading past 0.80.
  Integration's nine-pair read on the held-out seed is the one that scores.

## 5. Budget

The three required jobs took 3.06 h of child wall (estimate 3.5 h, budget 4.75 h). The optional
2.9 h of budget was not spent.
