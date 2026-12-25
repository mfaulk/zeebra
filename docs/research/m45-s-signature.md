# M45 S: the pinned adoption read of the signature engine's switches (#2273)

**Verdict:** rejected as defaults: none of S1–S6 passes plan §4's guard gate, so no default changes. Five are **kept opt-in** with a named blocking row and one is **removed**. `ranked_cascade` takes 0.52–0.64× of the off wall on bilinear 4×12 and is blocked by BabyBear Eco-14 at 8 workers, **1.036× [1.032, 1.040]** on ÷ off. `interreduction_lane` takes 0.745× on MinRank q = 8 at one worker and is blocked at both gates by BabyBear Noon-9 and -10 (1.06–1.08×). `coprime_stop` is the nearest miss: it passes on ÷ off on all 48 guard cells (worst 1.015×) and misses on ÷ Z0 on two (1.026×, 1.023×). `shared_lane_reducers` is blocked by BabyBear dense MQ at 8 workers (1.037–1.047×). `band_width = 8` reads 0.949× on bilinear 8×8 on a single pair, nothing on 4×12, and is blocked by BabyBear Chandrasekhar-H 13 at 8 workers (1.053×). `narrow_columns` gains on no row and is removed. Every figure is three pairs or fewer and is descriptive. **Changed by the combined read:** `ranked_on_bilinear`, S1 under a shape condition, is the default (#2378, [`m45-s-combined.md`](m45-s-combined.md) §4); every entry of this note stands.
**Status:** M45 package S, signature F4, read 2026-12-23 and -24. Jobs declared in `research/2273-signature-switches/plan.py` and pushed before their attempts. No default was changed and no code deleted here: that is #2277's, after all four S reads.
**Measured at:** S tree `dc6cdf8892a8ada8ceb8f403dddd7a98cdca1bd0` (tag `measured/m45-s-tree`), `m34_matrix` SHA-256 `e252f5efbadf732d6206c0e29b7c3227f347fec58f2b16eadb46883db9fe2b2c`; Z0 `7c194615dbc4f5d875fb2a78a1a71ddc3fdb3922` (tag `measured/2161-final`), `m34_matrix` SHA-256 `15273c653ba9271fd4b7ece9b631dfbfdee45973d9f70e471308a4885489aa5a`. Both are `--release` builds from a `git archive` of the commit into an empty target directory (`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, thin LTO, 16 codegen units), taken from the pinned store and not rebuilt.
**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), CCDs 1–4 reserved (CPUs 8–39), `tools/bench-job` **publication mode**, attended. Each attempt ran on the first *w* of those CPUs with the SMT siblings idle.
**Records:** [`research/2273-signature-switches/`](../../research/2273-signature-switches/README.md); every table is in its [`tables.md`](../../research/2273-signature-switches/tables.md).
**Issue:** #2273. Rule: [`MILESTONE-DEFAULTS-AND-LEADS.md`](../MILESTONE-DEFAULTS-AND-LEADS.md) §3 S and §4. Slice: [`m45-a-baseline.md`](m45-a-baseline.md) §3.1.

## 1. Design

Every arm but `z0` is the S tree's one binary under other flags, so on ÷ off is two launches of one
file. `off` passes no flag.

| Arm | Flags | Reads |
|---|---|---|
| `z0` | Z0's binary, no flag | the reference |
| `off` | none | the S tree's defaults |
| `ranked` | `--ranked-cascade` | S1 |
| `ranked-band8` | `--ranked-cascade --band-width 8` | S4, on top of S1 |
| `ir0`, `ir512` | `--interreduction-lane --interreduction-min-column-entries 0` or `512` | S2 at each gate |
| `coprime` | `--coprime-stop` | S3 |
| `shared-narrow` | `--shared-lane-reducers --narrow-columns` | S5 with S6 |
| `shared`, `narrow` | each alone, on the Eco-13 rows only | which of S5 and S6 a change belongs to |

| Job | Rows | Workers | Repetitions | Attempts | Ran (UTC) |
|---|---|---|--:|--:|---|
| `guards`, `e353a3412a7f` | M40's 24 guard rows, `z0`, `off` and the six on arms | 1, 8 | 3 | 1,152 | 12-23 22:43 – 12-24 02:16 |
| `claims`, `19be45828cf3` | the claimed rows of §3 | 8, 32, and 1 where the claim was read at 1 | 3 | 708 | 12-24 05:44 – 07:40 |
| `s4-8x8`, `e426a66f3fe0` | bilinear 8×8 at BabyBear, `ranked` against `ranked-band8` | 32 | 1 | 2 | 12-24 09:50 – 10:17 |

- **Gates** (plan §4, declared in the records' README before any attempt). A guard cell passes
  when the median paired `call_ns` ratio is at most 1.02 on ÷ `off` **and** on ÷ `z0`, the median
  paired peak-RSS ratio is at most 1.10 and no pair's is above 1.25. One basis digest a row. A
  claimed row *gains* at on ÷ off ≤ 1/1.05 = 0.952, on the clock or, for S5 and S6, on the peak.
- **Verdicts.** *Default*: every guard cell passes and a claimed row gains. *Kept opt-in*: a row
  gains and a named cell blocks. *Removed*: no row inside the gates gains 1.05×.
- Arms rotate one place a repetition; a ratio is the median of the per-repetition ratios with a
  95% bootstrap interval (`tools/bench_stats.py`). **Three pairs make an interval of three
  points.** Nothing here is a speed claim, which needs nine pairs on a held-out row.
- Every row took the dispatcher's signature route at 1, 8 and 32 workers under the S tree's
  defaults (`--route-only`, before staging), so `--engine adaptive` reaches each switch.
- **One change after staging.** The claimed rows were staged as three jobs and ran as one
  (`claims`): the other three S reads were queued on the same exclusive lock, and each job
  boundary handed the bench away. The three were cancelled with no attempt; rows, arms, command
  lines, workers and repetitions are the same, and the change was pushed before `claims` had an
  attempt (records' README).
- **Session.** 1,860 attempts of the first two jobs all completed; 51 are flagged and not timed
  (2.7%, the session is not void). 49 of the flags are the clock rule on attempts too short to
  hold a clock (42 of them on calls under 0.1 s: Noon-7 and the small planted rows) and two are a
  busy SMT sibling, both on Goldilocks 4×12 at 32 workers. No attempt ran beside a compiler.

## 2. Guards

48 cells an arm (24 rows at 1 and 8 workers), three pairs a cell. All 24 rows return one basis
digest across the eight arms.

| Arm | Worst on ÷ off | Cells over 1.02 | Worst on ÷ Z0 | Cells over 1.02 | Worst peak, median / pair (÷ off) | Gate |
|---|---|--:|---|--:|--:|---|
| `off` | — | — | 1.015, BabyBear MQ-12 at 1 | 0 | 1.023 (÷ Z0) | pass |
| `ranked` | **1.036 [1.032, 1.040], BabyBear Eco-14 at 8**; 1.039 [0.994, 1.083], Eco-12 at 2⁶⁴ − 59 at 1, two pairs | 2 | 1.029, BabyBear Eco-14 at 8; 1.026, Eco-12 at 8 | 3 | 1.016 / 1.088 | **fail** |
| `ranked-band8` | **1.053 [1.044, 1.054], BabyBear Chandrasekhar-H 13 at 8**; 1.044, H-14 at 8 | 5 | 1.051, H-13 at 8 | 3 | 1.029 / 1.047 | **fail** |
| `ir0` | **1.072 [1.070, 1.085], BabyBear Noon-9 at 1**; 1.064, Noon-10 at 1 | 4 | 1.070, Noon-10 at 1 | 4 | 1.038 / 1.086 | **fail** |
| `ir512` | **1.083 [1.072, 1.087], BabyBear Noon-9 at 1**; 1.063, Noon-10 at 1 | 5 | 1.063, Noon-10 at 1 | 5 | 1.034 / 1.056 | **fail** |
| `coprime` | 1.015, BabyBear Chandrasekhar-H 13 at 1 | 0 | **1.026 [0.998, 1.028], BabyBear Chandrasekhar-H 13 at 1**; 1.023 [1.016, 1.023], Katsura-12 at 8 | 2 | 1.034 / 1.064 | **fail**, on ÷ Z0 only |
| `shared-narrow` | **1.047 [1.032, 1.054], BabyBear MQ-11 at 8**; 1.037 [1.035, 1.038], MQ-12 at 8 | 2 | 1.042, MQ-11 at 8; 1.040, MQ-12 at 8 | 2 | 1.020 / 1.064 | **fail** |

No peak gate fails: the worst median paired peak is 1.038 and the worst single pair 1.088.

- **S1, the ranked cascade.** BabyBear Eco-14 at 8 workers reads 9.829 s against 9.490 s:
  **1.036× [1.032, 1.040]** on ÷ off and 1.029× on ÷ Z0. That is the row that failed #2242 at
  1.184× before #2255; the banded phase A took most of the loss back and not all of it. BabyBear
  Eco-13 at 8, 1.060× then, is 0.997× now. The other cell over the bound against `off`, Eco-12 at
  2⁶⁴ − 59 at one worker, has two pairs (the third was flagged) and an interval that spans 1. On
  the guards the cascade wins where #2242 saw it win: Katsura-12 at 8 (0.884× at 2⁶⁴ − 59, 0.934×
  at BabyBear) and Noon-9 and -10 at 8 (0.946–0.969×).
- **S4, eight-row bands.** Against `ranked`, the eight-row band costs 1.052× [1.043, 1.054] on
  BabyBear Chandrasekhar-H 13 at 8 workers and 1.045× on H-14 (19.835 s against 18.980 s), and
  1.037× on BabyBear Katsura-12 at 8. No cell at 2⁶⁴ − 59 is slower by 2%.
- **S2, the interreduction lane.** Both gates lose on BabyBear Noon at one worker (Noon-10:
  6.453 s against 6.046 s ungated, 6.426 s gated) and at 8 (1.027–1.033×). The gate of 512 column
  entries does not keep BabyBear Noon out. The lane wins on BabyBear dense MQ (0.877–0.946×) and
  Eco at one worker (0.953–0.973×).
- **S3, the coprime stop.** Every cell is within 1.015 of `off`. The two cells over the bound are
  against Z0 only: Chandrasekhar-H 13 at one worker, where `off` itself is 1.010× of Z0, and
  Katsura-12 at 8, a 0.36 s cell. The interval on the first reaches 0.998.
- **S5 with S6.** The loss is BabyBear dense MQ at 8 workers (MQ-12: 1.266 s against 1.221 s).
  The same arm is the fastest of the eight on BabyBear Katsura-13 at 8 (0.866×), Katsura-12
  (0.895×) and Eco-12 to -14 (0.938–0.948×), with the peak at 0.86–0.92 of `off` on seven BabyBear
  cells at 8 workers. No row at 2⁶⁴ − 59 moves: its cells read 0.993–1.011 on the call and
  0.993–1.014 on the peak.

## 3. Claimed rows

Ratios are on ÷ off unless a column says otherwise. Seconds are the median `call_ns`.

### S1 `ranked_cascade` and S4 `band_width = 8`: bilinear 4×12

| Row | Workers | Pairs | `off` (s) | `ranked` (s) | `ranked` ÷ `off` | `ranked` ÷ Z0 | `ranked-band8` ÷ `ranked` | Peak, `ranked` ÷ `off` |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| 4×12 s8014, BabyBear (held out) | 8 | 3 | 29.923 | 17.007 | **0.568** [0.568, 0.569] | 0.570 [0.570, 0.572] | 0.980 [0.978, 1.010] | 0.992 |
| 4×12 s8014, BabyBear (held out) | 32 | 3 | 21.874 | 11.422 | **0.522** [0.522, 0.522] | 0.527 [0.518, 0.529] | 1.013 [1.007, 1.045] | 0.983 |
| 4×12 s1, Goldilocks | 8 | 3 | 76.757 | 48.751 | **0.635** [0.628, 0.635] | 0.634 [0.633, 0.634] | not read | 0.996 |
| 4×12 s1, Goldilocks | 32 | 2 | 45.483 | 23.813 | **0.524** [0.521, 0.526] | 0.523 [0.520, 0.525] | not read | 0.983 |

- The cascade's gain on the held-out row is larger than M44 I read on Z0's tree (0.690× of Z0 at
  8 workers there, 0.570× here), since #2255 landed between. `off` is within 1.010 of Z0 on all
  four cells.
- T32/T8 on the held-out row, as ratios of medians: 0.731 for `off` and 0.672 with the cascade.
  The cascade gains more at 8 workers than at 32, so it moves that ratio less than it moves
  either wall.
- One pair on Goldilocks at 8 workers has a peak 1.23× of Z0's on both `off` and `ranked`
  (median 1.006 and 0.999): the gate's 1.25 is not reached, and the switch is not in it.
- **S4 does not gain on 4×12:** 0.980× at 8 workers and 1.013× at 32, against 0.952 to count.

### S4 `band_width = 8`: bilinear 8×8, one pair

| Row | Workers | Pairs | `ranked` (s) | `ranked-band8` (s) | `ranked-band8` ÷ `ranked` | Peak ratio | `ranked` peak (GiB) |
|---|--:|--:|--:|--:|--:|--:|--:|
| 8×8 s1, BabyBear | 32 | 1 | 815.357 | 773.712 | **0.949** | 0.990 | 28.07 |

- **One pair, no interval.** 0.949 is under the 0.952 that counts as a gain by three thousandths,
  on a single pair with `ranked` run first. Both arms return one digest. The budget allowed one
  pair of this row, and that was the declaration.
- #2250 read 0.946× on this row's degree-9 and -10 batches on the laptop; the whole run agrees
  with it in direction and size.

### S2 `interreduction_lane`: MinRank, small-prime Noon, dense MQ at 2³¹ − 1

| Row | Workers | Pairs | `off` (s) | `ir0` ÷ `off` | `ir512` ÷ `off` | `ir512` ÷ Z0 |
|---|--:|--:|--:|--:|--:|--:|
| MinRank d=3 q=8, GF(32003) | 1 | 3 | 91.920 | **0.745** [0.744, 0.748] | **0.745** [0.744, 0.746] | 0.745 |
| MinRank d=3 q=8, GF(32003) | 8 | 3 | 18.137 | 0.828 [0.820, 0.832] | 0.821 [0.816, 0.836] | 0.813 |
| MinRank d=3 q=8, GF(32003) | 32 | 3 | 9.379 | 0.910 [0.903, 0.933] | 0.916 [0.908, 0.917] | 0.886 |
| MinRank d=3 q=7, GF(32003) | 1 | 3 | 2.949 | 0.777 [0.777, 0.779] | 0.776 [0.776, 0.781] | |
| MinRank d=3 q=7, GF(32003) | 8 | 3 | 0.762 | 0.892 [0.887, 0.893] | 0.893 [0.892, 0.897] | |
| MinRank d=3 q=7, GF(32003) | 32 | 3 | 0.681 | 0.992 [0.977, 0.998] | 0.986 [0.985, 1.010] | |
| Dense MQ-12, 2³¹ − 1 | 1 | 3 | 6.130 | 0.902 [0.899, 0.905] | 0.911 [0.905, 0.912] | |
| Dense MQ-12, 2³¹ − 1 | 8 | 3 | 1.280 | 0.940 [0.935, 0.940] | 0.933 [0.933, 0.941] | |
| Dense MQ-12, 2³¹ − 1 | 32 | 3 | 0.834 | 0.994 [0.987, 0.998] | 0.992 [0.983, 1.000] | |
| Dense MQ-11, 2³¹ − 1 | 1 | 3 | 0.891 | 0.910 [0.907, 0.914] | 0.917 [0.912, 0.934] | |
| Noon-9, GF(32003) | 1 | 3 | 0.842 | 1.049 [1.049, 1.082] | 1.002 [0.990, 1.023] | |
| Noon-8, GF(32003) | 1 | 3 | 0.135 | 1.058 [1.038, 1.089] | 0.995 [0.984, 1.016] | |
| Noon-8, GF(7681) | 1 | 3 | 0.135 | 1.044 [1.030, 1.072] | 0.982 [0.975, 0.995] | |
| Noon-9, GF(32003) | 8 | 3 | 0.544 | 1.014 [1.000, 1.020] | 1.004 [1.001, 1.005] | |
| Noon-9, GF(32003) | 32 | 3 | 0.665 | 1.023 [1.015, 1.024] | 0.988 [0.971, 1.016] | |

- **The laptop's claim holds in direction and is smaller:** 1/0.745 = 1.34× at one worker and
  1.21× at 8 on MinRank q = 8, against 1.53× and 1.38×; dense MQ-11 and -12 at 2³¹ − 1 read 1.10×
  and 1.11× at one worker against 1.21× and 1.25×. The gain shrinks with workers and is gone on
  the small rows at 32.
- **The gate does what it was fitted for at the small primes:** ungated, Noon at GF(32003) and
  GF(7681) loses 1.044–1.058× at one worker, as M43 L read; gated, the same rows read
  0.982–1.002×, and MinRank and dense MQ keep their gain. Noon-6 and -7 are under 0.04 s a call
  and most of their attempts are flagged; they are in `tables.md` and are not read here.
- **It is not enough at BabyBear** (§2), which is where the guard rows are.

### S3 `coprime_stop`: #1538's planted overdetermined rows

| Row | Field | Workers | Pairs | `off` (s) | `coprime` ÷ `off` | `coprime` ÷ Z0 |
|---|---|--:|--:|--:|--:|--:|
| planted 16×29 | GF(31) | 1 | 3 | 2.012 | **0.800** [0.785, 0.805] | 0.809 |
| planted 16×29 | GF(31) | 8 | 3 | 0.418 | **0.755** [0.754, 0.767] | 0.759 |
| planted 16×29 | GF(31) | 32 | 3 | 0.323 | **0.759** [0.755, 0.764] | 0.770 |
| planted 15×30 | GF(32003) | 1 | 3 | 0.574 | 0.982 [0.978, 1.015] | |
| planted 15×30 | GF(32003) | 8 | 3 | 0.141 | 0.944 [0.942, 0.948] | |
| planted 15×30 | GF(32003) | 32 | 3 | 0.140 | 0.888 [0.867, 0.913] | |
| planted 14×28 | GF(32003) | 1 | 2 | 0.243 | 0.992 [0.987, 0.998] | |
| planted 13×26 | GF(32003) | 8 | 3 | 0.037 | 0.557 [0.552, 0.558] | |
| planted 12×24 | GF(32003) | 1 | 3 | 0.037 | 0.621 [0.610, 0.623] | |
| planted 12×24 | GF(31) | 1 | 3 | 0.034 | 0.608 [0.606, 0.610] | |
| planted 11×22 | GF(32003) | 1 | 3 | 0.015 | 0.758 [0.750, 0.760] | |
| planted 10×20 | GF(32003) | 1 | 3 | 0.006 | 0.901 [0.894, 0.934] | |

- **The stop pays on every planted row where the laptop said it would,** in the same order:
  10×20 least, 13×26 most, 14×28 and 15×30 level at one worker. The one row long enough to weigh,
  16×29 at GF(31), takes 0.755–0.800× at all three worker counts (1.25–1.32×; the laptop read
  1.54× at one worker). Rows under 0.3 s are shown for direction only.
- The peak is level (median within 1.07 of `off` on every cell).

### S5 `shared_lane_reducers` and S6 `narrow_columns`: Eco-13

| Row | Workers | Pairs | `off` (s) | `off` peak (MiB) | `shared`: call, peak | `narrow`: call, peak | `shared-narrow`: call, peak |
|---|--:|--:|--:|--:|--:|--:|--:|
| Eco-13, 2³¹ − 1 | 1 | 3 | 3.447 | 223.3 | 0.971, 1.024 | 1.002, 1.004 | 0.973, 1.028 |
| Eco-13, 2³¹ − 1 | 8 | 3 | 1.600 | 307.2 | **0.948, 0.887** | 1.007, 0.984 | 0.951, 0.896 |
| Eco-13, 2³¹ − 1 | 32 | 2 | 1.642 | 341.5 | 0.959, **0.871** | 1.005, 0.996 | 0.968, 0.876 (one pair) |
| Eco-13, 2⁶⁴ − 59 | 1 | 3 | 8.357 | 208.2 | 1.003, 1.007 | 1.005, 1.002 | 1.001, 1.000 |
| Eco-13, 2⁶⁴ − 59 | 8 | 3 | 2.595 | 282.6 | 1.000, 1.012 | 1.002, 0.989 | 1.001, 0.995 |
| Eco-13, 2⁶⁴ − 59 | 32 | 2 | 2.187 | 311.6 | 0.997, 1.010 | 1.001, 0.987 | 1.001, 0.978 |

- **S5's memory claim is not seen at one worker and is seen above it.** The laptop's −25.5% is a
  heap peak at one worker; the solver's peak RSS at one worker is 1.024 of `off`. At 8 and 32
  workers the RSS falls to 0.887 and 0.871 of `off` and the call to 0.948 and 0.959. What the
  measure here is and is not: RSS, not live heap bytes.
- **S6 gains on no row.** Alone, `narrow_columns` moves the peak by at most 1.6% and the clock by
  at most 0.7% on either field, at any worker count. Its claim was a laptop count that put Eco-13
  at 2⁶⁴ − 59 inside 1.5× grobx's peak; against its own off arm the row's RSS reads 1.002, 0.989
  and 0.987. Beside `shared`, it adds nothing the pair can resolve.

## 4. Verdicts

| # | Switch | Verdict | Blocking row and figure | Headline claimed row | Unblocks it |
|---|---|---|---|---|---|
| S1 | `ranked_cascade` | **kept opt-in** | BabyBear Eco-14 at 8 workers, 1.036× [1.032, 1.040] on ÷ off (1.029× on ÷ Z0) | bilinear 4×12 s8014 at BabyBear: 0.522× at 32, 0.568× at 8; Goldilocks 0.524× at 32 | #2254 |
| S2 | `interreduction_lane`, gates 0 and 512 | **kept opt-in** | BabyBear Noon-9 at 1 worker, 1.072× ungated and 1.083× gated; Noon-10 at 1, 1.064× and 1.063× | MinRank d=3 q=8 at GF(32003): 0.745× at 1, 0.821× at 8, 0.916× at 32 (gate 512) | #1949: a gate that keeps BabyBear Noon out as 512 keeps GF(32003) Noon out |
| S3 | `coprime_stop` | **kept opt-in**, the nearest miss | on ÷ Z0 only: BabyBear Chandrasekhar-H 13 at 1 worker, 1.026× [0.998, 1.028]; Katsura-12 at 8, 1.023×. On ÷ off passes on all 48 cells (worst 1.015×) | planted 16×29 at GF(31): 0.755× at 8, 0.759× at 32, 0.800× at 1 | #1538: nine pairs on those two cells, which #2277's combined read can take |
| S4 | `band_width = 8` | **kept opt-in**, on one pair | BabyBear Chandrasekhar-H 13 at 8 workers, 1.053× [1.044, 1.054] on ÷ off, 1.052× against `ranked`; H-14 at 8, 1.044× | bilinear 8×8 at BabyBear at 32: 0.949× of `ranked`, one pair (773.7 s against 815.4 s). On 4×12 it does not gain: 0.980× at 8, 1.013× at 32 | #2280 (the band kernel); #2250 is closed |
| S5 | `shared_lane_reducers` | **kept opt-in** | with S6 on: BabyBear dense MQ-11 at 8 workers, 1.047× [1.032, 1.054]; MQ-12 at 8, 1.037× [1.035, 1.038] | Eco-13 at 2³¹ − 1: peak 0.887× and call 0.948× at 8; BabyBear Katsura-13 at 8, 0.866× (guard, with S6) | #1595: the 8-worker loss on dense MQ |
| S6 | `narrow_columns` | **removed** | — | none: Eco-13 at 2⁶⁴ − 59 reads 1.002×, 0.989×, 0.987× on the peak and 1.001–1.005× on the call | — |

- **The ranked cascade does not pass for default.** One cell blocks it, by 1.6 points over the
  bound with a tight interval, and its claimed gain is the largest in this read. It is the switch
  an Eco-shaped fix would move furthest.
- **S5's block is read on the combined arm.** `shared` and `narrow` ran alone only on Eco-13,
  where `narrow` is level, so the MQ loss is put on `shared` by inference, not by a pair.
- **For #2277.** No switch of this slice enters the adopted set by the rule. `coprime_stop` is the
  candidate a longer read could admit: it never fires on a guard row, its two misses are against
  Z0 on cells where three pairs cannot tell 1.02 from 1.03, and it costs nothing against `off`.
- S7–S12 were not read: their verdicts are the citations of
  [`m45-a-baseline.md`](m45-a-baseline.md) §5.

## 5. Ledger

| Job | Id | Attempts | Complete and unflagged | Child wall (s) | Hours |
|---|---|--:|--:|--:|--:|
| `guards` | `e353a3412a7f` | 1,152 | 1,149 | 9,372 | 2.60 |
| `claims` | `19be45828cf3` | 708 | 660 | 3,850 | 1.07 |
| `s4-8x8` | `e426a66f3fe0` | 2 | 2 | 1,637 | 0.45 |
| **Total** | | 1,862 | 1,811 | **14,859** | **4.13** |

Against a budget of 18,000 s (5.0 h). Three jobs staged for the claimed rows
(`4d491d9c67cf`, `508415294a59`, `abb4bfb2e6a1`) were cancelled with no attempt and cost
nothing. No job failed and none was resubmitted. **Nothing was cut:** every declared row, arm,
worker count and repetition ran. The 51 flagged attempts were not re-run.

## 6. Not verified

- Three pairs a cell, two where an attempt was flagged. Every ratio is descriptive, and a cell
  within about a point of a bound could fall either side on a longer read. That applies to S3's
  two misses and to the lesser cells of §2, not to the blocking rows of S1, S2, S4 and S5, whose
  intervals clear 1.02.
- S6's verdict rests on six cells of one system (Eco-13 at two fields), read on RSS. Its claim was
  a heap count; no heap figure was taken here.
- The memory figures are the solver's peak RSS, which carries allocator and thread-stack overhead
  that a heap peak does not.
- The guard arm for S5 and S6 is the two together; neither was read alone on the guard rows.
- S4's guard cells were read with the ranked cascade on, as declared; `--band-width 8` without it
  was not read.
- S4's gain is one pair at 0.949 against a bound of 0.952. It is the weakest verdict here: a second
  pair could put it on the *removed* side. The guard block does not depend on it.
- The Noon-6 and Noon-7 rows at the small primes are too short for the clock rule and are not
  read.
