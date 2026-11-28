# #1163: M35 WP G's untouched confirmation read

**Plan:** [`MILESTONE-FINITE-FIELD-COMPETITIVENESS.md`](../../docs/MILESTONE-FINITE-FIELD-COMPETITIVENESS.md) §7.7, §8, §10, §17.

## Protocol (frozen before any confirmation attempt runs)

This section was committed and tagged `measured/1163-protocol` before the first attempt of any job below. Nothing in it changes after a result is seen. A deviation is recorded under *Deviations* with its reason, and it never selects rows, arms or repetitions by their times.

### Route and builds

- **ZF** is `origin/main` at the freeze, built from `git archive` of tag `measured/1163-zf`. It is the shipping `Adaptive` engine as a user calls it: `m34_matrix --engine adaptive`, shipping limits, with no research flag set. Every merged M35 change is in it. Opt-in lanes (E #1123, E2 #1183) stay off, because they are opt-in.
- **Z0** is A's frozen baseline. It is `measured/1200-harness` (`ee691468`), whose `src/` is Z0 `125658bb`. A's own binary is reused (sha256 `3cacaabb74db42f2…`).
- **grobx** 0.155.1 at `8005a2a1`, the driver A used (sha256 `9dcb4f14c92feb8a…`). `grobx` is its default route. `grobx-certified` is its exact checker (§8.1), reported separately.

### Rows

No M35 package has read any of these rows (§8.4).

| Set | Rows | Why untouched |
|---|---|---|
| **R1 confirmation** | Chandrasekhar-H 11, 12, 13 at `wide64` = 2⁶⁴ − 353; Chandrasekhar-H 14 at p64 = 2⁶⁴ − 59 | A new support (a second 64-bit prime, the same `PrimeFieldElement64<P>`) and one new rung. A–H read 11–13 at p64 only |
| **R2 confirmation** | Katsura-12, Eco-12, Eco-13 at `wide64`; Katsura-13 and Eco-14 at 2⁶⁴ − 59 | The same construction. Eco-14 is `confirm.py`'s transcription of `benchmark_systems::eco`, which `m33_qualify` instantiates only to N = 13; `inputs` checks it against `m33_qualify`'s Eco-13 before writing |
| **Untouched cohort** | M34's sealed untouched split (`research/m34-gate-h/s0/cohorts.json`, 88 records, 31- and 64-bit) | Allocated to G on 2026-11-25 (#1161); read by no package |

Chandrasekhar-H 14 is `m34_public_corpus.chandrasekhar_h(14, 51/50)`, the generator of the 11–13 rows.

### Arms and jobs

All arms run at one worker on CPUs 8–23 (a CCD reservation) unless marked otherwise. Every attempt is a fresh process through `tools/bench-job` in publication mode, with a 300 s in-solver cap, a 330 s outer cap and a 16 GiB RSS guard.

| Job | Rows | Arms | Repetitions |
|---|---|---|---:|
| `r-9` | R1 and R2 confirmation rows except Chandrasekhar-H 14 and Eco-14 | `zf1`, `z0`, `zf16` (ZF at 16 workers, CPUs 8–23), `grobx` | 9 |
| `r-3` | Chandrasekhar-H 14 at p64, Eco-14 at 2⁶⁴ − 59 | the same | 3 |
| `exact` | all nine R rows | `grobx-certified` | 3 |
| `u-1` | the 88 untouched records | `zf1`, `grobx` | 1 |
| `u-5` / `u-3` | untouched rows where both arms completed clean in `u-1`: under 60 s process wall on both → 4 more (n = 5); otherwise 2 more (n = 3) | `zf1`, `grobx` | 4 / 2 |

The two long rows get 3 repetitions by extrapolation from the rung below, as A's 60 s rule would assign them. Untouched cells censored, failed or contaminated in `u-1` are not repeated. They are reported as outcomes.

### Scores (`confirm.py score`)

- **R** = median ZF library-call seconds ÷ median grobx `solve_ns`, per row, with an independent-ratio bootstrap (`bench_stats.independent_ratio`).
- **Regime score:** the geometric mean within each lineage (Chandrasekhar-H; Katsura; Eco), then across lineages. The 95% interval is a percentile bootstrap over each row's attempts.
- **Competitive target (§3 row 3), per regime:** geometric mean ≤ 1.05, upper bound ≤ 1.10, every row's median ≤ 1.10. **Stretch:** ≤ 2/3, upper bound < 0.75, no row above 1.
- **Core improvements (§3 row 2):** ZF ÷ Z0 per lineage. It needs two lineages at a gain ≥ 1.15× with an upper bound < 1.
- **Secondary latency (§9.10):** ZF at 16 workers ÷ grobx, geometric mean ≤ 1.0, upper bound < 1. It scores no §3 outcome.
- **Exact-guarantee comparison:** ZF ÷ `grobx-certified`, per row.
- **Untouched cohort:** R per row, the family-weighted geometric mean, attempt outcomes and digest agreement. It is diagnostic and scores no outcome; it is the broad check that ZF is correct and that its gap is not confined to the declared regimes.
- **Correctness:** every completed attempt's `reduced-basis-v1` digest must equal grobx's on the same row. grobx is an independent implementation. A disagreement is a wrong answer until shown otherwise.

A row that is incomplete in either arm leaves its regime **incomplete**. A timeout is never converted into a ratio.

## Correctness and caps (ZF, before the confirmation read)

`cargo test --release --lib --tests` was run from the `measured/1163-zf` archive. Logs are in `/buildcache/cargo-target/zeebra-1163/suite-{max,1}.log`.

| Run | Workers | Binaries | Lib tests | Result |
|---|---|---:|---:|---|
| unpinned, 128 CPUs | the default cap (16) | 42 / 42 | 3340 passed, 28 ignored (5.0 s) | **pass** |
| `taskset -c 100` | 1: each `Auto` clamps to the available parallelism (#886) | 41 / 42 | 3340 passed, 28 ignored (54 s) | **pass, with one expected exception** |

The exception is `tests/m33_thread_cap.rs`. It asserts that a parallel phase is sampled so that the cap is exercised, and at one CPU shipping F4 never starts a team. It reports `shipping F4, cap 3: no parallel phase sampled`, which is its precondition failing, not a cap breach. It passes in the unpinned run.

The cap-tripping tests are part of both runs and pass in both. These are lib test names matching each cap:

| Pattern | Tests |
|---|---:|
| `wall\|deadline\|timeout` | 13 |
| `cancel\|stop\|observer` | 66 |
| `live_bytes\|live_entr\|budget\|memory\|rss` | 126 |
| `too_many_rows\|matrix_limit\|max_rows\|rows_limit\|max_matrix` | 2 |
| `worker` | 33 |
| `fallback\|falls_back\|retain\|refus` | 136 |

The confirmation read below adds one more check per attempt. Each of its 300 s caps and 16 GiB guards is either respected (a typed stop) or recorded as a harness kill.

## Deviations

None yet.
