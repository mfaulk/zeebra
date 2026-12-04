# M39 U: the flat row-reuse buffer at 2³¹ − 1, with and without packed keys (#1608)

**Status:** first read taken, 2026-12-04. **The session is void** (168 of 480 attempts flagged, all
by the clock rule), so no rule has a verdict yet. On the void session's pairs, read two ways,
U's go rule fails with packed keys off and on, and `packed_keys` alone fails its 1.05× bar. A
valid session is still owed (§8). The read also found that the buffer's missed-row path does not
use the shipping lookups, which is why it is slower with packed keys on (§5).
**Measured at:** `9ff0f288` (tag `measured/1608-first-read`) for the four arms and the A/A arm:
one `m34_matrix` binary built from a `git archive` of that commit with `--release --locked
--features research-adjacent` (`profile=release; opt-level=3; lto=thin; codegen-units=16`,
`-C target-cpu=x86-64-v3`; sha256 prefix `9c1061fc65934858`). The Z0 arm is package A's binary at
`6cf14a21` (tag `measured/1605-z0`), the same profile with no features (sha256 prefix
`7131c7610cecd313`). `9ff0f288` differs from `6cf14a21` in three documents and in
`examples/m34_matrix.rs`, which gains `--adjacent-flat`; nothing under `src/` differs.
**Mode:** `tools/bench-job` in **development mode**, job `319b56084eea`, CCDs 1–2 reserved, CPUs
8–23, Threadripper PRO 5995WX, 2026-12-04, one worker, 10 repetitions, arm order rotated, other
agents building on the other CCDs. Every ratio is paired inside the job; no second is a
publication figure.
**Data:** [`research/1608-m39-u/`](../../research/1608-m39-u/README.md).
**Plan:** [`MILESTONE-BAND-ELIMINATION.md`](../MILESTONE-BAND-ELIMINATION.md) §3 (B3), §4 (U), §6.
**Inputs:** [`adjacent-round-reuse-census.md`](adjacent-round-reuse-census.md) §6–§7 (the buffer),
[`m38-n-symbolic.md`](m38-n-symbolic.md) §7 (packed keys at M38).

## 1. Outcome

- **Void session.** 35% of the attempts are flagged, against a limit of 20%. Inside one
  repetition the clocks of two arms of one row differ by 5–10% (§3). No cell has nine unflagged
  pairs. The figures below are that session's, for comparison only.
- **The flat buffer, packed keys off:** 1.00–1.04× on the nine scored rows. Family means are
  1.015–1.028× on the unflagged pairs and 1.016–1.027× on all pairs. No family reaches 1.03×;
  Katsura is 0.002–0.003 short.
- **The flat buffer, packed keys on:** 0.82–0.95×. It is slower on every row, by 5–18%.
- **`packed_keys` alone:** family means of 1.022–1.030×, against 1.05×. M38 read 1.035–1.053×;
  its off arm carried the cost #1602 later removed (§6).
- **The two do not add.** Both on is 0.88–0.98× of neither.
- **Memory.** The buffer raises the call's peak RSS to 1.10–1.24× of the off arm on every row.
  The adoption rule allows 1.10×.
- **Digests and work counters** are equal across the arms on all 480 attempts.

## 2. Design

The buffer is `AdjacentMode::Flat` in `SigF4Options::adjacent`, compiled only under
`research-adjacent`. `m34_matrix` had no flag for it, so `9ff0f288` adds `--adjacent-flat` (the
`sig` arm, one worker, default budget). The dispatcher does not carry either switch, so the four
arms use `--engine sig`, as M38's packed-keys read did.

| Arm | Binary | Arguments | Rows |
|---|---|---|---|
| `off` | feature build | `--engine sig --stages` | 10 |
| `pk` | feature build | `off` plus `--packed-keys` | 10 |
| `flat` | feature build | `off` plus `--adjacent-flat` | 10 |
| `flat-pk` | feature build | `off` plus both flags | 10 |
| `off-aa` | feature build | as `off`: the A/A | 3 |
| `z0` | Z0, no features | `--engine adaptive`, as package A scores it | 5 |

- **Every rule ratio is inside one binary.** `off ÷ flat` and `pk ÷ flat-pk` are the buffer;
  `off ÷ pk` is packed keys.
- **`z0 ÷ off` guards the shared baseline.** The feature build compiles a per-row test for the
  buffer into `Engine::symbolic`, and `sig` is a different entry from the dispatcher. If either
  moved the off arm, a ratio against it would not be a ratio against Z0.
- **Rows.** #1568's development rows at 2³¹ − 1, less Noon-10, to fit one bench hour. Grid-5×5,
  the row the census has 7.4% slower, is not in this panel and was not read.
- **Rules.** Fixed in `read.py`'s docstring before the job was submitted. A speedup is
  baseline ÷ candidate, the median of per-repetition ratios with a paired bootstrap. A family
  passes when the geometric mean of its rows' medians meets the bar and no row is below 1.00×
  (plan §6).

## 3. The session

480 attempts, all completed; 168 flagged, every one by the clock rule and one of them also
by a busy sibling. The
session ran 61 minutes, 22:12:38–23:13:52 UTC.

| Repetition | Median clock (GHz) | Flagged | Widest gap between two arms of one row |
|--:|--:|--:|--:|
| 0 | 3.899 | 20 of 48 | 9.8% |
| 1 | 3.965 | 21 of 48 | 9.9% |
| 2 | 3.843 | 6 of 48 | 5.3% |
| 3 | 3.886 | 16 of 48 | 7.6% |
| 4 | 3.815 | 11 of 48 | 5.6% |
| 5 | 3.819 | 10 of 48 | 4.6% |
| 6 | 3.840 | 10 of 48 | 9.4% |
| 7 | 4.079 | 35 of 48 | 8.7% |
| 8 | 3.899 | 24 of 48 | 9.1% |
| 9 | 3.915 | 15 of 48 | 7.6% |

- The clock does not drift across the session, as it did in M38's void session
  ([`m38-n-symbolic.md`](m38-n-symbolic.md) §7). It moves between attempts a few seconds apart.
- So pairing does not cancel it here: two arms of one repetition can run at clocks 10% apart.
- Three other agents were building on the other CCDs. Whether that is the cause was not tested.

## 4. Controls

All ten repetitions, flagged attempts timed; the unflagged pairs are in
[`tables.md`](../../research/1608-m39-u/tables.md).

| Row | A/A: `off ÷ off-aa` [95%] | `z0 ÷ off` [95%] |
|---|---|---|
| Chandrasekhar-H 11 | 1.008 [1.001, 1.018] | – |
| Chandrasekhar-H 12 | – | 0.996 [0.968, 1.005] |
| Katsura-12 | 1.002 [0.993, 1.009] | 0.989 [0.983, 0.997] |
| Eco-12 | – | 0.998 [0.986, 1.004] |
| dense MQ-11 | 1.007 [0.987, 1.024] | 0.989 [0.983, 0.997] |
| Noon-9 | – | 0.996 [0.990, 1.011] |

- **The A/A reads 1.002–1.008**, with intervals 2–4% wide. A 3% effect is at the edge of what
  this session resolves.
- **The off arm is 0.2–1.1% slower than Z0.** `z0 ÷ off` is 0.989–0.998 on the five rows, and
  on Katsura-12 and dense MQ-11 the interval lies below 1.00. That is inside the A/A's spread
  and under the off-arm rule's 1.01 as an interval (`off ÷ z0` is at most 1.011 [1.003, 1.017]),
  but it has one sign on every row. Which of the feature build and the `sig` entry it comes
  from was not separated.
- **So a speedup against Z0 is up to 1% less than the same speedup against `off`.** Every
  rule figure below is against `off`, the paired arm. Against Z0 the buffer is further from its
  bar, not nearer: Katsura's 1.027 becomes about 1.016.
- Z0's basis digest equals the four arms' on its five rows.

## 5. The four arms

All ten repetitions, flagged attempts timed: comparison only. The last column is the unflagged
pairs of the buffer's ratio.

| Row | `off` (s) | Packed keys: `off ÷ pk` | Flat: `off ÷ flat` | Flat, keys on: `pk ÷ flat-pk` | Both: `off ÷ flat-pk` | `off ÷ flat`, unflagged (pairs) |
|---|--:|---|---|---|---|---|
| Chandrasekhar-H 11 | 0.685 | 1.036 [1.030, 1.051] | 1.015 [0.998, 1.024] | 0.879 [0.865, 0.894] | 0.920 [0.898, 0.926] | 1.011 (1) |
| Chandrasekhar-H 12 | 3.456 | 1.016 [1.007, 1.042] | 1.007 [0.964, 1.067] | 0.910 [0.907, 0.923] | 0.927 [0.910, 0.964] | 1.007 (4) |
| Chandrasekhar-H 13 | 17.468 | 1.024 [0.997, 1.042] | 1.027 [1.013, 1.036] | 0.943 [0.916, 0.964] | 0.959 [0.935, 0.983] | 1.027 (6) |
| Katsura-12 | 1.666 | 1.023 [1.017, 1.033] | 1.027 [1.019, 1.041] | 0.920 [0.914, 0.933] | 0.941 [0.932, 0.961] | 1.025 (6) |
| Katsura-13 | 12.961 | 1.021 [1.011, 1.025] | 1.028 [1.013, 1.040] | 0.950 [0.942, 0.968] | 0.975 [0.948, 0.991] | 1.032 (5) |
| Eco-12 | 1.078 | 1.018 [1.009, 1.023] | 1.008 [0.999, 1.012] | 0.890 [0.887, 0.899] | 0.903 [0.899, 0.917] | 1.008 (7) |
| Eco-13 | 6.832 | 1.036 [1.022, 1.077] | 1.030 [1.008, 1.077] | 0.910 [0.905, 0.931] | 0.941 [0.933, 0.981] | 1.028 (7) |
| dense MQ-11 | 0.992 | 1.061 [1.053, 1.069] | 1.044 [1.028, 1.058] | 0.885 [0.872, 0.893] | 0.939 [0.926, 0.953] | 1.043 (5) |
| dense MQ-12 | 6.579 | 1.000 [0.975, 1.008] | 1.004 [0.987, 1.020] | 0.949 [0.935, 0.956] | 0.947 [0.929, 0.955] | 0.998 (3) |
| Noon-9 | 0.974 | 0.997 [0.992, 1.012] | 0.990 [0.980, 1.004] | 0.879 [0.868, 0.890] | 0.877 [0.866, 0.888] | 0.968 (2) |

The symbolic stage alone, `off ÷` each arm, with what the buffer served:

| Row | Symbolic, of the call | `pk` | `flat` | `flat-pk` | Rows served | Terms served |
|---|--:|--:|--:|--:|--:|--:|
| Chandrasekhar-H 11 | 19.3% | 1.222 | 1.111 | 0.696 | 58.0% | 51.9% |
| Chandrasekhar-H 12 | 16.1% | 1.134 | 1.111 | 0.682 | 60.7% | 54.5% |
| Chandrasekhar-H 13 | 14.1% | 1.210 | 1.219 | 0.778 | 63.3% | 57.0% |
| Katsura-12 | 15.4% | 1.136 | 1.171 | 0.692 | 65.4% | 64.9% |
| Katsura-13 | 12.0% | 1.245 | 1.431 | 0.902 | 68.0% | 68.2% |
| Eco-12 | 15.1% | 1.102 | 1.049 | 0.604 | 64.0% | 52.4% |
| Eco-13 | 13.3% | 1.332 | 1.174 | 0.666 | 63.9% | 51.8% |
| dense MQ-11 | 17.3% | 1.399 | 1.317 | 0.758 | 54.4% | 58.4% |
| dense MQ-12 | 10.6% | 1.093 | 1.231 | 0.681 | 55.3% | 60.1% |
| Noon-9 | 46.3% | 0.983 | 0.978 | 0.774 | 49.9% | 33.6% |

- **The buffer serves 52–68% of the terms** on the scored rows and cuts the stage by 5–30%
  (1.05–1.43×). With the stage at 11–19% of the call, that is 1–4% of the call.
- **Noon-9 gains nothing.** A third of its terms are served and its stage does not shorten.
- **With packed keys on the buffer makes the stage 1.1–1.7× longer than with neither.** The
  cause is in the code, not the clock. A row the buffer does not serve is interned through
  `RowTerms::product_id`, which calls `MonomialTable::find_or_insert`. On a packed table that is
  `find_or_insert_packed`: a monomial product, a pack of the product and a probe, out of line.
  The shipping route interns the same term with `intern_times_packed`: one key addition and a
  probe. So `flat-pk` gives up packed keys on the 32–66% of terms it builds.
- **With packed keys off the missed path is also not the shipping one.** It reaches the hashed
  lookup through `find_or_insert` and `local`, each of which tests for the packed index. #1602
  took those tests off the default route (`intern_times`). What they cost here was not measured.
- The census found the same kind of fault once before, and fixing it moved the stage from
  1.00–1.10 to 0.64–0.86 ([`adjacent-round-reuse-census.md`](adjacent-round-reuse-census.md)
  §7.2).

## 6. The rules

No verdict stands on a void session. Read both ways, each rule gives the same answer.

**U's go rule: the flat buffer at 1.03× on two families, packed keys off or on.**

| Family | Rows | Keys off, unflagged | Keys off, all pairs [95%] | Worst row, all pairs | Short of 1.03 | Keys on, all pairs [95%] |
|---|--:|--:|---|--:|--:|---|
| Chandrasekhar-H | 3 | 1.015 | 1.016 [1.000, 1.036] | 1.007 | 0.014 | 0.910 [0.902, 0.918] |
| Katsura | 2 | 1.028 | 1.027 [1.019, 1.037] | 1.027 | 0.003 | 0.935 [0.930, 0.945] |
| Eco | 2 | 1.018 | 1.019 [1.008, 1.042] | 1.008 | 0.011 | 0.900 [0.897, 0.910] |
| dense MQ | 2 | 1.020 | 1.024 [1.013, 1.033] | 1.004 | 0.006 | 0.916 [0.909, 0.922] |
| Noon | 1 | 0.968 | 0.990 [0.980, 1.004] | 0.990 | 0.040 | 0.879 [0.868, 0.891] |

- **Keys off: no family passes; two are needed.** Katsura is nearest, 0.003 short, and its
  interval reaches 1.037. Every scored family's interval reaches past 1.03. On the
  unflagged pairs dense MQ-12 reads 0.998 (3 pairs), which would fail that family on its worst
  row as well.
- **Keys on: no family passes.** Every row is below 1.00×.
- **As read: fail on both columns.** The keys-off column is within this session's noise of the
  bar on Katsura and nowhere else on the median.

**`packed_keys` alone at 1.05× on two families.**

| Family | Unflagged | All pairs [95%] | Worst row, all pairs | Short of 1.05 | At M38 |
|---|--:|---|--:|--:|--:|
| Chandrasekhar-H | 1.026 | 1.025 [1.016, 1.036] | 1.016 | 0.025 | 1.052 |
| Katsura | 1.023 | 1.022 [1.016, 1.026] | 1.021 | 0.028 | 1.040 |
| Eco | 1.027 | 1.027 [1.019, 1.047] | 1.018 | 0.023 | 1.035 |
| dense MQ | 1.027 | 1.030 [1.017, 1.036] | 1.000 | 0.020 | 1.053 |
| Noon | 1.024 | 0.997 [0.992, 1.013] | 0.997 | 0.053 | 1.012 |

- **No family passes.** Every mean is 0.020–0.028 short and no interval reaches 1.05.
- **It reads 0.8–2.7% lower than at M38.** M38's read took both arms from one binary at
  `8d5f10b9`, whose off arm tested for the packed index on every lookup. #1602 measured that
  cost at 1.0–4.6% and removed it. This read's off arm is at Z0 (§4), so the gain is measured
  against the default as it now is.
- Dense MQ-12 is at 1.000 and Noon-9 at 0.997 on all pairs.

**Do they add?** The product of the two single gains is 0.99–1.11×. Both on reads 0.88–0.98×.
They do not add as the code stands, and §5 gives the reason. Whether they add once the missed
path uses the packed lookup is not known from this read.

## 7. Memory and digests

Median `call_peak_rss_bytes`, MiB. The buffer's peak is its own count: two arenas and the slot
table.

| Row | Z0 | `off` | `pk` | `flat` | `flat-pk` | `flat ÷ off` | Buffer peak | Rows over budget |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| Chandrasekhar-H 11 | – | 100 | 101 | 115 | 114 | 1.147 | 16 | 0 |
| Chandrasekhar-H 12 | 307 | 309 | 309 | 362 | 363 | 1.172 | 64 | 0 |
| Chandrasekhar-H 13 | – | 1,144 | 1,148 | 1,336 | 1,341 | 1.168 | 257 | 0 |
| Katsura-12 | 164 | 165 | 165 | 204 | 205 | 1.237 | 64 | 0 |
| Katsura-13 | – | 679 | 679 | 844 | 843 | 1.243 | 256 | 0 |
| Eco-12 | 63 | 64 | 64 | 75 | 76 | 1.168 | 12 | 0 |
| Eco-13 | – | 222 | 224 | 273 | 275 | 1.233 | 80 | 0 |
| dense MQ-11 | 149 | 149 | 148 | 167 | 168 | 1.126 | 32 | 0 |
| dense MQ-12 | – | 492 | 492 | 566 | 566 | 1.150 | 128 | 0 |
| Noon-9 | 221 | 222 | 236 | 245 | 259 | 1.104 | 35 | 0 |

- **Every row is over 1.10×**, the adoption rule's limit against Z0: 1.10–1.24×. The off arm's
  peak is within 2% of Z0's on the five rows that have both.
- **The budget turned no row away**, so 256 MiB an arena does not bind on this panel. Passing
  the memory clause needs a budget that scales with the call, or a smaller buffer.
- Packed keys add nothing to the peak except on Noon-9 (1.06×).
- **Digests.** One basis digest a row across all six arms. One set of work counters a row
  across the four arms (every counter but the clocks and the table's own bytes).

## 8. What is owed, and what the read suggests

- **A valid session.** The plan's §8 re-runs a void session once. It was not re-run here:
  package A's publication jobs took the queue when this job ended, and the read's hour was
  spent. In development mode beside three building agents a second void is likely; the clock
  moved by 5–10% between attempts all session.
- **The corrective iteration is better spent on the missed path than on the same binary.** The
  keys-on column measures a path that drops packed keys on every term it builds. Making
  `product_id` take `intern_times` on a hashed table and `intern_times_packed` on a packed one
  is a change of about twenty lines under `research-adjacent`. It also removes the two tests
  the keys-off path pays. A re-read of that build is the read the go rule wants.
- **The prior does not favour a pass with keys off.** The buffer skips 52–68% of the lookups
  and gets 1–4% of the call, 0.3–1.4% short of the bar on four families. The census had the
  same size on the laptop (0.963–0.994× of the solve).
- **Even on a pass, memory fails adoption as the buffer stands** (§7).

## 9. Moving the buffer behind a switch (not done)

Not started: this stage stops at the read. What the move involves, from reading the code:

- **`SigF4Options`** (`src/grobner/sigf4/mod.rs`): `adjacent` and `adjacent_budget` lose their
  `cfg`. A shipping switch wants one field, the budget in bytes with `None` for off, and not the
  six-mode enum. `Count`, `Reuse`, `FlatCount` and `FlatGated` can stay under the feature.
- **`adjacent.rs`**: compiled always. Only `flat_row`, `Flat`, `finish` and the budget are
  needed; `AdjacentBatch::json`, the map buffer and the per-batch record stay research-only.
  `Flat::bytes` should be charged to `max_live_bytes`, which it is not today.
- **`engine.rs`**: the `Engine::adjacent` field, its construction in `run`, the two call sites
  in `Engine::symbolic` (target rows and reducer rows) and the `finish` after the column sort.
  `RowTerms for View` needs the missed-path fix of §8 first. `source_key` loses its `cfg`.
- **Workers.** The option's comment says serial runs only and nothing enforces it.
  `Engine::symbolic` looks serial at any worker count; that needs checking, and a test at two
  workers.
- **`dispatch::signature_options`** is untouched while the switch is off by default.
- **Tests.** `adjacent::tests` (the serving modes agree with the default, the budget bounds the
  buffer and not the basis) and `tests.rs`'s id-terms loop exist under the feature. To add: the
  default is off; digests and work counters equal with the switch on, at 2³¹ − 1 and a 64-bit
  field, with `packed_keys` off and on; a budget of zero serves nothing; two workers.
- **Harness.** `m34_matrix --adjacent-flat` drops its feature test. `tools/ci-research.sh`'s
  `research-adjacent` lane keeps the census modes.
- **Before it merges:** the off-arm read of plan §6 on `chain.py`'s six rows, then
  `CHANGELOG.md` and `docs/guide/f4.md`.

## 10. Budget

One session of 61 minutes: 1.02 bench hours of U's 2.5, void. One `--release` build of
`m34_matrix` with the feature, 8.8 minutes, before the session.
