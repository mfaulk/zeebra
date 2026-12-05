# M39 U: the flat row-reuse buffer at 2³¹ − 1, with and without packed keys (#1608)

**Status:** read, 2026-12-05. **U's go rule passes** on a valid session: with packed keys off the
flat buffer is 1.039–1.046× by family on Chandrasekhar-H, Katsura, Eco and dense MQ, and no row
of those is under 1.03×. With packed keys on it passes on Katsura only. **`packed_keys` alone
fails its 1.05× bar** (1.024–1.033×). The buffer's peak RSS is 1.13–1.24× of the off arm, over
the adoption rule's 1.10×. The first session (§8) was void; this read is the package's one
corrective iteration, on a build whose missed rows take the shipping lookups (§2).
**Measured at:** `0f9c2e28` (tag `measured/1608-reread`; the tree of `main` at `b0f670b0`, PR
#1619) for the re-read's four arms and A/A arm: one `m34_matrix` binary built from a
`git archive` of that commit with `--release --locked --features research-adjacent`
(`profile=release; opt-level=3; lto=thin; codegen-units=16`, `-C target-cpu=x86-64-v3`; sha256
prefix `1fa035999113cfc5`). The void first session (§8) is at `9ff0f288` (tag
`measured/1608-first-read`), the same build recipe (sha256 prefix `9c1061fc65934858`). The Z0 arm
of both is package A's binary at `6cf14a21` (tag `measured/1605-z0`), the same profile with no
features (sha256 prefix `7131c7610cecd313`).
**Mode:** the re-read is `tools/bench-job` job `d9a4df80785a` in **publication mode**, taken for
its start conditions (no compiler, load under 4, exclusive lock) and not for a competitive
figure: every ratio is Zeebra ÷ Zeebra, paired inside the job. The first session is job
`319b56084eea` in **development mode**. Both: CPUs 8–23 reserved, Threadripper PRO 5995WX, one
worker, 10 repetitions, arm order rotated, boost clock.
**Data:** [`research/1608-m39-u/`](../../research/1608-m39-u/README.md).
**Plan:** [`MILESTONE-BAND-ELIMINATION.md`](../MILESTONE-BAND-ELIMINATION.md) §3 (B3), §4 (U), §6.
**Inputs:** [`adjacent-round-reuse-census.md`](adjacent-round-reuse-census.md) §6–§7 (the buffer),
[`m38-n-symbolic.md`](m38-n-symbolic.md) §7 (packed keys at M38).

## 1. Outcome

- **Valid session.** 47 of 450 attempts are flagged (10.4%, limit 20%), every one by the clock
  rule. A cell has 6–10 unflagged pairs.
- **The flat buffer, packed keys off: pass.** Four families at 1.039–1.046×, worst row 1.031×.
  The rule needs two families at 1.03×.
- **The flat buffer, packed keys on:** 1.013–1.031× by family. Katsura passes; one row,
  Chandrasekhar-H 11, is below 1.00×.
- **`packed_keys` alone: fail.** 1.024–1.033× by family against 1.05×.
- **The two add in part.** Both on is 1.042–1.062× of neither, against a product of the single
  gains of 1.07–1.08×. Both on reaches 1.05× on Katsura and dense MQ.
- **Memory.** Peak RSS with the buffer is 1.13–1.24× of the off arm on the scored rows, and
  1.13–1.24× of Z0 on the three rows read with Z0. Adoption allows 1.10×.
- **Noon-9** gains nothing from either switch (0.985–0.998×).
- **Digests and work counters** are equal across the arms on all 450 attempts.

## 2. Design

The buffer is `AdjacentMode::Flat` in `SigF4Options::adjacent`, compiled only under
`research-adjacent`. `m34_matrix --adjacent-flat` (the `sig` arm, one worker, default budget)
turns it on. The dispatcher carries neither switch, so the four arms use `--engine sig`, as
M38's packed-keys read did.

| Arm | Binary | Arguments | Rows, re-read | Rows, first session |
|---|---|---|--:|--:|
| `off` | feature build | `--engine sig --stages` | 10 | 10 |
| `pk` | feature build | `off` plus `--packed-keys` | 10 | 10 |
| `flat` | feature build | `off` plus `--adjacent-flat` | 10 | 10 |
| `flat-pk` | feature build | `off` plus both flags | 10 | 10 |
| `off-aa` | feature build | as `off`: the A/A | 2 | 3 |
| `z0` | Z0, no features | `--engine adaptive`, as package A scores it | 3 | 5 |

- **Every rule ratio is inside one binary.** `off ÷ flat` and `pk ÷ flat-pk` are the buffer;
  `off ÷ pk` is packed keys.
- **`z0 ÷ off` guards the shared baseline.** The feature build compiles a per-row test for the
  buffer into `Engine::symbolic`, and `sig` is a different entry from the dispatcher.
- **Rows.** #1568's development rows at 2³¹ − 1, less Noon-10, to fit one bench hour a session.
  Grid-5×5, the row the census has 7.4% slower, is not in this panel and was not read.
- **Rules.** Fixed in `read.py`'s docstring before each job was submitted. A speedup is
  baseline ÷ candidate, the median of per-repetition ratios over the repetitions where neither
  attempt is flagged, with a paired bootstrap. A family passes when the geometric mean of its
  rows' medians meets the bar and no row is below 1.00× (plan §6).

**What changed for the re-read.**

- **The missed rows take the shipping lookups** (PR #1619, `research-adjacent` only). The first
  session found that a row the buffer does not serve was interned through
  `MonomialTable::find_or_insert` (§8.3). `RowTerms::intern_range` now packs the multiplier once
  a call and makes the lookup `View::intern_times` makes, through `intern_times_id` and
  `intern_times_packed_id`, which also return the run-wide id the buffer keeps. Two tests cover
  it: the new lookups against the shipping ones on a hashed table, a packed one and one that
  falls back, and every buffer mode against the default with packed keys and term-backed
  elements.
- **Publication mode, for the clock.** The first session's clock followed the builds on the
  other CCDs: a median of 4.10 GHz in the attempts with no compiler running elsewhere and
  3.83 GHz with four. A fixed clock needs root and none is set up, and the arms of a row were
  already adjacent in time. Publication mode holds each attempt until no compiler runs. No
  threshold was changed.
- **Fewer control rows**, to keep ten repetitions inside the hour.

## 3. The re-read's session

450 attempts, all completed, 58.5 minutes (00:28:16–01:26:45 UTC). 47 flagged by the clock rule,
one of them also by load on the other CPUs. No attempt started beside a compiler; the one-minute
load was 2.3 at the median.

| Repetition | Median clock (GHz) | Flagged | Widest gap between two arms of one row |
|--:|--:|--:|--:|
| 0 | 4.003 | 15 of 45 | 6.2% |
| 1 | 4.033 | 4 of 45 | 5.8% |
| 2 | 4.023 | 8 of 45 | 5.4% |
| 3 | 3.990 | 13 of 45 | 5.5% |
| 4 | 4.051 | 2 of 45 | 7.9% |
| 5 | 4.133 | 0 of 45 | 3.1% |
| 6 | 4.135 | 1 of 45 | 8.3% |
| 7 | 4.136 | 1 of 45 | 3.5% |
| 8 | 4.131 | 1 of 45 | 9.7% |
| 9 | 4.128 | 2 of 45 | 4.8% |

- The clock stepped from about 4.02 to 4.13 GHz after the fifth repetition and held. The flags
  are the earlier repetitions' attempts, 3% under their cell's session median.
- One or two CPUs outside the bench CCDs were busy throughout (another agent's analysis).

**Controls.**

| Row | A/A: `off ÷ off-aa` [95%] | pairs | `z0 ÷ off` [95%] | pairs | `z0 ÷ flat` [95%] | `z0 ÷ flat-pk` [95%] |
|---|---|--:|---|--:|---|---|
| Chandrasekhar-H 11 | 1.019 [1.005, 1.024] | 8 | – | – | – | – |
| Katsura-12 | – | – | 0.995 [0.979, 1.021] | 8 | 1.053 [1.034, 1.054] | 1.057 [1.039, 1.072] |
| Eco-12 | – | – | 0.988 [0.974, 1.056] | 6 | 1.048 [1.012, 1.058] | 1.028 [1.027, 1.052] |
| dense MQ-11 | 1.005 [0.988, 1.023] | 9 | 0.992 [0.976, 1.008] | 8 | 1.049 [1.028, 1.064] | 1.069 [1.061, 1.089] |

- **The A/A reads 1.005 and 1.019.** Chandrasekhar-H 11's interval excludes 1.00, so a row of
  0.7 s carries about 2% that is not the change. That is the size of the margin over the bar on
  some rows (§5).
- **`z0 ÷ off` is 0.988–0.995**, every interval spanning 1.00. The first session had the same
  sign (§8.2). Against Z0 directly the buffer is 1.048–1.053× on the three rows.

## 4. The four arms

Unflagged pairs only.

| Row | `off` (s) | Pairs | Packed keys: `off ÷ pk` | Flat: `off ÷ flat` | Flat, keys on: `pk ÷ flat-pk` | Both: `off ÷ flat-pk` |
|---|--:|--:|---|---|---|---|
| Chandrasekhar-H 11 | 0.681 | 6 | 1.052 [1.049, 1.067] | 1.038 [1.014, 1.056] | 0.985 [0.977, 1.001] | 1.038 [1.007, 1.050] |
| Chandrasekhar-H 12 | 3.192 | 9 | 1.011 [0.990, 1.013] | 1.031 [1.007, 1.035] | 1.031 [1.016, 1.041] | 1.029 [1.026, 1.053] |
| Chandrasekhar-H 13 | 16.398 | 10 | 1.031 [1.027, 1.040] | 1.047 [1.036, 1.054] | 1.025 [1.022, 1.031] | 1.060 [1.056, 1.070] |
| Katsura-12 | 1.576 | 8 | 1.023 [1.011, 1.049] | 1.045 [1.031, 1.076] | 1.034 [1.026, 1.053] | 1.061 [1.035, 1.087] |
| Katsura-13 | 12.159 | 9 | 1.025 [1.022, 1.037] | 1.048 [1.041, 1.055] | 1.028 [1.020, 1.040] | 1.056 [1.051, 1.064] |
| Eco-12 | 0.996 | 6 | 1.021 [1.005, 1.040] | 1.040 [1.027, 1.057] | 1.021 [1.005, 1.022] | 1.041 [1.024, 1.053] |
| Eco-13 | 6.275 | 9 | 1.033 [1.025, 1.038] | 1.040 [1.025, 1.047] | 1.016 [1.005, 1.025] | 1.050 [1.037, 1.065] |
| dense MQ-11 | 0.942 | 6 | 1.061 [1.050, 1.076] | 1.053 [1.041, 1.073] | 1.013 [0.999, 1.033] | 1.085 [1.068, 1.096] |
| dense MQ-12 | 6.453 | 7 | 1.005 [1.001, 1.016] | 1.039 [1.034, 1.044] | 1.023 [1.022, 1.034] | 1.039 [1.026, 1.044] |
| Noon-9 | 0.931 | 8 | 0.990 [0.977, 1.000] | 0.985 [0.976, 1.004] | 0.996 [0.983, 1.026] | 0.998 [0.968, 1.011] |

*Pairs* is the fewest over the row's four ratios. Six rows have fewer than nine, so
`bench_stats` would call a per-row verdict on them `stopped`; the family rule reads medians.

The symbolic stage alone, `off ÷` each arm, and what the buffer served:

| Row | Symbolic, of the call | `pk` | `flat` | `flat-pk` | Rows served | Terms served |
|---|--:|--:|--:|--:|--:|--:|
| Chandrasekhar-H 11 | 19.4% | 1.211 | 1.138 | 1.304 | 58.0% | 51.9% |
| Chandrasekhar-H 12 | 15.6% | 1.095 | 1.252 | 1.357 | 60.7% | 54.5% |
| Chandrasekhar-H 13 | 14.4% | 1.228 | 1.430 | 1.654 | 63.3% | 57.0% |
| Katsura-12 | 15.7% | 1.108 | 1.345 | 1.458 | 65.4% | 64.9% |
| Katsura-13 | 12.4% | 1.256 | 1.633 | 1.848 | 68.0% | 68.2% |
| Eco-12 | 15.1% | 1.081 | 1.217 | 1.272 | 64.0% | 52.4% |
| Eco-13 | 13.3% | 1.293 | 1.314 | 1.520 | 63.9% | 51.8% |
| dense MQ-11 | 17.5% | 1.385 | 1.367 | 1.674 | 54.4% | 58.4% |
| dense MQ-12 | 10.1% | 1.059 | 1.437 | 1.500 | 55.3% | 60.1% |
| Noon-9 | 46.3% | 0.981 | 0.992 | 0.996 | 49.9% | 33.6% |

- **The buffer cuts the stage to 1.14–1.63×** on the scored rows, against 1.05–1.43× before the
  missed rows took the shipping lookups (§8.3). The call's gain by family was 1.02–1.03× in
  that session, which is void, and is 1.04–1.05× here.
- **With both switches the stage is 1.27–1.85× shorter**, more than with either alone on every
  scored row. The first session had it 1.1–1.7× *longer*.
- **Noon-9 does not move.** A third of its terms are served and its stage, 46% of the call, is
  the same length. Its time is not in the lookups either switch shortens, as M38 found.

## 5. The rules

**U's go rule: the flat buffer at 1.03× on two families, packed keys off or on.**

| Family | Rows | Keys off: `off ÷ flat` [95%] | Worst row | Passes | Keys on: `pk ÷ flat-pk` [95%] | Worst row | Passes |
|---|--:|---|--:|---|---|--:|---|
| Chandrasekhar-H | 3 | 1.039 [1.028, 1.045] | 1.031 | yes | 1.013 [1.008, 1.021] | 0.985 | no |
| Katsura | 2 | 1.046 [1.037, 1.062] | 1.045 | yes | 1.031 [1.025, 1.038] | 1.028 | yes |
| Eco | 2 | 1.040 [1.028, 1.049] | 1.040 | yes | 1.018 [1.009, 1.020] | 1.016 | no |
| dense MQ | 2 | 1.046 [1.040, 1.056] | 1.039 | yes | 1.018 [1.011, 1.030] | 1.013 | no |
| Noon | 1 | 0.985 [0.976, 1.004] | 0.985 | no | 0.996 [0.983, 1.026] | 0.996 | no |

- **Keys off: four families pass; two are needed. Pass.** The margins over 1.03 are
  0.009–0.016. Katsura's and dense MQ's lower bounds are above 1.03; Chandrasekhar-H's and Eco's
  are 1.028.
- **Keys on: one family passes. Fail on this column.** The rule is met by either column.
- With the flagged attempts timed as well, the keys-off means are 1.037, 1.046, 1.039 and
  1.045: the same four families pass.
- **The margin is of the size of this session's A/A** (1.005 and 1.019, §3). The pinned read
  is what settles 1.05×.

**`packed_keys` alone at 1.05× on two families.**

| Family | `off ÷ pk` [95%] | Worst row | Short of 1.05 | First session (void) | At M38 |
|---|---|--:|--:|--:|--:|
| Chandrasekhar-H | 1.031 [1.025, 1.038] | 1.011 | 0.019 | 1.025 | 1.052 |
| Katsura | 1.024 [1.018, 1.037] | 1.023 | 0.026 | 1.022 | 1.040 |
| Eco | 1.027 [1.019, 1.036] | 1.021 | 0.023 | 1.027 | 1.035 |
| dense MQ | 1.033 [1.027, 1.042] | 1.005 | 0.017 | 1.030 | 1.053 |
| Noon | 0.990 [0.977, 1.000] | 0.990 | 0.060 | 0.997 | 1.012 |

- **No family passes, and no interval reaches 1.05. Fail.** Under plan §11's decision 2 this
  read settles it: `packed_keys` is not adopted on its own.
- **It reads 0.8–2.1% lower than at M38.** M38 took both arms from one binary at `8d5f10b9`,
  whose off arm tested for the packed index on every lookup; #1602 measured that at 1.0–4.6%
  and removed it. On the scored families the two sessions here agree within 0.006.

**Do they add?**

| Family | Packed keys | Flat | Product | Both: `off ÷ flat-pk` [95%] | Worst row |
|---|--:|--:|--:|---|--:|
| Chandrasekhar-H | 1.031 | 1.039 | 1.071 | 1.042 [1.036, 1.053] | 1.029 |
| Katsura | 1.024 | 1.046 | 1.071 | 1.058 [1.046, 1.073] | 1.056 |
| Eco | 1.027 | 1.040 | 1.068 | 1.046 [1.036, 1.053] | 1.041 |
| dense MQ | 1.033 | 1.046 | 1.081 | 1.062 [1.053, 1.068] | 1.039 |
| Noon | 0.990 | 0.985 | 0.975 | 0.998 [0.968, 1.011] | 0.998 |

- **In part.** Both on is the best arm on every scored family, 0.013–0.029 under the product.
  The buffer removes half the lookups packed keys make cheaper, so the second gain is on what
  is left: the buffer adds 1.013–1.031× to packed keys, against 1.039–1.046× to the default.
- **Both on is at 1.05× on Katsura and dense MQ**, the adoption bar, and 0.004–0.008 short on
  Eco and Chandrasekhar-H. The buffer alone is at 1.05× on no family.

## 6. Memory and digests

Median `call_peak_rss_bytes`, MiB. The buffer's peak is its own count: two arenas and the slot
table.

| Row | Z0 | `off` | `pk` | `flat` | `flat-pk` | `flat ÷ off` | `flat ÷ Z0` | Buffer peak | Rows over budget |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Chandrasekhar-H 11 | – | 101 | 102 | 115 | 115 | 1.138 | – | 16 | 0 |
| Chandrasekhar-H 12 | – | 309 | 310 | 362 | 365 | 1.172 | – | 64 | 0 |
| Chandrasekhar-H 13 | – | 1,144 | 1,149 | 1,338 | 1,341 | 1.169 | – | 257 | 0 |
| Katsura-12 | 164 | 166 | 166 | 204 | 206 | 1.228 | 1.24 | 64 | 0 |
| Katsura-13 | – | 680 | 679 | 845 | 847 | 1.243 | – | 256 | 0 |
| Eco-12 | 64 | 64 | 66 | 76 | 77 | 1.177 | 1.19 | 12 | 0 |
| Eco-13 | – | 222 | 225 | 273 | 276 | 1.232 | – | 80 | 0 |
| dense MQ-11 | 149 | 150 | 149 | 169 | 170 | 1.133 | 1.13 | 32 | 0 |
| dense MQ-12 | – | 493 | 494 | 566 | 567 | 1.149 | – | 128 | 0 |
| Noon-9 | – | 223 | 237 | 246 | 261 | 1.105 | – | 35 | 0 |

- **Every row is over 1.10×**, the adoption rule's limit against Z0. The off arm's peak is
  within 2% of Z0's where both were read.
- **The budget turned no row away.** 256 MiB an arena does not bind on this panel, so the
  default budget is not what the adoption read should carry.
- **The peak is not the buffer's bytes alone.** On Katsura-13 the call's peak rises 165 MiB
  for a buffer that counts 256 MiB at its own peak; the two peaks are at different batches.
- **Digests.** One basis digest a row across all six arms. One set of work counters a row
  across the four arms (every counter that is not a clock or the table's own bytes).

## 7. What follows

- **The go rule is met; the switch move is the coordinator's call**, with 0.5 bench hours of
  U's 2.5 left (§10). Nothing was started.
- **Adoption needs more than this read shows.** Its bar is 1.05× on two families: the buffer
  alone is at 1.039–1.046×, and both switches together reach it on two families by 0.008 and
  0.012. It also needs peak memory within 1.10× of Z0, which the buffer misses on every row,
  and the 64-bit guard, which was not read.
- **A smaller buffer is the open design question.** A byte budget that scales with the call,
  or dropping the arena a batch does not need, would have to keep the hits: the arena is what
  serves them.
- **Not read:** grid-5×5 (7.4% slower in the census, nothing to serve), Noon-10, any 64-bit
  row, more than one worker.

## 8. The first session (void), kept for the record

Job `319b56084eea`, development mode, at `9ff0f288`, before the missed rows took the shipping
lookups. 168 of 480 attempts were flagged, so the session is void and none of its figures is a
verdict. Its tables are [`tables.md`](../../research/1608-m39-u/tables.md) (unflagged pairs)
and [`tables-all-attempts.md`](../../research/1608-m39-u/tables-all-attempts.md).

### 8.1 The session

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

### 8.2 Controls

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

### 8.3 The four arms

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

### 8.4 The rules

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
  cost at 1.0–4.6% and removed it. This read's off arm is at Z0 (§8.2), so the gain is measured
  against the default as it now is.
- Dense MQ-12 is at 1.000 and Noon-9 at 0.997 on all pairs.

**Do they add?** The product of the two single gains is 0.99–1.11×. Both on reads 0.88–0.98×.
They do not add as the code stands, and §8.3 gives the reason. Whether they add once the missed
path uses the packed lookup was not known from that session; §5 has the answer.

### 8.5 Memory and digests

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

## 9. Moving the buffer behind a switch (not done)

Not started: the package stops here for the coordinator's decision. What the move involves,
from reading the code:

- **`SigF4Options`** (`src/grobner/sigf4/mod.rs`): `adjacent` and `adjacent_budget` lose their
  `cfg`. A shipping switch wants one field, the budget in bytes with `None` for off, and not the
  six-mode enum. `Count`, `Reuse`, `FlatCount` and `FlatGated` can stay under the feature.
- **`adjacent.rs`**: compiled always. Only `flat_row`, `Flat`, `finish` and the budget are
  needed; `AdjacentBatch::json`, the map buffer and the per-batch record stay research-only.
  `Flat::bytes` should be charged to `max_live_bytes`, which it is not today.
- **`engine.rs`**: the `Engine::adjacent` field, its construction in `run`, the two call sites
  in `Engine::symbolic` (target rows and reducer rows) and the `finish` after the column sort.
  `RowTerms for View` now takes the shipping lookups through `intern_times_id` and
  `intern_times_packed_id`, copies of `intern_times` and `intern_times_packed` that also return
  the run-wide id. A shipping switch should make the shipping pair thin wrappers over them, and
  that is a default-path change the off-arm read has to see. `source_key` loses its `cfg`.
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

Two sessions: 61 minutes (void) and 58.5 minutes, 2.0 bench hours of U's 2.5. The second is the
initial experiment's re-run and the package's corrective iteration in one. Two `--release`
builds of `m34_matrix` with the feature, about 9 minutes each, outside the sessions.
