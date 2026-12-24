# M45 S: the pinned adoption read of conventional F4's switches (#2274)

**Verdict:** adopted: `F4Reduction::support_term_sort` (F1) passes every gate and should be on by default. The other four stay opt-in, each on one named blocker: `dense_quadratic_fewest_fl` (F2) slows its own held-out row `mq-random-10-s3` 1.05–1.10×; `promote_first` (F3) reads 1.026 on Poseidon2 R_P = 3 at eight workers, the row where conventional F4 ships; `uncounted_forward` (F4) and the two lanes (F5) pass every time gate and gain on their claimed rows, and each had one attempt in 101 peak 1.74× and 1.82× its paired arm against the 1.25 bound. None is removed: each gains 1.05× on a row inside the gates.

**Status:** M45 package S, staged 2026-12-23 and read 2026-12-24. Publication mode, 1,209 attempts, all complete, 9 flagged and left out (§1). 3.71 h of the 4.0 h budget.

**Measured at:** the S tree, Zeebra `dc6cdf8892a8ada8ceb8f403dddd7a98cdca1bd0` (tag `measured/m45-s-tree`): one `m34_matrix` (SHA-256 `e252f5efbadf732d6206c0e29b7c3227f347fec58f2b16eadb46883db9fe2b2c`), `--release`, thin LTO, 16 codegen units. Every switch is a flag of that one binary. Z0 is `7c194615dbc4f5d875fb2a78a1a71ddc3fdb3922` (tag `measured/2161-final`), `m34_matrix` SHA-256 `15273c653ba9271fd4b7ece9b631dfbfdee45973d9f70e471308a4885489aa5a`. Both came from the pinned store; nothing was built for this read. Machine: the bench host (ThinkStation P620, 64 cores), `tools/bench-job` publication mode on reserved CCDs 1–4 (CPUs 8–39), one job at a time under the machine lock.

**Records:** [`research/2274-f4-switches/`](../../research/2274-f4-switches/README.md): `plan.py`, `jobs/`, `job-<id>.json`, `records.jsonl.gz`, `tables.md`.

**Issue:** #2274, M45 package S ([`MILESTONE-DEFAULTS-AND-LEADS.md`](../MILESTONE-DEFAULTS-AND-LEADS.md) §3 S, §4). The slice is F1–F5 of [`m45-a-baseline.md`](m45-a-baseline.md) §3.2. This note decides; it flips no default and deletes no code. That is #2277's.

## 1. Method

**Arms.** `z0` is Z0's binary. `off` is the S binary with no switch flag. `f1`…`f5` are the S binary with one switch each, and `all` is the five together.

| | Option | Flag |
|---|---|---|
| F1 | `F4Reduction::support_term_sort` | `--support-term-sort` |
| F2 | `F4Reduction::dense_quadratic_fewest_fl` | `--dense-quadratic-fewest-fl` |
| F3 | `F4Reduction::promote_first` | `--promote-first` |
| F4 | `F4Reduction::uncounted_forward` | `--uncounted-forward` |
| F5 | `F4Lanes::prime31_lane` and `prime64_lane` | `--lane31 --f4-lane64` |

`--lane31` also sets the signature engine's 31-bit lane, which is already on by default, so `off` passes no flag and not `--no-lane31`.

**Jobs.** Six, in read order. Arms rotate by repetition; a ratio is the median of per-repetition ratios of the engine's `call_ns`, with a 95% bootstrap interval; peak is the solver's peak resident size.

| Job | Rows | Workers | Arms | Pairs | Child wall (s) |
|---|---|---|---|--:|--:|
| `named` `94449597d7c8` | #2018's four guards at 2³¹ − 1 (Katsura-7, -11, Cyclic-5, -7), forced `--engine f4` | 1, 8 | `z0`, `off`, `f1`–`f5` | 9 | 475 |
| `m40` `3acde7f3a1fa` | M40's 24 guard rows, adaptive route | 1, 8 | `z0`, `off`, `all` | 3 | 3,520 |
| `poseidon` `44efe129a2be` | Poseidon2 R_F = 2, R_P = 3 at Goldilocks, adaptive route (`SparseHighDegree`, conventional F4) | 8 | `z0`, `off`, `all` | 3 | 2,793 |
| `wide` `dfc0addc0ed7` | AIR chain heights 1–4 (F1); `mq-random-10-s1`, `-s3` (F2) | 8, 32 | `z0`, `off`, the one switch | 3 | 1,459 |
| `bisect` `b7c0919f8437` | the Poseidon2 row again, one arm a switch | 8 | `z0`, `off`, `f1`, `f3`, `f4`, `f5` | 2 | 3,703 |
| `serial` `f6dfe4f5a593` | nine claimed rows, forced `--engine f4` | 1 | `z0`, `off`, `f3`, `f4`, `f5`; `f2` on the three MQ rows | 3 | 1,418 |

**What the pair counts allow.** The `named` guards have nine pairs (seven or eight where a flagged attempt cost one). Every other figure has two or three pairs and is **descriptive**: it decides a gate, and it is not a speed claim (§4 of the milestone wants nine on a held-out row).

**Changed after staging.** `bisect` was declared after `poseidon` read, because the `all` arm failed there. It was paid for by cutting `serial` from four repetitions to three before it ran: a claimed-row repetition cut ahead of a guard. F2 has no arm in `bisect`, because `F4Reduction::admits_dense_quadratic` refuses any input with a generator whose degree is not two; on such input `f2` is `off`.

**Not timed.** Nine attempts were flagged by the session rules (eight on the bench-clock rule, seven of them Cyclic-7; one busy sibling CPU) and are left out; `tables.md` lists them. No attempt failed or timed out, so no ratio rests on a stop.

**Verification.** One basis digest a row across every arm and every clean attempt, on all 42 rows (`tables.md` §6).

## 2. Verdicts

Gates (M45 §4): every guard's median on ÷ off and on ÷ Z0 at most 1.02; median paired peak ratio at most 1.10 and every attempt at most 1.25; one digest a row; a gain on the claimed rows.

| | Verdict | Worst guard on ÷ off | Worst guard on ÷ Z0 | Worst peak attempt | Headline claimed row, on ÷ off | Blocker |
|---|---|--:|--:|--:|--:|---|
| F1 | **default** | 1.005 (Cyclic-5, 8 w) | 1.016 (Cyclic-5, 8 w) | 1.096 | AIR chain heights 1–4: 0.891–0.932 at 8 and 32 w, all 8 cells | none |
| F2 | **kept opt-in** | 1.009 (Cyclic-5, 8 w) | 1.021 (Cyclic-5, 8 w; inert there, §3) | 1.197 | `mq-random-10-s1` 0.758 at 1 w, 0.887 at 8 w | `mq-random-10-s3`: 1.046 at 1 w, **1.101** at 8 w, 1.062 at 32 w. #997 |
| F3 | **kept opt-in** | **1.026** (Poseidon2 R_P = 3, 8 w, 2 pairs) | 1.027 (Cyclic-5, 8 w; Poseidon2 the same) | 1.085 | Katsura-12 0.795, Katsura-11 0.808 (9 pairs), `mq-random-10-s1` 0.771 | the Poseidon2 row. #2325 |
| F4 | **kept opt-in** | 1.006 (Poseidon2, 8 w) | 1.008 (Poseidon2, 8 w) | **1.740** (`mq-random-10-s3`, 1 w, one attempt of 3) | Katsura-11 0.826 (9 pairs); 8 of 10 cells 0.83–0.90 | the one peak attempt. #2326 |
| F5 | **kept opt-in** | 1.008 (Cyclic-7, 8 w) | 1.009 (Cyclic-5, 8 w) | **1.817** (Katsura-11, 1 w, one attempt of 9) | Katsura-11 **0.578** (9 pairs), Katsura-12 0.598, MQ 0.73 | the one peak attempt. #2326 |

The shared `all` arm passes on all 48 cells of M40's rows (worst on ÷ off 1.016, worst on ÷ Z0 1.017, worst peak attempt 1.045) and fails on the Poseidon2 row (1.022 on ÷ off, 1.033 on ÷ Z0, three pairs), which `bisect` assigns to F3.

F6–F10 are by citation in the baseline note and were not read here.

## 3. The switches one at a time

**F1 `support_term_sort`: default.** All eight `named` cells and the Poseidon2 row (1.002 on ÷ off, 1.004 on ÷ Z0) are inside 1.02. On the AIR chain, where the adaptive route takes `SparseCubic`, the call is 0.891 and 0.906 at height 1 and 0.920–0.932 at heights 2–4, the same at 8 and 32 workers, with peak unchanged (1.000). That is the laptop's 1.11–1.14× (#2262) read pinned at about 1.08–1.12×.

**F2 `dense_quadratic_fewest_fl`: kept opt-in.** It gains on `mq-random-10-s1` (0.758 at one worker, 0.887 at 8, 0.952 at 32) and loses on `mq-random-10-s3` at every worker count (1.046, 1.101, 1.062). Both are dense quadratic input that its rule admits, so the rule cannot tell the row it helps from the row it hurts. This is the held-out loss [`997-dense-quadratic-fewest-fl.md`](997-dense-quadratic-fewest-fl.md) reported in development, now pinned. `mq-random-10-s0` at Goldilocks is flat (1.006). Its one guard miss, Cyclic-5 at eight workers at 1.021 on ÷ Z0, is not the switch: the rule refuses Cyclic input, the cell is a 0.9 ms call, `off` ÷ Z0 there is 1.010, and on ÷ off is 1.009. Unblocking is #997: an admission rule that separates the two rows.

**F3 `promote_first`: kept opt-in.** On serial dense rows it is a clear gain: Katsura-11 0.808 and Cyclic-7 0.903 at one worker (nine pairs), Katsura-11 0.855 at eight, Katsura-12 0.795, Katsura-11 at Goldilocks 0.803, `mq-random-10-s1` 0.771, `-s3` 0.865. Eco-11 and -12 read 0.981 and 0.964, and Noon-9 at Goldilocks 1.019. The blocker is the Poseidon2 row: 1.007 and 1.044 in `bisect`'s two pairs (median 1.026), consistent with the `all` arm's 1.022 [1.019, 1.026] over three, while F1, F4 and F5 alone read 1.002, 1.006 and 1.004. Cyclic-5 at eight workers also misses on ÷ Z0 (1.027 [1.012, 1.038], nine pairs; 1.015 on ÷ off), on a 0.9 ms call. Two pairs do not measure the size of the loss; they are enough not to adopt. Unblocking is #2325.

**F4 `uncounted_forward`: kept opt-in, on the peak gate alone.** Every time guard passes (worst 1.006 on ÷ off, 1.008 on ÷ Z0). It gains at one worker on eight of ten claimed cells: Katsura-11 0.826 and Cyclic-7 0.874 (`named`), Eco-11 0.848, Eco-12 0.852, MQ 0.861–0.894, Katsura-12 0.902, Katsura-11 at Goldilocks 0.877. Noon-9 at Goldilocks reads 1.015 and Noon-7 0.991. As the baseline says, it does nothing at eight workers on Katsura-11 and Cyclic (1.000, 1.004). One attempt, `mq-random-10-s3` repetition 0, peaked 220 MB against 126 MB for the paired `off` (1.740); the cell's other two read 126 MB.

**F5 `prime31_lane` + `prime64_lane`: kept opt-in, on the peak gate alone.** Every time guard passes (worst 1.008 on ÷ off). It is the largest gain of the five: Katsura-11 at 2³¹ − 1 0.578 and Cyclic-7 0.746 at one worker (nine pairs), Katsura-12 0.598, `mq-random-10-s1` and `-s3` 0.727 and 0.729, Eco-11 and -12 0.845 and 0.875, and Katsura-11 at Goldilocks 0.889 through the 64-bit lane. Median peak is at most 1.053 on every cell. One attempt, Katsura-11 repetition 5 of nine, peaked 213 MB against 118 MB (1.817); the other eight read 118 MB.

## 4. The two peak attempts

Both are about 95 MB above their cell, both at one worker under forced conventional F4, both unflagged, both with the row's digest and an ordinary call time. They are 1 of 101 attempts for each of F4 and F5. No attempt of `z0` or `off` (284 each), `f1`, `f2`, `f3` (93–101 each) or `all` (147) passed 1.20.

Two events in 202 against none in 1,007 does not show the switches cause it, and does not clear them. The rule bounds every attempt, so each blocks its switch as read. #2326 asks for the cheap reproduction (peak memory does not need a quiet box): if the no-flag arm shows the same excursion at the same rate, the gate should not block F4 and F5, and both pass everything else.

## 5. What this does not show

- **No speed claim outside `named`.** The claimed-row figures have three pairs.
- **F3's loss on Poseidon2 is two pairs**, with the `all` arm's three as corroboration.
- **The `all` arm was not split on M40's rows**, which it passed whole; a switch that fails alone and is masked by another's gain there would not show. The rows take the signature route, where F1–F4 do not act.
- **F5 was read as one arm.** The two lanes were not separated, and the rule's threshold (`forward_lane_min_reuse = 40`) was not swept.
- **`off` is not Z0.** `off` ÷ Z0 is within 0.97–1.02 on every guard cell, and 0.836 on Noon-9 at Goldilocks (7.20 s against 8.62 s, one worker): the S tree is faster there with no switch on, which is another package's change and not credited to F1–F5.

## 6. For #2277

- Flip `support_term_sort` on.
- Leave F2–F5 opt-in. F4 and F5 are one diagnostic (#2326) from adoption and carry the largest serial gains measured here; F3 needs #2325; F2 needs #997.
- The switch notes ([`2262-support-term-sort.md`](2262-support-term-sort.md), [`997-dense-quadratic-fewest-fl.md`](997-dense-quadratic-fewest-fl.md), [`exact-pass-promotion.md`](exact-pass-promotion.md), [`1818-accumulator-bookkeeping.md`](1818-accumulator-bookkeeping.md), [`f4-lane-rule.md`](f4-lane-rule.md)) still say *pending*; their verdict lines move with the flip.
