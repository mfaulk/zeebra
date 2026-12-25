# The small-prime lane's default as one switch, and its development read (#1843, #1840)

**Verdict:** adopted: the small-prime lane is on by default ([`m43-l-adoption.md`](m43-l-adoption.md)). When written: the bench host's pinned read at 1, 8 and 32 workers against M43's Z0 (§6 of `MILESTONE-PARALLEL-FRONTIER.md`). The switch is `SignatureTuning::SMALL_PRIME_LANE_BY_DEFAULT`, `false`. Unpinned at one worker the rule takes planted MQ-16 and MQ-18 at GF(31) to 0.20–0.21 of the default and MinRank q = 7 to 0.22, with every digest equal; Noon-6 and Noon-8 read 0.99–1.01 and Noon-7 1.02–1.03. The interreduction lane (#1840) costs each Noon row 4–6%.

**Status:** M43 package L, laptop stage, 2026-12-12. No default changes. Follows
[`1843-small-prime-lane-rule.md`](1843-small-prime-lane-rule.md), which states the rule.

**Measured at:** Zeebra `cf25c6d5` (`main` `d048561f` plus the switch, which changes no
default). Bench host (AMD Threadripper PRO 5995WX, 64 cores), rustc 1.99.1, `--release` (thin
LTO, 16 codegen units) built with `CARGO_INCREMENTAL=0`, `m34_matrix` SHA-256 `2f33574e…`.
Unpinned and unreserved, beside five other sessions' builds (load average 10–25). Every time
below is a **development figure**. Records and generated tables:
[`research/1843-small-prime-lane-rule/`](../../research/1843-small-prime-lane-rule/README.md)
(`timing-l-*`, `tables-l.md`).

## Summary

| Question | Answer |
|---|---|
| **What is the flip?** | One line, `src/grobner/sigf4/mod.rs`: `pub const SMALL_PRIME_LANE_BY_DEFAULT: bool = false;` to `true` (§1) |
| **Do the digests hold?** | Yes: the equality corpus's quick and nightly tiers with the rule and the interreduction lane on, and every row and arm of the read (§2) |
| **MQ and MinRank, one worker** | 0.20–0.22 of the default. With the interreduction lane as well, MinRank q = 7 reads 0.17 (§3) |
| **Noon inside 1.02×?** | Noon-6 and Noon-8 yes (0.99–1.01). **Noon-7 is at the edge**, 1.02–1.03 in three reads. A lane that is on and never admitted reads the same, so the cost is not a lane batch (§4) |
| **Was #1840's lane on?** | In the `+ir` arms, and it is **not free on Noon**: 1.04–1.06 by itself. It should not ride along with L's flip unread (§5) |

## 1. The switch

Before this change the lane's default was three values on two option surfaces:
`SigF4Options::small_prime_lane`, `F4Lanes::small_prime_lane` at the presets, and
`SignatureTuning::small_prime_lane_min_reuse`. Turning the first two on with the third left at 0
would ship the forced lane, which is the configuration #1123 rejected.

All three now default through `SignatureTuning::small_prime_lane_defaults(SMALL_PRIME_LANE_BY_DEFAULT)`:

| `SMALL_PRIME_LANE_BY_DEFAULT` | lane | `small_prime_lane_min_reuse` |
|---|---|--:|
| `false` (today) | off | 0, so setting the lane alone still forces it, as since #945 |
| `true` | on at every preset | `SMALL_PRIME_LANE_MIN_REUSE` = 4 |

The dispatcher is untouched: it already copies `F4Lanes::small_prime_lane` and the tuning.

**What the flip also moves.** A trial flip on this tree fails eight tests, all of which assert
the old default or count lane batches under it, and none of which compares a basis:

- `sigf4::tests`: `test_small_prime_lane_default_follows_one_switch`,
  `test_small_prime_lane_is_off_by_default`, `test_small_prime_lane_reuse_rule_keeps_the_basis`,
  `test_lane_threshold_selects_batches_and_keeps_the_basis`,
  `test_prime31_lane_is_ignored_outside_its_range`, `test_prime64_lane_is_ignored_outside_its_range`;
- `sigf4::dispatch::tests::test_small_prime_lane_and_threshold_reach_the_dispatched_signature_engine`;
- `m4gb_comparison`'s `test_the_lane_arm_is_adaptive_with_the_small_prime_lane`.

After the flip `--lane16` means the rule; the forced lane is `--lane16 --lane16-min-reuse 0`.
The interreduction lane is a separate default (`interreduction_lane: false` in
`SignatureTuning::default`) and the switch does not touch it.

## 2. Digest equality

- **Equality corpus.** `equality_corpus` has a third arm, `Arm::SmallLane`: the lane under the
  rule with the interreduction lane on. `Adaptive` returns conventional F4's basis on every row
  of the quick tier (PR CI) and of the nightly tier (run here, optimized, 26 s), which holds
  Noon-4 to Noon-7, Katsura-7 and -8 and dense MQ at GF(32003). The quick test also checks that
  the arm's options take lane batches on Katsura-7.
- **GF(31) and Noon.** `test_small_prime_lane_rule_with_the_interreduction_lane_keeps_the_basis`:
  the default's basis on dense quadratics at GF(31) and GF(32003), with lane batches taken, and
  on Noon-5 to Noon-7 at both fields, at one and two workers. At GF(32003) no Noon batch takes
  the lane.
- **The read.** `run.py` refuses a row whose arms disagree on `basis_sha256`; all 6 rows agreed
  across the 4 arms.

The corpus has no GF(31) field, so GF(31) is covered by the signature tests and the read only.

## 3. Planted MQ and MinRank, one worker

Arms interleaved and rotated by repetition; medians of per-repetition ratios to the default
(`field`), with the range; 5 repetitions. `+ir` adds `--interreduction-lane`.

| Row | default (s) | default + ir | rule | rule + ir |
|---|--:|--:|--:|--:|
| planted MQ-16 @ GF(31) | 7.38 | 1.00 (0.98–1.85) | 0.207 (0.20–0.24) | 0.206 (0.21–0.24) |
| planted MQ-18 @ GF(31) | 49.2 | 1.00 (0.97–1.03) | 0.202 (0.18–0.31) | 0.202 (0.19–0.30) |
| MinRank d = 3, q = 7 @ GF(32003) | 15.1 | 0.955 (0.94–0.97) | 0.222 (0.21–0.22) | 0.172 (0.17–0.18) |

- The gate's rows are MQ-20 and q = 8, a rung above each of these, at 0.30 of Z0. These rungs
  clear 0.30 with room; the laptop read of the earlier note had MQ-18 at 0.29 and q = 7 at 0.35.
- The interreduction lane does nothing for planted MQ and takes MinRank from 0.22 to 0.17.

## 4. Noon, one worker

| Read | Noon-6 | Noon-7 | Noon-8 |
|---|--:|--:|--:|
| default (s) | 0.0054 | 0.026 | 0.137 |
| rule, 15 repetitions, four arms | 1.011 (1.00–1.07) | 1.033 (0.97–1.11) | 1.003 (0.94–1.07) |
| rule, 30 repetitions, three arms | 1.001 (0.96–1.09) | 1.029 (0.98–1.11) | 0.991 (0.92–1.06) |
| rule, 60 repetitions, `taskset -c 40` | – | 1.020 (0.95–1.12) | 1.002 (0.89–1.09) |
| lane on, never admitted (threshold 4,000,000), same read | – | 1.024 (0.95–2.51) | 0.995 (0.87–1.13) |

- **Noon-6 and Noon-8 are inside 1.02×.** The rule takes no Noon batch into the lane.
- **Noon-7 is not shown inside it.** It reads 1.02–1.03 in three reads of a 26 ms call, about
  0.6 ms. A lane that is enabled and admits nothing reads the same, so the cost is in having the
  lane on (the workspace is charged at the lane's cell whether or not a batch is admitted,
  #1384), not in the rule's choice. Where it goes was not found here, and an unpinned read of a
  26 ms call cannot settle 1%. The pinned read decides; if it holds, it is a cost to remove
  before the flip, not a reason to move the threshold.

## 5. The interreduction lane (#1840) in these reads

It is on in every `+ir` arm: `--interreduction-lane` sets `SignatureTuning::interreduction_lane`
on Adaptive's signature route, and `--stages` shows the interreduction stage moving with it.

| Row | default + ir ÷ default, 15 reps | 30 reps | interreduction stage, off → on (ms) |
|---|--:|--:|--:|
| Noon-6 | 1.048 (1.02–1.14) | 1.049 (0.95–1.16) | 0.73 → 0.88 |
| Noon-7 | 1.059 (1.03–1.15) | 1.064 (1.01–1.12) | 3.7 → 4.5 |
| Noon-8 | 1.055 (0.99–1.13) | 1.039 (0.97–1.15) | 20.0 → 26.4 |

- **The sweep's lane loses on Noon for the reason the batches' lane did**: a pass into lane
  form that Noon's reuse does not repay. The stage column is one run per cell.
- With both on, Noon reads 1.03–1.05 of the default, outside the gate. With the interreduction
  lane on both sides the rule reads 0.98–1.00 on Noon (`tables-l.md`).
- So L's flip and #1840's default are two decisions. #1840's lane needs its own admission
  before it can be a default; on MinRank it is worth 0.22 → 0.17.

## 6. What the bench host reads

Against M43's Z0 once package A (#1908) freezes it, pinned, `--release` on both sides, one
candidate binary built at this commit without research features, at 1, 8 and 32 workers:

- **Guards:** M40's 24 guard rows, arms `z0` and `cand` with `--lane16 --lane16-min-reuse 4`,
  through `research/1805-r-adoption/adoption_manifest.py`. The guards are at BabyBear and
  2⁶⁴ − 59, where the small lane does not apply, so they read whether enabling it costs anything.
- **Noon:** Noon-6 to Noon-9 at GF(32003) and GF(7681), same arms, plus the never-admitted
  control (`--lane16 --lane16-min-reuse 4000000`) to place §4's Noon-7 cost.
- **Targets:** planted MQ-20 at GF(31) and MinRank q = 8 at GF(32003), at most 0.30 of Z0 at one
  worker.
- **#1840 separately:** each arm again with `--interreduction-lane`.
- The earlier note's open question stands: at 8 and 32 workers the per-worker threshold takes
  Katsura, Eco and Cyclic-8 out of the lane.

## Reproduce

See [`research/1843-small-prime-lane-rule/README.md`](../../research/1843-small-prime-lane-rule/README.md),
*Package L's development read*.
