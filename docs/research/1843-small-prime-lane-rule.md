# An admission rule for the small-prime lane: reuse, not size (#1843)

**Verdict:** adopted: the small-prime lane is on by default under this rule ([`m43-l-adoption.md`](m43-l-adoption.md)). When written: the bench host's pinned read at 1, 8 and 32 workers (#1843 step 3), after M42 package A's baseline (#1804). On the laptop, the reuse rule the 31-bit lane already ships with (#1273, 4 products per entry and per worker) keeps the small lane off every Noon batch, keeps it on 96–100% of the products of every held-out row but Noon-9 at one worker, and passes Noon-9, the held-out row #1123's entry rule fails.

**Status:** laptop stage (steps 1 and 2 of #1843), 2026-12-10. The rule is implemented behind
`SignatureTuning::small_prime_lane_min_reuse` (default 0, today's behaviour) and the small lane
stays off at every preset: M42 changes no default before package A's baseline.

**Measured at:** Zeebra `af0b488b` (tag `measured/1843-small-prime-lane-rule`: `main` `ddccd636`
plus the opt-in rule). The branch was then rebased onto `3806bc8d` (#1815's row-sized dispatcher
rules, all off by default); the rule's code is unchanged and its basis tests were rerun there. Apple M4 Pro
laptop (10 performance cores, 48 GiB, macOS arm64), rustc 1.99.1 release builds with thin LTO and
16 codegen units, unpinned, while other agents built on the machine (load average 15–30). Every
time below is a **development figure** and every count is machine-independent. Records, recipe
and generated tables: [`research/1843-small-prime-lane-rule/`](../../research/1843-small-prime-lane-rule/README.md).

## Summary

| Question | Answer |
|---|---|
| **Does #1123's Noon-8 loss still hold?** | **Yes.** The lane forced on costs Noon-8 1.17–1.18× at one worker, and #1123's entry rule (≥ 100,000 entries) 1.14× at both GF(32003) and GF(7681), against #1123's 1.08–1.10× (§1) |
| **Why?** | **Reuse.** Noon-8's batches do 1.0–1.3 coefficient products per matrix entry. The lane pays a conversion pass over every entry (0.7 → 6.9 ms) and its pass is slower at that reuse (9.9 → 14.4 ms); elimination doubles, 10.7 → 22.6 ms of a 111 ms call. Batch size does not separate it: the entry rule admits six Noon-8 batches holding 91% of the products (§2) |
| **The rule** | **The 31-bit lane's own:** a batch takes the small lane when the batch before it predicts at least 4 products per entry and per worker (`LaneReuse::admits`, #1273). No new constant, nothing tuned on these rows (§3) |
| **Held out, one worker** | Noon-9, the unseen Noon rung, takes no lane batch, where the entry rule puts 99% of its products in the lane and loses 1.14–1.21×. Every other held-out row keeps 96–100% of its products in the lane and reads at the forced lane's time or better: Katsura-10–12 0.72–0.75, Eco-10–13 0.84–0.97, MQ-full 0.35–0.39, MQ-18 at GF(31) 0.29, MinRank q = 7 0.35 (§4) |
| **At 8 and 32 workers** | The threshold is per worker, so it rises to 32 and 128 products per entry. Planted MQ and MinRank keep 87–100% of their products in the lane at 32 workers; Katsura, Eco and Cyclic-8 lose most or all of it by 8 to 32. Whether they should is the bench host's read (§5) |
| **What the bench host must read** | The rule pinned at 1, 8 and 32 workers, both sides `--release`, on §4's rows, and whether the per-worker scaling is right for this lane, whose conversion is cheaper than the 31-bit lane's (§6) |

## 1. #1123's rejection, at current `main`

#1123 froze `lane_min_entries = 100_000` and failed its held-out read on Noon-8 at GF(32003)
(1.081) and GF(7681) (1.084), with the lane forced at 1.10 (`research/1123-m35-lane-dispatch/`).
Here its rows were regenerated with `sig_f4_study --generate` and run by Adaptive
(`m34_matrix --engine adaptive --memory-ceiling 24G`), arms interleaved. Medians of per-repetition
ratios to the field route, with the range; 15 repetitions on the Noon rows, 5 elsewhere.

| Row | field (s) | `--lane16` | #1123's rule | reuse rule (4) |
|---|--:|--:|--:|--:|
| Noon-6 @ GF(32003) | 0.0066 | 1.09 | 0.99 | 0.96 |
| Noon-7 @ GF(32003) / GF(7681) | 0.019 | 1.13 / 1.14 | 1.01 / 1.01 | 1.00 / 1.01 |
| **Noon-8 @ GF(32003)** | 0.089 | **1.17** (0.84–1.56) | **1.14** (0.82–1.26) | 1.00 (0.78–1.16) |
| **Noon-8 @ GF(7681)** | 0.088 | **1.18** (0.77–1.73) | **1.14** (0.75–1.62) | 1.01 (0.73–1.43) |
| mq-dense-15/16 @ GF(31), GF(32003), GF(7681) | 1.5–5.1 | 0.31–0.35 | 0.31–0.35 | 0.31–0.34 |
| mq-random-10 @ GF(31) / GF(32003) | 0.11 | 0.87 / 0.93 | 0.91 / 0.93 | 0.83 / 0.91 |
| mq-random-11 @ GF(32003) / GF(7681) | 14.7 / 9.6 | 0.84 / 0.94 | 0.78 / 0.96 | 0.93 / 1.02 |

- **The Noon-8 loss holds and is larger on this machine** (1.14 against 1.08 under the rule).
  Noon-6 and Noon-7 lose under the forced lane and not under the entry rule, as in #1123.
- **The dense regime's gain is smaller than #1123's** (0.31–0.35 against 0.15–0.16). The field
  route has sped up since `135a76ed` (#1407's column scan, #1415's shared rows), and the laptop
  is not the bench host. #1787 measured 3.3× on planted MQ-20 at this commit's parent.
- The rows under 10 ms (Katsura-7–9, Cyclic-6, Eco-8, mq-random-9) read between 0.74 and 1.26 in
  every arm, with ranges wider than any effect, on a machine at load 15–30. They are in
  `tables.md` and decide nothing here; §2's counts decide what each rule does on them.

## 2. Why Noon loses: a product per entry

The count pass (`--engine sig --stages`, built with `research-sigf4-split`) logs every batch's
entries (targets and reducers), products and conversion clock. It runs the forced signature
route, which is Adaptive's route on these rows, and returns the same basis digest and the same
counters in every arm.

| Row | Products per entry, whole run | Forced lane: elimination (ms) | of which conversion | Field: elimination (ms) |
|---|--:|--:|--:|--:|
| Noon-8 @ GF(32003) | 1.26 | 22.6 | 6.9 | 10.7 |
| Katsura-9 @ GF(32003) | 12.9 | 2.2 | 0.7 | 3.2 |
| mq-dense-16 @ GF(31) | 795 | 1,061 | 7.0 | 3,515 |

- **Noon's reducers are used about once.** Each of Noon-8's 15 batches does 1.0–1.4 products per
  entry. Putting a batch in lane form is one pass over its entries, and the lane's pass itself is
  slower than the field route's at that reuse (14.4 against 9.9 ms on Noon-8). Both costs land on
  a call where elimination is a tenth of the time, so the run loses 10–15%.
- **Size does not separate it.** The entry rule admits six of Noon-8's 15 batches, 91% of its
  products, all at 1.3 products per entry. On Noon-9 it admits ten, 99% of the products. Dense
  MQ's heavy batches do 570–3,000 products per entry, MinRank's 130–350, Katsura's and Eco's
  6–85. A per-entry rate separates them by an order of magnitude; an entry count does not.
- This is #1273's finding for the 31-bit lane (`31-bit-lane.md`, *Dispatch*), which loses on
  Noon-6 and Noon-8 for the same reason and ships with a reuse rule.

## 3. The rule

`SignatureTuning::small_prime_lane_min_reuse = 4`, with `SigF4Options::small_prime_lane` on: the
small lane answers to `LaneReuse::admits`, the rule the 31-bit lane runs under by default. A batch
takes the lane when the batch before it predicts at least 4 coefficient products per matrix entry
and per worker (its products per entry and per target, times this batch's targets). A run's first
batch never does. The rule reads two counts the engine already keeps; it adds no pass.

- **By prime:** nothing beyond the lane's own range (p ≤ 46,337). GF(31), GF(7681) and GF(32003)
  behave alike in every count here.
- **By shape:** reuse, measured on the batch before. The threshold, 4, is #1273's frozen value; it
  was not tuned on any row in this note. Thresholds 1, 2 and 8 are in the count tables: 2 already
  shuts Noon out of all but two Noon-8 batches (6% of products), 8 starts to cost Cyclic-6 and
  Katsura-7 lane share.
- **Implemented opt-in:** `m34_matrix --lane16 --lane16-min-reuse 4`. With the knob at its default,
  0, `--lane16` behaves as before. `test_small_prime_lane_reuse_rule_keeps_the_basis` checks at one
  and two workers that every threshold returns the field route's basis, that 4 keeps the lane off
  every Noon-6 batch and on some of Katsura-7's, and that the default is 0.

## 4. Held out: M35's small-prime families and #1787's rows

None of these rows was read before the rule was stated. The M35 small-prime panel's families at
GF(32003), its development field (`research/1351-small-prime-panel/panel.json`): its rungs
Katsura-11/12, Eco-12/13, Noon-9, Cyclic-8 and mq-full-11/12-s0, plus Katsura-10, Eco-10/11 and
mq-random-12 as unseen scales. (Cyclic-7 and Noon-8, the panel's other rungs, are §1's;
Chandrasekhar-H has no generator in these tools.) #1787's rows: planted MQ-18 and MQ-20 at GF(31),
and gamba's MinRank d = 3, q = 7 and q = 8 at GF(32003).

**Counts, one worker** (lane share = the share of the forward products in batches that took the
lane):

| Row | Batches | Forced lane | #1123's rule: batches, share | Reuse rule: batches, share |
|---|--:|---|--:|--:|
| Noon-9 | 17 | 17, 1.000 at 1.4 products/entry | 10, 0.991 | **0, 0.000** |
| Katsura-10 / 11 / 12 | 10 / 11 / 12 | all | 5–8, 0.93–1.00 | 7–9, 0.98–0.995 |
| Eco-10 / 11 / 12 / 13 | 19–27 | all | 1–21, 0.23–1.00 | 7–17, 0.96–0.994 |
| Cyclic-8 | 37 | all | 25, 0.999 | 24, 0.983 |
| mq-random-12-s12 | 22 | all | 17, 1.000 | 13, 0.957 |
| mq-full-11 / 12-s0 | 11 / 12 | all | 8–10, 0.998–1.000 | 10–11, 1.000 |
| planted MQ-18 / MQ-20, GF(31) | 5 | all | – | 4, 1.000 |
| MinRank q = 7 / q = 8 | 12 / 14 | all | – | 11 / 13, 1.000 |

The forced lane and the rule return the census's digests and counters on #1787's rows
(36.71 G, 308.09 G, 9.95 G and 338.33 G products, as `1787-small-field-gap.md` §1).

**Development timings, one worker** (ratios to the field route; 3 interleaved repetitions, and
15 more on Noon-9 in §1's Noon run):

| Row | field (s) | `--lane16` | #1123's rule | reuse rule |
|---|--:|--:|--:|--:|
| **Noon-9** | 0.56 / 0.75 | **1.15 / 1.20** | **1.14 / 1.21** | 1.00 / 1.03 |
| Katsura-10 / 11 / 12 | 0.03 / 0.19 / 1.17 | 0.73 / 0.72 / 0.73 | 0.73 / 0.72 / 0.73 | 0.73 / 0.72 / 0.75 |
| Eco-10 / 11 / 12 / 13 | 0.02 / 0.12 / 0.73 / 4.74 | 0.99 / 0.92 / 0.88 / 0.85 | 1.00 / 0.94 / 0.89 / 0.84 | 0.97 / 0.90 / 0.88 / 0.84 |
| Cyclic-8 | 3.66 | 0.99 | 1.00 | 0.99 |
| mq-random-12-s12 | 8.03 | 1.00 | 0.97 | 0.92 |
| mq-full-11 / 12-s0 | 1.34 / 9.27 | 0.39 / 0.35 | 0.39 / 0.35 | 0.39 / 0.35 |
| planted MQ-18, GF(31) | 24.3 | 0.29 | – | 0.29 |
| MinRank q = 7 | 7.36 | 0.35 | – | 0.35 |

- **Noon-9 is the held-out case #1123's rule fails** and this one passes: the entry rule loses
  14–21%, the reuse rule takes no lane batch, so it runs the field route's kernel (its ratio is
  noise around 1).
- **On every other row the rule keeps the lane's gain** and is at or below the forced lane. On
  Eco, Cyclic-8 and mq-random-12 it is slightly better: it keeps out the low-reuse batches whose
  conversion the forced lane pays for.
- 8-worker timings of #1787's two large rows are in §5.

## 5. At a team: the threshold scales with the workers

The rule asks for 4 products per entry **per worker**, because the conversion pass is serial and
the products it repays are the team's (#1273). At 8 workers that is 32, at 32 workers 128. The
parallel cascade does not write the split log, so the shares below replay the rule on each row's
one-worker log (`simulate.py`). The team passes' own `lane_batches` agree with the replay on 41
of 48 row and worker-count cells, #1787's rows at 8 and 32 workers among them; the other seven
are within 3 batches, all with more lane batches than the replay (the parallel cascade's products
differ slightly from the serial run's).

| Row | 1 worker | 8 workers | 32 workers |
|---|--:|--:|--:|
| planted MQ-18 / MQ-20, mq-dense-15/16 | 1.000 | 1.000 | 0.990–1.000 |
| MinRank q = 7 / q = 8 | 1.000 / 1.000 | 0.963 / 0.998 | 0.868 / 0.983 |
| mq-full-11 / 12-s0 | 1.000 | 0.986 / 0.992 | 0.753 / 0.951 |
| mq-random-11 / 12 | 0.991 / 0.957 | 0.911 / 0.622 | 0.563 / 0.407 |
| Eco-13 / Eco-12 / Eco-11 | 0.994 / 0.984 / 0.964 | 0.971 / 0.942 / 0.953 | 0.840 / 0.055 / 0 |
| Katsura-12 / 11 / 10 | 0.995 / 0.990 / 0.981 | 0.957 / 0.735 / 0.351 | 0 |
| Cyclic-8 | 0.974 | 0.390 | 0 |
| Noon-6 to Noon-9 | 0 | 0 | 0 |

**Development timings, 8 workers** (2–3 interleaved repetitions, at load average 25–30; ranges in
`tables.md`):

| Row | field (s) | `--lane16` | reuse rule | Reuse rule's lane share (replay) |
|---|--:|--:|--:|--:|
| planted MQ-18 / MQ-20, GF(31) | 5.45 / 63.0 | 0.27 / 0.27 | 0.28 / 0.28 | 1.000 |
| MinRank q = 7 | 1.23 | 0.50 | 0.48 | 0.963 |
| MinRank q = 8 (second read, 3 repetitions) | 42.2 | 0.30 | 0.31 | 0.998 |
| mq-full-12-s0 | 2.78 | 0.59 | 0.57 | 0.992 |
| Eco-13 / Eco-12 | 7.26 / 1.97 | 0.90 / 0.90 | 0.91 / 1.04 | 0.971 / 0.942 |
| Katsura-12 / Katsura-11 | 1.28 / 0.80 | 1.15 / 0.46 | 0.92 / 0.67 | 0.957 / 0.735 |
| Cyclic-8 | 1.71 | 1.01 | 1.01 | 0.390 |
| mq-random-11 / 12 | 5.83 / 10.9 | 0.96 / 1.02 | 0.99 / 0.86 | 0.911 / 0.622 |
| Noon-9 | 2.32 | 1.09 | 0.87 | 0 |

The first MinRank q = 8 read (2 repetitions) had one reuse-rule attempt at 31.8 s during a burst
of other agents' builds (0.41 median, 0.13–0.68); the second read, 12.6–17.0 s against the forced
lane's 12.5–12.6 s, replaces it.

- **#1843's two target rows keep the lane at every count read.** MinRank q = 8 and planted
  MQ-20 keep 98–100% of their products in it at 32 workers.
- **The mid-size families lose the lane as the team grows.** At 8 workers on this machine the
  timings cannot say whether that costs anything: Katsura-11 reads 0.46 forced and 0.67 under the
  rule, Katsura-12 1.15 and 0.92, with ranges of 0.4–1.6. Whether they should lose it is not
  settled here: the small lane's conversion writes `u32` cells, half the 31-bit lane's `u64`, so its pass
  may be repaid at a lower reuse than #1273 measured. If the 8-worker rows above lose gain under
  the rule, a per-lane threshold, or no worker scaling for this lane, is the alternative to read.

## 6. What the bench host reads (step 3)

- `field`, `--lane16` and the rule (`--lane16 --lane16-min-reuse 4`), pinned, `--release` both
  sides, at 1, 8 and 32 workers, on §1's Noon controls (Noon-6 to Noon-9 at GF(32003) and
  GF(7681)), §4's panel families and #1787's four rows: the gate is #1123's, D ≤ L + 0.10(F − L)
  on targets and an upper 95% bound of 1.05 on controls.
- The same at threshold 4 without worker scaling, if §5's 8-worker rows show the scaling costing
  gain: that is a second rule and needs its own held-out rows.
- Adoption changes a default (`F4Lanes::small_prime_lane` and the threshold at the presets), so it
  waits for #1804's frozen baseline, as M42 requires.

## Reproduce

See [`research/1843-small-prime-lane-rule/README.md`](../../research/1843-small-prime-lane-rule/README.md).

## Instrument retired

The research features this note names (`research-sigf4-split`) left the tree in #1303. `6f22e1e7` is
the last commit that carried it; build from there to rerun a figure that needs one.
