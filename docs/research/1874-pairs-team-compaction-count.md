# #1874, M43 K's laptop stage: the store's compaction left on the calling thread, counted, and the guards at small rungs

**Verdict:** reference: a count for the adoption of `pairs_team` ([`m43-k-adoption.md`](m43-k-adoption.md)). When written: No build: with `SignatureTuning::pairs_team` on, the syzygy store's compaction inside the pair loop is 0.16–0.17 s on planted dense MQ-20 at 8 workers, 16–17% of the pair loop's clock and 0.3–0.8% of the call, and 4 ms on bilinear 4×12; the largest compaction left on the calling thread is outside the pair loop, the zero rows' inserts at 0.25–0.27 s. The switch stays off, one line from a default. At small rungs the equality corpus keeps every basis with it on, and no guard row reads slower with it than the one-worker control's own spread; the 1.02× guards and the 32-worker read are the bench host's.
**Status:** laptop stage, 2026-12-12. The bench host's guards against Z0 and its pinned 32-worker read remain (§7).
**Measured at:** the count at Zeebra `f770589e` (tag `measured/1874-compaction-count`: `main` at `b96e1d2e` plus fourteen counters in the store, a measuring commit that is not on `main`), the guards at `50dce94c` (tag `measured/1874-pairs-team-guards`; this pull request's first commit before its last rebase), whose engine source is `b96e1d2e`'s. `m34_matrix` built `--release --locked --features research-sigf4` with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0` into an empty target directory each, rustc 1.99.1. The bench host with no reservation and no `bench-job`, other sessions' builds and runs on it throughout and, from 17:38, moved onto the CCDs these reads used by package A's reservation; `taskset`-pinned, 8 workers on CPUs 40–47, one on CPU 48 or 56: **development figures**. A ratio is between two arms run back to back, order rotated by repetition; absolute seconds are not bench-host figures. A `--stages` attempt attributes time and is not a timing record.
**Records:** [`research/1874-pairs-team-compaction/`](../../research/1874-pairs-team-compaction/README.md).
**Issue:** #1874, M43 package K ([plan](../MILESTONE-PARALLEL-FRONTIER.md) §4, §6). It follows [`1874-pairs-team-marks.md`](1874-pairs-team-marks.md) (#1879) and [`m42-t-team-idle-count.md`](m42-t-team-idle-count.md) (#1806); package N's attribution of the same remainder is [`1898-remainder-attribution.md`](1898-remainder-attribution.md).

## 1. What had landed

All of #1874's build is on `main` since #1879: a block's drops of entries stored before it are marks in a per-bucket bitset, removed by one pass a bucket when the block ends (`SyzygyStore::end_round`); the split of creation-time rejections is the serial loop's; a block holds 64 elements. The team's switch is off.

With the switch on, three compactions still run on the calling thread:

| Site | When | What it passes |
|---|---|---|
| `end_round` | once a block, each bucket that holds a mark | the bucket from its first mark |
| `admit` inside a round | a kept Koszul signature that divides an entry *of its own block* | the block's entries of that bucket from the first one dropped, three swaps an entry kept |
| `admit` outside a round | a zero row's signature that divides stored entries (`Engine::settle`, in elimination's settle) | the whole bucket from the first one dropped |

The third is not in the pair loop and the switch does not reach it.

## 2. The count

`m34_matrix --engine sig --task gb --stages`, with and without `--pairs-team`, two attempts a cell; the measuring commit times each site and counts the entries it passes and removes. Medians. The pair loop's clock is `pairs_ns + criteria_ns` of the reply's `remainder_stages`. Every attempt of a row returned one basis digest. The manifest has no planted MQ-16 at GF(31) and no bilinear 6×6, so the small rungs are MQ-16 at 2³¹ − 1, MQ-18 at both fields and bilinear 7×7; the three rows of K's gate were added at 8 workers because the small rungs understate the term.

**The team on, 8 workers:**

| Row | Call s | Pair loop s | `end_round` ms | In-round `admit` ms | Both ÷ pair loop | Both ÷ call | Zero rows' `admit` ms | ÷ call |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| `mq-dense-16-s16@m31` | 0.54 | 0.043 | 0.04 | 0.15 | 0.4% | 0.04% | 5.7 | 1.1% |
| `mq-dense-18-s18@m31` | 3.59 | 0.136 | 0.80 | 3.67 | 3.3% | 0.12% | 22.6 | 0.6% |
| `mq-dense-18-s18@gf31` | 6.84 | 0.140 | 0.86 | 3.73 | 3.3% | 0.07% | 22.5 | 0.3% |
| `mq-dense-20-s20@m31` | 21.38 | 0.988 | 27.6 | 136.7 | 16.6% | 0.77% | 268.1 | 1.25% |
| `mq-dense-20-s20@gf31` | 60.72 | 1.065 | 33.5 | 138.7 | 16.2% | 0.28% | 272.8 | 0.45% |
| `bilinear-7x7-s1@babybear` | 54.86 | 3.699 | 0.08 | 0.05 | 0.004% | 0.0002% | 702.2 | 1.28% |
| `bilinear-4x12-s1@babybear` | 34.94 | 2.463 | 2.34 | 1.81 | 0.17% | 0.01% | 244.9 | 0.70% |

`update_ns` is 1–14 ms on every row and holds no store call. At one worker the switch does nothing, and the serial loop's compaction is the last column of the next table.

**What #1879 removed, for scale** (the team off, every `admit` outside a round):

| Row | Workers | Call s | Pair loop s | `admit`'s compaction s | Calls | Entries passed |
|---|--:|--:|--:|--:|--:|--:|
| `mq-dense-18-s18@m31` | 1 | 33.55 | 0.610 | 0.076 | 34,752 | 10.1 M |
| `mq-dense-18-s18@gf31` | 1 | 71.19 | 0.593 | 0.069 | 34,752 | 10.1 M |
| `bilinear-7x7-s1@babybear` | 1 | 182.07 | 24.53 | 1.04 | 11,379 | 73.9 M |
| `mq-dense-20-s20@m31` | 8 | 29.17 | 6.416 | 3.65 | 192,689 | 359.6 M |
| `mq-dense-20-s20@gf31` | 8 | 64.76 | 6.467 | 3.81 | 192,689 | 359.6 M |
| `bilinear-4x12-s1@babybear` | 8 | 45.18 | 10.75 | 0.28 | 22,133 | 57.5 M |

On dense MQ-20 the serial loop spends 3.7–3.8 s compacting, 57–59% of its pair loop; with the team on, all three sites together take 0.43–0.45 s. On the bilinear rows the compaction was never the pair loop's: nine tenths of the entries passed are under the zero rows' inserts, with the team on or off.

The full table, with each site's calls and entries, is [`count-table.md`](../../research/1874-pairs-team-compaction/count-table.md).

## 3. No build

Plan §4 gives K's laptop stage "the remaining compaction on the calling thread", to be built if the count finds a visible share. It does not:

- **In the pair loop** the two sites are a sixth of the loop's clock on dense MQ-20 and under 1% of the call (0.16 s of 21.4 s and 0.17 s of 60.7 s). If those seconds do not move with the worker count, as bookkeeping's do not ([`m42-t-team-idle-count.md`](m42-t-team-idle-count.md) §2), they are 1.4% and 0.9% of that note's 32-worker calls with the switch on (11.60 s and 18.89 s) and 0.02% of bilinear 4×12's. The share grows with the rung: 0.4%, 3.3% and 16.6% of the pair loop at 16, 18 and 20 variables.
- **Not all of it is removable.** The in-round `admit` clock holds the divisibility test of every entry it passes as well as the swaps; marks would keep the tests. `end_round`'s one pass a bucket is what the marks cost.
- **Putting `end_round` on the team would lose.** It is 28–33 ms over 83 blocks on dense MQ-20, 0.4 ms a block over about eleven buckets, less than a team's spawns.
- **The zero rows' inserts are the largest site**, 0.25–0.27 s on three of the four large rows and 0.70 s on bilinear 7×7, 0.5–1.3% of an 8-worker call and by the same projection 2.3%, 1.4% and 1.1% of the three gate rows' 32-worker calls. They run in elimination's settle, which package N attributes (#1898); N's go rule asks 10% of the call of a term. N's profile found about 0.43 s of `SyzygyStore::admit` left on the calling thread under the team and could not divide it between its callers ([`1898-remainder-attribution.md`](1898-remainder-attribution.md) §4). This count divides it: on dense MQ-20, 0.14 s under the pair loop's inserts and 0.27 s under the zero rows', which is most of the 0.38 s and 0.29 s that `elimination_settle_ns` read on those attempts at 2³¹ − 1 and GF(31).

None of these is measurable against this machine's noise today (§5), and each is under any gate's resolution. If N's attribution at 32 workers on MQ-22 or above finds the term grown, the build is the one #1879 made for the old entries, applied to the block's own: mark, do not swap, and let `end_round` remove them; and for the zero rows, a round that spans a batch's settle.

## 4. The flip

The default is one line, `pairs_team: false` in `impl Default for SignatureTuning` (`src/grobner/sigf4/mod.rs`). `SigF4Options` and `F4Options::signature` both read it, and the dispatcher copies the tuning whole.

A trial of `true` at `50dce94c`, debug, `cargo nextest run --profile ci --tests` (4,342 lib tests and 316 integration tests):

- **One test fails**, by design: `grobner::sigf4::tests::test_pairs_team_is_off_by_default_and_ignored_at_one_worker`, whose first assertion pins the default.
- Before this note's pull request two more would have: `test_pairs_team_matches_the_serial_pair_loop_across_families` and `test_pairs_team_matches_the_reference_and_the_level_index` took their serial arm from the default. `assert_pairs_team_matches_serial` now names the switch in both arms.

Not run under the trial: the doctests, the examples' own tests, and the ignored (nightly) tests. The flip also owes the field's doc comment and the guide's paragraph (`docs/guide/f4.md`), which both say *off by default*.

## 5. Guards at small rungs

`--engine adaptive`, the default route, with and without `--pairs-team`, one binary, no stage clocks. Five pairs a row at 8 workers (three on bilinear 7×7), three at one worker. Rows are small rungs of M40's guard families (Katsura, Eco, Noon, Cyclic, Reimer, dense MQ) and of M42's panel (planted MQ, bilinear). M40's own 24 rows and the MinRank fixtures were not read: their inputs are #1549's request files and the Gamba archive.

| Row | Workers | Route | Pairs | `off` s | `on` s | `on` ÷ `off` | min, max | Fastest `on` ÷ fastest `off` | Peak RSS `on` ÷ `off` | Digest |
|---|--:|---|--:|--:|--:|--:|---|--:|--:|---|
| `bilinear-7x7-s1@babybear` | 8 | Signature | 3 | 62.108 | 50.517 | 0.807 | 0.805, 0.826 | 0.820 | 1.004 | same `375d583c` |
| `cyclic-8@gf32003` | 1 | Shipping(DegreeSpread) | 3 | 6.095 | 6.077 | 0.998 | 0.993, 1.008 | 0.994 | 1.001 | same `105e90de` |
| `cyclic-8@gf32003` | 8 | Shipping(DegreeSpread) | 5 | 1.259 | 1.262 | 1.001 | 1.000, 1.004 | 1.001 | 0.998 | same `105e90de` |
| `eco-14@wide64` | 8 | Signature | 5 | 22.799 | 20.067 | 0.895 | 0.849, 0.964 | 0.863 | 1.004 | same `364c2665` |
| `katsura-13@wide64` | 1 | Signature | 3 | 21.699 | 25.179 | 1.160 | 0.996, 1.378 | 0.996 | 1.000 | same `b74fa3f7` |
| `katsura-13@wide64` | 8 | Signature | 5 | 3.260 | 3.180 | 0.979 | 0.923, 1.072 | 0.977 | 1.000 | same `b74fa3f7` |
| `mq-dense-14-s14@m31` | 1 | Signature | 3 | 0.344 | 0.342 | 0.997 | 0.966, 0.998 | 0.997 | 1.000 | same `e102e35c` |
| `mq-dense-14-s14@m31` | 8 | Signature | 5 | 0.101 | 0.089 | 0.886 | 0.877, 0.888 | 0.886 | 0.982 | same `e102e35c` |
| `mq-dense-16-s16@m31` | 1 | Signature | 3 | 2.733 | 2.720 | 0.950 | 0.887, 0.995 | 0.950 | 0.990 | same `55fc88bd` |
| `mq-dense-16-s16@m31` | 8 | Signature | 5 | 0.510 | 0.467 | 0.934 | 0.816, 0.947 | 0.934 | 1.005 | same `55fc88bd` |
| `mq-dense-18-s18@gf31` | 8 | Signature | 5 | 6.418 | 6.478 | 1.010 | 0.961, 1.023 | 0.970 | 1.001 | same `ccff46b5` |
| `mq-dense-18-s18@m31` | 1 | Signature | 3 | 20.614 | 21.891 | 1.022 | 1.007, 1.434 | 1.007 | 1.019 | same `964efb0f` |
| `mq-dense-18-s18@m31` | 8 | Signature | 5 | 3.337 | 3.131 | 0.944 | 0.938, 1.011 | 0.944 | 1.000 | same `964efb0f` |
| `mq-full-13-s0@babybear` | 8 | Signature | 5 | 7.827 | 7.669 | 0.982 | 0.969, 1.061 | 0.978 | 1.000 | same `d2211e16` |
| `mq-full-13-s0@goldilocks` | 8 | Signature | 5 | 18.006 | 17.906 | 0.995 | 0.994, 0.999 | 0.995 | 1.000 | same `2dc00d9b` |
| `mq-full-13-s0@m31` | 1 | Signature | 3 | 45.441 | 45.205 | 0.997 | 0.995, 1.272 | 0.997 | 1.000 | same `86da44f3` |
| `mq-full-13-s0@m31` | 8 | Signature | 5 | 7.703 | 7.745 | 0.991 | 0.622, 1.010 | 0.987 | 1.000 | same `86da44f3` |
| `noon-10@wide64` | 1 | Signature | 3 | 7.259 | 7.621 | 1.015 | 1.008, 1.110 | 1.061 | 1.000 | same `0010cc21` |
| `noon-10@wide64` | 8 | Signature | 5 | 4.733 | 3.523 | 0.749 | 0.728, 0.762 | 0.760 | 1.000 | same `0010cc21` |
| `reimer-7@gf32003` | 1 | Shipping(DegreeSpread) | 3 | 3.749 | 3.740 | 0.987 | 0.983, 1.009 | 0.997 | 0.999 | same `434eccae` |
| `reimer-7@gf32003` | 8 | Shipping(DegreeSpread) | 5 | 0.838 | 0.838 | 0.999 | 0.995, 1.002 | 0.999 | 1.003 | same `434eccae` |

- **At one worker the switch is not read** (`Engine::pairs_on_team`), so that half is a control of the machine, not of the build: its pairs span 0.89 to 1.43 on rows where the two arms run the same code. A 1.02× guard cannot be judged here.
- **At 8 workers** no row's median is above 1.02: 0.75 on Noon-10, 0.81 on bilinear 7×7, 0.90 on Eco-14, 0.89–0.94 on planted MQ-14 to -18 at 2³¹ − 1, 0.98–1.00 on Katsura-13 and the three dense MQ-13 rows, and 1.01 on planted MQ-18 at GF(31), whose pairs span 0.96 to 1.02 and whose fastest attempts read 0.97. The gains are where the pair loop is a large part of an 8-worker call; they are single development reads and enter no speed claim.
- **Cyclic-8 and Reimer-7** take conventional F4 under the dispatcher (`Shipping(DegreeSpread)`); the switch does not reach them.
- **Memory.** Peak RSS with the switch on is within 2% of off on every row.
- Every attempt of a row returned one basis digest, on and off, at both counts.

## 6. Equality

- `test_the_pairs_team_keeps_every_basis_on_the_quick_corpus` (new): the equality corpus's quick tier under `GradedEngine::Adaptive` with the switch on returns conventional F4's basis on every row at 1 and 4 workers, and the options the dispatcher hands the signature engine do read blocks on a team. `test_the_pairs_team_keeps_every_basis_on_the_nightly_corpus` is the same on the nightly tier, ignored; run by hand before the default changes.
- The existing tests hold the rest: the queue, the store, every batch and every count but scan lengths equal the serial loop's on eight systems, and the pre-#1185 oracle's rejection split holds with the switch on.

## 7. For the bench host

Z0's own binary reads both arms: the switch is a flag and this pull request changes no engine code. With package A's tier flags (`tools/campaign_manifest.py flags --tier discovery --engine adaptive`):

```text
m34_matrix --catalog <record> --id <row> --workers <w> --task gb --engine adaptive --wall-s 1740
    --live-budget-mb 68720 --matrix-side 100000000 --conversion-mb 68720
    --conversion-dimension 40000 --memory-ceiling 68719476736 --require-pinned [--pairs-team]
```

- **Guards against Z0:** M42's panel at one worker and M40's 24 guard rows, `--workers 1` and `--workers 8`, the two arms paired by repetition; bar 1.02×, and peak RSS within 1.10× of Z0's.
- **The 32-worker read:** `--workers 32` on `bilinear-4x12-s1@babybear`, `mq-dense-20-s20@m31` and `mq-dense-20-s20@gf31`, nine pairs a row; bar 1.10×. #1806's build read 1.33×, 1.15× and 1.09× before #1879.
- **Attribution**, not timing: the same with `--stages` once an arm, for `remainder_stages` (`pairs_ns`, `criteria_ns`, `pairs_team_ns`, `elimination_settle_ns`).
- **The block's size**, only if a row is under the bar: a `--features research-sigf4` build and `ZEEBRA_PAIRS_BLOCK=16|32|128` beside the default 64.

## 8. Not read here

- 32 workers, and any row against Z0: package A had not frozen it.
- M40's 24 guard rows themselves and MinRank (§5).
- Planted MQ-16 at GF(31) and bilinear 6×6 (§2).
- The swaps' part of the in-round `admit` clock, apart from its tests (§3).

Two builds passed the ten-minute budget beside other sessions' compiles: 12 min 56 s (the measuring commit, three examples) and 12 min 23 s (the guards' binary).
