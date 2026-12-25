# #1874: a pair block's drops as marks, the rejection split made exact, and the block re-read

**Verdict:** adopted: `pairs_team` is on by default ([`m43-k-adoption.md`](m43-k-adoption.md)). When written: the laptop stage is done: under `SignatureTuning::pairs_team` the syzygy store's compaction no longer runs once per dropping insert on the calling thread, the split of creation-time rejections is the serial loop's, and the block holds 64 elements. On planted dense MQ-20 at 8 workers the bookkeeping clock is 0.19× the serial loop's where #1806's build had 0.53×, and the call is 1.10× faster than #1806's build at both fields; bilinear 4×12 does not move. The switch stays off: the gate is package T's 32-worker read and the guards, which are the bench host's.
**Status:** laptop stage, 2026-12-10. The bench host's pinned read at 32 workers and the guards against Z0 remain (§6).
**Measured at:** Zeebra `0d777ab6` (tag `measured/1874-pairs-team-marks`) against `73c40399` (`main` after #1873, which carries #1806's build), `m34_matrix` built `--release --locked --features research-sigf4` from a `git archive` of each commit with thin LTO and 16 codegen units, rustc 1.95.0. Two earlier iterations, `eb2da2bf` (tag `measured/1874-pairs-team-marks-first`) and `438a8a30` (`measured/1874-pairs-team-marks-second`), were read the same way (§3). The branch was rebased onto `main` after the read; the source of `0d777ab6` is the pull request's but for the block's default (§4), which the read set through `ZEEBRA_PAIRS_BLOCK`. A development laptop (Apple M4 Pro, 10 performance and 4 efficiency cores, 48 GiB), unpinned, other sessions' builds on the machine for part of the read: **development figures**. A ratio is between arms interleaved in one read, arm order rotated by repetition; absolute seconds are not bench-host figures.
**Records:** [`research/1874-pairs-team-marks/`](../../research/1874-pairs-team-marks/README.md).
**Issue:** #1874, the follow-up of #1806 ([`m42-t-team-idle-count.md`](m42-t-team-idle-count.md) §5–§7).

## 1. What changed

#1806's build reads a block of new elements' pairs on the team against the store as the block began, and settles on the calling thread, in the serial loop's order, the pairs that store did not answer. Its remainder was `SyzygyStore::admit`'s whole-bucket compaction: a kept Koszul signature that divided a stored entry swept and compacted the whole bucket, once for every such insert (§7 of the note above).

1. **Drops as marks.** The team's read lists, for each open Koszul signature, the positions of the stored entries it divides (`SyzygyStore::dividing_positions`). When the calling thread keeps the signature, it marks those entries dropped in a per-bucket bitset (`SyzygyStore::insert_in_round`), idempotently and counted once, and sweeps only the block's own entries. `SyzygyStore::end_round` compacts each bucket that holds a mark once, in order, when the block ends, and kills the entries' level-index slots. Entries stored before the block keep their positions for its length; nothing between two blocks sees a mark.
2. **Exact attribution.** The team's read returns the covering entry's position with its source (`SyzygyStore::covering_position`). A covered pair is counted by that source unless an insert before its turn marked the entry dropped; then the calling thread rebuilds the pair's signature and asks the live store (`SyzygyStore::covering_live`), which is what the serial loop's query would have answered. A covered pair costs the read twenty bytes (partner, bucket, position, source).
3. **The block** holds 64 elements, up from sixteen (§4).

Every store method the serial loop calls is unchanged: `insert_counted`, `admit`, `covering*` and the level index read what they read at `73c40399`. The serial path's only difference is a new, empty field in each bucket.

## 2. Exactness

`assert_pairs_team_matches_serial` now compares `rejected_koszul` and `rejected_zero_row` separately, not their sum. Before the change it failed on its first system, Eco-7 over Goldilocks at two workers with blocks of three elements: 2,274 Koszul and 2,381 zero-row rejections where the serial loop has 2,271 and 2,384. After it, every count but the store's scan lengths equals the serial loop's on the eight systems at 2 to 8 workers. New tests:

- `test_pairs_team_matches_the_reference_and_the_level_index`: with the switch on, `assert_pairs_match_reference` (the pre-#1185 oracle, which splits by the earliest covering entry) holds on Eco-8, Cyclic-5 and dense quadratics; and the team matches the serial loop with `syzygy_levels` on, on three systems.
- `test_syzygy_store_round_marks_drops_and_matches_serial_inserts`: two inserts dropping the same entry count it once, and a round's store and insert counts are the serial inserts', with and without the level index.

On the three measured rows the split of #1806's build already equalled the serial loop's (§3's `counts = off` column for `base-on`), so the inexact case is real but rare at that size.

## 3. The read

`m34_matrix --engine sig --task gb --stages` at 8 workers, three repetitions; `off` is the candidate without the switch, `base-on` is `73c40399` with it (#1806's build, blocks of sixteen), `onB` the candidate with it and blocks of *B* (`ZEEBRA_PAIRS_BLOCK`). Medians; insertion is the bookkeeping clock less selection. Every attempt of every arm returned the row's basis digest and the serial loop's counts, the rejection split included.

| Row | Arm | Call s | Bookkeeping s | Insertion s | Call ÷ `off` | Bookkeeping ÷ `off` | Blocks | Peak RSS GiB |
|---|---|--:|--:|--:|--:|--:|--:|--:|
| `mq-dense-20-s20@m31` | `off` | 18.30 | 4.74 | 4.47 | 1.000 | 1.000 | 0 | 1.72 |
| | `base-on` | 16.09 | 2.53 | 2.26 | 0.879 | 0.534 | 260 | 1.73 |
| | `on16` | 14.65 | 1.01 | 0.75 | 0.800 | 0.214 | 260 | 1.79 |
| | `on32` | 14.60 | 0.92 | 0.65 | 0.798 | 0.194 | 146 | 1.71 |
| | `on64` | 14.58 | 0.91 | 0.64 | 0.796 | 0.191 | 78 | 1.88 |
| `mq-dense-20-s20@gf31` | `off` | 31.64 | 4.75 | 4.48 | 1.000 | 1.000 | 0 | 0.73 |
| | `base-on` | 30.47 | 2.50 | 2.23 | 0.963 | 0.526 | 260 | 0.74 |
| | `on16` | 28.72 | 0.95 | 0.68 | 0.908 | 0.201 | 260 | 0.72 |
| | `on32` | 27.91 | 0.88 | 0.62 | 0.882 | 0.186 | 146 | 0.72 |
| | `on64` | 27.57 | 0.88 | 0.61 | 0.871 | 0.186 | 78 | 0.74 |
| `bilinear-4x12-s1@babybear` | `off` | 33.16 | 11.77 | 11.00 | 1.000 | 1.000 | 0 | 1.72 |
| | `base-on` | 24.01 | 2.77 | 1.99 | 0.724 | 0.235 | 457 | 1.74 |
| | `on16` | 24.38 | 2.79 | 2.01 | 0.735 | 0.237 | 457 | 1.70 |
| | `on32` | 24.33 | 2.75 | 1.96 | 0.734 | 0.233 | 246 | 1.70 |
| | `on64` | 24.42 | 2.71 | 1.94 | 0.737 | 0.230 | 130 | 1.71 |

- **Dense MQ-20.** The marks take 1.6 s of #1806's 2.5 s of bookkeeping off the call at both fields. At 64 elements a block the call is 0.906× `base-on` at 2³¹ − 1 and 0.905× at GF(31), 1.10× faster at both.
- **Bilinear 4×12** does not move. Its insertion was not the store's compaction: #1806's build already took it from 11.0 s to 2.0 s, and what is left is the read on the team. The call's 0.4 s gap to `base-on` in this read is not the change: a control of both binaries with the switch off and on, interleaved (`control-stages.md`), reads 24.41 s for `base-on` and 24.48 s for `on16`, and 33.28 s and 33.25 s with the switch off, the difference all in elimination, which neither build touches.
- **Memory** is unchanged within the spread of attempts. A block's marks are one bit an entry of the buckets it drops from, and a covered pair costs twenty bytes until its element settles.

**Two iterations came first**, read the same way (`table-eb2da2bf.md`, `table-438a8a30.md`). The first kept a pair-sized step for every covered pair, which made bilinear's insertion 0.2 s slower than #1806's; the second kept twenty bytes and left it 0.17 s slower. A `sample` profile of bilinear at 8 workers named the cause: `dividing_positions`, a branch an entry, had twice the samples of the check it replaced, which used `first_hit`'s eight-lane filter. The third (`0d777ab6`) filters eight masks at a time and is the read above.

## 4. The block size

Sixteen elements a block was chosen when the block's own scans were believed to be the remainder (the note above, §7). With the compaction gone they are not what bounds the stage either: on dense MQ-20 insertion falls from 0.75 s at 16 to 0.65 s at 32 and 0.64 s at 64, and the second iteration read 0.73 s at 128 (`table-438a8a30.md`); bilinear is flat between 16 and 64 (2.01, 1.96, 1.94 s) and 128 was its slowest. A block of 64 spawns a quarter of the teams that sixteen does (78 against 260 on dense MQ-20).

The laptop cannot read 32 workers, and the block's size matters there for a second reason: a block's first step runs on `min(workers, elements)` threads, so a block of sixteen leaves half of 32 workers idle in the pair loop. Sixty-four fills them. The constant is 64; `ZEEBRA_PAIRS_BLOCK` under `research-sigf4` lets the bench host re-read it at 32 workers without a rebuild.

## 5. Not read here

- **32 workers.** Package T's gate is the 32-worker call on `bilinear-4x12-s1@babybear`, `mq-dense-20-s20@m31` and `mq-dense-20-s20@gf31` (plan §6, at least 1.10×). The laptop has ten performance cores; the gate's read is the bench host's.
- **The guards against Z0** (M40's 24 rows at 1 and 8 workers). At 8 workers on a small basis a block's first step either pays a team's spawns or stays on the calling thread (`TEAM_PAIRS`); a larger block reaches `TEAM_PAIRS` sooner. Not read.
- **The default route.** These reads force `--engine sig`, which reports the bookkeeping clock; `adaptive` takes the signature route with a full team on these rows at 32 workers ([`m42-t-team-idle-count.md`](m42-t-team-idle-count.md) §1), and the gate reads `adaptive`.

## 6. Verdict

**Pending; the default stays off.** What #1874 asked of the laptop is done: the store's compaction is one pass a block, the rejection split is exact, and the block is re-read. The 8-worker evidence says the change helps the two dense MQ-20 rows, where #1806's build was weakest at 32 workers (1.15× and 1.09×), and leaves bilinear where it was. Whether that carries the GF(31) row over 1.10× at 32 workers, and whether the guards hold, is the bench host's read; with both, the switch could be proposed as a default.
