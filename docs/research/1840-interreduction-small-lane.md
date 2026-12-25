# The final interreduction in the small lane at primes up to 46,337 (#1840)

**Verdict:** rejected as a default: `interreduction_lane` stays opt-in after M45's pinned read ([`m45-s-signature.md`](m45-s-signature.md) §4; final table in [`m45-s-combined.md`](m45-s-combined.md) §5). Blocking row: BabyBear Noon-9 at one worker, 1.072 of off ungated and 1.083 gated at 512. When written: The stage is exact in the small lane and 9–14× faster at one worker on MinRank at GF(32003) on the laptop, but `interreduction_lane` stays off by default until M42 freezes package A's baseline and the bench host reads it.

**Status:** laptop stage done, 2026-12-10. The change is in, off by default. The pinned read
(1, 8 and 32 workers) and any default change belong to the bench host and to M42.

**Measured at:** Zeebra `5d748140` (tag `measured/1840-interreduction-small-lane`: `main` at
`45626544` plus the change), Apple M4 Pro laptop (10 performance and 4 efficiency cores,
48 GiB, macOS arm64), rustc 1.99.1 release builds (`CARGO_PROFILE_RELEASE_LTO=thin
CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`). Unpinned, with other agents building on the machine:
every time below is a **development figure**, arms interleaved and rotated, medians of three.
Every count is machine-independent. grobx's figures are #1787's, read at `610eb940` on the same
laptop, and were not re-run. Records:
[`research/1840-interreduction-small-lane/`](../../research/1840-interreduction-small-lane/README.md),
[`tables.md`](../../research/1840-interreduction-small-lane/tables.md).

## Summary

| Question | Answer |
|---|---|
| **The change** | `SignatureTuning::interreduction_lane` now takes the small lane (`u16` values, `u32` cells) at primes up to `MAX_LANE_PRIME` = 46,337, as well as the 31-bit lane above it. The same width-generic `LaneRow` and `LaneWorkspace` serve both, so the change is the lane's selection. Off by default |
| **Exact?** | Yes. On MinRank q = 7 and q = 8 at GF(32003) and planted MQ-18 at GF(31), at 1 and 8 workers, the reduced-basis digest and all 31 counts of the forced signature route are equal with the switch off and on, with and without `--lane16` (§2). Unit tests cover GF(7), GF(31), GF(7681), GF(32003) and 46,337 |
| **MinRank q = 8, one worker** | Interreduction **27.9 → 2.0 s** (7.7 G products/s, against grobx's 4.5–5.0 at 3.1–3.5 s). The `--lane16` call **74.9 → 49.0 s**, 1.53×, inside #1840's ceiling of 45–50 s |
| **MinRank q = 8, 8 workers** | Interreduction 3.9 → 0.49 s, the call 12.4 → 9.0 s (1.38×) |
| **MinRank q = 7** | Interreduction 0.88 → 0.10 s; the `--lane16` call 2.48 → 1.66 s at one worker. On the default path (no `--lane16`) the call is 7.18 → 6.38 s |
| **Planted MQ-18 at GF(31)** | No harm: the stage is 18 rows and 895 products, and the calls are within noise (6.88 / 6.76 s at 1 worker, 1.26 / 1.26 s at 8) |

## 1. The change

`Engine::interreduce_in_columns` chose its lane with `F::prime31_lane`, so at a prime up to
46,337 the sweep ran in the field `Workspace`, one Montgomery product per multiply-add. It now
asks `F::small_prime_lane()` first and `F::prime31_lane()` after (a field offers at most one).
`LaneRow::from_monic`, `LaneWorkspace::reduce` and the team sweep (#1655) were already generic
over the lane's width, and the small lane's invariant (cells below a multiple of p with room for
one more product, `docs/research/31-bit-lane.md`) holds for a sweep as it does for a batch. Where
`columns × (p − 1)² + p` fits a `u32` (GF(31) at any width, GF(7681) up to 72 columns) the
conditional subtract is compiled out.

The switch is independent of `small_prime_lane`, the batches' lane. `m34_matrix
--interreduction-lane` now reaches the adaptive route as well as the `sig` arm.

A `PrimeFieldElement64` at a small prime offers no small lane (only `PrimeFieldElement32` and the
runtime prime do), so such a field ignores the switch as it ignores `--lane16`.

## 2. Work, counted

The forced signature route (`m34_matrix --engine sig --stages`, `research-sigf4` build), one
repetition per cell. Every count of its `counters` object is equal between the arms, except the
team's `claim_*_waits` spin counts at 8 workers, which follow thread scheduling and differ between
any two runs.

| Row | Interreduction rows | Columns | Interreduction products | Batch products |
|---|--:|--:|--:|--:|
| MinRank q = 7 | 1,212 | 6,315 | 471,732,002 | 9,953,137,843 |
| MinRank q = 8 | 3,885 | 21,381 | 15,623,029,082 | 338,332,547,226 |
| planted MQ-18, GF(31) | 18 | 19 | 895 | 36,708,742,304 |

These are #1787's counts: the same 3,885 rows and 15.62 G products that grobx charges 15.62 G
subtractions for.

## 3. Stage clocks and timings

`m34_matrix --engine adaptive --memory-ceiling 24G`, the scored command line, with `--lane16`.
Interreduction and elimination are the `--stages` clocks; the call is from the timing pass
without `--stages`. grobx's interreduction clock is #1787's, on the same matrix.

| Row | Workers | Interreduction, off → on (s) | Elimination (s) | Call, off → on (s) | Call ratio |
|---|--:|--:|--:|--:|--:|
| MinRank q = 8 | 1 | 27.92 → **2.02** (grobx 3.1–3.5) | 42.1 / 42.2 | 74.86 → **48.97** | 1.53 |
| | 8 | 3.89 → 0.49 | 7.2 / 7.2 | 12.37 → 8.99 | 1.38 |
| MinRank q = 7 | 1 | 0.88 → 0.10 (grobx 0.1) | 1.2 / 1.2 | 2.48 → 1.66 | 1.49 |
| | 8 | 0.13 → 0.03 | 0.4 / 0.4 | 0.59 → 0.51 | 1.16 |
| MQ-18, GF(31) | 1 | 0.00 → 0.00 | 6.4 / 6.4 | 6.88 → 6.76 | 1.02 |
| | 8 | 0.00 → 0.00 | 0.9 / 0.9 | 1.26 → 1.26 | 1.00 |

- **The stage now runs at 7.7 G products/s at one worker**, against 0.56 in the field (#1787 read
  0.4–0.5) and grobx's 4.5–5.0. In the lane it is cheaper than grobx's on the same matrix, as the
  batches already were (#1787 §4).
- **What is left of MinRank q = 8 at one worker is the batches.** The call is 49.0 s, of which
  42.2 s elimination and 2.0 s interreduction. #1787 read grobx's call at 77.1 s (72.2 s
  elimination) on this laptop at `610eb940`, so the ratio would be about 0.64 with `--lane16` and
  this switch; that ratio mixes two sessions and is not a reading.
- **Peak RSS is unchanged** within noise (4.94–5.22 GiB on q = 8): lane rows are smaller than field
  rows, and a reducer's field row is dropped once it is in lane form.
- **Without `--lane16`** (MinRank q = 7 only, `timing-default.jsonl.gz`): interreduction
  0.90 → 0.10 s, the call 7.18 → 6.38 s at one worker and 1.05 → 0.96 s at 8. The switch does not
  need the batch lane.

## 4. What the laptop leaves to the bench host

- The pinned read at 1, 8 and 32 workers, `--release` both sides, in publication mode, and grobx
  in the same session.
- Whether to turn `interreduction_lane` on by default, at both widths. #1571's 31-bit read
  (`m38-n-interreduction.md`) was rejected on its two-family rule; the small lane's case rests on
  MinRank alone, and M42 changes no default until package A's baseline is frozen.
- MinRank q = 9 and planted MQ-20/22 at GF(31) were not read.

## Reproduce

See [`research/1840-interreduction-small-lane/README.md`](../../research/1840-interreduction-small-lane/README.md).
