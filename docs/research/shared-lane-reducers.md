# Shared sparse reducers in the 31-bit lane: tests, the per-product call, and an x86 count (#1595)

**Verdict:** rejected as a default: `shared_lane_reducers` stays opt-in after M45's pinned read ([`m45-s-signature.md`](m45-s-signature.md) §4; final table in [`m45-s-combined.md`](m45-s-combined.md) §5). Blocking row: BabyBear dense MQ-11 at 8 workers, 1.047 [1.032, 1.054] of off. When written: pending the pinned read; the switch stays off. With the switch on, Eco-13's heap peak at 2³¹ − 1 falls 25.5% at one worker (153.8 → 114.6 MiB), and 30.2% (107.4 MiB) with `narrow_columns` too, against the predicted ~27% (~111 MiB). Bases and work counters are unchanged. Before this PR the switch was 1.04–1.29× slower at one worker because every product made an indirect call. After the fix, no row is clearly slower in unpinned runs.

**Status:** laptop stage of #1595, 2026-12-16. The kernel and switch came in #1777
(`SigF4Options::shared_lane_reducers`, off by default). This PR adds the equality tests, removes a
per-product indirect call, and takes the count on x86. The bench host still owes the pinned read
(§5).
**Measured at:** `01ad8fc8` (base: `origin/main` `bc571d56` plus this PR's tests and example rows)
and `5b54cbb0` (head: the same plus the kernel fix). Tagged `measured/1595-shared-lane-x86`.
`examples/sigf4_held_bytes` built with `cargo build -j24 --release --features research-sigf4`,
`CARGO_INCREMENTAL=0`, a separate empty target directory per binary, rustc 1.99.1: sha256
`66fe4d8ac13d388d…` (base), `bb0498817c588433…` (head).
**Mode.** Development figures. The byte figures are a tracking allocator's heap peak over the call,
which is exact and does not depend on load. The held-block figures are lengths times a `size_of`
from `SigF4Statistics::held`, taken from serial batches only. Wall time comes from the same runs:
AMD Threadripper PRO 5995WX, Linux, unpinned, no CCDs reserved, load average 6.5–13.9 (median
9.8) from other sessions. Time is a direction only, not a result.
**Rows.** At 2³¹ − 1 (`Zp2147483647`): Eco-12, Eco-13, Katsura-11, Katsura-12, Cyclic-8, and
Noon-9 (which has no lane batch, so it serves as the control). Each at 1 and 16 workers, with the
parallel cascade at 16.
**Evidence:** [`research/1595-shared-lane-rows/`](../../research/1595-shared-lane-rows/README.md)
(`x86.sh`, `x86_summary.py`, `x86.jsonl.gz`).
**Background:** [`m38-eco13-peak.md`](m38-eco13-peak.md) §2 (the prediction),
[`m37-reducer-row-coefficients.md`](m37-reducer-row-coefficients.md) (#1415, shared reducer rows
off the lane).

## Outcome

| Question | Answer |
|---|---|
| Exact? | Yes. Bases, queued pairs, batches term for term and 20 work counters agree with the switch off and on. Checked at Mersenne31, BabyBear and `Zp2147483647`, at 1 and 4 workers and in the parallel cascade, with every batch in the lane and with `narrow_columns`. Products per row are unchanged (§1) |
| Eco-13's peak at 2³¹ − 1 | 153.8 → 114.6 MiB (−25.5%) at one worker, 179.3 → 140.1 (−21.8%) at 16. With `narrow_columns` as well, 107.4 MiB (−30.2%) at one worker. The prediction was about 111 MiB (−27%) (§2) |
| The other rows | −21% to −30% wherever a serial lane batch holds the peak. About 0% on Noon-9 (no lane batch) and on Katsura-11 at 16 workers (§2) |
| Time, before the fix | The switch was 1.04–1.29× slower at one worker: Eco-13 1.29×, Katsura-12 1.26×, Eco-12 1.21× (§3) |
| Time, after the fix | Median on ÷ off 0.92–1.06 across the twelve cells, all inside their run-to-run ranges. Head on ÷ base off is 0.91–1.01. No clear slowdown, but this host cannot resolve 1.02× (§3) |

## 1. Tests

#1777 shipped the switch with no test that held it to the default. These are written in the style
of #1542's `narrow_columns`:

- `test_shared_lane_reducers_keep_the_batches_counters_and_basis`
  (`src/grobner/sigf4/tests.rs`). Katsura-7 at Mersenne31, Eco-8 at `Zp2147483647` and Katsura-6
  at BabyBear, each at the default, with every batch in the lane, and with `narrow_columns`. Also
  Katsura-7 off the lane and Katsura-6 at 2⁶⁴ − 59, where there is nothing to share. Each runs at
  1 worker, at 4, and in the parallel cascade, with signatures checked. Bases, queued pairs,
  batches and 20 counters (`coefficient_products` among them) are equal.
- `test_shared_lane_reducers_hold_columns_only`. In every lane batch, the reducer block's bytes
  outside sparse rows are unchanged. An owned sparse row's `u32` values disappear, and its columns
  become two bytes, including the lead. Nothing else held changes.
- `test_31_bit_shared_pivots_match_owned_pivots` (`src/linalg/lane.rs`). The workspace over
  `from_shared` pivots, with four- and two-byte columns, returns the same entries and product
  count as over `from_monic` pivots and as a field reference. This holds for three field-selected
  lanes and for a lane with maps of its own.

All three passed before the kernel change in §3 and still pass after it.

## 2. Held bytes

The heap peak over the call, in MiB. "Block" is the largest serial lane batch's reducer block,
from `held`; 16 workers reduce most batches in parallel, where `held` is not recorded.

| Row | Workers | Off | On | Cut | Block off → on |
|---|--:|--:|--:|--:|--:|
| `eco-13` | 1 | 153.8 | 114.6 | 25.5% | 64.6 → 18.1 |
| `eco-12` | 1 | 38.2 | 29.1 | 23.9% | 13.6 → 4.3 |
| `katsura-12` | 1 | 67.0 | 50.9 | 24.1% | 41.6 → 29.3 |
| `katsura-11` | 1 | 19.2 | 15.1 | 21.4% | 11.5 → 7.6 |
| `cyclic-8` | 1 | 74.9 | 58.2 | 22.3% | 35.1 → 15.5 |
| `noon-9` | 1 | 99.6 | 99.6 | 0.0% | no lane batch |
| `eco-13` | 16 | 179.3 | 140.1 | 21.8% | |
| `eco-12` | 16 | 47.2 | 38.1 | 19.4% | |
| `katsura-12` | 16 | 76.9 | 54.1 | 29.6% | 7.4 → 5.2 |
| `katsura-11` | 16 | 16.0 | 16.0 | 0.0% | |
| `cyclic-8` | 16 | 67.4 | 63.5 | 5.8% | 22.4 → 13.6 |
| `noon-9` | 16 | 108.1 | 108.1 | −0.1% | no lane batch |

At one worker the tracking allocator's peak was identical in every run of an arm. At 16 workers it
varied by under 0.5 MiB, and the table gives the largest. Basis digests and
counters agree across all four arms (base and head, off and on) in every cell.

**Against the prediction.** #1542 counted about 111 MiB: batch 16 losing its 31.0 MiB of lane
values and 15.5 MiB of column bytes, with the peak moving to the symbolic step. Measured, the
block falls 64.6 → 18.1 MiB, and the peak moves to batch 16's symbolic step and row split (34.3
MiB of handles). That leaves 114.6 MiB, 3.6 MiB above the prediction.

The gap is the split. Without `narrow_columns`, the reducers' handles come out of symbolic
preprocessing as `u32` and are narrowed one row at a time while the lane rows are built, so the
four-byte block is still held whole beside the targets at the start of the build. With
`narrow_columns`, they are narrowed as they are split off, and Eco-13 reaches 107.4 MiB (−30.2%,
the same digest). The pinned read should therefore measure the two switches together.

## 3. Time, and the per-product call

**Before.** In #1777's kernel, a shared row read each coefficient through `Lane::narrow.raw`, a
`fn(&F) -> u32` stored in the lane. That is an indirect call for every product, in the scalar arm
(`apply_shared`) and in the band kernels (`shared_avx2`, `shared_neon`, portable). The base binary
shows the cost:

| Row | Workers | base on ÷ off, median (range) |
|---|--:|--:|
| `eco-13` | 1 | 1.287 (1.17–1.37) |
| `katsura-12` | 1 | 1.257 (1.18–1.40) |
| `eco-12` | 1 | 1.211 (1.18–1.28) |
| `katsura-11` | 1 | 1.120 (1.01–1.17) |
| `eco-13` | 16 | 1.124 (1.10–1.14) |
| `cyclic-8` | 1 | 1.065 (1.02–1.09) |

The macOS run in #1777 had Katsura-12 at 1.50× (1 worker) and 3.41× (8 workers). That run used
one attempt per arm.

**The fix.** A lane chosen for its field (`dispatch::LaneOptions`) now records that its maps are
`F::word_representation`'s. The shared kernels then take that map from the trait, where it
resolves at compile time and inlines to a load of the element's stored word. A lane built with other maps (`Lane::new_31`) still calls through the pointer. Rows
are built and stored the same way, and the arithmetic is unchanged.

**After.** Five rounds, arm order rotated each round, ratios paired within a round:

| Row | Workers | head on ÷ head off | head on ÷ base off | head off ÷ base off |
|---|--:|--:|--:|--:|
| `eco-13` | 1 | 1.059 (0.96–1.11) | 0.983 (0.94–1.03) | 0.963 (0.86–0.99) |
| `eco-12` | 1 | 0.975 (0.96–1.02) | 0.941 (0.92–0.99) | 0.966 (0.96–0.97) |
| `katsura-12` | 1 | 0.964 (0.89–1.03) | 0.972 (0.89–0.98) | 0.979 (0.95–1.02) |
| `katsura-11` | 1 | 0.969 (0.92–1.03) | 0.984 (0.91–1.03) | 0.999 (0.95–1.06) |
| `cyclic-8` | 1 | 0.982 (0.94–1.03) | 0.980 (0.97–1.01) | 1.013 (0.97–1.04) |
| `noon-9` | 1 | 0.998 (0.98–1.06) | 1.013 (0.96–1.07) | 1.011 (0.96–1.07) |
| `eco-13` | 16 | 0.955 (0.92–0.98) | 0.927 (0.90–0.96) | 0.977 (0.95–0.99) |
| `eco-12` | 16 | 0.956 (0.94–0.98) | 0.926 (0.90–0.94) | 0.974 (0.91–0.99) |
| `katsura-12` | 16 | 0.922 (0.91–0.92) | 0.905 (0.90–0.93) | 0.990 (0.98–1.01) |
| `katsura-11` | 16 | 1.004 (0.99–1.03) | 0.995 (0.97–1.04) | 0.993 (0.98–1.01) |
| `cyclic-8` | 16 | 0.990 (0.99–1.00) | 0.988 (0.96–1.00) | 0.998 (0.97–1.00) |
| `noon-9` | 16 | 1.017 (0.99–1.03) | 0.994 (0.98–1.02) | 0.984 (0.98–1.00) |

The direction is no slowdown, and possibly a small gain at 16 workers, where less memory traffic
would help. Eco-13 at one worker is the one median above 1.02 (1.059). Its range reaches 0.96, and
the same runs give 0.983 against the base's off arm, so on this host it is noise. The "head off ÷
base off" column has no reason to differ from 1, since the default path is unchanged; it moves by
up to 4%, which is the host's resolution under this load. A 1.02× bound needs the pinned read.

## 4. Limits

- **Heap, not resident.** The bench host's `call_peak_rss_bytes` replaces these figures. In #1542
  the tracking allocator's peak was a few MiB below it.
- **Unpinned, loaded.** Load average 6.5–13.9 on 64 cores, with no CCD reservation. The lane's
  time per product depends on the x86 microarchitecture and on code placement (#1488).
- **Inlining was not read from the binary.** The time change (1.26× → 0.96× on Katsura-12 at one
  worker) is the evidence that the indirect call is gone. The assembly was not inspected.
- **16 workers** reduce most batches in phase-A or cascade workspaces, which `held` does not count.
  There the heap peak is the only figure.

## 5. The bench host

The pinned read (#1595's accept): Eco-13 at 2³¹ − 1 at least 20% under today's peak, no
development row slower than 1.02× at 1 or 16 workers, digests unchanged. Arms: `off`, `on`
(`--shared-lane-reducers`), and `on+narrow` (`--shared-lane-reducers --narrow-columns`), all from
one binary of the PR head. This note's count expects the memory clause to pass with either `on`
arm (−25.5% and −30.2% heap at one worker). The time clause is open.
