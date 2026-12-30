# M48 S: select and setup on the team, the development A/B against Z0 (#2628)

**Verdict:** adopted: select's sort and criteria and setup's row conversions run on the worker team. Pinned beside other sessions, the held-out bilinear 4×12 call reads **0.880 of Z0 at 32 workers** (four clean pairs, range 0.874–0.887) against the census's projection of 0.868, and 0.929 at 8 workers against 0.917. The panel's seed reads 0.879 at 32. Every row returned Z0's basis digest. Bilinear 8×8 at BabyBear reads 0.944 at 32 workers (two pairs) with a median paired peak ratio of 1.056. The guard screen and its re-read pass 46 of 48 cells, 34 of them at or under Z0, and leave one row, `babybear/mq-full-11-s0`, due for a layout read at 1.024 and 1.028; its stage clocks put the difference in stages the change does not touch (§3). This is a development read: the scored nine-pair, two-session cell is #2631's.

**Measured at:** Zeebra `c019245b` (tag `measured/2628-batch-team`), the change on `main` at `c0bbe5e7`; its `m34_matrix` is `b09dc106…8393`, built by `tools/guard_protocol.py build --tree cand --layouts 1` from an archive of the commit (`--release --locked -j24`, thin LTO, 16 codegen units, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, empty target directory, under `bench-job build-lock`, pinned). Z0 is `8c8b6836` (`v0.12.0`, binary `a4b53f90…e387`, pinned by #2624). Bench host, Threadripper PRO 5995WX, CCDs 1–4 reserved (CPUs 8–39, SMT siblings idle), `tools/bench-job` dev mode, 2026-12-30: A/B job `488178f9bb8c` (08:49–08:58Z), guard screen `804def8170f7` (08:59–09:25Z), bilinear 8×8 `9bcf9033df84` (09:33–10:07Z), guard re-read `6300f5985910` (11:16–11:24Z). Records: [`research/2628-batch-team/`](../../research/2628-batch-team/).

**Issue:** #2628. Census: [`m48-s-census.md`](m48-s-census.md) (#2627). Plan: [`MILESTONE-PRODUCT-RATE.md`](../MILESTONE-PRODUCT-RATE.md) §3 S, §4. Guard protocol: [`benchmarking.md`](../guide/benchmarking.md#the-guard-gate-layout-variants-and-the-floor-2590).

## Summary

| Question | Answer |
|---|---|
| Held-out 4×12 at 32 workers, cand ÷ Z0 | **0.880** (4 pairs, 0.874–0.887); projected 0.868 at a 4-wide team |
| Held-out 4×12 at 8 workers | 0.929 (5 pairs, 0.928–0.936); projected 0.917 |
| `bilinear-4x12-s1` at 32 workers | 0.879 (4 pairs, 0.874–0.886); projected 0.876 |
| Basis digests | one a row on every row read, Z0's (`cb899664…`, `4067d57a…`, `b7363eee…`; guards: one a cell) |
| Bilinear 8×8 at BabyBear, 32 workers | 0.944 (2 pairs, 0.933–0.955); no regression |
| Peak, median paired ratio | 4×12: 0.87 (held-out 32), 0.83 (held-out 8); 8×8: 1.056, max 1.059; guards: median 0.997, max 1.063 |
| Guards (#2590 protocol, screen and re-read at 8 and 32) | 23 pass and 1 due at each worker count: `babybear/mq-full-11-s0` 1.024 / 1.028, owed a layout read; its stage clocks put the difference outside select and setup (§3) |
| P620 child wall | 0.99 h (A/B 0.14, screen 0.28, 8×8 0.55, re-read 0.02) |

## The change

One mechanism at the two call sites the census named (§4 there), both on the existing team
(`util::team`), no new pool and no dependency:

- **Select** (`sigf4/batch_team.rs`, `Engine::select`). The degree's pending entries are sorted by
  `util::team::sort_stable`: each member sorts one contiguous run, every run is cut at the same
  splitter values (an entry goes to the first part whose splitter it does not exceed, so equal
  signatures share a part), and each part, copied run by run in arrival order, is sorted as one
  task. A stable order is unique, so the result is `sort_by`'s. The criteria (syzygy store and
  rewriter) then run over pieces of whole signature groups, `PIECES_PER_MEMBER` pieces a member;
  they read the store and basis as the batch began and write only counters, which are summed on the
  calling thread. Targets are concatenated in piece order, the serial loop's.
- **Setup** (`eliminate`). The target and reducer rows' sparse forms, and the reducers' lane forms
  (`LaneRow::from_shared` / `from_monic`), are a chunked map over rows (`util::team::map_chunks`).
- Each team map runs through `FiniteField::run_concurrent`, as phase A does, so a field that cannot
  be shared across threads keeps the serial loop. Below 2¹⁵ pending entries (select) or 2¹³ batch
  rows (setup) each stays on the calling thread.

Tests: `util::team` checks the sort against `sort_by` (lengths 0–10,007, 1–2⁶⁴ distinct keys,
teams of 1–64) and both helpers' thresholds by the spawn census; `batch_team` runs katsura-7 and a
planted bilinear 3×3 at teams of 2, 4 and 7 against the same runs held serial, and requires the
same basis, pair trace, batch trace (every target and row in order) and criteria counters.

## 1. The A/B

`research/2628-batch-team/tables.md`. Arms `h` and `s` use the scored command line (M46's
`scored-h412`, no `--stages`); `st` is the held-out row with `--stages`, for the stage clocks.
Five attempts of 40 were flagged for a busy SMT sibling (CPUs 96–97), each with its pair.

| Row | Workers | Pairs | Z0 median (s) | cand median (s) | cand ÷ Z0 | range | peak ratio |
|---|--:|--:|--:|--:|--:|---|--:|
| held-out `bilinear-4x12-s8014` | 8 | 5 | 16.371 | 15.257 | **0.929** | 0.928–0.936 | 0.829 |
| held-out `bilinear-4x12-s8014` | 32 | 4 | 10.209 | 8.982 | **0.880** | 0.874–0.887 | 0.874 |
| `bilinear-4x12-s1` | 32 | 4 | 10.220 | 8.995 | **0.879** | 0.874–0.886 | 0.865 |
| held-out, `--stages` | 32 | 3 | 10.396 | 9.204 | 0.884 | 0.877–0.890 | 0.865 |
| `bilinear-8x8-s1` | 32 | 2 | 487.370 | 459.901 | **0.944** | 0.933–0.955 | 1.056 |

**Projection against measurement.** The census projected (`base` − saving) ÷ Z0 with select and
setup run *E* wide: 0.868 at *E* = 4, 0.847 at 8 and 0.831 at 32. The engine's clocks in the
staged arm read what the two stages kept:

| Clock, held-out at 32 workers | Z0 (s) | cand (s) | Saved (s) |
|---|--:|--:|--:|
| `selection_ns` (the sort and grouping) | 0.904 | 0.292 | 0.613 |
| `criteria_ns` (select's criteria and the pair loop's) | 0.951 | 0.861 | 0.090 |
| `elimination_setup_ns` | 0.743 | 0.215 | 0.529 |
| call (`call_ns`, unstaged arms) | 10.209 | 8.982 | 1.227 |

The clocks account for 1.23 s, the call's whole saving. At *E* = 4 the census expected 0.79 s from
select and 0.51 s from setup, 1.30 s: setup did better than 4 wide (its clock fell 3.5 times), select
a little worse (its sort clock 3.1 times), and the call landed 0.012 above the 4-wide projection.
What select keeps is the sort: a merge whose copy and last parts are narrower than the team, as the
census's limits expected. The tree between the census's `base` (`651f608f`, `base` ÷ Z0
0.994–1.002) and this change's parent changes no file under `sigf4`, `linalg` or `util`, so the
ratio against Z0 is the change's.

**Peak memory.** The sort holds one more copy of a degree's pending list while it is cut into parts.
It does not show: the held-out call's peak fell from 1.27 to 1.11 GiB at 32 workers and from 1.19 to
0.99 GiB at 8. Bilinear 8×8's rose from 27.7 to 29.2 GiB, a median paired ratio of 1.056 (max
1.059), inside M46 §4's 1.10 and 1.25. Neither change of peak was attributed further.

## 2. Bilinear 8×8

Two pairs at 32 workers, one digest: 0.933 and 0.955 of Z0. The census expected no regression,
since the change adds one team dispatch a site and a batch to a 482 s call; it gains 5.6% instead,
since 8×8's degrees and batches are far above both thresholds. Its peak is the one figure that rose
(1.056).

## 3. The guards

`tools/guard_protocol.py` over the screen (`records-screen.jsonl.gz`), Z0's layout-0 link against
the candidate's, three repetitions at 8 and 32 workers. 41 cells pass, most of them faster: 34 of
the 48 read at or under 1.0 and 18 under 0.95, the chandrasekhar, eco and katsura-13 rows at
0.88–0.94. Three read over 1.01, all `babybear`: `mq-full-12-s0` at 8 (1.013, a pass) and the due row below. Five 32-worker cells are
`short`, each with one attempt flagged for a busy SMT sibling, and read 0.968–1.006 on two pairs.

One row is `due` at both worker counts: **`babybear/mq-full-11-s0`**, 1.019 [1.012, 1.033] at 8 and
1.029 [0.998, 1.034] at 32, a 0.2 s call. A due cell is decided only by a layout read (three links
of each tree, nine repetitions), which needs the candidate's two shuffled links and, at 32 workers,
a layout floor that #2624 has not yet completed.

**The re-read** (job `6300f5985910`, 11:16–11:24Z, nine repetitions, `reread.py`) cleared the five
short cells, which pass pooled with the screen, and read the due row again: 1.024 [1.019, 1.026]
over 12 pairs at 8 workers and 1.028 [1.019, 1.034] over 11 at 32. Its staged arms locate the
difference (medians of nine attempts at 8 workers and eight at 32, milliseconds):

| Clock, `babybear/mq-full-11-s0` | Z0 at 8 | cand at 8 | Z0 at 32 | cand at 32 |
|---|--:|--:|--:|--:|
| `selection_ns` | 1.38 | 1.39 | 1.50 | 1.51 |
| `criteria_ns` | 4.73 | 4.75 | 8.56 | 8.60 |
| `elimination_setup_ns` | 35.16 | 36.21 | 26.14 | 26.92 |
| symbolic | 49.70 | 52.04 | 89.98 | 90.23 |
| elimination | 140.06 | 141.18 | 114.55 | 117.44 |
| call (`total_ns`) | 221.07 | 224.33 | 240.64 | 243.78 |

Select is untouched (this row's degrees stay under 2¹⁵ pending entries, so it stays serial), and
setup moved by 1 ms of the 3 ms. The rest of the difference sits in the symbolic stage and the
elimination, which the change does not touch, and `w59/mq-full-11-s0`, the same system at another
prime, reads 1.002 and 1.001. That is the pattern of a layout move rather than of the team's
dispatch, but the protocol decides it only by the layout read, which this read did not take: the
bench host's build gate was held by publication jobs, and the 32-worker floor is #2624's to finish.
With the re-read pooled, `gate` reads 23 pass and 1 due at each worker count (exit 2, `gate.md`).

## 4. What #2631 should read

- The scored cell: held-out `bilinear-4x12-s8014@babybear` at 32 workers, nine pairs in each of two
  sessions on different days, Z0 against the frozen tree; 8 workers beside it. This read puts it at
  about 0.88, under 0.90 and above *Successful*'s 0.85.
- Bilinear 8×8 at BabyBear at 32 workers, two pairs, with peaks: 0.944 and 1.056 here.
- The guards by #2590's protocol, with a layout read of `babybear/mq-full-11-s0` at 8 and 32 workers
  declared up front (as M48 declares `katsura-13` at 8), against #2624's 32-worker floor.
- Margin, if wanted: the census's third site, the serial pass's per-row conversions and frees
  (≤ 0.46 s at *E* = 4), is not built here; the census projected 0.824 with it.

## Limits

- Dev mode, pinned beside other sessions: paired ratios only. The absolute walls are development
  figures. Every attempt behind a ratio passed the per-attempt sibling, foreign-time and clock rules.
- Four or five pairs a 4×12 cell and two for 8×8, against the nine a speed claim needs.
- The guard gate is not decided: one row is due a layout read (§3).
- The red-green order was not kept for the code: the bench host's build gate was held by
  publication jobs for about four hours, and the tests were written first but first compiled with
  the implementation beside them.
