# M46 A: Z0 at 0.11.0, the comparand pins, the baseline cells and the hour model (#2456)

**Verdict:** reference: Z0 is `4d6333ae` (tag `v0.11.0`), its pinned `m34_matrix` is in the store with the recorded hash, and its baseline cells are read. Held-out bilinear 4×12 is 16.95 s at 8 workers and 11.49 s at 32 (nine attempts each); bilinear 8×8 at 32 workers is 817.4 s at BabyBear (two attempts) and 2,674.1 s at Goldilocks (one); the AIR chain's basis at 8 workers is 0.603, 2.609, 5.160 and 12.19 s at heights 1–4. All 72 guard cells hold three unflagged attempts and one digest a row. grobx 0.202.2 and msolve 0.12.0 are still the latest stable releases, so both pins stay. The standing panel's second 32-worker session (#2439) repeats all twenty cells of the three jobs on the first session's binaries: every cell ranks the same in both sessions (grobx 8 ahead; msolve 5 ahead, 1 behind; msolve `--signature-f4 0` 2 ahead, 4 behind) and none is unstable. The package spent 2.50 hours of child wall of its 4. The hour model puts M46 at about 33 P620 hours of the 60-hour ceiling, or about 37 if bilinear 8×8 at Goldilocks is read on five pairs in two sessions, which alone takes C past its 18.
**Status:** M46 package A, complete, 2026-12-27.
**Measured at:** `4d6333aef628e448ea94102e3d7349cbfdd85b01` (tag `v0.11.0`), `m34_matrix` SHA-256 `13aef68b…441b`, a `--release` build from an archive of the commit, with no flag; `tools/bench-job` publication mode on the bench host, CCDs 1–4 reserved, 2026-12-26 22:18Z to 2026-12-27 00:27Z, and four guard cells again on 2026-12-27 at 09:08Z. The second panel session (§5) is Zeebra `1d0cf1e03a3961b9b8013c3313f8d113527fd61f` (tag `measured/m45-final-tree`, `m34_matrix` `3ae82ea4…2101`) with no flag, the same mode and CPUs, 2026-12-27 09:08Z to 10:14Z. The figures of §4 that are not in §3 are quoted from the notes cited beside them, which carry their own commits (`1d0cf1e0`, `79ddca4a` and Z0 `7c194615` for [`m45-s-combined.md`](m45-s-combined.md), [`m45-l-panel.md`](m45-l-panel.md) and [`m45-l-matched-cells.md`](m45-l-matched-cells.md)). grobx 0.202.2 `4062aef6` (scored driver `eba286ec…456d`), msolve 0.12.0 `ee8e27aa` (`dd49faeb…242f`), `comparand_arm` at `559a2b7f`: the comparands ran in §5 only.
**Issue:** #2456 and #2439; plan [`MILESTONE-WORKING-CORES.md`](../MILESTONE-WORKING-CORES.md) §3 A and §4. Records and manifests: `research/2456-baseline/`, `research/2439-panel-second-session/`.

## 1. Z0

| | Value | Defined in |
|---|---|---|
| Commit | `4d6333aef628e448ea94102e3d7349cbfdd85b01`, tag `v0.11.0` | the 0.11.0 release |
| Timing binary | `m34_matrix`, SHA-256 `13aef68bbaa3bf997c985d1891aa9bd98f4e4e011f7ea18ae872030d4c0c441b`, 314,310,912 bytes | `research/2456-baseline/build-z0.json` |
| Where it is | the pinned store: `tools/pinned_store.py get 13aef68bbaa3` | [benchmarking guide](../guide/benchmarking.md#pinned-artifacts-the-store-and-the-start-check-2272) |
| Build | `research/2456-baseline/build.sh v0.11.0`: an archive of the commit into an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 --example m34_matrix`, thin LTO and 16 codegen units from `Cargo.toml`; the recipe of `research/2161-integration/build.sh`, under the shared build lock, with `bench-job quiet-needed` at 1 | `research/2456-baseline/README.md` |
| Guard rows | M40's 24, the rows M45 read (`research/2277-combined/plan.py`, `guard_rows`) | [`m45-s-combined.md`](m45-s-combined.md) |
| Held-out seed | 8014: `bilinear-4x12-s8014@babybear`, record `032c3ec8…e157` in the store | [`m45-a-baseline.md`](m45-a-baseline.md) §1 |

## 2. Comparand pins

Read from the upstream release and tag lists on 2026-12-26 (`gh api repos/<repo>/releases`, `…/tags`).

| Engine | Pin | Latest stable upstream | Decision |
|---|---|---|---|
| grobx | 0.202.2, `4062aef6b7e226675071e2732f1f9d59ed50969d` (tag `v0.202.2`); driver `eba286ec…456d` in the store | `v0.202.2`, published 2026-12-03 (`code1-de/grobx`); no later release or tag | kept |
| msolve | 0.12.0, `ee8e27aa2ce80b480860f7d1f416fc539603553d` (tag `v0.12.0`); binary `dd49faeb…242f` | `v0.12.0`, published 2026-12-19 (`algebraic-solving/msolve`); no later release or tag | kept |

Capabilities by field are [`m45-a-baseline.md`](m45-a-baseline.md) §2.1's, unchanged: grobx takes
prime fields below 2⁶⁴ under grevlex and lex; msolve gives a basis for p < 2⁶² and refuses
Goldilocks. `comparand_arm` stays `7256d4c4…548e` (`559a2b7f`).

## 3. The baseline cells

Seven publication jobs on CCDs 1–4 (CPUs 8–39), one arm, Z0 with no flag; an attempt runs on the
first *w* of those CPUs. Rows, records and command lines are M45's. Seconds are medians of the
engine's `call_ns` over the attempts that completed unflagged; `research/2456-baseline/tables.md`
has every cell, the guards included.

| Row | Workers | Attempts | Median (s) | Range (s) | Largest peak (GiB) | Route |
|---|--:|--:|--:|---|--:|---|
| held-out bilinear 4×12 s8014, BabyBear | 8 | 9 | 16.948 | 16.842–17.007 | 1.19 | signature |
| held-out bilinear 4×12 s8014, BabyBear | 32 | 9 | 11.488 | 11.452–11.548 | 1.30 | signature |
| bilinear 8×8 s1, BabyBear | 32 | 2 | 817.4 | 815.8–819.0 | 27.82 | signature |
| bilinear 8×8 s1, Goldilocks | 32 | 1 | 2,674.1 | one attempt | 32.21 | signature |
| Poseidon2 AIR chain height 1, basis | 8 | 3 | 0.603 | 0.601–0.606 | 2.31 | conventional F4 (`SparseCubic`) |
| Poseidon2 AIR chain height 2, basis | 8 | 3 | 2.609 | 2.598–2.615 | 8.39 | conventional F4 (`SparseCubic`) |
| Poseidon2 AIR chain height 3, basis | 8 | 3 | 5.160 | 5.149–5.186 | 14.68 | conventional F4 (`SparseCubic`) |
| Poseidon2 AIR chain height 4, basis | 8 | 3 | 12.190 | 11.353–12.221 | 31.75 | conventional F4 (`SparseCubic`) |

- **The targets of plan §4, in seconds.** Successful: held-out 4×12 at 32 workers at or under
  9.19 s, and 8×8 at BabyBear at or under 653.9 s. Strong: 8×8 at or under 547.7 s at BabyBear
  and 1,791.6 s at Goldilocks. AIR heights 1 and 2 twice as fast are 0.302 s and 1.305 s. A claim
  is still a paired ratio in the scored job; these say where the bar is.
- **T32 ÷ T8 on the held-out row is 0.678** (0.675 on M45's final tree). It scores nothing.
- **Guards.** 72 cells (24 rows at 1, 8 and 32 workers), three timed attempts each, one basis
  digest a row. Against the final tree's cells in #2277's records, a different session, the
  medians read 0.981 to 1.016 with a median of 1.001: descriptive, since a guard is scored as a
  pair inside one job.
- **Digests.** The Goldilocks 8×8 basis has the digest M45 recorded for Zeebra and grobx
  (`91fbdf8d…`). Height 4's three calls are 11.35, 12.19 and 12.22 s; the others are within 1%.
- **A 32-worker cell here is one session.** It sets a target and ranks nothing.

| Job | Id | Attempts | Unflagged | Child wall (s) |
|---|---|--:|--:|--:|
| `guards` | `98fe30ae1dbb` | 216 | 203 | 1,293 |
| `h412` | `0567bfeb7551` | 18 | 18 | 274 |
| `air` | `23e91a4fa884` | 12 | 12 | 238 |
| `b8x8-bb` | `4d1ea8a08d75` | 2 | 2 | 1,683 |
| `guards-reread` | `5e9c63a3cf13` | 9 | 9 | 41 |
| `b8x8-gl` | `34ac22ddf09f` | 1 | 1 | 2,702 |
| `guards-overlap` | `4dd078bb1878` | 4 | 4 | 7 |
| | | 262 | 249 | **6,237 (1.73 h)** |

*Unflagged* counts the harness's flags and the four attempts excluded by hand (below). With the
second panel session's 2,746 s (§5) the package spent 8,983 s, 2.50 of its 4 hours.

### Changed after staging

- **Nine guard attempts were flagged and their cells re-read once** (`guards-reread`, staged and
  pushed before its attempts). Two had a busy SMT sibling (`eco-12` and `eco-13` at BabyBear, 32
  workers); seven had a bench clock 3.0–7.4% off the session median (five at 32 workers, three at
  one). The flagged attempts are in the records and are not timed; each of those cells has two
  attempts from `guards` and one from the re-read. 9 of 216 is 4.2%, under the 20% that voids a
  session.
- **The harness held every attempt until the box was quiet.** `guards` was submitted at 21:54Z
  beside other sessions' builds and a pinned run on the reserved CPUs; publication mode's start
  conditions refused 25 times over 1,701 s, and the first attempt started at 22:18:41Z, after
  both had ended (about 22:00Z). No attempt of any job started before 22:01Z.
- **Four more guard attempts are excluded by hand and their cells re-read once**
  (`guards-overlap`, 2026-12-27, staged and pushed before its attempts). Another session
  reported that its unpinned run overlapped attempts 0–5 of `guards`: `eco-12` and `eco-13` at
  BabyBear at 1, 8 and 32 workers. The two 32-worker attempts were among the nine the harness
  flagged and were already re-read. The other four passed the harness's rules; they are listed in
  `research/2456-baseline/excluded.json` and not timed, and their medians moved by under 1.5%
  with the fresh attempt. Every guard cell holds three timed attempts.
- **`b8x8-gl` ran to completion** in 2,674 s, inside the 3,400 s at which it was to be cancelled.
- The 8×8 cells are a reference on two attempts and one, as staged: five Z0 attempts at both
  fields would have been about 4.9 hours. The five pairs of plan §4 belong to C's scored job.

## 4. The hour model

Child wall on the P620, in hours. A paired cell costs Z0's wall plus the candidate's, and the
candidate is taken at the tier's bar. A 32-worker cell that is scored is read in two sessions
(plan §3, *Scope decisions*). Every line but A's is an estimate from the wall of an M45 job or cell, named
in the line, and not a sum of records. §3's cells are within 1% of the walls used below (811 s
and 2,691 s for 8×8), so the lines are left as first written.

| Package | Budget | Estimate | What is in it |
|---|--:|--:|---|
| A, with #2439 | 4 | 2.50, spent | §3: 1.73; the panel's second session, 0.76 (§5) |
| C | 18 | 15.9, or 19.7 | below |
| W | 6 | 2.5 | below |
| F | 4 | 1.5 | below |
| R | 10 | 9.4 | below |
| I | 6 | 1.3 | M45 I spent 0.70: the guards at 8 and 32 on three pairs, `h412` and the AIR point; and a second session of its 32-worker guard cells |
| **All** | **48** | **33.1, or 36.9** | of a ceiling of 60 |

**C.** The census (#2443, #2444) is one instrumented run of 8×8 at each field and three of the
held-out 4×12 at 8 and 32: 0.25 + 0.82 + 0.03, and 1.35 with one repeat at BabyBear. After a go,
K's re-read is one pair on the BabyBear call, 0.45. The scored read (#2457), a session:

| Cell | Pairs | A session | Rests on |
|---|--:|--:|---|
| the 24 guards at 1, 8 and 32 | 3 | 0.77 | #2277's `guards` |
| held-out 4×12 at 8 and 32 | 9 | 0.21 | #2277's `confirm-4x12` |
| 8×8 at BabyBear at 32 | 5 | 2.03 | 5 × (811 + 649) s at the 0.80 bar; 2.25 at parity |
| 8×8 at Goldilocks at 32 | 5 | 6.24 | 5 × (2,691 + 1,803) s at the 0.67 bar; 7.48 at parity |

The first session is 9.25. A second session repeats the 32-worker cells: the guards at 32 (0.25),
4×12 (0.10), BabyBear (2.03) and Goldilocks.

- **Goldilocks on five pairs in both sessions:** 1.35 + 0.45 + 9.25 + 8.62 = **19.7**, 1.7 over
  C's 18. The plan returns unused hours to C, and W and F are modelled 6 under their budgets.
- **Goldilocks on five pairs once and two pairs in the second session** (2.50): **15.9**. Whether
  two pairs make a second session under protocol §7.5 is the owner's call.
- **Without the Goldilocks clause** (Strong's): 7.2.

**W.** #1916's counts on heights 1 and 2 are seconds (0.05). The scored read: AIR heights 1–4 at
8 workers on nine pairs, about 100 s of process wall an arm a repetition (0.50); msolve as it
ships on the same rows, three attempts (0.10); the 24 guards at 1, 8 and 32 on three pairs (0.77)
and Katsura-7, Cyclic-5 and planted MQ-20 on nine (0.20); the AIR point for #2339 at 8 and 32
(0.10); one re-read or bisection (0.80).

**F.** Counting runs at one worker on planted MQ-20 at two fields and bilinear 4×12, for Zeebra's
shipped route and msolve `--signature-f4 0`: #2279's whole one-worker job was 0.75, so 1.0 for
Zeebra with the counters on and 0.5 for msolve.

**R.** M45's four S reads spent 14.3 hours on 18 entries, 0.8 an entry. Seven candidates and the
three unread entries at that rate are 8.0. The combined read shares C's tree and its guards, so it
adds the claimed rows on three pairs (0.6), nine-pair confirmations (0.3) and a second session of
the 32-worker claims (0.5). This is the line with the least under it: 0.6 over the rate and R is
at its budget.

## 5. The standing panel's second 32-worker session (#2439)

[`m45-l-panel.md`](m45-l-panel.md) read its 32-worker cells in one session on 2026-12-26, which
under protocol §7.5 rule 4 ranks nothing. Its three 32-worker jobs (`w32`, `w32-held`,
`w32-long`) ran again on 2026-12-27 from the same binaries, by hash, with manifests equal to the
first session's in every arm, row, record hash, command line and limit: 105 attempts, 93 samples,
0.76 hours of child wall. Zeebra ÷ comparand, the median paired ratio and its pairs; below 1
Zeebra is faster. *Against fastest / slowest* divides each session's Zeebra median by the
comparand's fastest and slowest session medians (rule 3). Seconds and the comparand's own medians
(rule 2) are in [`tables.md`](../../research/2439-panel-second-session/tables.md) §1.

| Row | Comparand | Session 1 | Session 2 | Comparand (s), 1 / 2 | Against fastest / slowest | Standing |
|---|---|--:|--:|--:|--:|---|
| planted MQ-20, 2³¹ − 1 | grobx | 0.561 (3) | 0.556 (3) | 14.00 / 14.08 | 0.556 / 0.561 | ahead |
| planted MQ-20, 2³¹ − 1 | msolve | 0.745 (3) | 0.640 (3) | 10.44 / 12.23 | 0.640 / 0.752 | ahead |
| planted MQ-20, 2³¹ − 1 | msolve-f4 | 2.486 (3) | 2.143 (3) | 3.16 / 3.65 | 2.143 / 2.486 | behind |
| planted MQ-20, GF(31) | grobx | 0.487 (3) | 0.463 (3) | 11.03 / 11.40 | 0.459 / 0.482 | ahead |
| planted MQ-20, GF(31) | msolve | 0.509 (3) | 0.513 (3) | 10.45 / 10.28 | 0.501 / 0.517 | ahead |
| planted MQ-20, GF(31) | msolve-f4 | 2.700 (3) | 2.942 (3) | 1.95 / 1.77 | 2.682 / 3.005 | behind |
| planted MQ-20, GF(31), held-out seed | grobx | 0.483 (9) | 0.487 (9) | 11.05 / 10.91 | 0.477 / 0.488 | ahead |
| planted MQ-20, GF(31), held-out seed | msolve | 0.503 (9) | 0.530 (7) | 10.59 / 9.97 | 0.498 / 0.534 | ahead |
| planted MQ-20, GF(31), held-out seed | msolve-f4 | 2.592 (9) | 2.587 (8) | 2.08 / 2.08 | 2.535 / 2.565 | behind |
| MQ-14, BabyBear | grobx | 0.195 (3) | 0.199 (2) | 94.00 / 92.03 | 0.195 / 0.199 | ahead |
| MQ-14, BabyBear | msolve | 0.231 (1) | 0.233 (1) | 79.79 / 79.61 | 0.231 / 0.233 | ahead |
| MQ-14, BabyBear | msolve-f4 | 0.292 (1) | 0.295 (1) | 63.14 / 62.99 | 0.292 / 0.295 | ahead |
| MQ-13, Goldilocks | grobx | 0.153 (3) | 0.158 (3) | 37.81 / 36.50 | 0.152 / 0.158 | ahead |
| MinRank d=3 q=8, GF(32003) | grobx | 0.121 (3) | 0.119 (3) | 77.84 / 76.62 | 0.118 / 0.122 | ahead |
| MinRank d=3 q=8, GF(32003) | msolve | 0.290 (1) | 0.298 (1) | 31.94 / 31.03 | 0.289 / 0.299 | ahead |
| MinRank d=3 q=8, GF(32003) | msolve-f4 | 0.353 (1) | 0.325 (1) | 26.23 / 28.46 | 0.325 / 0.353 | ahead |
| bilinear 4×12, BabyBear | grobx | 0.045 (1) | 0.045 (1) | 253.48 / 253.41 | 0.045 / 0.045 | ahead |
| bilinear 4×12, BabyBear | msolve | 1.256 (3) | 1.450 (3) | 9.07 / 7.88 | 1.257 / 1.450 | behind |
| bilinear 4×12, BabyBear | msolve-f4 | 3.311 (3) | 3.295 (3) | 3.44 / 3.47 | 3.287 / 3.322 | behind |
| Poseidon2 R_P = 3, Goldilocks | grobx | 0.297 (1) | 0.295 (1) | 361.17 / 364.67 | 0.294 / 0.298 | ahead |

| Column | Cells | Ahead | Behind | Unstable |
|---|--:|--:|--:|--:|
| grobx, 32 workers | 8 | 8 | 0 | 0 |
| msolve as it ships, 32 workers | 6 | 5 | 1 | 0 |
| msolve `--signature-f4 0`, 32 workers | 6 | 2 | 4 | 0 |

- **Every cell ranks the same in both sessions, and no column is unstable.** No reading of any
  cell crosses 1; the nearest is planted MQ-20 at 2³¹ − 1 against msolve, 0.640 to 0.752.
- **msolve moves more between sessions than grobx or Zeebra.** Its medians differ by up to 1.17×
  (planted MQ-20 at 2³¹ − 1; 1.15× on bilinear 4×12), grobx's by at most 1.04×, and Zeebra's by
  under 2% on every row.
- **Four comparand attempts were flagged** for a busy SMT sibling (one grobx attempt on MQ-14,
  three msolve attempts on the held-out seed) and are not timed. Their cells keep 2, 7 and 8
  pairs and were not re-read.
- **Seven cells are one pair a session** (`w32-long`'s): each side of 1 is the same twice, with no
  interval.
- **The AIR chain's 32-worker cells are still one session.** They were read by #2279's `air` and
  `air-tall` jobs, which #2439 does not repeat; Zeebra is 1.4–10.6× behind all three arms there.

## 6. Not verified

- The Goldilocks 8×8 cell is one attempt and the BabyBear cell two.
- The guards' comparison with M45's final tree divides medians from two sessions.
- W, F and R's lines are rates and single cells from M45 applied to work whose shape is not yet
  fixed; R's entry count assumes every candidate is read alone before the combined read.
- The pins were read from GitHub's release and tag lists; msolve's own site was not checked.
