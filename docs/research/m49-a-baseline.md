# M49 A: Z0 at 0.13.0, the floor, the baseline cells, `main` and the panel's short grobx cells (#2752)

**Verdict:** reference. Z0 is `8e34a8d0` (tag `v0.13.0`), pinned as `59cf4c56…e2f4` with relinks `cfbfd36f…a207` and `42018ddb…9bde`. It does not reproduce `f68e790b`'s `07956ecf…f083` byte for byte; the only compiled input that differs is the version bump. It does reproduce the measured tree's cells to within 0.4%. Z0's layout floor is 0.0042, 0.0032 and 0.0055 at 1, 8 and 32 workers. The baseline cells at 32 workers: held-out 4×12 8.972 s (8.613 s is 0.96 of Z0, 7.626 s is 0.85), the AIR chain 0.177, 0.626, 1.352 and 2.462 s at heights 1–4, and 8×8 at BabyBear 451.0 s. At 8 workers, MQ-14 is 39.82 s. `main` at `c44997c0` reads level with Z0 on every cell in development mode. That includes held-out 4×12 at 32 workers at 0.989 [0.988, 1.001], so #2725 shows about 1% where the census projected 0.932 of Z0; #2757 reads it on nine pairs. On three pairs a cell, the panel's short grobx cells split two ways. MQ-14 at one worker is behind, 1.348 [1.338, 1.348], and so are AIR heights 3 and 4 at every worker count, 2.18–2.45. Every other short cell is ahead. grobx 0.202.2 and msolve 0.12.0 are still the latest stable releases, so both pins stay. A spent 4.38 of its 5 P620 hours. The hour model puts M49 at about 24 of its 40.
**Status:** M49 package A, #2752, 2027-01-01.
**Measured at:** Z0 `8e34a8d0542903af8c7d6d39fb2be3ebd24477b1` (tag `v0.13.0`), `m34_matrix` SHA-256 `59cf4c56…e2f4` and relinks `cfbfd36f…a207`, `42018ddb…9bde` (`research/2752-baseline/build-z0.json`); `main` `c44997c05e56aa504d91114c1ced6a4fa4e66440`, `e4274b23…7d59` (`build-main.json`). Every binary is a `--release --locked` build from a `git archive` of its commit into an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, built by `tools/guard_protocol.py build`, no flag at run time. grobx 0.202.2 `4062aef6` (driver `eba286ec…456d`). Bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), `tools/bench-job` on CPUs 8–39 (CCDs 1–4, reserved by the drain), 2027-01-01 09:03Z to 14:40Z.
**Issue:** #2752; plan [`MILESTONE-EVERY-CELL.md`](../MILESTONE-EVERY-CELL.md) §2, §3 A and §4; protocol [§7.6](external-comparison-protocol.md#76-a-guard-cell-a-layout-move-is-not-an-engine-regression-2590). Records, manifests and tables: [`research/2752-baseline/`](../../research/2752-baseline/README.md).

## 1. Z0

| | Value | Defined in |
|---|---|---|
| Commit | `8e34a8d0542903af8c7d6d39fb2be3ebd24477b1`, tag `v0.13.0`, on `release/0.13.0` | the 0.13.0 release |
| Three links | `l0` `59cf4c56f4f019332539923a232a00023bf90320bca80916dc01a953cee3e2f4`; `l1` `cfbfd36f…a207` and `l2` `42018ddb…9bde` relink it with `--shuffle-sections=.text*=1` and `=2` | `research/2752-baseline/build-z0.json` |
| Where they are | the pinned store, `tools/pinned_store.py get 59cf4c56f4f0` | [benchmarking guide](../guide/benchmarking.md#pinned-artifacts-the-store-and-the-start-check-2272) |
| Against the measured tree | `reproduces_expected: false` against `f68e790b`'s `07956ecf…f083`. `git diff f68e790b 8e34a8d0 -- src examples build.rs Cargo.toml Cargo.lock` is the version line in `Cargo.toml` and `Cargo.lock`, which changes the crate's metadata hash and so the binary | §4 below: the cells agree |
| `main` | `c44997c0` (#2762, where this plan merged), one link `e4274b23…7d59` | `build-main.json` |

The builds took about 20 minutes each, under the build lock (1.18 h in `bench-job hours`' build column, not in the budget).

## 2. Comparand pins

Read from the upstream release and tag lists on 2027-01-01 (`gh api repos/<repo>/releases`, `…/tags`),
before any cell was allocated.

| Engine | Pin | Latest stable upstream | Decision |
|---|---|---|---|
| grobx | 0.202.2, `4062aef6` (tag `v0.202.2`); driver `eba286ec…456d` in the store | `v0.202.2`, published 2026-12-03; no later release or tag | kept |
| msolve | 0.12.0, `ee8e27aa` (tag `v0.12.0`); binary `dd49faeb…242f` | `v0.12.0`, published 2026-12-19; no later release or tag | kept |

## 3. The layout floor

Protocol §7.6 rule 1: Z0's three links on M40's 24 guard rows at 1, 8 and 32 workers, three
repetitions, the links rotated one place a repetition (`guard_protocol.py manifest floor`). A row's
spread is the sample standard deviation of the logarithms of its three link medians; the floor is the root of the mean
squared spread over rows. This is the floor every M49 guard read is decided against, under #2590's
protocol as fixed by #2662. The rule is not changed after this read.

| Workers | Floor | Widest row | Its spread | Layout-read limit at the floor |
|--:|--:|---|--:|--:|
| 1 | 0.0042 | `babybear/eco-13` | 0.0081 | 1.0270 |
| 8 | 0.0032 | `w59/noon-9` | 0.0062 | 1.0253 |
| 32 | 0.0055 | `w59/mq-full-12-s0` | 0.0117 | 1.0292 |

*Layout-read limit* is `min(1.02 · exp(2 · s · √(2/3)), 1.05)` at the floor alone; a cell's own
spread widens it when larger. At 1 and 8 workers the floor is below M48's (0.0055 and 0.0047) and at 32 it
matches (0.0057). The per-row table is `research/2752-baseline/tables.md` §1.

**Flagged attempts and their re-reads.** Ten of the 648 floor attempts were flagged: nine for a
bench clock 3.0–6.9% off the session median, and one for rest load 4.13. That left eight cells short of
three repetitions holding all three links. `floor-reread` (`f56b779de891`) read those cells on one more
repetition. In it `babybear/eco-12` at 32 workers was flagged on two links for a busy SMT sibling,
and `babybear/katsura-12` at 32 still held only two full repetitions. `floor-reread2` (`3665397c199c`)
read those two cells once more and completed clean. The floor rule has no pass or fail, so reading it
again selects no outcome. Both re-reads were staged and pushed before their attempts. In all, 12 of
678 attempts were flagged, 1.8%.

## 4. The baseline cells

Publication mode, one arm, Z0 with no flag. Rows, records and command lines are M45's, as M48 A and
I read them. Seconds are medians of the engine's `call_ns` over the attempts that completed
unflagged. *M48 I, final tree* is the same cell in [`m48-i-integration.md`](m48-i-integration.md)'s
scored read (`research/2631-integration/scored-s1.md`, the `final` arm at `f68e790b`): another
session, descriptive.

| Row | Workers | Attempts | Median (s) | Range (s) | Largest peak (GiB) | M48 I, final tree (s) |
|---|--:|--:|--:|---|--:|--:|
| held-out bilinear 4×12 s8014, BabyBear | 8 | 9 | 15.148 | 15.114–15.256 | 1.02 | 15.255 |
| held-out bilinear 4×12 s8014, BabyBear | 32 | 9 | 8.972 | 8.911–9.025 | 1.11 | 9.005 |
| MQ-14 s0, BabyBear | 8 | 3 | 39.824 | 39.673–39.841 | 7.38 | 39.9 (panel) |
| bilinear 8×8 s1, BabyBear | 32 | 2 | 451.004 | 450.962–451.045 | 29.21 | 451.586 |
| Poseidon2 AIR chain height 1, basis | 1 / 8 / 32 | 3 / 3 / 3 | 0.220 / 0.176 / 0.177 | | 2.22 | – |
| Poseidon2 AIR chain height 2, basis | 1 / 8 / 32 | 3 / 3 / 3 | 0.712 / 0.627 / 0.626 | | 7.70 | – |
| Poseidon2 AIR chain height 3, basis | 1 / 8 / 32 | 3 / 3 / 3 | 1.530 / 1.366 / 1.352 | | 14.68 | – |
| Poseidon2 AIR chain height 4, basis | 1 / 8 / 32 | 3 / 3 / 3 | 2.770 / 2.510 / 2.462 | | 28.26 | – |

- **Routes and digests.** The bilinear rows and MQ-14 take the signature route; the AIR rows take
  conventional F4 (`Shipping(SparseCubic)`). There is one basis digest a row: `cb899664…` (4×12 s8014),
  `4df03921…` (MQ-14), `b7363eee…` (8×8), and `4e12d9b7…`, `fb8d35ab…`, `3c98edf3…`, `c6e78a0f…`
  for AIR heights 1–4.
- **The 4×12 targets of plan §4, in seconds.** Successful: held-out 4×12 at 32 workers at or under
  **8.613 s** (0.96 of 8.972), in each of two sessions. Strong: at or under **7.626 s** (0.85), or ahead
  of msolve as it ships (7.97 s in M48 I's panel) in both sessions.
- **The AIR bars, at 8 workers.** grobx reads heights 1–4 in 0.108 and 0.293 s (M48 I's panel) and 0.578
  and 1.024 s (§6 here). So within 2× is 0.216, 0.586, 1.156 and 2.048 s, against Z0's 0.176, 0.627,
  1.366 and 2.510 s. To draw level takes 1.63×, 2.14×, 2.36× and 2.45×. A claim is still a paired ratio in
  the scored job; these figures only say where the bar is.
- **A 32-worker cell here is one session.** It sets a target and ranks nothing. One AIR attempt
  (height 1 at 8 workers) was flagged for the bench clock and read once more (`air-reread`), so every
  AIR cell holds three.

## 5. `main` beside Z0, development mode

`main` at `c44997c0` already carries #2642 (the feature scan), #2647 (the coprime stop), #2498
(counters in the pair update) and #2725 (the serial pass's conversions and frees on the team). It
ran on the same cells and command lines, paired with Z0 in one job: three pairs, MQ-14 and 8×8 on
one. This is a development read on the bench lane, so it is descriptive. Eight `main-air` attempts were flagged, leaving two
pairs in six of its cells.

| Row | Workers | `main` ÷ Z0 [95%] | Pairs | Peak, median |
|---|--:|--:|--:|--:|
| held-out 4×12 s8014 | 8 | 0.991 [0.988, 0.994] | 3 | 1.052 |
| held-out 4×12 s8014 | 32 | 0.989 [0.988, 1.001] | 3 | 1.004 |
| MQ-14 | 1 / 8 | 0.998 / 0.994 | 1 / 1 | 1.000 / 1.002 |
| bilinear 8×8 | 32 | 1.004 | 1 | 1.019 |
| AIR chain heights 1–4 | 1, 8, 32 | 0.975–1.018 (12 cells) | 2–3 | 1.000–1.001 |

- **#2725 reads about 1% on held-out 4×12 at 32 workers**, against the census's projection of 0.824 of
  0.12.0, which is 0.932 of Z0. Three development pairs cannot separate 0.989 from 1. S's pinned read (#2757) takes nine pairs
  at 8 and 32 workers, and it starts from this: the projection did not show up here.
- **The AIR chain on `main` is Z0's.** No cell moved by more than 2.5%. C's count
  (#2753) can therefore take Z0 for `main` on that row.
- **The peak of 4×12 at 8 workers is 5% higher on `main`** (1.02 GiB to about 1.07), inside plan
  §4's 1.10 median bound. S's read names it.

## 6. The panel's short grobx cells

M48 I's panel on the final tree (`research/2631-integration/panel-tables.md`) is adopted as the
panel on Z0's source (plan §3 A, owner decision 3). Its grobx cells at 1 and 8 workers that held
fewer than three pairs were read again, Zeebra beside grobx in one job, three pairs a cell, with M48 I's
panel jobs and command lines. The Zeebra arm is Z0's `l0`. To the plan's list this adds bilinear
4×12 s1 at 8 workers (grobx on one pair in M48 I), which the list had left out. *Behind* is an
interval wholly above 1 (plan §4).

| Row | Workers | Zeebra (s) | grobx (s) | Zeebra ÷ grobx [95%] (3 pairs) | Standing | M48 I (1 pair) |
|---|--:|--:|--:|--:|---|--:|
| planted MQ-20, 2³¹ − 1 | 1 | 44.6 | 94.0 | 0.474 [0.473, 0.475] | ahead | 0.480 |
| planted MQ-20, GF(31) | 1 | 46.9 | 53.1 | 0.883 [0.883, 0.883] | ahead | 0.885 |
| MQ-14, BabyBear | 1 | 228.3 | 169.3 | **1.348 [1.338, 1.348]** | **behind** | 1.349 |
| MQ-13, Goldilocks | 1 | 125.0 | 240.9 | 0.519 [0.511, 0.526] | ahead | 0.512 |
| MinRank d=3 q=8, GF(32003) | 1 | 68.0 | 72.6 | 0.937 [0.936, 0.938] | ahead | 0.948 |
| bilinear 4×12 s1, BabyBear | 1 | 73.8 | 445.2 | 0.166 [0.165, 0.166] | ahead | 0.165 |
| bilinear 4×12 s1, BabyBear | 8 | 15.2 | 203.7 | 0.074 [0.074, 0.076] | ahead | 0.074 |
| AIR chain height 3 | 1 | 1.531 | 0.646 | **2.391 [2.340, 2.410]** | **behind** | 2.402 |
| AIR chain height 3 | 8 | 1.372 | 0.578 | **2.376 [2.362, 2.389]** | **behind** | 2.367 |
| AIR chain height 3 | 32 | 1.346 | 0.623 | **2.181 [2.101, 2.216]** | **behind** | 2.199 |
| AIR chain height 4 | 1 | 2.761 | 1.181 | **2.345 [2.314, 2.346]** | **behind** | 2.302 |
| AIR chain height 4 | 8 | 2.511 | 1.024 | **2.454 [2.448, 2.454]** | **behind** | 2.465 |
| AIR chain height 4 | 32 | 2.476 | 1.113 | **2.225 [2.170, 2.322]** | **behind** | 2.308 |

- **Every M48 I one-pair reading holds.** Each new median lies within 3.6% of M48 I's single pair, and no cell
  changes side. MinRank at one worker stays ahead at 0.937 on three pairs, so M48's comparand move
  (grobx from 173 s to 72 s) has settled.
- **The cells grobx wins at 1 and 8 workers now rank with intervals.** MQ-14 at 1 (D, #2756) and AIR
  heights 3 and 4 at 1, 8 and 32 (C). The 32-worker AIR cells here are one session and rank nothing.
- **One basis digest a row** across Zeebra and grobx.
- **Not read:** Poseidon2 R_P = 3 at 8 workers (grobx on one pair in M48 I, Zeebra ahead at 0.621)
  and at one worker (never read). Exceptional's clause (every grobx cell at 1 and 8 on at least
  three pairs) needs it in I; it costs about 0.6 h at 8 workers on three pairs.

## 7. The hour model

Child wall on the P620 in hours, every solver, against plan §2's ceiling of 40 (34 allotted, 6 in
reserve). *Spent* is `tools/bench-job hours` on 2027-01-01 (attempts only; builds are beside the
ledger, not in it). *Still to run* is modelled from this note's process walls, with each candidate taken
at Z0's time.

| Package | Budget | Spent | Still to run | Estimate | What is in it |
|---|--:|--:|--:|--:|---|
| 0 + A | 5 | 4.38 | 0 | 4.38 | floor 1.07 (678 attempts); baseline cells 0.53; `main` 0.78; short cells 2.00 |
| C | 9 | 0 | 3.5 | 3.5 | the count at 1, 8 and 32 with stage clocks and grobx beside it, about 0.6; two builds' development A/Bs and guard screens, about 1.4 each |
| D | 3 | 0.44 | 1.4 | 1.9 | #2756's count 0.44; #2772's dense-band switch: MQ-14 at 1 and 8 on three pairs (0.5) and a guard screen (0.75), plus a re-read |
| S | 4 | 0 | 2.8 | 2.8 | #2757: 4×12 at 8 and 32 on nine pairs 0.15, 8×8 at BabyBear on three pairs 0.75, the guard screen 0.75; #2758's development count 0.1 and, if it builds, its gate read about 1.0 |
| I | 13 | 0 | 11 | 11 | M48 I's 12.95 less bilinear 8×8 at Goldilocks (3.88), plus the grobx cells at 1 and 8 workers on three pairs (short-w1 took 1.55 here) and the AIR chain at 1 and 32 workers |
| **All** | **34** | **4.82** | **18.7** | **23.6** | of a ceiling of 40 |

- **The ceiling is not close.** The largest open line is I's. Its largest new item is the one-worker
  grobx cells on three pairs (about 1.6 h: grobx takes 445 s on 4×12 s1 and 241 s on MQ-13 an attempt).
- **C's projected builds are small beside the reserve.** A third C build draws on the 6 h reserve only if
  the count names it (plan §3 C).

## 8. Not verified

- *Spent* counts `bench-job` attempts only. Builds (1.52 h so far, of which 1.18 are A's) and laptop
  work are beside the ledger.
- `main`'s read is development mode on two or three pairs a cell. The 4×12 reading of #2725 is
  S's to settle on nine pairs.
- Z0's cells agree with M48 I's final tree to within 0.4% on the rows both read, but those are different
  sessions, and no cell here was paired against `f68e790b`.
- The AIR bars mix M48 I's grobx cells (heights 1 and 2) with this note's (heights 3 and 4).
