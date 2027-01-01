# M48 I: the pre-freeze check and the integration read on the final tree (#2631)

**Verdict:** reference: the final tree `f68e790b` passed #2590's guard gate before the freeze and was frozen once. Against Z0 (`v0.12.0`) in two sessions on different days, held-out bilinear 4×12 at 32 workers reads **0.887** and **0.881** on nine pairs each, which misses *Successful*'s 0.85; planted MQ-20 at 2³¹ − 1 at 8 workers reads **0.987**, which misses its 0.80, since P's build was rejected. The Poseidon2 AIR chain's basis is 1.47, 1.60, 1.43 and 1.64 times faster at heights 1–4 at 8 workers and now ahead of msolve as it ships at every height (0.972, 0.630, 0.443, 0.360), which meets *Successful*'s AIR clause; it is 1.61–2.41× behind grobx, within 2× at height 1 only. Bilinear 8×8 reads 0.941 at BabyBear and 0.989 at Goldilocks in both sessions. Every guard cell passes under the protocol before the freeze and every second-session cell but one, which a short layout read leaves due (#2658), every peak is inside its bounds and every row has one digest. On M48 A's standing panel, the final tree's geometric mean against msolve `--signature-f4 0` over M43's workstation rows is 0.957 at 8 workers and 0.801 and 0.808 at 32 in two sessions (Z0: 0.970; 0.855 and 0.915), which meets *Strong*'s and *Exceptional*'s panel clauses. Scored *Minimum*, with the *Exceptional* panel clause met. 12.95 P620 hours.
**Status:** M48 package I, #2631, complete. Pre-freeze check 2026-12-30 13:40–16:45 local; scored session 1 2026-12-30 16:46–21:05; session 2 submitted 2026-12-31 00:00, ran to 05:05; the panel on the final tree 2026-12-31 05:57–09:21, its 32-worker cells again 2027-01-01 00:00–01:14. Released as 0.13.0.
**Measured at:** the final tree `f68e790b2cbbabfb5a6973754d007cd1541f469e` (`main` at #2628's merge, tag `measured/m48-final-tree`), `m34_matrix` SHA-256 `07956ecfaa07ba7179c2c79282842b90f63f242760ec35f7ebbc27c5e062f083` with its relinks `484d4d55…688e` and `a76fcedf…7b2c` (`research/2631-integration/build-final.json`); beside Z0 `8c8b6836a0e582c626f75b365193806cadbd0fe6` (tag `v0.12.0`, `a4b53f90…e387`, relinks `1233e7af…5fad` and `e1c034fb…801c`) from the pinned store, not rebuilt. Every binary is a `--release --locked` build from a `git archive` of its commit into an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, the relinks by `tools/guard_protocol.py build`, with no flag at run time. Comparands: grobx 0.202.2 `4062aef6` through the scored driver `eba286ec…456d`, msolve 0.12.0 `ee8e27aa` as it ships, through `comparand_arm` `7256d4c4…548e` (`559a2b7f`).
**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), CCDs 1–4 reserved (CPUs 8–39), `tools/bench-job` publication mode, unattended under the `zeebra-bench-drain` unit, arms rotated one place a repetition, no retries.
**Records:** [`research/2631-integration/`](../../research/2631-integration/README.md).
**Issue:** #2631; tracker #2632. Plan: [`MILESTONE-PRODUCT-RATE.md`](../MILESTONE-PRODUCT-RATE.md) §4 and §5; the report is its §6. Protocol [§7.5](external-comparison-protocol.md#75-a-comparand-cell-that-moves-between-sessions-2139) and [§7.6](external-comparison-protocol.md#76-a-guard-cell-a-layout-move-is-not-an-engine-regression-2590).

## 1. Declared before any attempt

- **The candidate** is `main` at #2628's merge, `f68e790b`, the first commit with every M48 code
  package merged: P's attribution (#1970, a note) and its rejected build (#2626, reverted), S's
  batch on the team (#2628), W's sparse basis terms (#2522) and N's no-go (#2630, a note). It was
  built once in three links (`tools/guard_protocol.py build --tree final`, 45 minutes under
  `bench-job build-lock` with `quiet-needed` at 1). `main` gained one source change while the
  links were built, #2656 (a univariate kernel, `d5b5a8bd`), which no scored row reaches; it is
  not in the frozen tree and not in 0.13.0.
- **The jobs** are `research/2631-integration/plan.py` (the scored cells), `panel.py` (the panel
  on the final tree) and the protocol's own manifests for the guards, each committed and pushed
  before its first attempt. Rows, records and command lines are the ones M48 A read Z0 with.
- **Pairs.** Planted MQ-20 at 2³¹ − 1 and the held-out 4×12 nine a cell a session; the AIR chain's
  basis nine against Z0 and nine beside the comparands; 8×8 at BabyBear and at Goldilocks three a
  session (plan §3: a long row is read at three pairs a session); the guards under #2590's
  protocol. A 32-worker cell is read again in a second session submitted on a later local day.
- **The floor** is M48 A's publication floor (0.0055, 0.0047 and 0.0057 at 1, 8 and 32 workers,
  M48 A's baseline note §3, `docs/research/m48-a-baseline.md` on draft PR #2636), copied as `floor-z0.json`.

## 2. The pre-freeze check

One screen of the 24 guard rows at 1, 8 and 32 workers with the scored rows' peaks added
(`1313111f4d09`), the layout read declared for `babybear/mq-full-11-s0` at 8 and 32 workers
(`cc56d54b5b05`; #2628's development reads had it at 1.024 and 1.028), and one pair of 8×8 at
BabyBear for its peak (`c039e91441cb`). The screen left two more cells due and six cells short of
three clean pairs after flagged attempts; each was read once more (`043d0706adf6`,
`d26a0185c609`, and one repetition each for the two layout reads that a flag left at seven and
eight, `59d1ac8bea1b` and `2cce5618c699`). 2026-12-30, 13:40 to 16:45 local, 2.30 hours of child
wall.

**`guard_protocol.py gate` exits 0** (`research/2631-integration/gate.md`):

| Workers | Cells | Pass on the screen | Layout read | Set: geometric mean (bar 1.01) | Default links, range |
|--:|--:|--:|--:|--:|--:|
| 1 | 24 | 22 | 2, both layout moves | 0.999 | 0.990–1.022 |
| 8 | 24 | 23 | 1, pass | 0.968 | 0.895–1.016 |
| 32 | 24 | 23 | 1, pass | 0.968 | 0.893–1.009 |

| Cell | Workers | Default links (pairs) | Layout-averaged *E* [95%] | Spread | Limit | Outcome |
|---|--:|--:|--:|--:|--:|---|
| `babybear/mq-full-11-s0`, declared | 8 | 1.016 (12) | 1.008 [1.006, 1.015] | 0.0092 | 1.035 | pass |
| `babybear/mq-full-11-s0`, declared | 32 | 1.009 (13) | 1.012 [1.005, 1.017] | 0.0057 | 1.030 | pass |
| `babybear/gen-chandrasekhar-h-14` | 1 | 1.022 (12) | 1.005 [1.003, 1.017] | 0.0090 | 1.035 | layout move |
| `babybear/katsura-12` | 1 | 1.022 (13) | 1.007 [1.004, 1.021] | 0.0081 | 1.034 | layout move |

- **The cell #2628 left due passes.** Averaged over three links of each tree it reads 1.008 at 8
  workers and 1.012 at 32, under the bar of 1.02 without the floor's widening.
- **Two one-worker cells were over on the default links and are layout moves.** Both read
  1.022 on the release links and 1.005 and 1.007 over the links, a move of the layout and not of
  the engine by the protocol's rule.
- 49 of the 72 cells read at or under Z0 on the default links, and the set means at 8 and 32
  workers are both 0.968.
- **The `katsura-13@babybear` cell at 8 workers**, which M48 A passed 0.0003 under the bar
  against `v0.11.0`, reads 0.900 of Z0 here, on three pairs.
- One basis digest a row across every arm and link.

The peaks of the scored rows on the candidate, three pairs each and one for 8×8:

| Row | Workers | Final ÷ Z0, clock | Peak ratio, median / worst pair | Largest peak, Z0 / final (GiB) |
|---|--:|--:|--:|--:|
| planted MQ-20, 2³¹ − 1 | 8 | 0.986 | 0.991 / 0.992 | 1.01 / 1.00 |
| planted MQ-20, 2³¹ − 1 | 32 | 0.923 (2) | 0.993 / 1.008 | 1.18 / 1.19 |
| held-out bilinear 4×12 | 8 | 0.935 | 0.821 / 0.850 | 1.21 / 1.01 |
| held-out bilinear 4×12 | 32 | 0.880 | 0.855 / 0.855 | 1.30 / 1.11 |
| AIR chain heights 1–4 | 8 | 0.615–0.703 | 0.893–1.000 / 0.893–1.000 | 31.63 / 28.26 at height 4 |
| bilinear 8×8, BabyBear | 32 | 0.939 (1) | 1.042 | 27.82 / 28.99 |

Every peak is inside the plan's bounds (median at most 1.10, no pair above 1.25), so the
candidate was frozen: tag `measured/m48-final-tree`, binary `07956ecf…f083` in the pinned store.

## 3. The scored cells, against Z0

Final ÷ Z0 is the median of the paired `call_ns` ratio inside one job, with its 95% bootstrap
interval (`research/2631-integration/scored-s1.md`, `scored-s2.md`).

| Cell | Workers | Session | Pairs | Z0 (s) | Final (s) | Final ÷ Z0 [95%] | Pairs' range | Peak ratio, median / worst | Bar |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| planted MQ-20, 2³¹ − 1 | 8 | 1 | 9 | 6.792 | 6.709 | **0.987** [0.984, 0.991] | 0.983–0.991 | 0.991 / 0.995 | 0.80: **missed** |
| planted MQ-20, 2³¹ − 1 | 32 | 1 | 9 | 3.080 | 2.888 | 0.955 [0.914, 0.983] | 0.908–0.992 | 1.006 / 1.015 | none |
| | 32 | 2 | 9 | 3.090 | 2.942 | 0.958 [0.937, 0.987] | 0.906–0.997 | 1.000 / 1.010 | none |
| held-out bilinear 4×12 s8014, BabyBear | 8 | 1 | 9 | 16.210 | 15.255 | 0.941 [0.939, 0.945] | 0.939–0.945 | 0.822 / 0.857 | none |
| held-out bilinear 4×12 s8014, BabyBear | 32 | 1 | 9 | 10.150 | 9.005 | **0.887** [0.884, 0.890] | 0.883–0.891 | 0.865 / 0.872 | 0.85: **missed** |
| | 32 | 2 | 9 | 10.159 | 8.951 | **0.881** [0.873, 0.884] | 0.837–0.890 | 0.867 / 0.871 | 0.85: **missed** |
| bilinear 8×8 s1, BabyBear | 32 | 1 | 3 | 479.84 | 451.59 | 0.941 [0.936, 0.943] | 0.936–0.943 | 1.048 / 1.048 | must not regress: held |
| | 32 | 2 | 3 | 483.11 | 454.50 | 0.941 [0.936, 0.945] | 0.936–0.945 | 1.047 / 1.050 | must not regress: held |
| bilinear 8×8 s1, Goldilocks | 32 | 1 | 3 | 1,142.9 | 1,127.9 | 0.989 [0.984, 0.991] | 0.984–0.991 | 0.939 / 0.940 | none |
| | 32 | 2 | 3 | 1,145.0 | 1,127.2 | 0.989 [0.981, 0.989] | 0.981–0.989 | 0.911 / 0.945 | none |

Session 1 is 2026-12-30, 16:46 to 21:05 local (EST); session 2 was submitted on 2026-12-31 at
00:00 and ran from 00:00 to 05:05, beside M48 A's panel jobs, which the drain ran between them. Every cell has one basis digest across both arms and
both sessions.

- **Planted MQ-20 at 2³¹ − 1 at 8 workers reads 0.987**, nine pairs, 6.79 s to 6.71 s. No M48
  package changed its route's kernel: P's build (#2626) was a measured rejection and reverted, so
  the plan's 0.80 is missed by the margin P projected and did not land.
- **The held-out 4×12 at 32 workers reads 0.887 in session 1 and 0.881 in session 2**, against the 0.85 of
  *Successful*: S's batch on the team (#2628) took it from 10.15 s to 9.0 s, the 0.880 its
  development read gave, and the census's projection (0.868) was not reached.
- **8×8 at BabyBear reads 0.941 in both sessions** and **at Goldilocks 0.989 in both**, three
  pairs a session; neither regresses, which is S's must-not clause. Peaks: 1.048 at BabyBear (29.2 GiB against 27.8) and
  0.94 at Goldilocks, inside both bounds.
- **T32 ÷ T8 on the held-out row** is 0.590 on the final tree and 0.626 on Z0 in session 1.
- **Flagged attempts and their re-reads.** MQ-20 at 32 workers had two attempts flagged on the
  bench clock in session 1 and was read once more on two pairs (`e766b6e0bbea`). In session 2 five
  of its repetitions and one of 4×12's lost an attempt to the bench clock or a busy SMT sibling;
  each cell was read once more (`38203948705b`, `e706eceaa76e`), so every cell holds nine pairs.
- **The two sessions rank every 32-worker cell the same way**, and no cell is unstable in
  protocol §7.5's sense: the medians of a cell differ by at most 0.006 between sessions.

## 4. The AIR chain's basis at 8 workers

Nine pairs a row against Z0 (`84d7a4c0efbc`), and the final tree beside grobx 0.202.2 and msolve
0.12.0 as it ships on nine to ten repetitions (`4c39e59cd7a9`, which stopped on its aggregate wall
at 95 of 108 attempts, and `fc973338cb9a`, its last two repetitions):

| Height | Z0 (s) | Final (s) | Final ÷ Z0 [95%] | Peak ratio, median | grobx (s) | Final ÷ grobx | msolve (s) | Final ÷ msolve |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| 1 | 0.258 | 0.175 | 0.678 [0.676, 0.682] | 0.964 | 0.109 | 1.612 [1.584, 1.643] | 0.180 | **0.972** [0.968, 0.973] |
| 2 | 1.010 | 0.631 | 0.624 [0.618, 0.628] | 0.921 | 0.301 | 2.106 [2.085, 2.137] | 1.000 | **0.630** [0.627, 0.636] |
| 3 | 1.950 | 1.366 | 0.701 [0.694, 0.709] | 1.000 | 0.583 | 2.339 [2.327, 2.348] | 3.075 | 0.443 [0.441, 0.446] |
| 4 | 4.122 | 2.513 | 0.610 [0.608, 0.617] | 0.893 | 1.044 | 2.407 [2.379, 2.442] | 6.960 | 0.360 [0.356, 0.362] |

- **W's sparse basis terms hold on the scored read**: 1.47, 1.60, 1.43 and 1.64 times faster at
  heights 1–4 (#2522's development reads 1.49, 1.60, 1.47 and 1.68), with the digest unchanged and
  the peak at 0.89–1.00 of Z0. This read covers the post-A/B fix for terms that outgrow the
  sparse form, which #2522 did not measure again.
- **Zeebra is now ahead of msolve as it ships at every height**, by 3% at height 1 (it was
  behind by 1.43 on M46's final tree) and by 1.6–2.8× at heights 2–4.
- **grobx still leads at every height**: within 2× at height 1 (1.61) and 2.1–2.4× behind at
  heights 2–4, where the tracker's line (#1925) is 2×.
- Zeebra and grobx return one `reduced-basis-v1` digest on every row; msolve reports a basis of
  the same size.

## 5. Guards and memory

The guards are §2's pre-freeze read, on the frozen binary. The 32-worker screen was read again in session 2
(`48080f12c1fe`, with its re-reads `7533f8b5fdf3`, `a069d3d44d91` and `795f5142192e`;
`research/2631-integration/gate-s2.md`, by `gate` as fixed in #2662): `gate` exits 2, the set **due** on one cell; the other 23 cells pass or are layout moves.

| Cell at 32 workers, session 2 | Default links (pairs) | Layout-averaged *E* [95%] | Limit | Outcome |
|---|--:|--:|--:|---|
| `babybear/mq-full-11-s0` | 1.021 (12) | 1.012 [1.006, 1.020] | 1.030 | layout move |
| `babybear/mq-full-12-s0` | 1.016 (12) | 1.007 [0.998, 1.017] | 1.033 | pass |
| `babybear/noon-9` | 1.002 (12) | 1.004 [0.993, 1.011] | 1.030 | pass |
| `w59/mq-full-12-s0` | 1.006 (12) | 1.003 on eight repetitions | – | **due**: 8 of 9 layout repetitions |

`w59/mq-full-12-s0`'s layout read lost one repetition to a busy SMT sibling and its one re-read
lost it again, so it holds eight full repetitions. This is the case of #2658, which M48 A filed when
`gate` passed `eco-13@w59` on its default links while that cell's layout read was short: before
#2662, `gate` decided this cell the same way, on its pooled default links (1.006, pass), and exited
0 with a set mean of 0.970. As fixed, it keeps the cell `due`, and the protocol's one re-read is
spent, so the second session's guard set is reported as due on this cell and not as a pass. Over
its eight full repetitions *E* is 1.003. The freeze's gate (§2) is unchanged by the fix: re-run
with #2662's `gate` it still exits 0 with the same table. `babybear/mq-full-11-s0` reads 1.012
averaged over the links in both sessions; its default links read 1.009 and 1.021.

Memory: no scored pair is above 1.25 and every median is at or under 1.05 (largest, 8×8 at
BabyBear at 32 workers, 1.048 with 29.2 GiB against 27.8). The held-out 4×12 peak falls to 0.82–0.87
of Z0 and the AIR chain's to 0.89–1.00.

## 6. The standing panel on the final tree

M48 A's panel (`research/2625-panel`, [`m48-a-panel.md`](m48-a-panel.md)) read again with the
final tree in Zeebra's arm and nothing else changed: the same ten jobs, rows, limits and comparand
binaries (`research/2631-integration/panel.py`), session 1 on 2026-12-31 from 05:57 to 09:21
(340 attempts, 1 flagged, 2.83 h), session 2 of every 32-worker cell submitted on 2027-01-01 at
00:00 and run from 00:00 to 01:14 (137 attempts, 1 flagged, 0.86 h). `panel_tables.py` writes `panel-tables.md`, which sets each cell beside Z0's.

Geometric mean of Zeebra ÷ comparand over M43's eight workstation rows, the set A's verdict and
M45 §2.1 use, on the cells both panels hold:

| Comparand | Workers | Cells | Final, session 1 | Z0, session 1 | Change | Final, session 2 | Z0, session 2 |
|---|--:|--:|--:|--:|--:|--:|--:|
| grobx | 1 | 7 | 0.633 | 0.555 | 1.14 | – | – |
| grobx | 8 | 8 | 0.535 | 0.546 | 0.98 | – | – |
| grobx | 32 | 8 | 0.158 | 0.164 | 0.97 | 0.157 | 0.165 |
| msolve | 1 | 5 | 0.839 | 0.829 | 1.01 | – | – |
| msolve | 8 | 6 | 0.429 | 0.437 | 0.98 | – | – |
| msolve | 32 | 6 | 0.323 | 0.338 | 0.96 | 0.326 | 0.345 |
| msolve-f4 | 1 | 5 | 1.211 | 1.198 | 1.01 | – | – |
| **msolve-f4** | **8** | 6 | **0.957** | 0.970 | 0.99 | – | – |
| **msolve-f4** | **32** | 6 | **0.801** | 0.855 | 0.94 | **0.808** | 0.915 |

With the AIR chain added (ten cells), the msolve-f4 means are 1.502, 1.294 and 0.824 at 1, 8 and
32 workers, against Z0's 1.915, 1.545 and 1.037: the AIR work moves the all-rows means and not the
workstation ones.

- **The workstation rows barely move**, as the scored cells said: no package changed planted MQ or
  the small rows. The one-worker grobx mean's 1.14 is one cell, MinRank at one worker, where
  grobx's single run took 72.4 s against 173.0 s in A's panel while Zeebra's took 68.6 s and 67.5 s;
  a comparand's one-pair cell moving, not Zeebra.
- **The AIR chain moves** against every arm at every worker count: against msolve as it ships at
  8 workers 0.97, 0.63, 0.45 and 0.36 at heights 1–4 (Z0: 1.44, 1.02, 0.63, 0.59).
- **Every cell has one basis digest** across arms; no Zeebra attempt stopped. msolve refuses the
  Goldilocks rows, as in every panel.

**Every 32-worker cell in two sessions** (`panel-tables.md` §4, protocol 7.5 rule 3). Against grobx
8 cells are ahead and 4 behind (the four AIR heights, 1.43–2.31); against msolve as it ships 9
ahead and 1 behind (bilinear 4×12, 1.12, where Z0 read 1.29); against msolve `--signature-f4 0`
5 ahead, 4 behind (planted MQ-20 at GF(31) and its held-out seed, bilinear 4×12, AIR height 2) and
1 unstable (AIR height 4, one pair a session, 1.27 and 0.85). Z0's panel had two msolve-f4 cells
unstable; planted MQ-20 at 2³¹ − 1, one of them, now reads ahead in both sessions.

## 7. Tier clauses

Plan §4 asks for each tier's evidence "on the no-flag final tree with the guard gate passing".
The gate passed before the freeze (§2); in session 2 the 32-worker guards are due on one cell whose layout read is short (§5, #2658).

| Tier | Clause | Bar | Read | Result |
|---|---|---|---|---|
| Minimum | the panel on 0.12.0, both sessions of every 32-worker cell, its means | published | [`m48-a-panel.md`](m48-a-panel.md) (#2625, PR #2636, merged as `3debe439`) | met |
| Minimum | #1970's attribution and S's census with each candidate's projected saving | published | [`1970-product-attribution.md`](1970-product-attribution.md), [`m48-s-census.md`](m48-s-census.md) | met |
| Minimum | the guard protocol merged and used | | #2590 (PR #2640); this read's gate | met |
| Minimum | no scored read beside a compile or another timing | | no attempt of any job here recorded a compiler; every timing went through `bench-job` | met |
| Successful | planted MQ-20 at 2³¹ − 1 at 8 workers, nine pairs | ≤ 0.80 | 0.987 [0.984, 0.991] | **missed** |
| Successful | held-out 4×12 at 32 workers, nine pairs in each of two sessions | ≤ 0.85 | 0.887 and 0.881 | **missed** |
| Successful | AIR heights 1 and 2 at 8 workers not behind msolve as it ships | ≤ 1 | 0.972 and 0.630 | met |
| Strong | the panel's mean against msolve `--signature-f4 0` at 8 and at 32 workers, final tree | ≤ 1.15 | 0.957 at 8; 0.801 and 0.808 at 32 (§6) | met |
| Strong | AIR heights 1–4 within 2× of grobx at 8 workers | ≤ 2 | 1.61, 2.11, 2.34, 2.41 | **missed** |
| Strong | held-out 4×12 at 32 workers | ≤ 0.75 | 0.887 and 0.881 | **missed** |
| Exceptional | bilinear 9×9 inside 4 h, or the panel's mean against msolve `--signature-f4 0` at 32 workers | ≤ 1.0 | 9×9: N's no-go; the panel: 0.801 and 0.808 at 32 (§6) | met, on the panel clause |

**Scored: Minimum.** The targets are reported independently (plan §4). *Successful* is missed on
two of its three clauses: P's build was rejected, and S's batch on the team took the held-out 4×12
call 11–12% where the bar asked for 15%. Of *Strong*'s clauses the panel's is met (0.957 at 8
workers; 0.801 and 0.808 at 32) and the other two are missed. *Exceptional*'s panel clause is met:
the 32-worker mean against msolve `--signature-f4 0` is 0.801 and 0.808 in the two sessions, on
M43's workstation rows, and 0.824 and 0.836 with the AIR chain added. On Z0 that mean already read
0.855 and 0.915 (M48 A), so the clause is met by the standing the milestone started from, moved a
further 6–12% by this milestone's work.

## 8. Hours

Child wall of this read, publication mode (`tables.py ledger`), against I's 14 hours:

| Stage | Jobs | Child wall (s) | Hours |
|---|---|--:|--:|
| Pre-freeze check | `1313111f4d09`, `cc56d54b5b05`, `c039e91441cb`, `043d0706adf6`, `d26a0185c609`, `59d1ac8bea1b`, `2cce5618c699` | 8,268 | 2.30 |
| Session 1 | `41d212de4348`, `e766b6e0bbea`, `84d7a4c0efbc`, `4c39e59cd7a9`, `fc973338cb9a`, `55b6c7ae29ee`, `6880986848db` | 14,028 | 3.90 |
| Session 2 | `316251fc2043`, `38203948705b`, `e706eceaa76e`, `48080f12c1fe`, `7533f8b5fdf3`, `a069d3d44d91`, `795f5142192e`, `068e33e72239`, `613db4dac99d` | 11,025 | 3.06 |
| The panel on the final tree, session 1 | `ebc3fb765508`, `a304518d6941`, `0739ec8e5ffb`, `0d2733243ea5`, `aaea9aa66f6b`, `9e078c9f17d2`, `04a43db8ca54`, `6b2d956c7a03`, `a64caba14dea`, `68baf7014702` | 10,173 | 2.83 |
| The panel on the final tree, session 2 | `db3fb3c4de6d`, `251afdc80994`, `d704b5a9f682`, `d1b3c7af0ac7`, `a95388ed8fc4` | 3,108 | 0.86 |
| **This read** | | **46,602** | **12.95** |

Builds (45 minutes for the three links, about 25 minutes for the release checks) are not
counted. 8×8 at Goldilocks is 3.88 of the 12.95.

## 9. Changed after staging

Every job below was written, committed and pushed before its first attempt
(`research/2631-integration/README.md`, *Changed after staging*).

- **The pre-freeze check is four jobs, not one**, plus its re-reads: `bench-job` takes one
  repetition count a job, so the screen with the scored rows' peaks (three), the declared layout
  read (nine) and 8×8's peak (one pair) were three submissions.
- **Re-reads**: six short screen cells; the two cells the screen left due; two layout reads a
  flag left at seven and eight repetitions (the `gate` fallback of #2658 had called one of them
  `pass` on its pooled default links; the guide's rule, which keeps it `due`, was followed);
  MQ-20 at 32 workers in session 1; MQ-20 and 4×12 at 32 workers in session 2; the 32-worker
  guards' second session's short and due cells.
- **`air-comparands` stopped on its aggregate wall** at 95 of 108 attempts: `bench-job` refuses an
  attempt when the child wall spent plus one attempt cap (2,070 s) would pass the job's budget,
  and the declared estimate did not cover the cap. `air-comparands-rest` read its last two
  repetitions with the same arms, so each cell holds nine or ten.
- **`guards-s2`**, declared after the freeze and before session 2: the 32-worker guard screen on a
  second day, as M46 read its 32-worker guards. It is reported as a disclosure; the gate that
  froze the tree is §2's.
- **Goldilocks 8×8 at three pairs a session** and **BabyBear 8×8 at three** (M46 read five), the
  plan's long-row rule.

## 10. Not read

- `main` past the freeze (#2656) is not measured here.
- The flags of this read's 32-worker attempts were mostly a busy SMT sibling (CPUs 96 and 97) or a
  bench clock 3–5% off the session median; what loaded the siblings was not traced.
