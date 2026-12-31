# M48 I: the pre-freeze check and the integration read on the final tree (#2631)

**Verdict:** VERDICT
**Status:** STATUS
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
  [`m48-a-baseline.md`](m48-a-baseline.md) §3), copied as `floor-z0.json`.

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
