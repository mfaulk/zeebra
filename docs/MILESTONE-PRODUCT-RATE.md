# M48 — Product Rate

**Status:** planned 2026-12-29; integration read on the final tree 2026-12-30 to 2027-01-01 (§6); released as 0.13.0. Tracker [#2632](https://github.com/mfaulk/zeebra/issues/2632).

**Measured at:** `fdc3dc22` (M46's final tree, released as 0.12.0) beside Z0 `4d6333ae`
(`v0.11.0`) for the [M46 integration read](MILESTONE-WORKING-CORES.md#6-integration-report-2460),
the [cascade census](research/m46-c-census.md) and the
[product counts against msolve](research/m46-f-msolve-f4-products.md); `1d0cf1e0` (M45's final
tree) for the [standing panel](research/m45-l-panel.md). grobx 0.202.2 `4062aef6`, msolve 0.12.0
`ee8e27aa`. Every measurement quoted below comes from those documents, and the M48 figures here
are targets and budgets.

## 1. Objective

Find out where the standing is after 0.12.0, and close the gap that M46 named and did not touch:
**a conventional F4 that does as many coefficient products a second as msolve's, a bilinear 4×12
call that is not held by one thread, and a small wide call without its fixed costs.**

M46 scored Minimum with one guard cell over its bar. What it measured points at four places:

| M46 observation | Decision for M48 |
|---|---|
| msolve 0.12.0's conventional F4 does not do fewer coefficient products than Zeebra (0.94× on planted MQ-20, 0.62× on bilinear 4×12) and leads by 1.5–4.0×. It does 2.4–2.7× Zeebra's products a second on planted MQ-20 at 2³¹ − 1 and 2.5× rising to 5.4× at 32 workers on bilinear 4×12. The counts could not say why. | Attribute the clock by stage and per product, then one build (P). |
| Held-out bilinear 4×12 at 32 workers reads 0.886 of 0.11.0 in both sessions against a bar of 0.80; M45 missed its bar on the same row. The cascade is flat at 4.6 s from 8 to 32 workers and one thread holds 3.98 s of the call at 32. | Count what that thread holds before setting another target (S). |
| The AIR chain's basis is 2.35–2.71× faster at 8 workers and still 2.4–4.0× behind grobx. Against msolve as it ships it is behind at height 1 (1.433), level at height 2 and ahead at heights 3 and 4: the smaller the row, the worse the ratio. | A sparse term for basis elements, and the fixed costs of a small wide call (W). |
| Bilinear 8×8 at BabyBear went from 813.5 s to 481.6 s at 32 workers. Bilinear 9×9 was last modelled at 13–16 h. | Re-project 9×9 before spending four hours on it (N). |
| The standing panel is M45's. Six rule-gated defaults, the second lane and the wide-ring changes are not in it; only the AIR rows were re-read against the comparands. | Re-read the panel on 0.12.0 first (A). Its means are the denominators of the upper tiers. |
| Two freezes turned on a guard cell 0.1–0.4% over a 2% bar, on two different rows, with no attributable cause; the first frozen tree's session cost 9.06 hours and scored nothing. Three development runs overlapped one publication job. | A guard protocol and a pre-freeze check, before any scored read (Phase 0, I). |

## 2. Work and budget

**Phase 0.** Before any scored read: the guard protocol of
[#2590](https://github.com/mfaulk/zeebra/issues/2590) is merged and the baseline's guards are read
with it; the default research set runs again
([#2621](https://github.com/mfaulk/zeebra/issues/2621)); the test harness's compile memory keeps
its margin on the CI runner ([#2167](https://github.com/mfaulk/zeebra/issues/2167)). Every timing
in M48, development figures included, goes through `tools/bench-job`: an agent takes no timing
with a bare `taskset`, and checks `tools/bench-job quiet-needed` before each compile. Laptop work
in P, S and W starts immediately.

| Package | Priority | P620 hours | Laptop development | P620 validation |
|---|---|---:|---|---|
| 0 + A · Guard protocol, baseline, the panel on 0.12.0 | P0 | 8 | [#2590](https://github.com/mfaulk/zeebra/issues/2590), [#2621](https://github.com/mfaulk/zeebra/issues/2621), [#2167](https://github.com/mfaulk/zeebra/issues/2167) | [#2624](https://github.com/mfaulk/zeebra/issues/2624), [#2625](https://github.com/mfaulk/zeebra/issues/2625) |
| P · Products a second in conventional F4 | P0 | 12 | [#1970](https://github.com/mfaulk/zeebra/issues/1970) | [#1970](https://github.com/mfaulk/zeebra/issues/1970), then [#2626](https://github.com/mfaulk/zeebra/issues/2626) |
| S · The serial remainder of bilinear 4×12 | P0 | 8 | [#2627](https://github.com/mfaulk/zeebra/issues/2627) | [#2627](https://github.com/mfaulk/zeebra/issues/2627), then [#2628](https://github.com/mfaulk/zeebra/issues/2628) |
| W · Wide terms and small wide calls | P1 | 8 | [#2522](https://github.com/mfaulk/zeebra/issues/2522), [#2629](https://github.com/mfaulk/zeebra/issues/2629) | the same two |
| N · A projection for bilinear 9×9 | P1 | 2 | — | [#2630](https://github.com/mfaulk/zeebra/issues/2630) |
| I · Pre-freeze check, integration, release 0.13.0 | P0 | 14 | — | [#2631](https://github.com/mfaulk/zeebra/issues/2631) |

The packages sum to 52 hours under a ceiling of 60 P620 child-wall hours across all solvers;
eight are held in reserve, and a go in N draws its four-hour attempt from them (M46 used about
38.5 of 60). Return unused time to P. A is first. P's attribution, S's census, W and N depend on
nothing but A. Each build waits on its count. I closes the measured tree.

## 3. Experiments and decisions

### A · Guard protocol, baseline and the panel

Z0 is the 0.12.0 tree, tag `v0.12.0`, built once and put in the pinned store
([#2624](https://github.com/mfaulk/zeebra/issues/2624)). The comparand pins stay at grobx 0.202.2
and msolve 0.12.0 unless a stable release has moved; a bump is recorded before any cell is
allocated. The guards are read under #2590's protocol, and `katsura-13@babybear` at 8 workers,
the cell M46 left at 1.0204, is re-read against `v0.11.0` as that issue asks.

Then the standing panel is read again on Z0 against grobx, msolve as it ships and msolve
`--signature-f4 0` at 1, 8 and 32 workers ([#2625](https://github.com/mfaulk/zeebra/issues/2625)),
every 32-worker cell in two sessions on different days and the AIR rows included. Its geometric
means against each arm are published beside M45's. No scored read starts before #2590 is merged.

### P · Products a second in conventional F4

**Attribution ([#1970](https://github.com/mfaulk/zeebra/issues/1970)).** On planted MQ-20 at
2³¹ − 1 and at GF(31), and on bilinear 4×12 at BabyBear, at 1, 8 and 32 workers: the call's clock
by stage, nanoseconds and cycles a coefficient product in the elimination kernel, and the share of
each batch that is not products (the symbolic step, row assembly, sorting, allocation). msolve
0.12.0 `--signature-f4 0` is profiled on the same rows with the method of
[`msolve-012-work.md`](research/msolve-012-work.md), so that each Zeebra stage has a figure beside
it. The note ranks the candidates by what each would return on the planted MQ-20 call at 8
workers.

**One build ([#2626](https://github.com/mfaulk/zeebra/issues/2626)), chosen by the attribution.**
If the kernel's inner loop is the gap, the build is in the kernel: the reduction form, the
accumulator's width, the vector width. If the gap is outside the products, it is in the stage that
holds it. If it opens only at 32 workers, it is what the added workers wait on. The build proceeds
only at a projection of 1.25× or more on the planted MQ-20 call at 8 workers; otherwise the table
is the result. Bases are identical by digest. The rejections of the row cache, linear
substitution, the hand-over probe and
[`2149-elimination-reuse.md`](research/2149-elimination-reuse.md) stand.

### S · The serial remainder of bilinear 4×12

**Census ([#2627](https://github.com/mfaulk/zeebra/issues/2627)).** A stage and per-thread split
of the held-out call and one more seed at 8 and 32 workers on the 0.12.0 tree: wall with exactly
one thread running, by stage, and for each stage over 5% of the call the dependency that keeps it
serial with a projected saving if it ran on the team.

**One build ([#2628](https://github.com/mfaulk/zeebra/issues/2628)), only if the census projects
the held-out call at 32 workers at or below 0.90 of Z0.** Otherwise the 4×12 clause is reported as
out of reach with the reason, and no third target is set on this row. Bilinear 8×8 must not
regress.

### W · Wide terms and small wide calls

A sparse term for basis elements ([#2522](https://github.com/mfaulk/zeebra/issues/2522)): a term
of a wide ring is carried, copied and hashed at the ring's width for about three nonzero
exponents, and `memmove` of full-width terms is 24% of the call's cycles at height 2. Beside it,
the fixed costs of a small call ([#2629](https://github.com/mfaulk/zeebra/issues/2629)): a split
of heights 1 and 2 into setup, the batches and finishing, against msolve's wall. Narrow rings must
not pay: Katsura-7, Cyclic-5, planted MQ-20 and the guards stay inside the guard protocol's bar.
The tracker's line is the AIR chain within 2× of grobx
([#1925](https://github.com/mfaulk/zeebra/issues/1925)).

### N · A projection for bilinear 9×9

[#2630](https://github.com/mfaulk/zeebra/issues/2630) re-runs M44's model of the 9×9 call with
the second lane's rate, measured on 8×8's batches of the same degrees, and checks it with one
probe to the end of degree 9. A four-hour attempt is scheduled only if the corrected model
projects completion inside 3.5 h and a peak under 400 GiB.
[#2137](https://github.com/mfaulk/zeebra/issues/2137) stays open either way.

### Scope decisions

- **No four-hour attempt on bilinear 9×9 or Poseidon2 R_P = 4** without N's go.
  [#2136](https://github.com/mfaulk/zeebra/issues/2136) stays open and unscheduled.
- **One build a package.** P and S each build one change, chosen by a count published first, as
  C did in M46.
- **32 workers stays the primary count**, and a 32-worker ranking is published only from two
  sessions on different days (protocol §7.5). A long row is read at three pairs a session.
- **Freeze once.** The final tree passes I's pre-freeze check before it is frozen.
- **The dispatch question of [#2530](https://github.com/mfaulk/zeebra/issues/2530)** (which rule
  holds the sparse bilinear shape at 8 to 16 workers) is read in the panel and decided only if
  the panel shows it on a standing row.
- The resultant route (M47) and the wider algebra API
  ([#2345](https://github.com/mfaulk/zeebra/issues/2345)) continue on the laptop track and are not
  scored here.
- Deferred: GF(2) and GF(256) kernels (#2259, #2363), block Wiedemann (#1964), off-shape
  conversion (#1967), the workspace split (#1302), moving the records (#1301).

## 4. Adoption and scoring

Carry forward [M46 §4](MILESTONE-WORKING-CORES.md#4-adoption-and-scoring): no completed rung
regressing to a stop, median paired peak ratio ≤ 1.10 with every attempt ≤ 1.25, one basis digest
a row, verified points only, nine clean pairs on a held-out row for a speed claim, a target stated
as a time against Z0 at the same worker count. Two changes:

- **The guard gate is #2590's protocol**
  ([section 7.6](research/external-comparison-protocol.md#76-a-guard-cell-a-layout-move-is-not-an-engine-regression-2590),
  decided by `tools/guard_protocol.py gate`), fixed before Z0's guards are read and not changed
  afterwards. A cell that fails it fails; a cell is not re-read until it passes.
- **A tree is frozen once**, after the pre-freeze check of
  [#2631](https://github.com/mfaulk/zeebra/issues/2631).

Targets are reported independently, and a package can close with a measured rejection.

| Tier | Required evidence, on the no-flag final tree with the guard gate passing |
|---|---|
| Minimum | The panel on 0.12.0 is published with both sessions of every 32-worker cell and its means. #1970's attribution and S's census are published with each candidate's projected saving. The guard protocol is merged and used. No scored read was taken beside a compile or another timing. |
| Successful | Planted MQ-20 at 2³¹ − 1 at 8 workers ≤ 0.80 of Z0, nine pairs. Held-out bilinear 4×12 at 32 workers ≤ 0.85 of Z0, nine pairs in each of two sessions. AIR chain basis heights 1 and 2 at 8 workers not behind msolve as it ships. |
| Strong | The panel's geometric mean against msolve `--signature-f4 0` is at or below 1.15 at 8 and at 32 workers. AIR chain basis heights 1–4 within 2× of grobx at 8 workers. Held-out bilinear 4×12 at 32 workers ≤ 0.75 of Z0. |
| Exceptional | Bilinear 9×9 at BabyBear completes inside 4 h at 32 workers, or the panel's geometric mean against msolve `--signature-f4 0` is at or below 1.0 at 32 workers. |

## 5. Integration report

[#2631](https://github.com/mfaulk/zeebra/issues/2631) will append the frozen revisions and pins,
the panel on Z0 and on the final tree, P's attribution and what was built from it, S's census and
what was built, W's gains, N's projection, the guards and memory results, both sessions of every
32-worker ranking, each tier clause, the budget ledger and the deviations. It rewrites the
standing paragraph of the [status page](guide/status.md), regenerates the research index, tags
the measured commits and releases 0.13.0.

## 6. Integration report (#2631)

**Measured at:** the final tree `f68e790b2cbbabfb5a6973754d007cd1541f469e` (tag `measured/m48-final-tree`, `m34_matrix` SHA-256 `07956ecfaa07ba7179c2c79282842b90f63f242760ec35f7ebbc27c5e062f083`) beside Z0 `8c8b6836a0e582c626f75b365193806cadbd0fe6` (tag `v0.12.0`, `a4b53f90…e387`); the bench host, `tools/bench-job` publication mode on CCDs 1–4, `--release` builds from a `git archive` of each commit. The figures are [`m48-i-integration.md`](research/m48-i-integration.md)'s. The panel on Z0 is M48 A's ([`m48-a-panel.md`](research/m48-a-panel.md)); the panel on the final tree is the same jobs with the final tree's arm (note §6).

**M48 scores Minimum, with the *Exceptional* panel clause met.** The pre-freeze check passed the guard gate on its first read and the tree was frozen once. On the no-flag final tree against Z0, held-out bilinear 4×12 at 32 workers reads **0.887** and **0.881** on nine pairs in each of two sessions, against *Successful*'s 0.85: missed. Planted MQ-20 at 2³¹ − 1 at 8 workers reads **0.987**, against 0.80: missed, because P's one build was a measured rejection. The AIR chain's basis is 1.43–1.64 times faster at 8 workers and now **ahead of msolve as it ships at every height** (0.972 at height 1, 0.630 at height 2): met. grobx is within 2× at height 1 only, so that *Strong* clause is missed. Bilinear 8×8 reads 0.941 at BabyBear and 0.989 at Goldilocks in both sessions, so it does not regress. On M48 A's standing panel the final tree's geometric mean against msolve `--signature-f4 0` over M43's workstation rows is **0.957** at 8 workers and **0.801** and **0.808** at 32 in two sessions (Z0: 0.970; 0.855 and 0.915), which meets *Strong*'s panel clause and *Exceptional*'s.

### 6.1 Frozen revisions and pins

| What | Commit | `m34_matrix` SHA-256 | Tag |
|---|---|---|---|
| Z0, 0.12.0 | `8c8b6836` | `a4b53f90…e387`, relinks `1233e7af…5fad`, `e1c034fb…801c` | `v0.12.0` |
| Final tree, released as 0.13.0 | `f68e790b` | `07956ecf…f083`, relinks `484d4d55…688e`, `a76fcedf…7b2c` | `measured/m48-final-tree` |
| P's rejected build (#2626) | `91dd73d6` | `57dfbe3c…9780` | `measured/2626-band-u32` |
| S's census instrument (#2627) | `04571a22` | | `measured/2627-census` |
| S's build, development read (#2628) | `c019245b` | `b09dc106…8393` | `measured/2628-batch-team` |

Comparands: grobx 0.202.2 `4062aef6` through the scored driver `eba286ec…456d`; msolve 0.12.0 `ee8e27aa` (`dd49faeb…242f`); `comparand_arm` `7256d4c4…548e` (`559a2b7f`). Both were still the latest stable releases when Z0 was frozen (M48 A's baseline note, #2624). `main` gained one source change while the final tree was built (#2656, `d5b5a8bd`); it is not in the frozen tree.

### 6.2 P's attribution and what was built from it

[`1970-product-attribution.md`](research/1970-product-attribution.md): on the route 0.12.0 ships, the product gap to msolve's conventional F4 is the elimination kernel's inner loop. Zeebra's band kernel spends 1.16–1.19 cycles a coefficient product at 2³¹ − 1 against msolve's 0.64–0.67, at 1, 8 and 32 workers alike, and the difference follows the accumulator's width (8-byte cells against 4-byte Shoup-reduced ones). The one build was a 32-bit band cell, projected at 1.56× on planted MQ-20 at 8 workers. [`2626-band-u32.md`](research/2626-band-u32.md): **rejected**. It cost 1.38 cycles a product against 1.17 and read 1.139 of Z0 on the clock; the band's step is bound by its instructions and the pivot stream, not by the cell's width. The code was reverted. Planted MQ-20 at 2³¹ − 1 at 8 workers reads **0.987** of Z0 on the final tree (§6.7).

### 6.3 S's census and what was built

[`m48-s-census.md`](research/m48-s-census.md): at 32 workers the held-out bilinear 4×12 call ran 5.44 s of its 10.59 s with exactly one thread computing. Select, the ranked pass, insert, the symbolic stage, setup and the serial pass held most of it; select and setup were serial only as written. Run on the team they projected the call at 0.847–0.868 of Z0, under the 0.90 build gate. [`m48-s-batch-team.md`](research/m48-s-batch-team.md) built that (#2628, PR #2657). Scored: **0.887** and 0.881 at 32 workers, 0.941 at 8; bilinear 8×8 0.941 at BabyBear and 0.989 at Goldilocks, so it does not regress. The ranked pass's one thread is the next candidate, and it needs a soundness argument first (census §3).

### 6.4 W's gains

[`m48-w-air-small-heights.md`](research/m48-w-air-small-heights.md) put the AIR chain's deficit to msolve at small heights in the work before the first batch; [`2522-sparse-basis-terms.md`](research/2522-sparse-basis-terms.md) keeps a wide ring's basis terms as sparse keys. Scored on the final tree at 8 workers, nine pairs:

| AIR chain basis, 8 workers | Height 1 | Height 2 | Height 3 | Height 4 |
|---|--:|--:|--:|--:|
| Final ÷ Z0 | 0.678 | 0.624 | 0.701 | 0.610 |
| Times faster | 1.47 | 1.60 | 1.43 | 1.64 |
| Peak ratio, median | 0.964 | 0.921 | 1.000 | 0.893 |
| Final ÷ msolve as it ships | 0.972 | 0.630 | 0.443 | 0.360 |
| Final ÷ grobx | 1.612 | 2.106 | 2.339 | 2.407 |

Digests unchanged. Zeebra is now ahead of msolve as it ships at every height. grobx leads at every height, within 2× at height 1 only. The narrow guards pass (§6.6).

### 6.5 N's projection

[`m48-n-9x9-projection.md`](research/m48-n-9x9-projection.md): the corrected model projects bilinear 9×9 at BabyBear at 27,900 s (7.7 h) at 32 workers with a peak of 301–399 GiB, checked by a probe to the end of degree 9 (848.6 s measured against 847 s modelled). The go rule was 3.5 h: **no-go**, no four-hour attempt, #2137 stays open.

### 6.6 Guards and memory on the final tree

| Workers | Session | Cells | Lowest | Highest, default links | Layout reads | Set mean (bar 1.01) | `gate` |
|--:|--:|--:|--:|--:|---|--:|---|
| 1 | 1 | 24 | 0.990 | 1.022 | 2, both layout moves (1.005, 1.007) | 0.999 | pass |
| 8 | 1 | 24 | 0.895 | 1.016 | 1, `mq-full-11-s0` 1.008 | 0.968 | pass |
| 32 | 1 | 24 | 0.893 | 1.009 | 1, `mq-full-11-s0` 1.012 | 0.968 | pass |
| 32 | 2 | 24 | 0.893 | 1.021 | 4: one layout move, two pass, one due (8 of 9) | (0.970 before #2662) | due on one cell |

- **Every cell passes under #2590's protocol before the freeze, and every second-session cell but one** (`w59/mq-full-12-s0`, due on a short layout read, §6.10). The cell #2628 left due,
  `babybear/mq-full-11-s0`, reads 1.008 at 8 workers and 1.012 at 32 averaged over three links of
  each tree. 49 of the session-1 cells read at or under Z0.
- **Memory.** Median paired peak ratio at most 1.05 on every scored cell (8×8 at BabyBear 1.048,
  worst pair 1.050); the held-out 4×12 0.82–0.87, the AIR chain 0.89–1.00, Goldilocks 8×8 0.91–0.94.
  Inside 1.10 and 1.25.
- **Digests.** One basis digest a row on every row of every job, every arm and link, both
  sessions. No completed rung regresses to a stop. No attempt recorded a compiler.

### 6.7 Both sessions of every 32-worker ranking

Final ÷ Z0, session 1 on 2026-12-30 and session 2 on 2026-12-31:

| Cell at 32 workers | Pairs a session | Session 1 [95%] | Session 2 [95%] | Bar | Same side in both |
|---|--:|--:|--:|---|---|
| held-out bilinear 4×12 s8014, BabyBear | 9 | 0.887 [0.884, 0.890] | 0.881 [0.873, 0.884] | 0.85, 0.75 | yes: missed |
| planted MQ-20, 2³¹ − 1 | 9 | 0.955 [0.914, 0.983] | 0.958 [0.937, 0.987] | none | yes |
| bilinear 8×8 s1, BabyBear | 3 | 0.941 [0.936, 0.943] | 0.941 [0.936, 0.945] | must not regress | yes: held |
| bilinear 8×8 s1, Goldilocks | 3 | 0.989 [0.984, 0.991] | 0.989 [0.981, 0.989] | none | yes |
| the 24 guard rows | 3 | `gate` pass | 23 decided, 1 due (§6.10) | protocol §7.6 | yes, on the 23 |

At 8 workers (one session): planted MQ-20 0.987, held-out 4×12 0.941. T32 ÷ T8 on the held-out row
is 0.590 on the final tree and 0.626 on Z0. The standing panel on the final tree, 32 workers, workstation rows:

| Comparand | Cells | Session 1 | Session 2 | Z0, sessions 1 / 2 | Cells ahead / behind / unstable, two sessions |
|---|--:|--:|--:|--:|---|
| grobx | 8 | 0.158 | 0.157 | 0.164 / 0.165 | 8 / 4 / 0 of 12 |
| msolve as it ships | 6 | 0.323 | 0.326 | 0.338 / 0.345 | 9 / 1 / 0 of 10 |
| msolve `--signature-f4 0` | 6 | 0.801 | 0.808 | 0.855 / 0.915 | 5 / 4 / 1 of 10 |

The standing counts are over every 32-worker cell including the AIR chain (note §6).

### 6.8 Tier clauses

| Tier | Clause | Result |
|---|---|---|
| Minimum | the panel on 0.12.0 with both sessions of every 32-worker cell and its means | met ([`m48-a-panel.md`](research/m48-a-panel.md)) |
| Minimum | #1970's attribution and S's census with each candidate's projected saving | met |
| Minimum | the guard protocol merged and used | met |
| Minimum | no scored read beside a compile or another timing | met |
| Successful | planted MQ-20 at 2³¹ − 1 at 8 workers ≤ 0.80, nine pairs | **missed**: 0.987 |
| Successful | held-out 4×12 at 32 workers ≤ 0.85, nine pairs in each of two sessions | **missed**: 0.887 and 0.881 |
| Successful | AIR heights 1 and 2 at 8 workers not behind msolve as it ships | met: 0.972 and 0.630 |
| Strong | the panel's mean against msolve `--signature-f4 0` ≤ 1.15 at 8 and at 32 workers | met: 0.957 at 8; 0.801 and 0.808 at 32 |
| Strong | AIR heights 1–4 within 2× of grobx at 8 workers | **missed**: 1.61, 2.11, 2.34, 2.41 |
| Strong | held-out 4×12 at 32 workers ≤ 0.75 | **missed** |
| Exceptional | 9×9 inside 4 h at 32 workers, or the panel's mean against msolve `--signature-f4 0` ≤ 1.0 at 32 workers | met on the panel clause: 0.801 and 0.808 (9×9: N's no-go) |
| every tier | the guard gate passing | met: the freeze's gate passes; the second session's 32-worker set is due on one cell |

**Scored: Minimum**, the highest tier with every clause met. The targets are reported independently (§4): *Successful* misses two of three clauses, *Strong* meets one of three (the panel's), and *Exceptional*'s panel clause is met. That last is mostly the standing M48 started from: on Z0 the 32-worker mean already read 0.855 and 0.915, and this milestone's work moved it 6–12% further.

### 6.9 Budget ledger

Child wall on the bench host, each attempt counted once, against a ceiling of 60 hours (52 planned, 8 in reserve). A, P, S, W and N are from M48 A's hour model (#2624, read 2026-12-30 10:20 local); I is this read's ledger.

| Package | Planned (h) | Used (h) |
|---|--:|--:|
| 0 + A: guard floor, baseline, guards, the panel on Z0 (two sessions) | 8 | about 6.4 |
| P: the attribution and the rejected build's development reads | 12 | 0.95 |
| S: the census and the build's development reads | 8 | 1.18 |
| W: the split and the build's development reads | 8 | 1.12 |
| N: the probe | 2 | 0.56 |
| I: the pre-freeze check | | 2.30 |
| I: scored session 1 | | 3.90 |
| I: scored session 2 and the 32-worker guards again | | 3.06 |
| I: the panel on the final tree, two sessions | | 3.69 |
| **M48** | 52 of 60 | **about 23.2** |

### 6.10 Deviations

- **The panel on the final tree ran a day after the rest of I**, once #2625 merged: session 1 on 2026-12-31, its 32-worker cells again on 2027-01-01, the same jobs as M48 A's with the final tree's arm. I's child wall is 12.95 h of its 14.
- **The pre-freeze check was four jobs and their re-reads, not one** (`bench-job` takes one repetition count a job).
- **`air-comparands` stopped on its aggregate wall** at 95 of 108 attempts; its last two repetitions were read in a second job (`air-comparands-rest`).
- **One layout cell of the guards' second session holds eight of nine repetitions** after its one re-read (`w59/mq-full-12-s0`, *E* 1.003 on eight). This is #2658's case, which A filed when `gate` passed `eco-13@w59` on its default links with a short layout read: `gate` before #2662 passed it on its default links (1.006); as fixed it is `due`, so the second session's 32-worker guard set is reported due on this one cell. The freeze's gate is unchanged under the fixed tool.
- **8×8 is three pairs a session at both fields** (M46 read five at BabyBear), the plan's long-row rule.
- **`main` moved past the freeze with one source change** (#2656); it is in neither the measured tree nor 0.13.0.
- **Flags.** Most flagged 32-worker attempts were a busy SMT sibling (CPUs 96, 97) or the bench clock 3–5% off the session median; each cell was read once more.

### 6.11 Release

0.13.0 is cut from the measured tree `f68e790b` per [`guide/development.md`](guide/development.md#releasing), on `release/0.13.0` with this report's documents and no other change (#2656 stays out), tagged `v0.13.0`. The standing paragraph of [`guide/status.md`](guide/status.md) is rewritten and the research index regenerated.
