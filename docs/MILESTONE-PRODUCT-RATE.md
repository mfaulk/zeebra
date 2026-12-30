# M48 — Product Rate

**Status:** planned 2026-12-29. Tracker [#2632](https://github.com/mfaulk/zeebra/issues/2632).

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
