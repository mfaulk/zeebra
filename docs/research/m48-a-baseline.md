# M48 A: Z0 at 0.12.0, the guards under the layout protocol, the baseline cells and the hour model (#2624)

**Verdict:** reference: Z0 is `8c8b6836` (tag `v0.12.0`), pinned as `a4b53f90…e387`, and the guards pass under #2590's protocol at 1, 8 and 32 workers. The publication layout floor is 0.0055, 0.0047 and 0.0057 at 1, 8 and 32 workers. Against `v0.11.0` every one of the 72 guard cells passes, and the set means are 0.986, 0.991 and 0.996 (bar 1.01). Two cells were read on all six links. `katsura-13@babybear` at 8 workers, the cell M46 left at 1.0204, reads 1.028 on the default links and 1.020 [1.016, 1.026] averaged over the links, so it passes as a layout move, 0.0003 under the bar. `eco-13@w59` at 32 workers reads 0.997 and passes. The baseline cells: planted MQ-20 at 2³¹ − 1 is 44.47, 6.794 and 3.052 s at 1, 8 and 32 workers. The held-out bilinear 4×12 is 16.25 s at 8 and 10.15 s at 32. The AIR chain's basis at 8 workers is 0.257, 1.024, 1.957 and 4.146 s at heights 1–4, and bilinear 8×8 at BabyBear at 32 is 482.1 s. grobx 0.202.2 and msolve 0.12.0 are still the latest stable releases, so both pins stay. The guards and the baseline cells spent 2.44 P620 hours, and package A comes to about 6.4 of its 8 hours with the panel. The hour model puts M48 at about 18 of the 60-hour ceiling, and integration (I) is the largest line still open, at 7.6.
**Status:** M48 package A, #2624, 2026-12-30.
**Measured at:** Z0 `8c8b6836a0e582c626f75b365193806cadbd0fe6` (tag `v0.12.0`), `m34_matrix` SHA-256 `a4b53f90…e387` with its two relinks `1233e7af…5fad` and `e1c034fb…801c` (#2590's `build-z0.json`); `v0.11.0` `4d6333aef628e448ea94102e3d7349cbfdd85b01` as tree `m46`, `13aef68b…441b` (M46's pinned Z0, reproduced byte for byte) with relinks `2fa2203b…9562` and `f11ae770…3d5d`. Every binary is a `--release --locked` build from a `git archive` of its commit into an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, no flag at run time. Bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), `tools/bench-job` publication mode on CPUs 8–39 (CCDs 1–4, reserved by the drain), 2026-12-30 03:25Z to 15:07Z.
**Issue:** #2624; plan [`MILESTONE-PRODUCT-RATE.md`](../MILESTONE-PRODUCT-RATE.md) §2, §3 A and §4; protocol [§7.6](external-comparison-protocol.md#76-a-guard-cell-a-layout-move-is-not-an-engine-regression-2590). Records and manifests: [`research/2624-baseline/`](../../research/2624-baseline/README.md). The panel re-read on Z0 is [`m48-a-panel.md`](m48-a-panel.md) (#2625).

## 1. Z0

| | Value | Defined in |
|---|---|---|
| Commit | `8c8b6836a0e582c626f75b365193806cadbd0fe6`, tag `v0.12.0` | the 0.12.0 release |
| Timing binary | `m34_matrix`, SHA-256 `a4b53f905b4ed8bc9d53fcca1ea6c62343de1758d41ba101945d6bb67dcae387`, 341,516,856 bytes | `research/2624-baseline/build-z0.json` |
| Where it is | the pinned store: `tools/pinned_store.py get a4b53f905b4e` | [benchmarking guide](../guide/benchmarking.md#pinned-artifacts-the-store-and-the-start-check-2272) |
| Build | `research/2624-baseline/build.sh v0.12.0`: M46's recipe (an archive of the commit into an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 --example m34_matrix`, thin LTO and 16 codegen units from `Cargo.toml`), under the shared build lock | `research/2624-baseline/README.md` |
| Three links | `l0` is the binary above; `l1`, `l2` relink it with `--shuffle-sections=.text*=1` and `=2`. #2590 built them (`research/2590-guard-protocol/build-z0.json`) and they were reused, not rebuilt | [`2590-guard-layout-protocol.md`](2590-guard-layout-protocol.md) |
| Guard rows | M40's 24, the rows M46 read (`research/2460-integration/jobs/guards-67392ef6aeac.json`, the template of `tools/guard_protocol.py manifest`) | [`m46-a-baseline.md`](m46-a-baseline.md) |
| Held-out seed | 8014: `bilinear-4x12-s8014@babybear`, M46's | [`m45-a-baseline.md`](m45-a-baseline.md) §1 |
| The guards' baseline | `v0.11.0` (M46's Z0) built by `guard_protocol.py build v0.11.0 --tree m46`; its `l0` reproduces `13aef68b…441b` (`reproduces_expected: true`). Three links, about 42 minutes on 2026-12-30 | `research/2624-baseline/build-m46.json` |

## 2. Comparand pins

Read from the upstream release and tag lists on 2026-12-29 and again on 2026-12-30
(`gh api repos/<repo>/releases`, `…/tags`).

| Engine | Pin | Latest stable upstream | Decision |
|---|---|---|---|
| grobx | 0.202.2, `4062aef6b7e226675071e2732f1f9d59ed50969d` (tag `v0.202.2`); driver `eba286ec…456d` in the store | `v0.202.2`, published 2026-12-03 (`code1-de/grobx`); no later release or tag | kept |
| msolve | 0.12.0, `ee8e27aa2ce80b480860f7d1f416fc539603553d` (tag `v0.12.0`); binary `dd49faeb…242f` | `v0.12.0`, published 2026-12-19 (`algebraic-solving/msolve`); no later release or tag | kept |

`comparand_arm` stays `7256d4c4…548e` (`559a2b7f`). No cell was allocated before this check.

## 3. The layout floor, the publication read

Protocol §7.6 rule 1: Z0's three links on the 24 guard rows at 1, 8 and 32 workers, three
repetitions, the links rotated one place a repetition (`tools/guard_protocol.py manifest floor`,
job `20f98754113e`). A row's spread is the sample variance of the logarithms of its three link
medians; the floor is the root of the mean over rows. This is the floor M48's guard reads use.
#2590's development figure at 8 workers (0.0047, dev mode on the `8-23` lane) is not.

| Workers | Floor | Widest row | Its spread | Layout-read limit |
|--:|--:|---|--:|--:|
| 1 | 0.0055 | `babybear/eco-12` | 0.0137 | 1.0292 |
| 8 | 0.0047 | `babybear/gen-chandrasekhar-h-11` | 0.0091 | 1.0279 |
| 32 | 0.0057 | `w59/eco-12` | 0.0134 | 1.0295 |

*Layout-read limit* is `min(1.02 · exp(2 · s · √(2/3)), 1.05)` at the floor alone; a cell's own
spread widens it when larger. The per-row table is `research/2624-baseline/tables.md` §1. The
publication floor at 8 workers is #2590's development figure to four places, on the other CCDs
and under the stricter start conditions.

**Flagged attempts and their re-reads.** Ten of the 648 attempts were flagged (nine for a bench
clock 3.2–4.3% off the session median, one for a busy SMT sibling), leaving eight cells short of
three repetitions holding all three links. Each was read once more on one repetition of the three
links (`floor-reread`, `c5a8dde4c898`). One of those attempts, `eco-13@babybear` at 32 workers,
was flagged again for a busy sibling, and so was its next re-read (`7716e67006d8`). It was then
read on two repetitions, so that a different link ran first (`b8c2b5a33b45`), and completed clean.
The floor rule decides nothing (it has no pass or fail), so re-reading it again does not select an
outcome. All four jobs were staged and pushed before their attempts
(`research/2624-baseline/reread.py`). 12 of 681 attempts were flagged, 1.8%.

## 4. The guards under the protocol

Z0 against `v0.11.0`, M46's Z0, the tree the milestone's guards were last read on: Z0 is the
numerator (`--num z0 --den m46`). The screen (`e52da6fa497d`) reads both default links on the 24
rows at 1, 8 and 32 workers, three pairs a cell; a cell above 1.015 is read on all six links, nine
repetitions; `gate` decides every cell and each worker count's set against the floor of §3.

| Workers | Cells | Pass on the screen | Layout read | Outcome | Set: geometric mean (bar 1.01) |
|--:|--:|--:|---|---|--:|
| 1 | 24 | 24 | none | all pass | 0.9860, pass |
| 8 | 24 | 23 | `katsura-13@babybear` (declared) | 23 pass, 1 layout move | 0.9909, pass |
| 32 | 24 | 23 | `eco-13@w59` | 24 pass | 0.9960, pass |

`guard_protocol.py gate` exits 0: every cell and every set passes. No digest differs between the
two trees or among the links, on any row. On the default links the cells run 0.883–1.006 at one
worker, 0.913–1.029 at 8 and 0.974–1.007 at 32, with medians 0.997, 0.997 and 0.998. The full
table is `research/2624-baseline/tables.md` §2.

**`katsura-13@babybear` at 8 workers, against `v0.11.0`, as #2590 asked.** Declared straight into
a layout read (`5eb24a63b571`), nine repetitions of all six links:

| Reading | Z0 ÷ `v0.11.0` [95%] | Pairs |
|---|--:|--:|
| Default links (this job's `l0` pairs) | 1.028 [1.017, 1.031] | 9 |
| Layout-averaged, *E* | 1.020 [1.016, 1.026] (1.0197) | 9 |
| Spread (the cell's own, above the floor's 0.0047) | 0.0065 | |
| Limit | 1.0308 | |

*E* is at or under 1.02, so the cell **passes as a layout move**: the default links read 2.8% over,
and averaged over three links of each tree the excess is 2.0%. M46 read this cell at 1.0204 on its
final tree's default links; on 0.12.0 against 0.11.0 the default links read 1.028–1.033 (this job
and the screen), and the layout read attributes about 0.8 of those 2.8 points to where the linker
put the code. It is the one cell of the 72
that the 1.02 bar would have failed on one pair of binaries. *E* sits 0.0003 under the bar, so
the next tree's read of this row is close to the line again; under the rule, a reading up to 1.031
on this cell would still pass inside the floor.

**`eco-13@w59` at 32 workers.** It screened at 1.016 [1.006, 1.018] and was read on six links
(`ff341e5cf1cf`). One `v0.11.0` attempt there was flagged (bench clock 3.1% off), which left eight
full repetitions; the cell was read once more (`3268010600c5`) and decided: *E* = 0.997
[0.994, 1.005], **pass**. With eight repetitions `gate` had reported it `pass` on the default links,
by pooling the layout job's `l0` pairs with the screen's (1.003 on eleven pairs); the guide says
such a cell stays `due` until its one re-read, which is what was done. That disagreement between
the tool and the guide is #2658.

**Re-reads.** Four screen attempts were flagged for the bench clock (four 32-worker cells left at
two pairs); those four cells were read once more on one pair (`da99e3170efb`) and pass. Every
re-read was staged and pushed before its attempts. Nothing failed, so nothing was read to pass.

## 5. The baseline cells

Six publication jobs, one arm, Z0 with no flag. Rows, records and command lines are M45's, as
M46's baseline read them (`research/2624-baseline/plan.py`). Seconds are medians of the engine's
`call_ns` over the attempts that completed unflagged; *against M46's Z0* divides by
[`m46-a-baseline.md`](m46-a-baseline.md) §3's cell, a different session, and is descriptive.

| Row | Workers | Attempts | Median (s) | Range (s) | Largest peak (GiB) | Against M46's Z0 |
|---|--:|--:|--:|---|--:|--:|
| planted MQ-20, 2³¹ − 1 | 1 | 9 | 44.471 | 44.247–45.325 | 0.68 | – |
| planted MQ-20, 2³¹ − 1 | 8 | 9 | 6.794 | 6.767–6.820 | 1.01 | – |
| planted MQ-20, 2³¹ − 1 | 32 | 9 | 3.052 | 2.918–3.143 | 1.18 | – |
| held-out bilinear 4×12 s8014, BabyBear | 8 | 9 | 16.247 | 16.191–16.310 | 1.20 | 0.959 |
| held-out bilinear 4×12 s8014, BabyBear | 32 | 9 | 10.145 | 10.083–10.256 | 1.30 | 0.883 |
| Poseidon2 AIR chain height 1, basis | 8 | 3 | 0.257 | 0.256–0.259 | 2.30 | 0.426 |
| Poseidon2 AIR chain height 2, basis | 8 | 3 | 1.024 | 1.022–1.032 | 8.36 | 0.392 |
| Poseidon2 AIR chain height 3, basis | 8 | 3 | 1.957 | 1.944–1.965 | 14.68 | 0.379 |
| Poseidon2 AIR chain height 4, basis | 8 | 3 | 4.146 | 4.135–4.154 | 31.63 | 0.340 |
| bilinear 8×8 s1, BabyBear | 32 | 2 | 482.121 | 482.004–482.238 | 27.84 | 0.590 |

- **The targets of plan §4, in seconds.** Successful: planted MQ-20 at 2³¹ − 1 at 8 workers at
  or under 5.435 s (0.80 of 6.794), and held-out 4×12 at 32 workers at or under 8.623 s (0.85 of
  10.145) in each of two sessions. Strong: held-out 4×12 at 32 at or under 7.609 s (0.75). The
  AIR clauses are against the comparands, so their bar is in the panel
  ([`m48-a-panel.md`](m48-a-panel.md)): msolve as it ships reads AIR heights 1 and 2 at 8 workers in 0.180 s and 1.000 s (Successful: not behind), and grobx reads heights 1–4 in 0.109, 0.298, 0.590 and 1.026 s, so within 2× is 0.218, 0.596, 1.180 and 2.052 s (Strong). A claim is still a paired ratio in the scored
  job; these say where the bar is.
- **Routes and digests.** MQ-20 and both bilinear rows take the signature route, the AIR rows
  conventional F4 (`SparseCubic`). One basis digest a row: `0446f601…` (MQ-20), `cb899664…`
  (4×12 s8014), `b7363eee…` (8×8), and one for each AIR height.
- **What moved since M46's Z0.** 0.12.0 carries M46's packages: the AIR chain's basis is 2.3–2.9×
  faster at 8 workers, bilinear 8×8 1.70× and the held-out 4×12 1.13× at 32 workers. Planted
  MQ-20 at 2³¹ − 1 was not a baseline cell of M46, so it has no column here.
- **T32 ÷ T8 on the held-out row is 0.624** (0.678 at M46's Z0).
- **A 32-worker cell here is one session.** It sets a target and ranks nothing.

| Job | Id | Attempts | Unflagged | Child wall (s) |
|---|---|--:|--:|--:|
| `mq20` | `2f2c056ebf0e` | 27 | 26 | 493 |
| `mq20-reread` | `af6a8d553928` | 1 | 1 | 3 |
| `h412` | `684c8b9bf59a` | 18 | 18 | 256 |
| `air` | `4488de5c9575` | 12 | 12 | 197 |
| `b8x8-bb` | `d38cd1bdf01e` | 2 | 2 | 1,013 |

One MQ-20 attempt at 32 workers was flagged (a bench clock 3.4% off the session median) and the
cell was read once more (`mq20-reread`, staged and pushed before its attempt), so it holds nine.

## 6. The hour model

Child wall on the P620 in hours, every solver, against plan §2's ceiling of 60 (52 allotted, 8 in
reserve). *Spent* is the sum of the `process_wall_ns` of every attempt of every `tools/bench-job`
job whose manifest names the package's issues, dev and publication, read from the job journals on
2026-12-30 at 10:20 local (EST). It does not count builds, laptop work or runs outside
`bench-job`. P, S, W and N have closed their issues; I has not started.

| Package | Budget | Spent | Still to run | Estimate | What is in it |
|---|--:|--:|--:|--:|---|
| 0 + A | 8 | 5.54 | 0.87 | 6.41 | #2590's dev floor 0.23; this note 2.44 (§3–5); the panel's first session 2.86; its second session, estimated from the first session's 32-worker attempts, 0.87 ([`m48-a-panel.md`](m48-a-panel.md) has the actual figure) |
| P | 12 | 0.95 | 0 | 0.95 | #1970's two attribution jobs 0.59; #2626's dev A/B reads 0.36 (the build was a measured rejection, #2652) |
| S | 8 | 1.18 | 0 | 1.18 | #2627's census 0.19; #2628's dev A/B and guard reads 0.99 |
| W | 8 | 1.12 | 0 | 1.12 | #2629's split 0.22; #2522's dev A/B reads 0.90 |
| N | 2 | 0.56 | 0 | 0.56 | #2630's probe; the model said no-go, so no four-hour attempt draws on the reserve |
| I | 14 | 0 | 7.6 | 7.6 | below |
| **All** | **52** | **9.35** | **8.5** | **17.8** | of a ceiling of 60 |

**I, from this note's own cells.** A paired cell costs twice Z0's process wall here (the candidate
taken at Z0's time): MQ-20 at 2³¹ − 1 at 1, 8 and 32 workers on nine pairs 0.27; the held-out 4×12
at 8 and 32 on nine pairs 0.14, and its 32-worker cell again in a second session 0.06; the AIR
chain at 8 workers on nine pairs 0.33 (its process wall is 66 s a repetition, against 7.4 s of
calls); bilinear 8×8 at BabyBear at 32, 0.28 a pair, so 1.41 on five; W's narrow rows (Katsura-7,
Cyclic-5, planted MQ-20) on nine pairs about 0.2. The guards of the final tree against Z0: the
screen at 1, 8 and 32 was 0.71 here (0.43 of it at one worker), with layout reads at 0.04 a cell
and re-reads, so 0.8, and the 32-worker cells in a second session 0.13. The panel on the final
tree in two sessions is this package's, 3.73. With 0.5 for one re-read or bisection, I is 7.6 of
its 14.

- **The ceiling is not close.** The model puts M48 at about 18 of 60 hours. The largest open item
  is I's panel (3.7), and the largest single cell is 8×8 at five pairs (1.4).
- **The scored reads of S's and W's builds are in I's line.** The ledger holds only development
  jobs for #2628 and #2522. Their publication pairs (the held-out 4×12 on nine pairs in two
  sessions, the AIR chain on nine pairs) are counted in I above, which reads them on the final
  tree, and not in S or W.

## 7. Not verified

- The hour model's *spent* column counts `bench-job` attempts only. A timing run outside it, which
  M48's rules forbid, would be missing, and so would builds.
- I's estimate takes every candidate at Z0's time, uses this session's process walls, and assumes
  one re-read. 8×8 is modelled on five pairs in one session. Whether I reads it on two pairs in a
  second session as well is I's call.
- `katsura-13@babybear` at 8 workers passes 0.0003 under the bar. The next tree's read of this
  row may land on either side of 1.02 for reasons of layout alone. The rule then judges it against
  the limit (1.031 here), and that is the case the rule is for.
- The comparison with M46's Z0 in §5 divides medians from two sessions.
- The pins were read from GitHub's release and tag lists; msolve's own site was not checked.
