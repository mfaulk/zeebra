# M45 I: the integration read on the release candidate, and the scorecard (#2281)

**Verdict:** reference. M45 scores **Minimum**: every one of the 35 frozen switches has a verdict and the standing panel is re-read against msolve 0.12.0 and grobx 0.202.2. *Successful* is missed on its scaling clause, held-out bilinear 4×12 T32 ÷ T8 = 0.675 [0.673, 0.676] on the no-flag final tree against 0.60, although its other clause, one lead, is met (Feistel-MiMC r10 by the lex route, on a row whose lex basis also follows by back-substitution). *Strong* and *Exceptional* are missed: one lead, and package K's go rule failed; package P's AIR point clause holds on its own, 0.447–0.502 of grobx's lex pipeline. The release candidate `5eb4e3a7`, thirty merges past the final tree, passes the guards: 48 cells at 8 and 32 workers, worst 1.010 of Z0 (`katsura-12@babybear` at 8 workers), none above 1.015, worst median peak 1.047 and worst pair 1.093, one digest a row. On three pairs it reads the final tree's figures on the held-out row (T32 ÷ T8 0.674 against the final tree's 0.670 in the same job) and on the AIR point (1.000–1.015 of the final tree). M45 used 43.03 of its 72 P620 hours.
**Status:** M45 package I, jobs declared in `research/2281-integration/plan.py` and pushed in PR 2441 before any attempt; read 2026-12-26.
**Measured at:** the release candidate `5eb4e3a7ad936836b23279597b7f92217eef75f5` (`main` at #2405's merge, tag `measured/2281-rc`), `--release`, `m34_matrix` SHA-256 `31329d169771ab11ba851800071997a2fc578fd54d50b6ba9ff2cc2abdd0bf3f`, built from a `git archive` into an empty target directory (`research/2281-integration/build.sh`, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`) under the exclusive bench lock; beside the final tree `1d0cf1e03a3961b9b8013c3313f8d113527fd61f` (tag `measured/m45-final-tree`, SHA-256 `3ae82ea4…2101`) and Z0 `7c194615dbc4f5d875fb2a78a1a71ddc3fdb3922` (tag `measured/2161-final`, SHA-256 `15273c65…aa5a`), both from the pinned store and not rebuilt. Every figure of §4–§7 that is not this read's is quoted from the note cited beside it, which carries its own commit.
**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), CCDs 1–4 reserved (CPUs 8–39, SMT siblings idle), `tools/bench-job` publication mode, attended, arms rotated one place a repetition, no retries.
**Records:** [`research/2281-integration/`](../../research/2281-integration/README.md); every figure of §2 and §3 is in its generated [`tables.md`](../../research/2281-integration/tables.md).
**Issue:** #2281; tracker #2270. Plan: [`MILESTONE-DEFAULTS-AND-LEADS.md`](../MILESTONE-DEFAULTS-AND-LEADS.md) §4 and §5; the milestone report is its §6.

## 1. Declared before any attempt

- **Why a second read.** #2277 froze the final tree `1d0cf1e0` and read it against Z0 on every guard at 1, 8 and 32 workers ([`m45-s-combined.md`](m45-s-combined.md) §2.4). Packages L and K measured that tree. `main` then took thirty more merges before L's last read landed. None changes a file of the F4, signature or FGLM engines; they add `src/codes/`, `src/runtime_ring/`, `src/grobner/primary.rs` and `syzygy.rs`, factorization and Frobenius-form modules, and methods on the field traits. 0.11.0 is cut from that `main`, a different link from the tree that was measured, so its guards are read here.
- **Arms.** `z0`, `final` and `rc`, each with no flag.
- **Jobs** (`research/2281-integration/plan.py`; rows, command lines and limits are #2277's):
  `guards`, M40's 24 guard rows at 8 and 32 workers, `z0` and `rc`, three pairs; `h412`, held-out
  bilinear 4×12 s8014 at BabyBear at 8 and 32 workers, three arms, three pairs; `airpt`, the
  Poseidon2 AIR chain's point at heights 1 and 2 by the default entry at 8 and 32 workers, three
  arms, three pairs; `guards-near`, six more pairs on every guard cell `guards` reads above 1.015.
- **Gates (plan §4).** A guard cell passes at a median paired call ratio ≤ 1.02 against Z0; it
  fails when its 95% interval lies wholly above 1.02. Peak ratio ≤ 1.10 by median, every pair
  ≤ 1.25. One digest a row. A failing guard is bisected between `1d0cf1e0` and `5eb4e3a7` and the
  merge that owns it is fixed or reverted before the release. The clock is the engine's `call_ns`.
- **Not read again.** The guards at one worker, the point controls, the claimed rows and the
  nine-pair held-out cells stay #2277's, on the final tree. `h412` and `airpt` are three pairs and
  descriptive: they say whether the release candidate differs from the final tree.

## 2. Guards on the release candidate

| Read | Cells | Call ratio, `rc` ÷ `z0` | Worst cell | Peak, median / largest pair | Gate |
|---|--:|---|---|---|---|
| Guard rows, 8 workers | 24 | 0.978–1.010, median 0.997 | 1.010 [0.994, 1.016] (`katsura-12@babybear`) | ≤ 1.014 / ≤ 1.079 | pass |
| Guard rows, 32 workers | 24 | 0.951–1.007, median 0.992 | 1.007 [1.000, 1.038] (`gen-chandrasekhar-h-14@babybear`) | ≤ 1.047 / ≤ 1.093 | pass |

- **No cell is over 1.02 and none is above 1.015,** so `guards-near` did not run. Every guard row
  returns one basis digest from both arms.
- **Six attempts are flagged and not timed,** each for a bench clock 3.3–4.2% off the session
  median, all at 32 workers on calls of half a second to a second. Five were in `guards` and left
  four cells with two pairs (`eco-12`, `gen-chandrasekhar-h-11` and `katsura-12` at BabyBear,
  `katsura-12` at w59). `guards-short`, declared after `guards` was scored, read three more
  repetitions of those four cells; one of its attempts was flagged too. The four cells have four
  or five pairs and read 0.985–0.994.
- **The peak nearest its gate** is `eco-12@babybear` at 32 workers, median 1.047 on five pairs;
  the largest single pair is 1.093 on `mq-full-11-s0@w59` at 32. On the final tree the same cell
  read 1.093 by median ([`m45-s-combined.md`](m45-s-combined.md) §2.4).
- **One worker was not read here.** The final tree's 24 cells at one worker read 0.972–1.005 in
  #2277.

## 3. The held-out row and the AIR point on the release candidate

Three pairs a cell, three arms in one job: descriptive.

| Row | Workers | Z0 (s) | Final (s) | RC (s) | `final` ÷ `z0` | `rc` ÷ `z0` | `rc` ÷ `final` |
|---|--:|--:|--:|--:|--:|--:|--:|
| bilinear 4×12 s8014 @ BabyBear | 8 | 29.750 | 16.966 | 16.914 | 0.570 [0.569, 0.571] | 0.568 [0.568, 0.570] | 0.997 [0.996, 0.998] |
| | 32 | 21.718 | 11.377 | 11.389 | 0.524 [0.516, 0.526] | 0.524 [0.517, 0.532] | 1.003 [1.000, 1.011] |
| AIR chain height 1, point | 8 | 0.804 | 0.059 | 0.059 | 0.073 [0.072, 0.073] | 0.073 [0.073, 0.073] | 1.000 [0.994, 1.017] |
| | 32 | 0.811 | 0.059 | 0.059 | 0.072 [0.072, 0.073] | 0.072 [0.072, 0.074] | 1.003 [0.994, 1.019] |
| AIR chain height 2, point | 8 | 3.413 | 0.171 | 0.172 | 0.050 [0.050, 0.050] | 0.050 [0.050, 0.052] | 1.005 [0.994, 1.030] |
| | 32 | 3.426 | 0.170 | 0.173 | 0.050 [0.050, 0.050] | 0.050 [0.050, 0.051] | 1.015 [1.003, 1.018] |

**Bilinear 4×12 s8014, T32 ÷ T8**, paired by repetition, three pairs:

| Arm | T8 (s) | T32 (s) | T32 ÷ T8 |
|---|--:|--:|--:|
| Z0 | 29.750 | 21.718 | 0.730 [0.726, 0.742] |
| final | 16.966 | 11.377 | 0.670 [0.669, 0.671] |
| release candidate | 16.914 | 11.389 | 0.674 [0.673, 0.680] |

- **The scaling clause reads the same on the tree that ships:** 0.674, against 0.675 [0.673, 0.676]
  on nine pairs on the final tree in #2277 and a target of 0.60. Not met.
- **The AIR point** is found and verified in all 36 attempts, one point a row across the three
  arms. The release candidate is within 1.5% of the final tree in every cell; the largest
  difference, 1.015 [1.003, 1.018] at height 2 and 32 workers, is 3 ms on a 0.17 s call on three
  pairs and inside the 1.02 gate. Peaks are equal (1.000).
- Each row returns one digest across its arms.

**No guard fails, so nothing was bisected and no merge was reverted.**

## 4. Scorecard

Plan §4's tiers, each on the no-flag final tree with all guards passing.

| Tier | Status | Evidence |
|---|---|---|
| **Minimum**: every switch on A's list has its verdict; the panel is read against msolve 0.12.0 and the pinned grobx | **met** | 35 entries: 5 default, 8 removed, 19 kept opt-in with a blocking row each, 3 unread and listed by name ([`m45-s-combined.md`](m45-s-combined.md) §5). The panel: 443 attempts against grobx 0.202.2 and msolve 0.12.0 in two arms ([`m45-l-panel.md`](m45-l-panel.md)) |
| **Successful**: held-out bilinear 4×12 T32 ÷ T8 ≤ 0.60 with no flags, and one lead | **missed** | The lead exists (Feistel-MiMC r10, [`m45-l-matched-cells.md`](m45-l-matched-cells.md)). The scaling clause does not hold: 0.675 [0.673, 0.676] on nine pairs against 0.60 ([`m45-s-combined.md`](m45-s-combined.md) §6) |
| **Strong**: leads on two distinct system types, and P's target on AIR heights 1 and 2 | **missed** | One lead. P's target holds on its own: the default point entry is 0.447–0.502 of grobx's lex pipeline on nine pairs a cell ([`m45-l-panel.md`](m45-l-panel.md) §3), with no control over 1.02 ([`m45-s-combined.md`](m45-s-combined.md) §2.4) |
| **Exceptional**: three leads, and K's go rule | **missed** | One lead. K's rule failed at its second half: 2.45× on the degree-10 cascade's replay, 0.988 on bilinear 8×8's call against 1.25 ([`m45-k-band-kernel.md`](m45-k-band-kernel.md)) |

- **The scaling clause missed while the row got faster.** On held-out bilinear 4×12 the no-flag
  final tree is 0.568 of Z0 at 8 workers and 0.525 at 32. The ranked rule alone is 0.569 and 0.524
  of the same binary without it, nine pairs; on bilinear 8×8 at BabyBear it is 0.411, one pair.
  The 8-worker time fell almost as far as the 32-worker time, so their ratio moved from 0.730 to
  0.675 and not to 0.60 (#2444).
- **The lead, read plainly.** Feistel-MiMC r10 at w59 by the lex route: Zeebra completes in
  18.05 s (median of five clean attempts, 0.09 GiB) and grobx 0.202.2, the one applicable
  comparand, is stopped at 13,920 s with its solve not returned. The row is a chain. Its reduced
  lex basis follows from the input by back-substitution in 1.5 s with no engine, and that basis
  has the digest Zeebra returns. The lead is therefore a statement about grobx's change of order
  at quotient dimension 59,049, not about the row being hard.
- **Three ratios, one grobx attempt each, in no speed claim:** bilinear 8×8 at Goldilocks 0.281,
  the D = 16,807 point 0.028, dense MQ-16 at Goldilocks 0.306.
- **An observation that is not a lead.** In the panel, Poseidon2 R_P = 3 at one worker completes
  for Zeebra in 1,682.6 s and stops grobx at the 1,740 s wall. Plan §3 L sets the lead tier at
  4 h, 256 GiB and 32 workers. This cell is the discovery tier at one worker, one attempt a side,
  with a 57 s margin, and the session does not say how far past the wall grobx runs. It is
  recorded and not counted.

## 5. Packages against their budgets

Hours are P620 child wall as the records give it (§6).

| Package | Budget (h) | Used (h) | Outcome | Note |
|---|--:|--:|---|---|
| 0 + A, baseline, pins, the list | 6 | 0.28 | Z0 frozen at `7c194615`; grobx pinned at 0.202.2 and msolve at 0.12.0; 35 switches frozen; pinned store (#2272), the tier's wall (#2163) and Noon's harness cost (#2266) settled | [`m45-a-baseline.md`](m45-a-baseline.md) |
| S, settle the switches | 22 | 19.68 | 5 defaults (`support_term_sort`, `bilinear_conventional`, the point orchestrator, the moment certificate, parked products) and the ranked cascade on bilinear shapes; 8 removed; 19 opt-in; 3 unread. The dependence team of 16 was adopted and reverted (#2376) | [`m45-s-signature.md`](m45-s-signature.md), [`m45-s-conventional.md`](m45-s-conventional.md), [`m45-s-dispatch.md`](m45-s-dispatch.md), [`m45-s-point.md`](m45-s-point.md), [`m45-s-combined.md`](m45-s-combined.md) |
| L, leads and standing | 22 | 18.71 | one lead, three ratios; the panel re-read; MQ-16 at 2³¹ − 1 not run | [`m45-l-matched-cells.md`](m45-l-matched-cells.md), [`m45-l-panel.md`](m45-l-panel.md) |
| P, one verified point | 3, inside S and L | inside S and L | target met on AIR heights 1 and 2; #1895 closed | [`m45-s-point.md`](m45-s-point.md), [`m45-l-panel.md`](m45-l-panel.md) §3 |
| K, the band kernel | 5 | 2.98 | no-go; no kernel lands; `band_width = 8` stays opt-in | [`m45-k-band-kernel.md`](m45-k-band-kernel.md) |
| M, what msolve 0.12.0 does | 0 | 0.68 | reference: its gain is its signature F4; the hand-over probe is rejected, 2.05× the better pure route | [`msolve-012-work.md`](msolve-012-work.md), [`msolve-implementation.md`](msolve-implementation.md) §7, [`msolve-handover-probe.md`](msolve-handover-probe.md) |
| I, integration | 8 | 0.70 | this note | |

## 6. The hour ledger

| Item | Hours | Source |
|---|--:|---|
| S: signature, conventional, dispatch, point reads | 4.13 + 3.71 + 3.71 + 2.74 | `process_wall_ns` summed over `research/2273-…`, `2274-…`, `2275-…`, `2276-…/records.jsonl.gz`, recomputed here |
| S: the combined read | 5.39 | `research/2277-combined/records.jsonl.gz`, recomputed here |
| L: comparand arms of the matched cells | 8.95 | [`m45-l-matched-cells.md`](m45-l-matched-cells.md) §6, as reported |
| L: Zeebra's arms and the returned hours | 4.93 | `research/2278-matched-cells/records/zeebra-attempts.jsonl.gz`, recomputed here |
| L: the panel | 4.83 | `research/2279-panel/records.jsonl.gz`, recomputed here |
| K: two exclusive lock holds, builds included | 2.98 | `research/2280-band-kernel/holds.md` |
| M: the hand-over probe | 0.68 | as reported by the package on #2270 |
| A: the grobx driver builds for the 0.202.2 pin | 0.28 | as reported by the package on #2270 |
| I: this read | 0.47 + 0.23 | `research/2281-integration/records.jsonl.gz`; the lock hold of the build from `~/.zeebra/benchlock.log` |
| **Total** | **43.03** | against a ceiling of 72 and a plan of 66 |

- The seven record sets recomputed here agree with what their packages reported to the hundredth
  of an hour.
- Package A's note takes no measurement: its hours are the driver builds. Development runs on
  unreserved CPUs (A's §2.1, the two dev-mode panel jobs at 0.06 h, the capability probes) are not
  P620 child wall under a reservation and are not in the total.
- K's figure is lock-hold time, which includes two builds of 827 s each; it is counted whole.
- The total does not include void sessions' reruns twice: a void session's attempts are in its
  package's records and so in its figure.

## 7. Deviations

- **`scripts/preflight` compiled beside publication jobs.** `preflight` runs rustdoc, clippy and a
  test build without asking `tools/bench-job quiet-needed`. Four agents' runs did so during M45 by
  the orchestrator's count; the records show three reads touched. #2277's `guards` job lost 38
  attempts, excluded by hand because rustdoc and clippy are not counted as compilers, and re-read
  seven rows ([`m45-s-combined.md`](m45-s-combined.md) §2.1). #2278's first session of the
  D = 16,807 point is void for a compiler process beside one of its two attempts. #2276 lost one
  Katsura-13 attempt at 16 workers with three compilers on the box, leaving that cell two pairs
  ([`m45-s-point.md`](m45-s-point.md) §1). No published figure uses a contaminated attempt. Filed
  as #2442.
- **Two void sessions in #2278**, rerun whole: Feistel-MiMC's first (one attempt of three 3.1% off
  the session's clock) and the point's first (above). Their figures are listed in
  [`m45-l-matched-cells.md`](m45-l-matched-cells.md) §2.2 and used nowhere.
- **The drain could not run the pinned-store manifests** (#2421): it runs a checkout older than
  #2272 and reserves two CCDs. The panel and this read ran attended, with CCDs 1–4 reserved by the
  session.
- **The 32-worker panel columns are one session.** Protocol §7.5 asks for a second session on
  another day. The panel ran on 2026-12-26 and so did this integration, so the second session
  (#2439) is not in this report and the status page marks those columns as one session.
- **`main` moved under the milestone.** The final tree carries fourteen merges unrelated to M45,
  and the release candidate thirty more. Each was read against Z0 on the guards for that reason
  (#2277, and §2 here).
- **Not run:** MQ-16 at 2³¹ − 1, the second returned-hours cell, since #2278's cap did not hold
  its three comparand arms.
- **Scoring decided here, not by a package:** the Poseidon2 R_P = 3 one-worker cell is not a lead
  (§4).

## 8. Unread, unresolved, and the next milestone's inputs

- **Unread switches** (plan §3 S, listed by name): R3 `SIGNATURE_CROSSOVER_WIDE_WORKERS = 16`,
  R5 the library's worker caps, P7 `SolveOptions::root_extraction`.
- **Filed from this milestone:** #2444 (4×12 from 8 to 32 workers), #2443 (cascade workers that
  wait by spinning), #2442 (`preflight` beside a publication job), #2439 (the second panel
  session), #2421 (the drain), #2374 (a size rule for the dependence team), #2339 (the point
  probe's two dense reads), #2325 and #2326 (what blocks `promote_first`, `uncounted_forward` and
  the F4 lanes). The AIR chain's basis, 1.4–10.9× behind all three comparand arms, is #1916's.
- **Carried over, unscheduled:** #2136 and #2137 (the barrier rows), #2259 (GF(2) and GF(256)),
  #1964 (block Wiedemann), #1967 (conversion off shape position), #1302 (the workspace split),
  #1301 (moving the records), #997 (the fewest-terms rule on MQ rows).
- **Open under the tracker:** #1981 (the orchestrator's remaining stages) and #2339.
