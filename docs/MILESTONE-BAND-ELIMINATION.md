# M39 — The 31-bit Engine: Bands, Row Reuse, and Where the Workers Stall

**Status:** reported 2026-12-05 as *band*: research delivered and the four-row band adopted
(§13). Accepted 2026-12-04 with the default in each of §11's decisions.
**Tracking issue:** #1611.
**Predecessor:** M38 — The Exact 31-bit Quadrant
([`MILESTONE-SPARSE-LANE.md`](MILESTONE-SPARSE-LANE.md); tracker #1565, report §13): *research
delivered*, nothing adopted.
**Planning base:** `main` at `6a9e5995` (2026-12-04) plus #1602's fix, release 0.4.0. Z0 is frozen
by package A on the commit that carries the fix.
**Competitor:** grobx v0.202.1 (`0ac297af76c594162e0de80578be9a84e0d3d795`), M38's pin, unchanged.
**Measured at:** §13.3 and §13.4, the report's own read: `55320494` (BabyBear and the 64-bit
guard, publication mode), against Z0 `6cf14a21`. §1 to §12 measure nothing: `a12af7bd` (M38
§13.3 and §13.4) and `a70aa22a` (the stage attribution at 2³¹ − 1) are M38's, and every other
figure is quoted from the note, issue or report named beside it and keeps that source's commit
and mode. Both sides of every ratio are built with `--release`.
**Project:** [Zeebra #7](https://github.com/users/mfaulk/projects/7); label `M39`.

**Focus.** M38 showed that the 31-bit gap is not a work gap and that no one-row form of the
elimination step closes it. It named two things grobx does that Zeebra does not: it reduces four
target rows against each pivot read, and it carries a fifth to two thirds of its matrix rows over
from the previous round. M39 builds against those two, counts first. grobx is also multi-threaded
now and gains more from 8 threads than Zeebra gains from any worker count, so M39 attributes
Zeebra's worker scaling by stage as well. That read is not a build: it is what the next
milestone's plan stands on.

## 1. Objective

Cut E31 through the two structural differences M38 found, and attribute the multicore gap by
stage before anything is built against it.

| Score | Zeebra arm | grobx arm |
|---|---|---|
| E31: exact, at 2³¹ − 1 and BabyBear | dispatcher, 1 worker | `exact_reduction`, 1 thread |
| E64 (guard) | dispatcher, 1 worker | as E31 |
| X31, multicore exact (reported) | dispatcher at the fastest of 1, 4, 8 and 16 workers | `exact_reduction` at the fastest of 1, 4 and 8 threads |
| D31 (reported) | dispatcher, 1 worker | default route, 1 thread |

M37's definitions carry over: guarantee matched to guarantee, medians with a paired bootstrap,
publication mode, `--release` on both sides of every ratio (#1459). X31 replaces M38's "faster of
1 and 16", which let grobx choose a count that slows it down (M38 §13.4).

## 2. Where it stands

| Fact | Figure | Source |
|---|---|---|
| E31 on the untouched BabyBear rows | 1.43–2.16, Noon-10 aside (0.34). Regime means: Chandrasekhar-H 1.64, Katsura and Eco 1.99, dense MQ 1.58 | M38 §13.3 |
| Elimination work | Zeebra's products are 1.00 of grobx's charges on Chandrasekhar-H and dense MQ, 0.84–0.92 on Katsura, 1.13–1.14 on Eco | [`m38-31bit-counts.md`](research/m38-31bit-counts.md) §2 |
| The kernels, per product | 1.7× grobx's on Chandrasekhar-H, 1.9–2.1× on Katsura, 1.4–1.5× on Eco, 1.0–1.3× on dense MQ; 19–32% of the call over grobx's on the first three | [`m38-stage-attribution.md`](research/m38-stage-attribution.md) §5, §7 |
| The best one-row step | 1.15× per product, against a rule of 1.25×. Rejected | [`m38-sparse-arm-screen.md`](research/m38-sparse-arm-screen.md) §7 |
| grobx's band step, standalone | 0.21–0.24 ns a product, 3.1–3.8× faster than the shipped loop; bimodal across processes, unexplained; outside M38's rule | same, §7 |
| How much grobx bands | 99.7–100% of its exact-arm charges are in band rounds on every Chandrasekhar-H, Katsura, Eco and MQ row; Noon-9 never bands | counts note, §8.5 |
| Symbolic preprocessing | 2.4–4.1× grobx's on every row, 9–11% of the call over grobx's on four families | attribution note, §7 |
| Rows grobx does not rebuild | 21–69% of its matrix rows come from the previous round's matrix | counts note, §4 |
| Zeebra's own repeat | 41–67% of reducer rows repeat from the batch before; the flat buffer (`AdjacentMode::Flat`, feature `research-adjacent`) is an opt-in bench-host candidate with no read at 2³¹ − 1 | [`adjacent-round-reuse-census.md`](research/adjacent-round-reuse-census.md) §7 |
| Packed monomial keys | 1.03–1.08× on the call; rejected at 1.05× on every row of two families; merged off | [`m38-n-symbolic.md`](research/m38-n-symbolic.md) §7 |
| Ceilings (arithmetic) | Kernels at grobx's seconds and nothing else changed: 1.31–1.47. Sparse arm free: seven of nine rows at or under 1.13 | attribution note, §6 |
| Multicore, exact, BabyBear | With grobx at 8 threads Zeebra is 2.1–3.5× behind at its own best count on twelve of thirteen rows | M38 §13.4, 3 repetitions, across two sessions |

**Two priors against bands, and why they do not settle it.**

- #715 put four-row bands into conventional F4 and got 2% of forward elimination from a 2.47× cut
  in pivot reads; its interleaved layout was 11–15% slower
  ([`multirow-reuse.md`](research/multirow-reuse.md)). That was a scalar step on the adaptive
  backend at fat LTO, on MQ10, Cyclic-5 and Katsura-6, before the lane existed. The SIMD increment
  it deferred was never reached, and #1196 is still open on it.
- S's 3.1–3.8× is a standalone replay with warm cells, on a traversal Zeebra does not make, and
  the figure moved between processes.

Neither says how many of the signature engine's applications would find four rows to share a
pivot read. That count is package C and it comes before any build.

**The multicore gap is two factors.** On M38's rows the 8-thread ratio is the one-worker ratio
times a scaling deficit:

| Row | One-worker gap | Scaling deficit | X31 as M38 read it |
|---|--:|--:|--:|
| Katsura-13 | 2.16 | 1.02 | 2.21 |
| Chandrasekhar-H 14 | 1.43 | 1.57 | 2.25 |
| Eco-14 | 2.02 | 1.71 | 3.46 |
| dense MQ-12 | 1.65 | 1.87 | 3.09 |

The one-worker gap is the larger factor on ten of the twelve rows where Zeebra is behind, and it
multiplies into every multicore ratio. The deficit is not uniform: Zeebra scales as grobx does on
Katsura-13 and gains nothing on Noon. Nobody has attributed it by stage.

**How Zeebra uses workers today.** With more than one worker every target is first reduced
against the reducer block alone, in parallel, and a serial pass then finishes each target in
signature order against earlier targets' results (`Engine::eliminate`, design 2 of
[`m31-sigf4-parallel.md`](research/m31-sigf4-parallel.md)). At one worker there is only the serial
pass. A band is four targets against one reducer read, so the reducer-block pass is where it
would live, at any worker count.

*Corrected by package T* ([`m39-t-scaling-attribution.md`](research/m39-t-scaling-attribution.md)
§1): above one worker the dispatcher runs the parallel cascade, whose two passes are both on the
team. Design 2's serial pass runs only on a batch the cascade abandons at a promotion. T's note
also holds the by-stage attribution this section says nobody has made.

## 3. Central bets

- **B1, most sparse-arm products are band-able.** The bet is that at 2³¹ − 1 at least half of the
  sparse arm's products on Katsura, Eco and Chandrasekhar-H are applications of reducer rows that
  two or more of four adjacent targets share. If the engine's products are mostly target against
  earlier target, a band has little to read and the bet fails at the count.
- **B2, the band step survives the engine.** A four-lane step on one 256-bit register (the bench
  host has AVX2; grobx's is SSE2 on two registers) keeps at least half of its standalone lead
  once cells are cold and dense-arm applications sit between the sparse ones.
- **B3, reusing rows pays at 31 bits.** The flat buffer skips about half the symbolic lookups.
  Symbolic preprocessing is a larger share of a 31-bit call than of a 64-bit one, so a mechanism
  that was a bench-host candidate at 64 bits should clear 1.05× here.
- **B4, the scaling deficit sits in a few serial stages.** The bet is that on Eco and dense MQ
  one or two stages hold most of the 8-worker call's serial seconds. If the deficit is spread
  over every stage, the next milestone has no single target.

**Not a bet:** another one-row kernel variant. M38 screened five.

## 4. Work packages

| WP | Issue | Work | Depends on | Bench host |
|---|---|---|---|---|
| A | #1605, #1599 | Freeze Z0 on the commit that carries #1602's fix. Re-read E31 and the E64 guard on the development rows. Take #1599's read as X31's baseline: Zeebra at 1, 4, 8 and 16 workers and grobx's two arms at 1, 4 and 8 threads, on the 22 development rows, in one session | #1602 | yes |
| C | #1606 | The band census, counts only. In the signature engine at 2³¹ − 1: split sparse-arm products into reducer-block and target-against-target applications; with targets grouped four at a time in signature order, count how many lanes share each reducer read; count what a reducer-block pass adds to one-worker products. Reproduce S's band figure in one process and explain its two modes | — | no |
| B | #1607 | The band. Step 1: a standalone four-lane kernel on traces C captures, with a control. Step 2, on a pass: a reducer-block band pass in `src/linalg/lane.rs` and `Engine::eliminate` behind `SigF4Options`, off by default, digests and work counters equal. Step 3: pinned read | C's go rule | steps 1 and 3 |
| U | #1608 | Row reuse. Read the flat buffer at 2³¹ − 1 on the development rows, with `packed_keys` off and on (four arms), as it stands behind `research-adjacent`. On a pass, move it behind a `SigF4Options` switch with its budget, then a pinned read | A's Z0 | both reads |
| T | #1609 | Worker-scaling attribution. Zeebra's stage clocks at 1, 4 and 8 workers and grobx's stage report at 1 and 8 threads, on Eco, dense MQ, Chandrasekhar-H, Katsura and Noon at 2³¹ − 1. Per stage: seconds at each count, speedup, and the seconds that did not shrink. No build | A's Z0 | yes |
| I | #1610 | Integrate, confirm on the untouched BabyBear rows with every score of §1, write §13 | all | yes |

**Counts first.** C decides whether B is built. It needs no bench hour. Counted 2026-12-04
([`m39-band-census.md`](research/m39-band-census.md)): the go rule passes on Katsura-12 and
Chandrasekhar-H 12, and Eco-13 fails its work clause.

**B, read 2026-12-05** ([`m39-b-band.md`](research/m39-b-band.md)): step 1 passes, the off-arm
rule passes, and the adoption gate is met: 1.22× on Chandrasekhar-H and 1.54× on Eco at one
worker, no kernel or 64-bit row slower than Z0 by 2%. The band is merged behind
`SigF4Options::band`, off by default; the verdict is adopt and the flip is I's. A first read
that deferred it compared an incremental build with Z0 (#1626) and is withdrawn.

**T, read 2026-12-05** ([`m39-t-scaling-attribution.md`](research/m39-t-scaling-attribution.md)):
B4 holds. At 8 workers 62–83% of the call is serial, and two stages hold 68% of those seconds on
Eco-13 and 85% on dense MQ-12. T's commit (Z0 plus the stage clocks) is 1.005 of Z0 on Noon-9 and
Noon-10 at one worker, so the clocks are not the Noon gap B's first read met, which was an incremental build (#1626).

**Laptop track (`laptop-dev`).**

| Issue | On the laptop | On the bench host |
|---|---|---|
| #1606 | All of it | Nothing |
| #1607 | The standalone kernel, the engine pass behind its switch, the equality tests | The screen and the pinned read |
| #1608 | Moving the buffer behind a switch, its tests | Both reads |
| #1609 | The stage clocks at more than one worker, if any is missing | The read |
| #1605, #1599, #1610 | Nothing | All of it |

**Nice-to-haves**, labelled `M39`, counted toward no score:

| Issue | What | Why it is here |
|---|---|---|
| #1598 | The bounded checker in one clean session, and why the clock rule voids quiet sessions | Four M38 sessions were void with no foreign load: 3.4 of 6.6 bench hours |
| #1496 | The sketch zero test's timing gate at 31 bits | The route to D31 |
| #1542 | Eco-13's memory | Deterministic, so the laptop can count it |

**Writers are sequential** in `src/linalg/lane.rs` and `Engine::eliminate` (B) and in
`Engine::symbolic` and `table.rs` (U). B and U share no function and can run beside each other.

**Outside the milestone:** any build against the scaling deficit (the next milestone, on T's
table); a one-row kernel variant; bookkeeping and final interreduction, each one family short of
M38's rule; Noon-9; grobx's default route beyond the reported D31; msolve and the small-prime
panel (#1358); AVX-512.

## 5. Panel

M38's, unchanged, so Z0 and the report compare row for row.

- **Fields.** Scored: 2³¹ − 1 (development) and BabyBear (untouched). Guard: 2⁶⁴ − 59.
- **Regimes.** R1 Chandrasekhar-H, R2 Katsura and Eco, R3 dense MQ, R4 Noon.
- **Kernel rows** for B: Eco-13, Katsura-12, Chandrasekhar-H 12 and dense MQ-12 at 2³¹ − 1, with
  Noon-9 as the row that must not move.
- BabyBear's untouched rows are read a third time. Nothing is tuned on them.

## 6. Gates (pre-declared)

- **A family passes a rule** when the geometric mean of its read rows meets the bar and no read
  row is below 1.00×. M38 left this undefined and `packed_keys` turned on it (M38 §13.2); the
  owner confirmed this reading (§11).
- **A score is met** under M36's rule: the regime geometric mean is at most 1.00 with an upper
  95% bound at most 1.05, and no row's median exceeds 1.10.
- **C's go rule.** B is entered only if, on two of Katsura, Eco and Chandrasekhar-H, reducer-block
  applications that two or more lanes of a band share hold at least 50% of the sparse arm's
  products, and the reducer-block pass adds at most 5% to one-worker products. A failed count is
  a reject, and B's hours go to T's second session (§8).
- **B's step 1.** The four-lane kernel is at least 1.5× faster per product than the shipped loop
  on C's traces from two families, the control reads within 1.03×, and the figure is stable
  across five processes.
- **B's adoption.** On a pinned read: at least 1.10× at one worker on two families at 2³¹ − 1 and
  at BabyBear's development rows, no kernel row slower than 1.02× of Z0 at 1 or 8 workers, dense
  MQ and Noon-9 included, every basis digest equal.
- **U's go rule.** The first read has the flat buffer at 1.03× or better on two families at
  2³¹ − 1 with `packed_keys` off or on. Adoption, on the pinned read: at least 1.05× on two
  families, no 64-bit row slower than 1.02×, digests equal, peak memory within 1.10× of Z0.
- **The 64-bit guard.** No change is adopted if it leaves any E64 row slower than 1.02× of Z0. A
  miss is re-read from one binary with a switch before it counts (#1488).
- **The off-arm rule (new, from #1602).** A change that merges behind a switch is read with the
  switch off against Z0 first, as paired arms of one job on the six rows of
  `research/1602-main-vs-z0/chain.py` (PR #1604). It merges only if no row's interval lies
  wholly above 1.01. M38's guard covered adopted changes only, and one switch, `packed_keys`,
  cost `main` 1.0–4.6% for a day.
- **A failed go rule is a reject**, recorded, and its hours are not spent.

## 7. Success tiers

- **Research delivered:** A, C, T and I complete; every package has an adopt, defer or reject;
  the scaling deficit is attributed by stage against grobx.
- **Reuse:** U adopted.
- **Band:** B adopted.
- **E31 narrowed:** no untouched BabyBear row above 1.50, Noon-9 aside. M38 missed this tier with
  ten rows above it.
- **E31 met:** stretch. M38's ceilings put kernels at grobx's rate at 1.31–1.47 with nothing else
  changed, so it needs B and U both and more.

## 8. Budget and stopping

16 bench-session hours: A 4, B 3 (1 for the screen, 2 for the pinned read), U 2.5, T 2.5, I 4.
C has none. If C's rule fails, B's 3 go to T: a second session at 16 workers and at 2⁶⁴ − 59.
One initial experiment and one corrective iteration per package. Insufficient evidence at the cap
is *defer*. M38 spent 9.09 of its 17, 3.4 of them on void sessions; a void session is re-run once
and reported.

Every build is `--release` and is expected to finish inside ten minutes (#1462).

## 9. Order

```
#1602 ─► A ─┬─► U (read ─► switch? ─► pinned) ────────────┐
            ├─► T (attribution) ───────────────────────────┼─► I
C (laptop) ─┴─► B (screen ─► build? ─► pinned) ───────────┘
```

C starts now and does not wait for A.

## 10. Risks

- **The engine may have few band-able products.** Signature order constrains which rows a target
  may use, and at one worker the engine does not separate the reducer block today. C reads this
  for no bench hours; a fail sends B's hours to T.
- **A reducer-block pass may cost work.** Reducing against the reducer block first and finishing
  in signature order is permitted, and it is what more than one worker already does, but its
  one-worker product count has not been compared with the serial pass's. C counts it.
- **The standalone figure may not survive.** #715's bands cut reads 2.47× and time 2%. B's
  adoption is a pinned read of the whole call, and step 1 is only a screen.
- **The flat buffer regressed a development row by 7.4%** (grid-5×5, at most 6% hits) and holds
  up to 256 MiB. U's rule reads memory and the 64-bit guard.
- **`packed_keys` and the buffer may not add.** Their interaction is untested
  (`m38-n-symbolic.md` §6), which is why U reads four arms.
- **T may find the deficit spread thin**, as M38 found the stages outside the kernel. Then the
  report says so and the next milestone is not a multicore one.
- **Clock-rule voids.** Unexplained in M38. If A's first session is void, #1598's second item is
  taken before any other read.
- **BabyBear is read a third time.** It is still untuned-on, but it is no longer fresh. The
  owner kept it over KoalaBear (§11).

## 11. Owner decisions (2026-12-04)

The owner accepted the plan with the default in decisions 1 to 6. Each alternative named is the
one not taken. Decision 7 had no default; the owner decided it the same day.

1. **Single-thread first.** M39 builds against E31 and only attributes the multicore gap. The
   alternative is a multicore milestone now; §2's table is the case against it.
2. **The meaning of "family"** in a rule (§6): geometric mean at the bar with no row below 1.00×.
   Under it `packed_keys` would have been adopted at M38 (1.052× and 1.053× on two families). The
   alternative is M38's reading, every row at the bar. U's four-arm read re-reads `packed_keys`,
   and it is adopted or not there, under this reading.
3. **The off-arm rule** (§6) for anything merged behind a switch. The alternative is M38's guard,
   which read adopted changes only.
4. **X31's definition** (§1): each engine at its fastest of the counts read. The alternative is
   M38's, the faster of 1 and 16.
5. **The budget:** 16 bench-session hours.
6. **The confirmation split:** BabyBear a third time. The alternative is KoalaBear, which no
   milestone has read.
7. **No release for M38.** Nothing was adopted and its six switches are additive; they stay
   under *Unreleased* in `CHANGELOG.md` and ship with M39's release.

## 12. Report

Written by I as §13 of this file, in M38 §13's form: header, status per tier, package
dispositions, the scoreboard, X31, T's attribution, remaining gap, negative results.

## 13. Integration report (#1610)

**One change was adopted: the four-row band, on by default since #1635.** On the untouched
BabyBear rows it takes the exact one-worker dispatcher from 1.43–2.16× behind grobx 0.202.1's
`exact_reduction` to 1.02–1.66×, Noon-10 aside. Two rows stay above 1.50, both dense MQ, which
the band does not move, so the tier *E31 narrowed* is missed by those two rows. Row reuse and
packed keys were read and not adopted. The scaling deficit is attributed by stage (§13.5), and
with the band on it is now the larger factor of the multicore gap on eleven of twelve rows
(§13.4).

### 13.0 Header

- **F:** `origin/main` at `55320494` (tag `measured/1610-m39-integration`): the shipping
  dispatcher (`--engine adaptive`) with default arguments, the band on because it is the
  default. `m34_matrix` built from `git archive` of that commit, `CARGO_INCREMENTAL=0 cargo build
  --release --locked` in an empty target directory, no feature (sha256 `65a022278d54f6de…`).
- **Correction (2026-12-05, #1658):** "shipping" names the route this report measured, not
  the default. `GradedEngine::Adaptive` is opt-in: `F4Options::default()` and the command line
  run conventional F4 ([F4 guide](guide/f4.md#through-the-conventional-entry-points)).
- **Z0:** `6cf14a21` (tag `measured/1605-z0`), package A's binary of the same harness, used by
  verified copy (sha256 `7131c7610cecd313…`). Between Z0 and F `src/` gained the band
  (`linalg::lane::LaneBand`, the sweep in `Engine::eliminate`), `SigF4Options::row_reuse`, off,
  the three stage clocks of #1614, research instruments behind features, and one changed
  default.
- **grobx:** 0.202.1 at `0ac297af` through `tools/external/grobx-driver`, package A's `--release`
  build (sha256 `9d23bd7193018b87…`), **unmodified** in both arms. The driver's source is the
  same at Z0 and F.
- **Builds, both sides:** rustc 1.99.1, `opt-level=3`, thin LTO, 16 codegen units,
  `-C target-cpu=x86-64-v3` (#1459), never `release-fat`.
- **Host:** the bench host (Threadripper PRO 5995WX), publication mode through `tools/bench-job`
  and the unattended drain: CCDs 1–2 reserved, solver CPUs 8–23, 300 s in-solver cap, 16 GiB RSS
  guard, 2026-12-05.
- **Measured at:** `55320494` (§13.3 and §13.4). §13.5 is quoted from package T at `33d3a80a`;
  every other figure is quoted from the note named beside it and keeps that note's commit and
  mode.
- **Since F:** `main` gained a NEON step for the band on aarch64 (#1642), which its note says
  leaves x86-64 untouched. Nothing here was read on it.
- **Evidence:** [`research/1610-m39-integration/`](../research/1610-m39-integration/README.md).
  Every figure of §13.3 and §13.4 is in its generated `tables.md`.

### 13.1 Status

| Tier (§7) | Status | Evidence |
|---|---|---|
| **Research delivered** | **met** | A, C, T and I are complete. Every package has an adopt, defer or reject (§13.2). The scaling deficit is attributed by stage against grobx (§13.5) |
| **Reuse** (U adopted) | **missed** | `row_reuse` reads 1.038× on Katsura and 1.028× on dense MQ against 1.05× on two families; with `packed_keys` 1.051× and 1.037× (§13.2) |
| **Band** (B adopted) | **met** | Every clause of B's adoption gate held on the re-read with clean builds; the default is flipped (#1635). On the untouched rows the band is 1.26× on Chandrasekhar-H, 1.52× on Eco and 1.75× on Katsura, paired against Z0 (§13.3) |
| **E31 narrowed** (no untouched BabyBear row above 1.50, Noon-9 aside) | **missed, by two rows** | Dense MQ-12 is 1.662 and dense MQ-11 1.501, whose interval spans the line. The other ten rows are at 0.33–1.41. M38 missed with ten rows above (§13.3) |
| **E31 met** (stretch) | **missed** | Regime means 1.25, 1.15 and 1.58 outside Noon; nine of thirteen rows above 1.10 |
| **The 64-bit guard**, for the adopted change (§6) | **holds** | All eleven rows at 2⁶⁴ − 59, F against Z0, 4 to 7 pairs a row: Z0 ÷ F is 0.994–1.026, so the slowest row is 0.6% behind Z0 against the 2% the rule allows. F's own `--no-band` arm is within 0.5% of F on every row (§13.3) |

**M39 is scored _band_**: research delivered and the band adopted, with reuse and both E31 tiers
missed. At BabyBear and one worker the exact dispatcher is 1.02–1.66× behind grobx's
`exact_reduction` on twelve rows, where M38 read 1.43–2.16×; Katsura-13, Eco-14 and
Chandrasekhar-H 14 are within 6%. Dense MQ (1.50, 1.66) and Noon-9 (1.62) are where they were.
Against grobx at its fastest thread count the exact dispatcher is 2.0–3.0× behind at its own on
twelve of thirteen rows (§13.4), and on Eco its own fastest count is now one worker.

### 13.2 Package dispositions

| Package | Disposition | Gate figures | PR |
|---|---|---|---|
| A #1605 | **done**: Z0 frozen at `6cf14a21`; E31 and the E64 guard re-read on the development rows | Z0 is 0.97–1.03 of M38's Z0, no interval wholly above 1.01. E31 regime means 1.73, 1.94 and 1.56 at 2³¹ − 1; E64 0.25–0.84 on ten rows, Noon-9 1.47 ([`m39-a-z0.md`](research/m39-a-z0.md)) | #1615 |
| A #1599 | **done**: X31's baseline | At 2³¹ − 1 Zeebra at its fastest count is behind grobx `exact_reduction` at its fastest on 10 of 11 rows, 1.93–3.25; regime means 2.14, 2.54 and 2.74 (the same note, §4) | #1615 |
| C #1606 | **go** | Reads that two or more lanes share hold 91.3% of the sparse arm's products on Katsura-12, 71.7% on Chandrasekhar-H 12 and 82.0% on Eco-13. A reducer-block pass first adds 0.01%, nothing and 23.3%, so Eco-13 fails the work clause and two of three rows pass ([`m39-band-census.md`](research/m39-band-census.md)) | #1616 |
| B #1607 | **adopt**: `SigF4Options::band`, on by default since #1635 | Step 1: 3.62× and 4.32× per product on Katsura-12 and dense MQ-12, in sessions the clock rule marks void. Off arm: 0.997–1.008 of Z0. Pinned: Chandrasekhar-H 1.22×, Eco 1.54×, Katsura-12 1.53× at 2³¹ − 1 and the same at KoalaBear; lowest kernel row dense MQ-12 at 0.987; four 64-bit rows at 1.001–1.007 ([`m39-b-band.md`](research/m39-b-band.md) §5) | #1625, #1627, #1632, #1635 |
| U #1608 | go rule **passed**; adoption **rejected**. `SigF4Options::row_reuse` stays off | Research buffer 1.039–1.046× on four families against 1.03×. The switch, pinned: Katsura 1.038×, dense MQ 1.028× against 1.05× on two families; with `packed_keys` 1.051× and 1.037×, Noon-9 0.985. Off arm 0.992–1.010 of Z0; peak RSS at most 1.034× ([`m39-u-flat-reuse.md`](research/m39-u-flat-reuse.md) §11) | #1618, #1619, #1622, #1624, #1633 |
| U, `packed_keys` (decision 2) | **not adopted**; the switch stays off | Alone 1.024–1.033× by family against 1.05×, under the reading decision 2 fixed. M38's 1.052× and 1.053× carried a lookup cost in the off arm that #1602 removed (the same note, §5) | #1633 |
| T #1609 | **done**: the scaling deficit attributed by stage; B4 holds | At 8 workers 62–83% of the call is serial on nine rows; two stages hold 68% of those seconds on Eco-13 and 85% on dense MQ-12 ([`m39-t-scaling-attribution.md`](research/m39-t-scaling-attribution.md)) | #1614, #1628 |
| I #1610 | **done**: the default flipped, this report | §13.3–13.8 | #1635, this PR |

Outside the packages:

| Issue | State | PR |
|---|---|---|
| #1602, `main` against M38's Z0 | closed before Z0 was frozen: Z0 carries its fix | #1604 |
| #1626, `main` against Z0 on Noon | closed: not a merge. Arms built with `CARGO_INCREMENTAL=1`, which the workstation's shells export, read 5–18% slow on rows of 9 to 11 variables ([`1626-main-vs-z0.md`](research/1626-main-vs-z0.md)) | #1631 |
| #1598, #1496, #1542 (nice-to-haves) | not taken | – |

### 13.3 Scoreboard: the untouched BabyBear rows at F

Job `278737b15162`: the 13 rows M37 §13.3 and M38 §13.3 read at BabyBear, from the same request
files, 5 repetitions, arm order rotated. 30 of its 575 attempts (5.2%) were flagged, all by the
clock rule, and are excluded; the session is not void. Every arm returns the same basis digest on
every row. Seconds are medians of the in-process call; a ratio is the median of the
per-repetition ratios with a paired-bootstrap 95% interval where both arms hold the same clean
repetitions, and a ratio of medians otherwise. grobx's default states no bound;
`exact_reduction` is exact. The M38 columns are its §13.3, at `a12af7bd` against the same grobx.

| Row | n | Exact, 1 | grobx default | grobx exact | D31 | 95% | E31 | 95% | M38 D31 | M38 E31 |
|---|---|--:|--:|--:|--:|---|--:|---|--:|--:|
| eco-12@babybear | 5/5/5 | 0.696 | 0.339 | 0.524 | 2.053 | 1.956–2.276 | 1.329 | 1.278–1.514 | 2.91 | 1.89 |
| eco-13@babybear | 4/4/5 | 3.722 | 1.650 | 3.149 | 2.253 | 2.237–2.328 | 1.182 | 1.152–1.217 | 3.70 | 1.95 |
| eco-14@babybear | 4/5/4 | 25.278 | 14.062 | 24.663 | 1.798 | 1.742–1.826 | 1.023 | 1.019–1.028 | 3.56 | 2.02 |
| gen-chandrasekhar-h-11@babybear | 5/4/4 | 0.550 | 0.385 | 0.390 | 1.429 | 1.405–1.447 | 1.410 | 1.385–1.456 | 1.72 | 1.72 |
| gen-chandrasekhar-h-12@babybear | 5/4/4 | 2.455 | 1.798 | 1.781 | 1.365 | 1.340–1.394 | 1.379 | 1.364–1.407 | 1.77 | 1.78 |
| gen-chandrasekhar-h-13@babybear | 4/4/4 | 11.925 | 9.533 | 9.620 | 1.252 | 1.243–1.275 | 1.242 | 1.223–1.263 | 1.68 | 1.67 |
| gen-chandrasekhar-h-14@babybear | 5/5/4 | 58.923 | 57.259 | 57.634 | 1.022 | 1.020–1.064 | 1.022 | 1.013–1.057 | 1.43 | 1.43 |
| katsura-12@babybear | 5/5/5 | 0.991 | 0.704 | 0.819 | 1.401 | 1.328–1.432 | 1.209 | 1.150–1.222 | 2.18 | 1.89 |
| katsura-13@babybear | 5/5/5 | 5.801 | 4.776 | 5.468 | 1.210 | 1.204–1.238 | 1.058 | 1.043–1.078 | 2.49 | 2.16 |
| mq-full-11-s0@babybear | 3/5/5 | 0.915 | 0.406 | 0.610 | 2.257 | 2.176–2.294 | 1.501 | 1.476–1.513 | 2.35 | 1.51 |
| mq-full-12-s0@babybear | 5/5/5 | 6.473 | 2.385 | 3.899 | 2.720 | 2.679–2.772 | 1.662 | 1.608–1.696 | 2.71 | 1.65 |
| noon-10@babybear | 5/5/5 | 6.295 | 15.405 | 19.224 | 0.409 | 0.406–0.411 | 0.327 | 0.325–0.328 | 0.42 | 0.34 |
| noon-9@babybear | 5/5/5 | 0.881 | 0.548 | 0.545 | 1.615 | 1.570–1.668 | 1.616 | 1.610–1.652 | 1.64 | 1.66 |

Regime geometric means with paired-bootstrap 95% intervals:

| Score | Arms | R1 Chandrasekhar-H | R2 Katsura, Eco | R3 dense MQ | R4 Noon | Verdict |
|---|---|---|---|---|---|---|
| E31 | exact, 1 ÷ grobx `exact_reduction`, 1 | 1.253 (1.245–1.270) | 1.151 (1.134–1.176) | 1.580 (1.551–1.596) | 0.727 (0.724–0.735) | missed in R1, R2 and R3 |
| E31 at M38 | `a12af7bd`, the same rows | 1.641 | 1.987 | 1.578 | 0.751 | |
| D31 | exact, 1 ÷ grobx default, 1 | 1.257 (1.249–1.271) | 1.624 (1.600–1.654) | 2.478 (2.433–2.511) | 0.812 (0.801–0.826) | reported; missed |
| D31 at M38 | `a12af7bd` | 1.644 | 2.804 | 2.521 | 0.833 | |

- **E31 is 1.02–1.66 on every row but Noon-10 (0.33).** M38 read 1.43–2.16 and 0.34. It is lower
  than M38 published on 12 of 13 rows; dense MQ-12 is the one that is not (1.66 against 1.65).
- **Two rows are above 1.50, Noon-9 aside: dense MQ-12 at 1.662 (1.608–1.696) and dense MQ-11 at
  1.501 (1.476–1.513).** M38 had ten. Dense MQ-11 sits on the line: its median is 0.001 over
  and its interval spans 1.50, on three clean repetitions of Zeebra's arm. Eco-12 is under the
  line at 1.329 with an interval that reaches 1.514. Noon-9 is 1.616.
- **The widest rows are now the ones the band does not touch.** Dense MQ and Noon read what they
  read at M38. The rows that were widest at M38, Katsura-13 (2.16) and Eco-14 (2.02), are at
  1.06 and 1.02.
- **Four rows are inside M36's row bound of 1.10**: Eco-14 1.023, Chandrasekhar-H 14 1.022,
  Katsura-13 1.058 and Noon-10. Nine are above it and no regime mean is at 1.00, so E31 is not
  met.
- **The gain grows with the row.** Within each of the three families the larger row is nearer
  grobx: Eco 1.33, 1.18, 1.02; Chandrasekhar-H 1.41, 1.38, 1.24, 1.02; Katsura 1.21, 1.06.
- **D31 is 1.02–2.72, Noon-10 aside (0.41)**; M38 read 1.43–3.70 and 0.42. On Chandrasekhar-H
  it equals E31, since grobx's two arms take the same time there. On Katsura and Eco it fell
  with E31 (2.80 to 1.62). On dense MQ it is where it was (2.48 against 2.52): what separates
  it from E31 there is zero rows, which a probabilistic test skips (#1496).

**The band's gain on the untouched rows, paired.** The control arm ran package A's Z0 binary
beside F's on 11 rows (Eco-14 and Chandrasekhar-H 14 left out for time). Z0 ÷ F, above 1 faster:

| Row | pairs | Z0 (s) | F (s) | Z0 ÷ F | 95% | E31 at F | E31 at Z0 | Peak RSS, F ÷ Z0 |
|---|--:|--:|--:|--:|---|--:|--:|--:|
| eco-12@babybear | 5 | 0.976 | 0.696 | 1.414 | 1.217–1.458 | 1.329 | 1.863 | 1.012 |
| eco-13@babybear | 4 | 6.038 | 3.722 | 1.624 | 1.571–1.784 | 1.182 | 1.917 | 1.018 |
| gen-chandrasekhar-h-11@babybear | 5 | 0.654 | 0.550 | 1.189 | 1.170–1.200 | 1.410 | 1.676 | 1.000 |
| gen-chandrasekhar-h-12@babybear | 5 | 3.115 | 2.455 | 1.276 | 1.244–1.282 | 1.379 | 1.749 | 1.006 |
| gen-chandrasekhar-h-13@babybear | 4 | 15.679 | 11.925 | 1.315 | 1.289–1.324 | 1.242 | 1.630 | 1.001 |
| katsura-12@babybear | 5 | 1.509 | 0.991 | 1.528 | 1.486–1.550 | 1.209 | 1.843 | 1.015 |
| katsura-13@babybear | 4 | 11.663 | 5.801 | 2.013 | 1.982–2.039 | 1.058 | 2.133 | 1.014 |
| mq-full-11-s0@babybear | 3 | 0.921 | 0.915 | 0.999 | 0.994–1.010 | 1.501 | 1.510 | 1.009 |
| mq-full-12-s0@babybear | 5 | 6.360 | 6.473 | 0.978 | 0.961–0.991 | 1.662 | 1.619 | 1.004 |
| noon-10@babybear | 5 | 6.315 | 6.295 | 1.002 | 0.999–1.015 | 0.327 | 0.328 | 1.002 |
| noon-9@babybear | 5 | 0.887 | 0.881 | 0.999 | 0.979–1.057 | 1.616 | 1.617 | 1.002 |

| Family | Untouched BabyBear rows, Z0 ÷ F | B's read at 2³¹ − 1 | B's read at KoalaBear |
|---|---|---|---|
| Chandrasekhar-H | 1.259 (11, 12, 13: 1.189, 1.276, 1.315) | 1.220 (11, 12: 1.177, 1.264) | 1.231 (1.189, 1.275) |
| Eco | 1.515 (12, 13: 1.414, 1.624) | 1.540 (1.433, 1.656) | 1.541 (1.433, 1.657) |
| Katsura | 1.754 (12, 13: 1.528, 2.013) | 1.527, Katsura-12 only | 1.550, Katsura-12 only |
| dense MQ | 0.989 (11, 12: 0.999, 0.978) | 0.987, dense MQ-12 only | not read |
| Noon | 1.001 (9, 10: 0.999, 1.002) | 0.996, Noon-9 only | not read |

- **The band's gain holds on the rows nothing was tuned on.** Row for row it is within 0.03 of
  what B read on the development fields: Chandrasekhar-H 11 1.189 against 1.177 and 1.189,
  Chandrasekhar-H 12 1.276 against 1.264 and 1.275, Katsura-12 1.528 against 1.527 and 1.550,
  Eco-12 1.414 against 1.433, Eco-13 1.624 against 1.656 and 1.657.
- **The rows B's re-read left out read as its withdrawn first read had them**: Katsura-13 is
  2.013 (2.014 there), and Chandrasekhar-H 13, which no read of B's had, is 1.315.
- **Dense MQ-12 is 2.2% slower with the band on** (0.978, interval 0.961–0.991, wholly below
  1.00), and E31 on that row is 1.662 at F against 1.619 at Z0. B read 0.987 on the same system
  at 2³¹ − 1 and its gate allows a kernel row 2%. BabyBear's dense MQ-12 is not one of the
  plan's kernel rows, which are at 2³¹ − 1, and it is not a guard row, so no rule fails on it.
  It is a 2% loss on a default route and is recorded as that (#1643). The guard job read the
  same two systems at 2³¹ − 1 with F's own `--no-band` arm beside them (below).
- **Noon does not move**, as C's count said it could not: it runs no lane batch.
- **Peak RSS is 1.000–1.018 of Z0's.**
- With Z0 as the numerator on the same 11 rows E31's regime means are 1.684, 1.936 and 1.564;
  at F on those rows they are 1.342, 1.191 and 1.580.
- The two rows without a control, across sessions and so only as a direction: Eco-14 took 49.74
  s at M38 and 25.28 s here, Chandrasekhar-H 14 82.12 s and 58.92 s.

**The 64-bit guard, on every guard row.** Job `a835cf2d48cf`: the eleven development rows at
2⁶⁴ − 59, one worker, 7 repetitions, three arms: F, Z0, and `off`, F's binary with `--no-band`.
29 of its 294 attempts (9.9%) were flagged, all by the clock rule, and are excluded; the session
is not void and digests are equal. The rule refuses a change that leaves a row slower than 1.02×
of Z0, which is Z0 ÷ F below 0.980. `off` and F are one binary, the read #1488 asks for before a
miss counts.

| Row | pairs | Z0 (s) | F (s) | Z0 ÷ F | 95% | Z0 ÷ off | 95% | off ÷ F | 95% | Peak RSS, F ÷ Z0 |
|---|--:|--:|--:|--:|---|--:|---|--:|---|--:|
| gen-chandrasekhar-h-11@w59 | 5 | 0.813 | 0.797 | 1.014 | 1.006–1.023 | 1.019 | 1.006–1.031 | 1.003 | 0.986–1.006 | 0.995 |
| gen-chandrasekhar-h-12@w59 | 6 | 3.931 | 3.936 | 1.006 | 0.989–1.014 | 1.006 | 0.999–1.011 | 1.002 | 0.991–1.005 | 1.000 |
| gen-chandrasekhar-h-13@w59 | 5 | 20.424 | 20.586 | 0.994 | 0.993–0.999 | 0.995 | 0.993–0.996 | 1.000 | 0.997–1.004 | 1.001 |
| katsura-12@w59 | 6 | 2.466 | 2.469 | 0.997 | 0.985–1.002 | 1.004 | 0.994–1.008 | 0.997 | 0.982–0.999 | 0.998 |
| katsura-13@w59 | 4 | 18.715 | 18.760 | 0.998 | 0.995–1.002 | 1.001 | 0.998–1.002 | 0.998 | 0.994–0.999 | 1.000 |
| eco-12@w59 | 6 | 1.324 | 1.314 | 1.008 | 0.999–1.019 | 1.005 | 0.992–1.018 | 1.001 | 0.994–1.014 | 0.999 |
| eco-13@w59 | 6 | 8.622 | 8.700 | 0.998 | 0.988–1.019 | 1.001 | 0.992–1.035 | 0.995 | 0.982–1.000 | 1.001 |
| mq-full-11-s0@w59 | 6 | 2.862 | 2.781 | 1.026 | 1.011–1.036 | 1.023 | 1.014–1.034 | 1.003 | 0.991–1.008 | 0.997 |
| mq-full-12-s0@w59 | 6 | 19.057 | 19.017 | 1.002 | 0.998–1.008 | 1.001 | 0.998–1.005 | 1.002 | 0.997–1.005 | 1.000 |
| noon-9@w59 | 7 | 0.915 | 0.914 | 0.999 | 0.995–1.006 | 0.996 | 0.993–1.007 | 1.005 | 0.997–1.006 | 1.002 |
| noon-10@w59 | 7 | 6.530 | 6.553 | 0.996 | 0.994–0.998 | 1.001 | 0.998–1.005 | 0.995 | 0.991–0.998 | 1.000 |

- **The guard holds on all eleven rows.** Z0 ÷ F is 0.994–1.026 with a geometric mean of 1.003;
  no row's median is below 0.980 and no interval reaches it (the lowest bound is 0.985, on
  Katsura-12). B had read four of these rows; the seven it left out are Chandrasekhar-H 12 and
  13, Katsura-13, Eco-13, dense MQ-11 and 12 and Noon-10.
- **The switch does nothing at 64 bits, as designed**: `off` ÷ F is 0.995–1.005.
- Chandrasekhar-H 13 (0.994, interval 0.993–0.999) and Noon-10 (0.996, 0.994–0.998) are slower
  than Z0 by 0.4–0.6% with intervals wholly below 1.00. Both are inside the rule.
- Dense MQ-11 is 2.3–2.6% *faster* than Z0 at 2⁶⁴ − 59, band on or off: the binary, not the
  switch.

**The open rows at 2³¹ − 1**, the same job and arms, where B's re-read had left dense MQ-11
unread and dense MQ-12 at 0.987:

| Row | pairs | Z0 (s) | F (s) | Z0 ÷ F | 95% | Z0 ÷ off | 95% | off ÷ F | 95% | Peak RSS, F ÷ Z0 |
|---|--:|--:|--:|--:|---|--:|---|--:|---|--:|
| mq-full-11-s0@m31 | 6 | 0.896 | 0.911 | 0.983 | 0.975–0.993 | 0.978 | 0.972–0.997 | 1.009 | 1.003–1.014 | 0.997 |
| mq-full-12-s0@m31 | 6 | 6.212 | 6.293 | 0.988 | 0.981–0.997 | 0.996 | 0.992–1.001 | 0.992 | 0.985–1.000 | 1.001 |
| noon-9@m31 | 6 | 0.907 | 0.906 | 1.000 | 0.990–1.010 | 0.995 | 0.991–1.003 | 1.002 | 0.997–1.012 | 1.000 |

- **Dense MQ-12 is 1.2% slower than Z0** (0.988, interval 0.981–0.997), as B read it. One
  binary puts 0.8% of that on the band (`off` ÷ F 0.992, interval reaching 1.000) and 0.4% on
  the build.
- **Dense MQ-11 is 1.7% slower than Z0, and that is not the band**: with the switch off the same
  binary is 2.2% slower (0.978, interval 0.972–0.997), and the band is 0.9% faster than the
  switch off. F's binary with every switch off is slower than Z0 on this row. B's and U's
  off-arm reads had the BabyBear row at 1.003 and 0.992 of Z0's time at earlier commits, so
  either a later merge or code placement moved it; this read cannot tell which (#1643).
- **Noon-9 does not move**: 1.000 (0.990–1.010).
- No kernel row is slower than 1.02× of Z0 here, so B's adoption clause stands on the two rows
  it had not settled. The lowest bound of any interval is 0.975, on dense MQ-11.

### 13.4 X31: each engine at its fastest count (reported, not scored)

The same job: Zeebra's exact arm at 1, 4, 8 and 16 workers and grobx `exact_reduction` at 1, 4
and 8 threads, so no ratio here crosses two sessions, which M38 §13.4's did. Median seconds over
the clean repetitions (5, or 3 to 4 where the clock rule took some):

| Row | Exact, 1 | 4 | 8 | 16 | grobx exact, 1 | 4 | 8 |
|---|--:|--:|--:|--:|--:|--:|--:|
| eco-12@babybear | 0.696 | 0.906 | 0.862 | 0.879 | 0.524 | 0.307 | 0.363 |
| eco-13@babybear | 3.722 [4] | 5.610 [4] | 4.963 | 4.679 | 3.149 | 1.535 [4] | 1.421 |
| eco-14@babybear | 25.278 [4] | 42.967 [4] | 35.519 | 31.969 | 24.663 [4] | 10.758 [4] | 9.327 |
| gen-chandrasekhar-h-11@babybear | 0.550 | 0.491 [4] | 0.485 | 0.522 | 0.390 [4] | 0.256 [4] | 0.242 |
| gen-chandrasekhar-h-12@babybear | 2.455 | 2.205 | 2.127 | 2.125 | 1.781 [4] | 0.997 [4] | 0.922 |
| gen-chandrasekhar-h-13@babybear | 11.925 [4] | 10.638 [4] | 9.844 | 9.526 | 9.620 [4] | 4.671 [4] | 4.078 |
| gen-chandrasekhar-h-14@babybear | 58.923 | 51.456 [4] | 47.559 | 45.315 | 57.634 [4] | 25.714 [4] | 21.051 |
| katsura-12@babybear | 0.991 | 0.808 | 0.704 | 0.748 | 0.819 | 0.381 | 0.308 |
| katsura-13@babybear | 5.801 | 5.010 [4] | 4.047 | 3.530 | 5.468 | 2.182 | 1.656 |
| mq-full-11-s0@babybear | 0.915 [3] | 0.570 [4] | 0.527 | 0.599 | 0.610 | 0.243 | 0.190 |
| mq-full-12-s0@babybear | 6.473 | 3.260 | 2.854 | 2.758 | 3.899 | 1.282 | 0.919 |
| noon-10@babybear | 6.295 | 6.162 | 6.078 | 6.164 | 19.224 | 16.164 | 15.781 |
| noon-9@babybear | 0.881 | 0.868 | 0.880 | 0.940 | 0.545 | 0.406 | 0.389 |

X31 is Zeebra at its fastest count over grobx at its fastest, a ratio of medians with each side
resampled; the counts taken are in brackets, Zeebra's first. *Scaling deficit* is X31 over the
one-worker gap. *M38* is its §13.4 "all counts read" column, which had no 4-thread grobx arm and
took its one-worker cells from another session.

| Row | X31 | 95% | One-worker gap | Scaling deficit | Exact@8 ÷ grobx@8 | Zeebra best ÷ own 1 | grobx best ÷ own 1 | M38 |
|---|--:|---|--:|--:|--:|--:|--:|--:|
| eco-12@babybear | 2.26 (1, 4) | 2.168–2.565 | 1.33 | 1.70 | 2.38 | 1.00 | 0.59 | 2.40 |
| eco-13@babybear | 2.62 (1, 8) | 2.581–2.699 | 1.18 | 2.22 | 3.49 | 1.00 | 0.45 | 3.30 |
| eco-14@babybear | 2.71 (1, 8) | 2.677–2.747 | 1.02 | 2.64 | 3.81 | 1.00 | 0.38 | 3.46 |
| gen-chandrasekhar-h-11@babybear | 2.00 (8, 8) | 1.982–2.010 | 1.41 | 1.42 | 2.00 | 0.88 | 0.62 | 2.06 |
| gen-chandrasekhar-h-12@babybear | 2.30 (16, 8) | 2.188–2.565 | 1.38 | 1.67 | 2.31 | 0.87 | 0.52 | 2.36 |
| gen-chandrasekhar-h-13@babybear | 2.34 (16, 8) | 2.298–2.445 | 1.24 | 1.88 | 2.41 | 0.80 | 0.42 | 2.40 |
| gen-chandrasekhar-h-14@babybear | 2.15 (16, 8) | 2.134–2.199 | 1.02 | 2.11 | 2.26 | 0.77 | 0.37 | 2.25 |
| katsura-12@babybear | 2.28 (8, 8) | 2.229–2.353 | 1.21 | 1.89 | 2.28 | 0.71 | 0.38 | 2.35 |
| katsura-13@babybear | 2.13 (16, 8) | 2.110–2.161 | 1.06 | 2.01 | 2.44 | 0.61 | 0.30 | 2.21 |
| mq-full-11-s0@babybear | 2.77 (8, 8) | 2.748–2.810 | 1.50 | 1.85 | 2.77 | 0.58 | 0.31 | 2.82 |
| mq-full-12-s0@babybear | 3.00 (16, 8) | 2.976–3.057 | 1.66 | 1.81 | 3.10 | 0.43 | 0.24 | 3.09 |
| noon-10@babybear | 0.39 (8, 8) | 0.382–0.388 | 0.33 | 1.18 | 0.39 | 0.97 | 0.82 | 0.40 |
| noon-9@babybear | 2.23 (4, 8) | 2.190–2.266 | 1.62 | 1.38 | 2.26 | 0.98 | 0.71 | 2.25 |

- **X31 is 2.00–3.00 on twelve of thirteen rows; Noon-10 is 0.39.** Regime means: Chandrasekhar-H
  2.19, Katsura and Eco 2.36, dense MQ 2.88. Package A's baseline at 2³¹ − 1 on the development
  rows was 2.14, 2.54 and 2.74.
- **The band moved X31 on Eco only, and by less than it moved E31.** Eco-12 is 2.26 against
  M38's 2.40, Eco-13 2.62 against 3.30 and Eco-14 2.71 against 3.46; every other row is within
  0.10 of M38's column, which is no more than two sessions differ by. The band runs at one
  worker. Above one the dispatcher takes the parallel cascade, which the switch does not reach,
  so Zeebra's times at 4, 8 and 16 workers are within 4% of M38's.
- **On Eco, one worker is now Zeebra's fastest count.** Eco-13 takes 3.72 s at one worker and
  5.61, 4.96 and 4.68 s at 4, 8 and 16; Eco-14 25.28 s against 42.97, 35.52 and 31.97; Eco-12
  0.70 s against 0.86 at best. A caller who asks the dispatcher for more than one worker on
  these rows gets a slower solve than one who asks for one (#1641). On Katsura and
  Chandrasekhar-H more workers still pay, by less than before: Katsura-13's best count takes
  0.61 of its one-worker time where M38 read 0.31.
- **The scaling deficit is now the larger factor on eleven of the twelve rows where Zeebra is
  behind**; Noon-9 is the exception. At M38 the one-worker gap was the larger on ten of twelve.
  The one-worker gap is 1.02–1.66 on those rows here and the deficit 1.38–2.64: the one-worker
  engine moved and the multicore one did not.
- **grobx's fastest count is 8 threads on twelve rows and 4 on Eco-12**; its best count takes
  0.24–0.82 of its one-thread time.
- grobx's default route was not read above one thread here. M38 §13.4 has it at 8 and 16.

### 13.5 The scaling deficit by stage (package T)

Quoted from [`m39-t-scaling-attribution.md`](research/m39-t-scaling-attribution.md): development
rows at 2³¹ − 1, publication mode, at `33d3a80a` (Z0 plus the stage clocks of #1614). Nothing
here was re-read by I, no BabyBear row has been attributed, and the read is of Z0: the band is
not in it.

| Row | Zeebra 1→8 | grobx 1→8 | Gap at 1 | Gap at 8 | Deficit | Serial share of the 8-worker call | Largest serial stages (share of serial seconds) |
|---|--:|--:|--:|--:|--:|--:|---|
| Eco-12 | 1.15 | 1.45 | 1.82 | 2.31 | 1.26 | 74% | symbolic 28%, bookkeeping 27%, serial pass 27% |
| Eco-13 | 1.25 | 2.19 | 1.95 | 3.42 | 1.76 | 69% | serial pass 38%, symbolic 25% |
| dense MQ-11 | 1.74 | 3.22 | 1.47 | 2.72 | 1.85 | 81% | symbolic 42%, interreduction 41% |
| dense MQ-12 | 2.34 | 4.27 | 1.59 | 2.89 | 1.82 | 73% | interreduction 48%, symbolic 37% |
| Chandrasekhar-H 11 | 1.40 | 1.57 | 1.73 | 1.95 | 1.13 | 83% | bookkeeping 43%, symbolic 37% |
| Chandrasekhar-H 12 | 1.51 | 1.94 | 1.73 | 2.22 | 1.28 | 83% | bookkeeping 52%, symbolic 31% |
| Chandrasekhar-H 13 | 1.61 | 2.36 | 1.64 | 2.41 | 1.47 | 83% | bookkeeping 56%, symbolic 28% |
| Katsura-12 | 2.12 | 2.66 | 1.83 | 2.29 | 1.25 | 73% | symbolic 53%, interreduction 18% |
| Katsura-13 | 2.92 | 3.33 | 2.14 | 2.44 | 1.14 | 62% | symbolic 63%, interreduction 14% |
| Noon-9 | 0.99 | 1.39 | 1.66 | 2.34 | 1.41 | 96% | symbolic 49%, bookkeeping 27% |

- **B4 holds.** On Eco and dense MQ two stages hold 62–68% and 83–85% of the 8-worker call's
  serial seconds, and the serial seconds are 69–81% of the call. The pair is not the same pair
  on the two families, and no one stage holds most on either.
- **The deficit is in the stages Zeebra runs on one thread and grobx runs on its threads.** From
  1 to 8 threads grobx's symbolic preprocessing gains 1.7–3.9×, its final interreduction
  1.1–5.0× and its bookkeeping 1.0–2.4×. Zeebra's are 0.85–1.04×.
- **It is not in the team's passes.** On equal work they scale 3.5–6.3× from 1 to 8 on dense MQ,
  Katsura and Chandrasekhar-H with the team 88–97% occupied; their scaling loss is 7–11% of the
  8-worker call.
- **Symbolic preprocessing is the first or second serial part on all ten rows**, 23–63% of the
  8-worker gap, and it is also 2.4–4.3× grobx's at one worker.
- **Eco.** Nine of Eco-13's 27 batches are abandoned by the cascade at a promotion and finished
  on one thread: 1.27 s, 26% of the 8-worker call. Above one worker the row also makes 23.3%
  more elimination products (C's count, reproduced).
- **The plan's §2 was corrected**: above one worker the dispatcher runs the parallel cascade,
  not design 2's serial finish.

### 13.6 Remaining gap

| Gap | Size | Where the evidence is |
|---|---|---|
| The 31-bit field, exact, one worker | E31 1.02–1.66 on BabyBear, Noon-10 aside; regime means 1.25, 1.15 and 1.58 | §13.3 |
| Dense MQ, exact, one worker | 1.50 and 1.66, unmoved; the band reads 0.98–1.00 there | §13.3. `band_min_sparse_percent` is meant to keep its dense-stored blocks out of the sweep; whether it does was not counted (#1643). A's stage table has final interreduction at 13% of the call over grobx's on this family and symbolic preprocessing at 9% (M38 §13.5) |
| Noon-9 | 1.62 exact and default at one worker; 2.23 at the fastest counts | §13.3, §13.4; #1416. No lane batch, so no band |
| The small rows of the banded families | Chandrasekhar-H 11 and 12 at 1.41 and 1.38, Eco-12 1.33, Katsura-12 1.21, against 1.02–1.06 on the largest row of each | §13.3. The band's gain grows with the row |
| grobx's default at 31 bits, one worker | D31 1.02–2.72, Noon-10 aside; 1.62 on Katsura and Eco, 2.48 on dense MQ | §13.3; #1496 |
| Multicore at 31 bits | X31 2.00–3.00 on twelve of thirteen rows; regime means 2.19, 2.36, 2.88 | §13.4 |
| The band above one worker | On Eco the dispatcher at 4, 8 and 16 workers is 1.24–1.26× slower than at one | §13.4; #1641 |
| The serial stages at 8 workers | 62–83% of the call; symbolic preprocessing first or second on every row | §13.5 |
| Symbolic preprocessing, one worker | 2.4–4.3× grobx's on every row; `row_reuse` takes 1.6–4.3% of the call and is not adopted | §13.5, §13.7 |

### 13.7 Negative results and follow-ups

- **E31 narrowed is missed on dense MQ, which nothing M39 built moves** (§13.3). The band
  reads 0.98–1.00 there, `row_reuse` 1.016–1.039 and it is not adopted. Dense MQ-12 is 1.66 at
  F, 1.65 at M38.
- **The band stops at one worker** (§13.4, #1641). X31 moved on Eco alone, and on Eco the
  dispatcher is now slower at 4, 8 and 16 workers than at one.
- **F is 1–2% slower than Z0 on dense MQ at 31 bits** (§13.3, #1643): 0.8% of it is the band on
  dense MQ-12; on dense MQ-11 it is the binary with the switch off, unattributed.
- **Row reuse gains 2–4% and misses a 5% bar** (U, #1608). The switch is 1.007–1.043× on the
  five rows read at 2³¹ − 1 and 1.016–1.027× on three 64-bit rows, with nothing slower than Z0
  and 1–3% of memory. B3, that a mechanism worth a bench-host read at 64 bits would clear 1.05×
  at 31, did not hold.
- **`packed_keys` is not adopted, under the reading the owner fixed** (decision 2). Alone it is
  1.024–1.033× by family against 1.05×. With `row_reuse` it passes on Katsura (1.051×), misses
  on dense MQ (1.037×) and costs Noon-9 1.5%. The two add only in part.
- **The research buffer's memory was the wrong thing to fear.** It held 1.13–1.24× of the off
  arm's peak RSS; the shipped switch holds 1.01–1.03×. Speed is what rejected it.
- **Eco-13 fails C's work clause**: a reducer-block pass first costs 23.3% more products at one
  worker. The band that was built sweeps the serial pass itself and adds no product, which is
  why Eco gains the most and not the least.
- **B's first verdict was a build artifact and is withdrawn** (#1626). Job `f13fbf073ecf` (82
  bench minutes, a valid session) compared `band` and `off` arms built with `CARGO_INCREMENTAL=1`
  against a Z0 built with `0`. It read Noon-9 at 0.915 and five 64-bit rows slower than 1.02×,
  understated the gains (Chandrasekhar-H 1.14 against 1.22, Eco 1.51 against 1.54), and
  deferred the band. An incremental `--release` build leaves the monomial product out of line
  and is 5–18% slower on rows of 9 to 11 variables. The build stamp does not record the setting
  (#1629).
- **Void sessions.** The clock rule voided four sessions, every one in development mode with
  builds running on the other CCDs:

  | Package | Job | Flagged | Bench minutes | Then |
  |---|---|---|--:|---|
  | U #1608 | `319b56084eea` | 168 of 480 (35%) | 61 | re-run in publication mode as `d9a4df80785a` (47 of 450), which decides |
  | B #1607, screen | `21b1bf653bee` | 5 of 9 processes | 24 for the two | re-run once, void again |
  | B #1607, screen | `a6ee269a7426` | 5 of 15 processes | | **not re-run.** Step 1 is read as met from ratios paired inside a process (least over 24 processes 2.54× against 1.5×); no session of the screen is clean |
  | B #1607, off arm | `01c1dcc285ee` | 52 of 108 | 11 | nothing quoted; the off arm was re-read twice |

  No publication-mode session of M39 was void. M38's four void sessions had no foreign load
  recorded; these had builds on the other CCDs moving the boost clock (U's note measured 4.10
  GHz with no compiler elsewhere and 3.83 with four). #1598's question stands for the quiet case.
- **The drain held package A's jobs for 4.6 hours of wall time** (#1623): a held job is not
  retried until the pass ends, and `run.mode_wait_seconds` is spent by run time.
- **The competitive board was not appended** (`research/competitive/`): M38's integration
  did not append it either.
- **Not done:** #1598, #1496 and #1542; a stage attribution at BabyBear or with the band on; T's
  second session (16 workers, 2⁶⁴ − 59), which was conditional on C failing; grobx's default
  route above one thread on the untouched rows; KoalaBear, msolve, Singular or Groebner.jl on
  the untouched rows; the 64-bit untouched rows.

**Open follow-ups.**

| Follow-up | Where |
|---|---|
| The band above one worker: sweep the parallel cascade's passes, or keep the dispatcher from choosing a slower count on Eco | #1641, filed by this package |
| Dense MQ at 31 bits, 1–2% slower at F than at Z0: count the sweep's batches there, and attribute dense MQ-11's off-arm 2.2% | #1643, filed by this package |
| The build stamp does not record `CARGO_INCREMENTAL`, and `bench-job` reads an incremental arm against a non-incremental one | #1629 |
| The drain: a held job is not retried until the pass ends; `mode_wait_seconds` is spent by run time | #1623 |
| Inline the monomial product, quotient and signature mask: 2–7.5% at 12 variables, −2.4% on Noon-9. It moves Z0, so it belongs at a milestone boundary | #1630 |
| Charge the row-reuse buffer to `max_live_bytes` | #1634 |
| The retained parallel symbolic stage, the first stage of T's ranking | #1040 |
| The sketch zero test's timing gate at 31 bits, the route to D31 | #1496 |
| The bounded checker in one clean session; why the clock rule voids quiet sessions | #1598 |
| Eco-13's memory | #1542 |

**Release.** Prepared and not published: 0.5.0, cut from this report's commit. M38's six
switches and M39's `band`, `row_reuse` and stage clocks are additive fields on structs that are
not `#[non_exhaustive]`, which `CHANGELOG.md` records as breaking for an exhaustive literal, so
the version is a new `y`. The one behaviour change is the band's default, which leaves every
basis, batch and work counter as it was. Publishing is the owner's decision.

### 13.8 Budget

Bench-session hours against §8.

| Package | Spent | Budget | Sessions |
|---|--:|--:|---|
| A | 3.49 | 4 | two publication jobs, 91 and 118 minutes, neither void ([`m39-a-z0.md`](research/m39-a-z0.md) §8) |
| C | 0 | – | counts on the laptop |
| B | 2.83 | 3 | the screen's two development sessions, both void (24 minutes); a void off-arm job (11); the withdrawn read (82); the re-read that decides (53) |
| U | 2.75 | 2.5 + 0.5 | 61 minutes void and 58.5 in stage 1; 12.6 and 32.8 in stage 2. The 0.5 is an orchestrator reallocation inside the 16; the plan gives C no hours to take it from, so it came out of the milestone's margin |
| T | 1.07 | 2.5 | one job and a corrective off-arm job, 64 minutes |
| I | 3.27 | 4 | two publication jobs, 144.1 and 52.2 minutes, neither void and neither re-run |
| **Total** | **13.41** | **16** | |

#1626's two development jobs, `4607a058bbd9` (57.6 minutes) and `ea70093d713f` (25.1), are 1.38
hours outside every package's budget: they were what it took to find that B's first read
compared two builds. With them the bench host ran 14.79 hours for M39. Of the 16, 1.60
hours were void sessions (U 61 minutes, B 35) and 1.37 were B's withdrawn read; the 2.59 hours
left over are the unspent margins of T (1.43), I (0.73), A (0.51) and B (0.17),
less U's 0.25 over its 2.5.

### 13.9 What the next plan stands on

- **The one-worker engine is no longer the larger factor.** With the band, E31 on the largest
  row of each banded family is 1.02–1.06 and the multicore ratio on the same rows is 2.1–2.7.
  §13.4 has the scaling deficit larger than the one-worker gap on eleven of twelve rows.
- **T's table is the multicore plan's base** (§13.5). Symbolic preprocessing is serial in Zeebra
  at every worker count, first or second among the serial parts on all ten rows, 23–63% of the
  8-worker gap, and 2.4–4.3× grobx's at one worker: the one-thread remedy and the scaling remedy
  are the same stage (#1040 holds the retained parallel stage). After it: final interreduction
  on dense MQ (51% of that family's gap), bookkeeping on Chandrasekhar-H (33–50%).
- **Eco's abandoned batches.** Nine of Eco-13's 27 batches are abandoned by the cascade at a
  promotion and finished on one thread, 26% of its 8-worker call, and above one worker the row
  makes 23.3% more products. A cascade that survives a promotion, or redoes only the targets
  after it, needs no new parallel stage.
- **The band is a one-worker mechanism today** (#1641). T's read is of Z0, without the band;
  it has the team's passes at 17–38% of the 8-worker call, which bounds what a banded cascade
  could gain there. On Eco the dispatcher should not be slower with more workers than with one.
- **Dense MQ is the one-worker remainder**: 1.50 and 1.66, and the row the band costs 2%.
  At 2³¹ − 1 one binary puts 0.8% of dense MQ-12's loss on the band and none of dense MQ-11's
  (§13.3). Whether the sweep enters any dense MQ batch was not counted: `m34_matrix --engine
  adaptive` does not report `band_rows` (#1643). The family's gap is outside elimination:
  final interreduction and symbolic preprocessing (M38 §13.5).
- **What the read does not cover**: T's attribution was taken at 2³¹ − 1 on the development
  rows, before the band. A plan that builds on its shares should re-read them at F first: the
  band removes one-worker seconds from elimination, so every other stage's share is larger now.
