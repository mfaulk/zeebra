# M39 — The 31-bit Engine: Bands, Row Reuse, and Where the Workers Stall

**Status:** accepted 2026-12-04, with the default in each of §11's decisions; M38 gets no
release (decision 7).
**Tracking issue:** #1611.
**Predecessor:** M38 — The Exact 31-bit Quadrant
([`MILESTONE-SPARSE-LANE.md`](MILESTONE-SPARSE-LANE.md); tracker #1565, report §13): *research
delivered*, nothing adopted.
**Planning base:** `main` at `6a9e5995` (2026-12-04) plus #1602's fix, release 0.4.0. Z0 is frozen
by package A on the commit that carries the fix.
**Competitor:** grobx v0.202.1 (`0ac297af76c594162e0de80578be9a84e0d3d795`), M38's pin, unchanged.
**Measured at:** `a12af7bd` (M38 §13.3 and §13.4: BabyBear, publication mode) and `a70aa22a` (the
stage attribution at 2³¹ − 1), both sides built with `--release`. This plan measures nothing:
every figure is quoted from the note, issue or report named beside it and keeps that source's
commit and mode.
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
