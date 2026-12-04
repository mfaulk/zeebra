# M38 — The Exact 31-bit Quadrant: the Call outside the Kernel, and the Sparse Arm

**Status:** accepted, 2026-12-03, with the default in each of §11's decisions.
**Tracking issue:** #1565.
**Predecessor:** M37 — Prime-Field Throughput and the Exact Quadrants against grobx
([`MILESTONE-PRIME-FIELD-THROUGHPUT.md`](MILESTONE-PRIME-FIELD-THROUGHPUT.md); tracker #1426, report
§13): *research delivered*; the 31-bit exact tier missed.
**Planning base:** `main` at `02487dce` (2026-12-03), release 0.4.0.
**Competitor:** grobx v0.202.1 (`0ac297af76c594162e0de80578be9a84e0d3d795`), pinned by #1549. The
grobx figures of §2 are against v0.155.1 (`8005a2a1670a7264617a6f49eeb2618d7fa21701`), M37's pin;
§2b shows that its one-thread times carry over.
**Measured at:** not measured here — every figure is quoted. §2b quotes
[`research/grobx-0202-read.md`](research/grobx-0202-read.md), measured at Zeebra `c2f02439` built
with `--release`; every other figure is quoted from the note, issue or report named beside it and
keeps that source's commit and mode.
**Project:** [Zeebra #7](https://github.com/users/mfaulk/projects/7); label `M38`.

**Focus.** M37 left the exact dispatcher ahead of grobx at 64-bit primes on every row but Noon-9,
and 1.29–2.07× behind at BabyBear. It ruled out storage conversion as the cause and located the
time: on Eco, Katsura and Chandrasekhar-H, a third to a half of a 31-bit call is one scalar loop,
the sparse arm of the lane. That loop is the smaller half of the gap. The time Zeebra spends
outside the lane kernel is already 0.7–1.1 of grobx's whole call (§2c, an estimate), so M38
attributes the 31-bit call against grobx by stage first, spends most of its hours on the stages
outside the kernel, and screens the sparse arm before building anything in it.

## 1. Objective

Cut E31, the exact one-worker ratio against grobx at the 31-bit fields. Attribute the 31-bit call
against grobx by stage, build against the largest stages outside the lane kernel, and adopt a
faster sparse arm only if a standalone read earns it.

| Score | Zeebra arm | grobx arm |
|---|---|---|
| E31: exact, at 2³¹ − 1 and BabyBear | dispatcher, 1 worker | random tests gated off (`grobx-gated`, *modified*, #1332) |
| E64 (guard) | dispatcher, 1 worker | as E31 |
| D31, multicore (reported) | dispatcher, 1 and 16 workers | default route; exact arm, each engine at the better of 1 and 16 threads |
| msolve (reported) | dispatcher | unscored, read by I |
| GF(65521) (reported) | dispatcher, 1 worker | grobx `exact_reduction` and default; msolve exact and probabilistic. Read once by G |

M37's definitions carry over unchanged: guarantee matched to guarantee, medians with a paired
bootstrap, publication mode, and `--release` on both sides of every ratio (#1459).

## 2. Where it stands

| Fact | Figure | Source |
|---|---|---|
| E31 on the untouched BabyBear rows | 1.29–2.07, Noon-10 aside. Regime means: Chandrasekhar-H 1.59, Katsura and Eco 1.92, dense MQ 1.58 | M37 §13.3, at `66549b26` |
| E31 on the development rows at 2³¹ − 1 | 1.35–2.22, Noon-10 aside | [`m37-z0-scores.md`](research/m37-z0-scores.md) §2, at `3778ffd4` |
| Conversion and off-lane work | 3.6–7.7% of the call; not the cause | [`m37-lane-conversion-count.md`](research/m37-lane-conversion-count.md) §1, at `942bd421`, development mode |
| The lane kernel | 39–62% of the call | same, §3 |
| The sparse arm | 34–58% of the call on Eco, Katsura and Chandrasekhar-H; 3% on dense MQ | same, §4 |
| The sparse arm's code | 12 scalar instructions an entry, one bounds check, `bound` reloaded from the stack | [`cpu-performance-review.md`](research/cpu-performance-review.md) §5.2, at `3176a60e` |
| Segmented pivots at runs of 8 or more | Bound 1.03–1.05× on Eco and Chandrasekhar-H, 1.27× on Katsura if the runs cost nothing. Rejected | [`m37-sparse-arm-runs.md`](research/m37-sparse-arm-runs.md) §3, counts at `0dc3909a` |
| Runs of 4 to 7 | 40–49% of sparse products on Eco and Chandrasekhar-H. Bound at a threshold of 4: 1.16–1.33× if such runs go 4× faster. With per-run overhead charged and such runs 2× faster, 1.114× on Eco-13 and 1.044–1.053× on Katsura and Chandrasekhar-H: R's go rule fails | same, §1 and §3; [`m38-lane-run-overhead.md`](research/m38-lane-run-overhead.md) (#1584) |

**The sparse arm cannot close E31 by itself.** The table below multiplies #1414's time shares by
Z0's ratios on the same rows at 2³¹ − 1. The shares are development reads that predate #1407,
#1434 and #1415, and the ratios are publication reads, so it is an estimate and not a measurement.

| Row | Sparse arm, of the call | E31 at Z0 | E31 if the arm ran 2× faster | E31 if the arm cost nothing |
|---|--:|--:|--:|--:|
| `eco-12@m31` | 44.0% | 1.95 | 1.52 | 1.09 |
| `eco-13@m31` | 58.0% | 2.09 | 1.48 | 0.88 |
| `katsura-12@m31` | 41.1% | 1.95 | 1.55 | 1.15 |
| `gen-chandrasekhar-h-12@m31` | 33.9% | 1.81 | 1.50 | 1.19 |
| `mq-full-11-s0@m31` | 3.2% | 1.65 | 1.62 | 1.60 |

Four consequences shape the plan:

1. **A realistic kernel gain leaves every family near 1.5.** Meeting E31 needs the rest of the
   call as well, and that rest has not been attributed against grobx at a 31-bit field. The last
   stage-by-stage comparison ([`m33-grobx-attribution.md`](research/m33-grobx-attribution.md)) was
   at a 64-bit prime, where it found grobx's symbolic stage 5.1–9.7× cheaper than Zeebra's.
2. **Dense MQ is not a sparse-arm row.** Its 1.58 has to come from the dense arm (44% of its
   call), symbolic preprocessing (18%) and final interreduction (18%, on field rows).
3. **Noon-9 has no sparse arm at all.** The reuse rule keeps every batch on field rows
   (`m37-sparse-arm-runs.md` §6.1). It stays #1416's problem and is not scored here.
4. **The stages outside the kernel are the larger half** (§2c). They get most of the hours, and
   the sparse arm gets a screen before it gets a build.

### 2c. The time outside the lane kernel

An estimate, not a measurement. It applies #1414's lane-kernel share of the call (development
mode at 2³¹ − 1, `942bd421`, before #1407, #1434 and #1415) to M37 §13.3's publication times on
the same systems at BabyBear (`66549b26`). The fields and commits differ; A re-takes it.

| System | Zeebra exact, 1 worker | Lane kernel, of the call | Zeebra outside the kernel | grobx gated, whole call | Outside ÷ grobx |
|---|--:|--:|--:|--:|--:|
| Eco-12 | 0.99 s | 48.7% | 0.51 s | 0.52 s | 0.98 |
| Eco-13 | 6.11 s | 61.9% | 2.33 s | 3.16 s | 0.74 |
| Katsura-12 | 1.49 s | 61.1% | 0.58 s | 0.82 s | 0.71 |
| Chandrasekhar-H 12 | 3.15 s | 38.7% | 1.93 s | 1.82 s | 1.06 |
| MQ-11 | 0.95 s | 47.5% | 0.50 s | 0.61 s | 0.82 |

With the whole lane kernel free, dense arm included, Eco-12 and Chandrasekhar-H 12 would still
not be ahead of grobx, and no row would be ahead by more than about 1.4×. What that time is made of,
from the same note's stage clocks: symbolic preprocessing is 15–20% of the call on every family,
bookkeeping 11–26% on Eco and Chandrasekhar-H, final interreduction 18% on dense MQ, and
conversion 3–8%.

### 2d. msolve

No package here is aimed at msolve, because on these rows there is no basis gap to close. M37
§13.5, one attempt a cell and unscored: at BabyBear and one worker the exact arm takes 0.10–0.35
of msolve 0.11.0's exact time and 0.13–1.14 of its probabilistic time (slower on Eco-14 only).
The 1.23–1.93× work gap of
[`msolve-small-prime-work.md`](research/msolve-small-prime-work.md) (counted at `b486189d`) is on
conventional F4, which the dispatcher does not take on these rows. Where msolve may still lead
has not been read: 16-bit primes, and solving to points (#1353). G's GF(65521) column is the
first of those; the rest stays with #1358.

## 2a. grobx 0.202.1

Released after M37's read. What its release notes say (<https://grobx.com/whatsnew.html>, read
2026-12-03; none of it is measured here):

| Change in 0.202.1 | What it does to this plan |
|---|---|
| Multi-threaded, all threads by default. Its own tables put it 2.1–2.7× ahead of 0.155 over ℚ, GF(2) and GF(65521), with 0.202 on 8 threads and 0.155 on one | Q4b set Zeebra at 16 workers against grobx at one thread because grobx had one. That comparison is void. The multicore score becomes workers against the same number of threads, and Zeebra's 64-bit lead there (0.09–0.67) has to be re-read |
| One-thread speed is not stated; memory on one thread is "about the same" as 0.155 | E31 and E64 may or may not have moved. Nothing in §2 can be trusted against the new version until it is read |
| A new `exact_reduction` option turns the random reduction off | It replaces `grobx-gated`, M36's *modified* build (#1332), with an unmodified exact arm. The E scores become comparisons against shipped grobx |
| The checker takes an error bound, and is said to be about 50× faster | `grobx-certified` never finished inside twice Zeebra's time, which is all that C31 and C64 rested on. They have to be re-read, and a bounded-error checker arm is a new comparand for Zeebra's probabilistic routes |
| A redesigned API: parameters moved into `Params::options`; `stopped`, `certified` and `flaw` are gone; a stop is an error | `tools/external/grobx-driver` does not build against it. The port is the first task |
| The memory ceiling now bounds what grobx allocates, and more threads use more memory | M's denominator is re-read at one thread |
| Its published tables are at GF(65521) | A 16-bit prime that no Zeebra panel has scored. G reads a few rows there as a reported column |

### 2b. What the read found (#1549)

Package G's port and side-by-side read are done:
[`docs/research/grobx-0202-read.md`](research/grobx-0202-read.md), 11 development rows at 2³¹ − 1
and 2⁶⁴ − 59, 3 repetitions. It replaces the guesses in the table above.

| Question | Measured |
|---|---|
| Did one-thread speed or memory move? | No. 0.202.1 ÷ 0.155.1 is 0.94 to 1.02 and peak memory is within 2 MiB. §2's one-thread figures stand |
| Can `exact_reduction` replace `grobx-gated`? | Yes: 0.91 to 1.03 of the modified build's time, same bases |
| What do 16 threads buy grobx? | 0.27 to 0.86 of its one-thread time on the larger 64-bit rows; slower than one thread on 10 of 11 rows at 2³¹ − 1 |
| Does the 64-bit multicore lead survive? | Yes, narrower: each engine at its better thread count, Zeebra ÷ grobx exact is 0.24 to 0.75 on 10 of 11 rows (Noon-9 1.47) |
| And at 2³¹ − 1? | Behind on 5 of 11 rows best against best (1.12 to 1.65), on 10 of 11 at one worker |

The multicore score is therefore **best against best**: each engine at whichever of 1 and 16
threads is faster for it on the row. Threads against the same number of threads flatters Zeebra
wherever threads slow grobx down. Still unread: grobx at 4 or 8 threads, the bounded checker, and
GF(65521).

## 3. Central bets

B3 carries the milestone. B0 and B1 are screened for an hour before either gets a build, and B2
is conditional on both S and A (§6).

- **B0, the scalar loop has slack.** Twelve instructions for a load, a multiply, an add, a
  correction and a store is more than the step needs. Hoisting `bound`, proving the column bound
  once per pivot instead of once per entry, unrolling, and taking the uncorrected step wherever
  the overflow proof allows it should cut instructions per entry by a third or more. This is the
  lowest-risk change and is tried first.
- **B1, a vector multiply with scalar stores beats the scalar loop.** AVX2 has a gather and no
  scatter. The bet is that gathering four cells, doing the multiply, add and correction in one
  vector, and storing four scalars is faster than four scalar steps on the bench host. It may not
  be: gathers are slow on Zen 3, and the review's 4-lane band (#1196) lost. A standalone kernel
  read decides before any engine code.
- **B2, short runs pay at a threshold of 4.** Runs of 4 to 7 hold 40–49% of the sparse products
  where the arm matters most. The bet is that a pivot stored as short dense segments plus a
  scalar remainder costs less per run than it saves. The count of per-run overhead comes first;
  M37 did not take it. **Counted 2026-12-03 (#1584): the bet does not hold.** Only Eco-13 clears
  1.10× with the overhead charged, and Katsura and Chandrasekhar-H stay under it even at zero
  overhead per segment.
- **B3, the remainder is in stages that do not shrink with the prime.** grobx runs 2.6–8.2× faster
  at 2³¹ − 1 than at 2⁶⁴ − 59 on the same system, and Zeebra's dispatcher 1.4–3.8× (M36 §13.5).
  The bet is that Zeebra's symbolic preprocessing, bookkeeping and interreduction cost the same at
  either field and so dominate at 31 bits. If the count shows instead that grobx simply does fewer
  products, the remainder is a work gap and no kernel reaches it.

**Not a bet: AVX-512 scatter.** The bench host has no AVX-512, so it cannot be measured or scored
there.

## 4. Work packages

| WP | Issue | Work | Depends on | Bench host |
|---|---|---|---|---|
| G | #1549 (done); #1566 for the three reads left | Port `grobx-driver` to 0.202.1 and pin it (done, §2b). Left: the bounded checker; grobx at 4 and 8 threads on the rows where 16 did not pay; and the reported GF(65521) column of §1 on four rows, one per regime | — | yes |
| A | #1567 (counts and source read), #1568 (bench host) | After G. Freeze Z0 at the planning base. Re-read E31 and the guards on the development rows. Re-take the lane census by arm on current `main`. Attribute the 31-bit call against grobx by stage: products against charges, time per product for each engine at 2³¹ − 1, and each stage's share and seconds on both sides. Read grobx's 31-bit row update from its source, for attribution only as M33 did at 64 bits, and record its per-entry step. Re-take §2c. A's table sets the split between N and S (§6) | — | yes |
| N | #1569, #1570, #1571; #1410 | The stages outside the kernel, and the main package. A ranks them by seconds over grobx's on two families. Up to three changes, one per stage, each with its own go rule and pinned read: candidates are symbolic preprocessing, pair and syzygy bookkeeping, final interreduction on words, and the monomial-table probes M37 deferred (#1410) | A | each deciding read |
| S | #1572 | The sparse arm's kernel. Step 1, a screen: standalone variants with a control, read on the bench host: tightened scalar, uncorrected step, gather with scalar stores, the Mersenne fold for 2³¹ − 1, and grobx's step as A recorded it. Steps 2 and 3 only on a pass: build the winner in `src/linalg/lane.rs` behind a switch, with bit-identical tests, then a pinned read | A's Z0 | steps 1 and 3 |
| R | #1584 (step 1); **not entered**, its go rule failed | Short runs, conditional (§6). Step 1: count runs of 4 to 7 per pivot and the per-run overhead a segmented pivot would pay. Step 2, on a pass: prototype on top of S's kernel. Step 3: pinned read | S adopted, and A's entry rule | step 3 |
| I | #1573 | Integrate, confirm on the untouched BabyBear rows, write §13 | all | yes |

**Counts first.** Two reads decide what is built: A's stage attribution and S's standalone
screen. Neither needs an engine prototype.

**Laptop track (`laptop-dev`).** Each issue's body says which stage is which.

| Issue | On the laptop | On the bench host |
|---|---|---|
| #1567, A's counts | All of it: products against charges by stage, and the read of grobx's source | Nothing |
| #1568, A's attribution | Nothing | All of it |
| #1569–#1571 and #1410, N | Profile the stage, build the change behind a switch, test it bit-identical | The go-rule check and each pinned read |
| #1572, S | The standalone harness, the variants, their tests and the overflow proof | The screen and the pinned read |
| #1566, G | The checker arm in the driver, the GF(65521) rows and the manifests | Every read |
| #1584, R | Its count (done: the go rule fails, R is not entered) | Nothing |
| #1573, I | Nothing | All of it |

- **What can start now:** #1567, then #1572's harness, the N prototypes and #1566's driver arm.
  None of them waits for a bench read.
- **N's prototypes are speculative.** They are built before A ranks the stages, because laptop
  hours are not the scarce resource and bench hours are. One whose stage misses §6's rule is
  recorded and not read.
- **A laptop timing is a direction, not a result.** S's screen is an x86 instruction sequence on
  this microarchitecture, and M37's 128-bit lane read the opposite way on the laptop and on the
  bench host (M37 §13.7).

**Nice-to-haves.** Lower priority than every package, labelled `M38`, and counted toward no
score:

| Issue | What | Why it is here |
|---|---|---|
| #1574 | A narrow shape set for development builds of `m34_matrix` | 201 shapes at about 1.5 s each (#1462); an experiment needs about ten |
| #1496 | The sketch zero test at 31 bits | It is what decision 3 of §11 would bring in |
| #1542 | Eco-13's memory | Peak bytes are deterministic, so the laptop can count them |
| #1351 | The small-prime panel declaration | It gives G's GF(65521) column declared rows |

**Writers are sequential.** S and R both rewrite `apply` and `Pivot` in `src/linalg/lane.rs`, so S
lands or is rejected before R starts. N works in `src/grobner/sigf4/` and can run beside S. N's
own changes run beside each other only where they share no file; which files each stage touches
is not established here, and A's ranking names them.

**Outside the scores:** the sketch zero test (#1496), which is probabilistic and so cannot
count toward an exact score, and Eco-13's memory (#1542); both are nice-to-haves above.

**Outside the milestone:** Noon-9 (#1416); code placement in the
64-bit loop (#1488); the conventional-F4 lane rule (#1308); parallel scaling on Eco and Noon
(#1216); primes below 46341; and the small-prime tracker against msolve (#1358), which gets a
fresh unscored column from I and G's GF(65521) column. Closing the gap to grobx's *default* is
also outside: the exact arm's gains carry to D31 one for one, but the rest of that gap is zero
rows, and the test that skips them (#1496) is probabilistic (§11, decision 3).

## 5. Panel

M37's, unchanged, so Z0 and the report compare with M37's figures row for row.

- **Fields.** Scored: 2³¹ − 1 (development) and BabyBear (untouched). Reported: KoalaBear, and
  GF(65521) once. Guard: 2⁶⁴ − 59. `m34_matrix` has no GF(65521) shape; G reads it through the CLI
  or adds the field to the harness, and the second costs build time (#1462). The untouched BabyBear
  rows were read once, by M37's package I, and nothing was tuned on them; they stay the confirmation
  split.
- **Regimes.** R1 Chandrasekhar-H, R2 Katsura and Eco, R3 dense MQ, R4 Noon.
- **Kernel rows** for S and R: Eco-13, Katsura-12, Chandrasekhar-H 12 and dense MQ-12 at 2³¹ − 1,
  with Noon-9 as the row that must not move.

## 6. Gates (pre-declared)

- **A score is met** under M36's rule: the regime geometric mean is at most 1.00 with an upper 95%
  bound at most 1.05, and no row's median exceeds 1.10.
- **A's split.** N's hours are the default (§8). S's build and pinned read keep theirs only if
  A's re-take has the sparse arm at 30% or more of the call on two families and S's step 1
  passes; otherwise they go to N.
- **S's step 1.** A variant earns an engine build if the standalone read has it at least 1.25×
  faster per entry than the shipped loop on gathered columns drawn from two families' pivots, and
  the control (the shipped loop, rebuilt through the same template) reads within 1.03× of the
  shipped loop.
- **S's adoption.** On a pinned read: at least 1.10× at one worker on two families at 2³¹ − 1, the
  same at BabyBear, no kernel row slower than 1.02× of Z0 at either worker count, dense MQ and
  Noon-9 included, and every basis digest and work counter unchanged.
- **R's entry and go rules.** R is entered only if S is adopted and A's re-take, with S on, still
  has the sparse arm at 40% or more of the call on two families. Its go rule: the counted
  per-run overhead leaves a bound of at least 1.10× on two families with runs of 4 to 7 going 2×
  faster, on top of S. Adoption is S's rule. **Counted (#1584) and failed: R is not entered.** The
  owner kept the rule as written (2026-12-03). The rule gives no credit for runs of 8 or more; with
  them also 2× faster, Eco and Katsura would clear 1.10×, but with S at 1.25× the entry rule would
  keep Katsura out (its sparse arm falls to 35.8% of the call).
- **N's go rule, per stage.** A's attribution shows the stage at 10% or more of the call on two
  families and at least twice grobx's seconds for the same stage. Stages are taken in order of
  seconds over grobx's, three at most. Adoption, per change: at least 1.05× on two families at
  2³¹ − 1, no 64-bit row slower than 1.02×, digests unchanged. The three together are expected
  to reach 1.15× on two families; if the adopted ones do not, the tier *Remainder* is missed.
- **The 64-bit guard.** No change is adopted if it leaves any E64 row slower than 1.02× of Z0.
  Because the pivot loop's speed depends on code placement (#1488), a guard miss is re-read from
  one binary with a switch before it counts.
- **A failed go rule is a reject**, recorded, and its hours are not spent.

## 7. Success tiers

- **Research delivered:** A and I complete; every package has an adopt, defer or reject; the
  31-bit gap is attributed by stage against grobx.
- **Remainder:** N's adopted changes together reach 1.15× on two families at 2³¹ − 1.
- **Sparse arm:** S adopted.
- **E31 narrowed:** no untouched BabyBear row above 1.50, Noon-9 aside.
- **E31 met:** stretch. §2 says the sparse arm cannot deliver it alone, and §2c that the stages
  outside the kernel would have to shrink by more than half as well.

## 8. Budget and stopping

17 bench-session hours: G 1.5 (2.1 of its original 3 were spent by #1549's read; the GF(65521)
column adds half an hour), A 4, N 4.5, S 3 (1 for the screen, 2 for the build's pinned read), I 4.
R has no hours of its own: if entered it spends what S and N leave. S's 2 go to N if §6's split
rule sends them there. One initial experiment and one corrective iteration per package, and per
stage in N. Insufficient evidence at the cap is *defer*. M37 spent 12.35 of its 26.

grobx is read twice, by A and by I. Go rules read counts where they can. Every build is
`--release` and is expected to finish inside ten minutes (#1462).

## 9. Order

```
G ─► A ─┬─► N (stages ranked by A ─► up to three changes, each read) ──┐
        └─► S (screen ─► build? ─► pinned) ─► R (only if entered) ────┼─► I
```

S's screen is an hour and runs first after A, so the split of §6 is settled before N's second
stage starts.

## 10. Risks

- **grobx 0.202.1 may have moved at one thread.** If G reads it faster there, every target in §7
  is further off than §2 says, and the 64-bit lead may be gone on some rows. If G reads a change
  of more than 10% on the scored rows, the tiers are re-set with the owner before A.

- **The standalone read may not predict the engine.** A kernel in isolation has warm caches and
  no surrounding code. M37's 128-bit lane passed on one machine and lost on another, and one loop
  read from 0.93 to 1.33 of the call across four forms of its source (#1415). S's adoption is
  therefore a pinned read of the whole call, and its step 1 is only a screen.
- **Gathers may lose on Zen 3.** Then B1 is rejected at step 1 for an hour's cost and B0 stands
  alone.
- **B0 alone may be worth under 1.10×.** A third fewer instructions on a loop bound by a load and
  a store may not be a third less time. The tier *Sparse arm* is then missed and reported.
- **The remainder may be a work gap.** If grobx does fewer products at 31 bits, N has no stage to
  build against and E31 stays near 1.5 whatever S does.
- **The remainder may be spread thin.** Symbolic preprocessing, bookkeeping, interreduction and
  conversion may each miss N's 10% rule on two families while being large together. Then N
  builds less than three changes, and the report says which stages were under the rule.
- **§2c mixes fields, commits and modes.** If A's re-take has the time outside the kernel well
  under 0.7 of grobx's call, the weights go back toward S through §6's split rule.
- **grobx's 31-bit step may be no faster than Zeebra's.** Then A's source read removes a
  candidate from S's screen and nothing else changes.
- **The shares in §2 are stale.** They predate three merged changes. A re-takes them first, and
  the gates read A's figures, not §2's.
- **Two forms of one loop** must stay bit-identical for as long as the switch exists. The lane's
  equality tests are the pattern.

## 11. Owner decisions (2026-12-03)

The owner accepted the plan with the default in every decision below. Each alternative named is
the one not taken.

1. **The target.** This draft scores *E31 narrowed* at 1.50 and makes *E31 met* a stretch, because
   §2 estimates that a free sparse arm closes one family of four and §2c that a free lane kernel
   leaves two rows behind. The alternative is to keep E31 met as the target, which no count
   here supports.
2. **The weights.** N is the main package (4.5 hours, up to three changes) and S is screened
   before it is built (§6's split rule). The alternative is the first draft's: S 4, R 2, N 2,
   with R unconditional. It is the better plan only if A overturns §2c.
3. **Exact or default.** M38 scores the exact arm against grobx's `exact_reduction`. A user compares
   defaults, where the gap is larger: D31's regime means are 2.68 on Katsura and Eco and 2.53 on
   dense MQ (M37 §13.3), and best against best at 2³¹ − 1 Zeebra is behind grobx's default on 7 of
   11 rows (§2b). Closing that needs a zero-row test that pays at 31 bits; M37's did not (best
   1.18×), and its follow-up is #1496. The alternative is to bring #1496 in as a package and score
   D31.
4. **The budget:** 17 bench-session hours.
5. **The multicore score.** The pin has moved (#1549), and one-thread figures carried over
   unchanged. This draft scores multicore best against best (§2b). The alternative is 16 workers
   against 16 threads, which is simpler to state and flatters Zeebra at 2³¹ − 1.
6. **`grobx-gated` or `exact_reduction`** as the exact arm. The read recommends `exact_reduction`:
   it matches the modified build to within 9% on every row and is unmodified grobx (§2b).
7. **The panel:** M37's unchanged, BabyBear as the confirmation split a second time.
8. **The GF(65521) column.** Reported, four rows, read once. It is grobx's own published field
   and a 16-bit prime msolve is tuned for. The alternative is to leave it to #1351.
9. **AVX-512** is out because the bench host lacks it. A second host would change that.

## 12. Report

Written by I as §13 of this file, in M37 §13's form: header, status per tier, package
dispositions, the scoreboard, the stage attribution, remaining gap, negative results.
