# M38 — The Exact 31-bit Quadrant: the Call outside the Kernel, and the Sparse Arm

**Status:** reported 2026-12-04 as *research delivered*, with nothing adopted; the report is
§13. Accepted 2026-12-03, with the default in each of §11's decisions.
**Tracking issue:** #1565.
**Predecessor:** M37 — Prime-Field Throughput and the Exact Quadrants against grobx
([`MILESTONE-PRIME-FIELD-THROUGHPUT.md`](MILESTONE-PRIME-FIELD-THROUGHPUT.md); tracker #1426, report
§13): *research delivered*; the 31-bit exact tier missed.
**Planning base:** `main` at `02487dce` (2026-12-03), release 0.4.0.
**Competitor:** grobx v0.202.1 (`0ac297af76c594162e0de80578be9a84e0d3d795`), pinned by #1549. The
grobx figures of §2 are against v0.155.1 (`8005a2a1670a7264617a6f49eeb2618d7fa21701`), M37's pin;
§2b shows that its one-thread times carry over.
**Measured at:** §13.3 and §13.4 only: Zeebra `a12af7bd` (tag `measured/1573-m38-integration`)
and, as a control arm, `a70aa22a` (tag `measured/1568-z0`), in publication mode, built with
`--release`; §13.0 has the builds. Every figure in §1–§12 is quoted: §2b quotes
[`research/grobx-0202-read.md`](research/grobx-0202-read.md), measured at Zeebra `c2f02439` built
with `--release`, and every other figure is quoted from the note, issue or report named beside it
and keeps that source's commit and mode.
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

## 13. Integration report (#1573)

**Nothing was adopted.** Every build this milestone entered was rejected by its pre-declared
rule, so the default engine at the end of M38 computes what Z0 computed. What M38 delivers is
the attribution of the 31-bit gap by stage (§13.5) and a re-read of the untouched BabyBear rows
against grobx 0.202.1's unmodified exact arm (§13.3). That re-read is a statement of where an
engine M38 did not improve stands against the new pin. It is not a gain and should not be read
as one: on most rows the ratio is a little worse than M37's.

### 13.0 Header

- **ZF:** `origin/main` at `a12af7bd` (tag `measured/1573-m38-integration`): the shipping
  dispatcher (`--engine adaptive`) with default arguments, `m34_matrix` built from `git archive`
  of that commit with `--release` and no feature (sha256 `18de35d0c43ed5bc…`).
- **Correction (2026-12-05, #1658):** "shipping" names the route this report measured, not
  the default. `GradedEngine::Adaptive` is opt-in: `F4Options::default()` and the command line
  run conventional F4 ([F4 guide](guide/f4.md#through-the-conventional-entry-points)).
- **Z0:** `a70aa22a` (tag `measured/1568-z0`), package A's binary of the same harness (sha256
  `55d657c159c4480a…`; [`research/m38-stage-attribution.md`](research/m38-stage-attribution.md)
  §1). `git diff a70aa22a a12af7bd -- src` is not empty: it is the six switches of §13.2
  (`packed_keys`, `syzygy_levels`, `interreduction_lane`, `table_prefetch`, `narrow_columns`,
  `sketch_zeros`), each off by default, their tests and research instruments. ZF ÷ Z0 is
  measured in §13.3.
- **grobx:** 0.202.1 at `0ac297af` through `tools/external/grobx-driver` from the same archive,
  built with `--release` (sha256 `9d23bd7193018b87…`), **unmodified** in both arms: its default
  route (probabilistic, no bound stated) and `exact_reduction` (exact). M37's exact arm was
  `grobx-gated`, a modified build of 0.155.1.
- **Builds, both sides:** rustc 1.99.1, `opt-level=3`, thin LTO, 16 codegen units,
  `-C target-cpu=x86-64-v3` (#1459), as at M37.
- **Host:** the bench host (Threadripper PRO 5995WX), publication mode through `tools/bench-job`:
  CCDs 1–2 reserved, solver CPUs 8–23, 300 s in-solver cap, 16 GiB RSS guard, 2026-12-04.
- **Measured at:** `a12af7bd` (§13.3 and §13.4). §13.5 is quoted from package A at `a70aa22a`;
  every other figure is quoted from the note named beside it and keeps that note's commit and
  mode.
- **Evidence:** [`research/1573-m38-integration/`](../research/1573-m38-integration/README.md).
  Every figure of §13.3 and §13.4 is in its generated `tables.md`.

### 13.1 Status

| Tier (§7) | Status | Evidence |
|---|---|---|
| **Research delivered** | **met** | A and I are complete. Every package has an adopt, defer or reject (§13.2). The 31-bit gap is attributed by stage against grobx (§13.5) |
| **Remainder** (N's adopted changes reach 1.15× on two families) | **missed** | N adopted nothing. Its one change that reached a pinned read, `packed_keys`, gained 1.03–1.08× and was rejected at a bar of 1.05× on two families |
| **Sparse arm** (S adopted) | **missed** | S was rejected at its screen: the best single-row step read 1.15× against a rule of 1.25× |
| **E31 narrowed** (no untouched BabyBear row above 1.50, Noon-9 aside) | **missed** | Ten of the twelve rows outside Noon-9 are above 1.50, at 1.51–2.16. Chandrasekhar-H 14 (1.43) and Noon-10 (0.34) are the two that are not (§13.3) |
| **E31 met** (stretch) | **missed** | The regime means are 1.64, 1.99 and 1.58 outside Noon, and every row but Noon-10 is above 1.10 |

**M38 is scored _research delivered_.** It attributed the 31-bit gap by stage and adopted nothing.
At BabyBear and one worker the exact dispatcher is 1.43–2.16× behind grobx 0.202.1's
`exact_reduction` on every row but Noon-10, where M37 read 1.29–2.07 against the modified build
of 0.155.1. With every switch off, `main` is 1.0–4.6% slower than Z0 (#1602). Against grobx at
8 threads the exact dispatcher is 2.1–3.5× behind at its own best worker count on twelve of
thirteen rows (§13.4).

### 13.2 Package dispositions

| Package | Disposition | Gate figures | PR |
|---|---|---|---|
| G #1549 | **done**: the driver ported and pinned to 0.202.1 | One-thread times unchanged from 0.155.1 (0.94–1.02); `exact_reduction` is 0.91–1.03 of the gated build ([`grobx-0202-read.md`](research/grobx-0202-read.md)) | #1551, #1560 |
| G #1566 | **done** for two of three reads; the checker read **deferred** to #1598 | grobx's threads pay at 4 and 8 on every row where 16 did not (exact arm at 8: 0.24–0.81 of one thread at 2³¹ − 1). GF(65521): grobx ahead on four of four rows (1.89–2.78 exact), msolve behind on four of four. The bounded-checker session is void ([`m38-g-reads.md`](research/m38-g-reads.md)) | #1578, #1600 |
| A #1567 | **done**: counts and grobx's 31-bit step read from source | Not a work gap: Zeebra's products are 1.00 of grobx's charges on Chandrasekhar-H and dense MQ, 0.84–0.92 on Katsura, 1.13–1.14 on Eco ([`m38-31bit-counts.md`](research/m38-31bit-counts.md)) | #1577 |
| A #1568 | **done**: Z0 frozen at `a70aa22a`; the call attributed by stage | Split rule met on three families (sparse arm 35–67% of the call). One stage meets N's go rule: symbolic preprocessing ([`m38-stage-attribution.md`](research/m38-stage-attribution.md)) | #1589 |
| S #1572 | **reject** at step 1; steps 2 and 3 not entered | Control within 1.02×. Best screened variant, grobx's one-row step, 1.15–1.16× against 1.25×; tightened scalar 1.10×; gather 1.02–1.04× ([`m38-sparse-arm-screen.md`](research/m38-sparse-arm-screen.md) §7) | #1579, #1592 |
| R #1584 | **reject**; not entered | With the counted per-run overhead the bound is 1.114× on Eco-13 and 1.044–1.053× on Katsura-12 and Chandrasekhar-H 12, against 1.10× on two families ([`m38-lane-run-overhead.md`](research/m38-lane-run-overhead.md)) | #1587, #1596 |
| N #1569, symbolic | go rule **passed**; adoption **rejected**. `SigF4Options::packed_keys` stays off | Stage 0.65–0.81×; call 1.028–1.076× on the nine scored rows at 2³¹ − 1; no 64-bit row slower; digests unchanged. No family has every row at 1.05× ([`m38-n-symbolic.md`](research/m38-n-symbolic.md) §7). See the note on the rule's reading below | #1582, #1601 |
| N #1570, bookkeeping | **reject** (go rule failed); `syzygy_levels` stays off, no pinned read | The stage is 10% of the call and twice grobx's on Eco only; on Chandrasekhar-H it is 25–28% of the call but 1.2–1.3× grobx's (A §7) | #1583 |
| N #1571, interreduction | **reject** (go rule failed); `interreduction_lane` stays off, no pinned read | The stage qualifies on dense MQ only (15–18% of the call, 4.9× grobx's) (A §7) | #1581 |
| N #1410, table probes | **defer**; not read as an N change. `table_prefetch` stays off | The laptop stage has the call at 0.985–1.008× with the switch, a direction ([`monomial-table-probes-m38.md`](research/monomial-table-probes-m38.md)). The issue's own 16-worker read was not taken | #1591 |
| I #1573 | **done**: this report | §13.3–13.8 | this PR |

Nice-to-haves, none of which counts toward a score:

| Issue | State | PR |
|---|---|---|
| #1574, narrow shape set | merged: `m34-narrow-shapes` | #1580 |
| #1542, Eco-13's memory | laptop stage merged: `SigF4Options::narrow_columns`, off by default. The count has it inside 1.5× grobx at 2⁶⁴ − 59 and short of the 20% cut at 2³¹ − 1 ([`m38-eco13-peak.md`](research/m38-eco13-peak.md)). No bench-host read | #1590 |
| #1351, small-prime panel | declared, with GF(40009) as its untouched 16-bit field (#1588) | #1586, #1597 |
| #1496, sketch zero test at 31 bits | laptop stage merged: `sig_f4_monte_carlo` behind `SigF4Options::sketch_zeros`, `None` by default, one worker only ([`m38-sketch-one-worker.md`](research/m38-sketch-one-worker.md)). Its pinned timing gate was not read | #1585 |

**`packed_keys` and the word "family".** §6's adoption rule reads "at least 1.05× on two families".
A's note fixed "a family qualifies when every read row of it does" for the go rule, and N's read
applied the same reading before its first session. Under it no family passes. By each family's
geometric mean, Chandrasekhar-H (1.052×) and dense MQ (1.053×) pass, by 0.002–0.003, and the
change would be adopted. On the plan's four kernel rows alone none passes (1.031–1.044×). The
rejection stands under the reading declared before the read; which reading the rule should carry
is the owner's question, and the switch is merged, exact and available if it is answered the
other way.

### 13.3 Scoreboard: the untouched BabyBear rows at ZF

Job `52c5ef08e57a`: the 13 rows M37 §13.3 read at BabyBear, from the same request files, one
worker and one thread, 5 repetitions, arm order rotated. None of its 250 attempts was flagged
and the session's clock held at 4.25–4.28 GHz. Every arm returns the same basis digest on every
row. Seconds are medians of the in-process call; a ratio is the median of the per-repetition
ratios with a paired-bootstrap 95% interval. grobx's default states no bound; `exact_reduction`
is exact. The M37 columns are its §13.3, at `66549b26` against grobx 0.155.1, whose exact arm
was the modified gated build.

| Row | Exact, 1 | grobx default | grobx exact | D31: exact ÷ default | E31: exact ÷ grobx exact | 95% | M37 D31 | M37 E31 |
|---|--:|--:|--:|--:|--:|---|--:|--:|
| eco-12@babybear | 0.99 | 0.34 | 0.53 | 2.91 | 1.89 | 1.88–1.94 | 2.82 | 1.89 |
| eco-13@babybear | 6.12 | 1.66 | 3.14 | 3.70 | 1.95 | 1.94–1.96 | 3.58 | 1.93 |
| eco-14@babybear | 49.74 | 13.97 | 24.63 | 3.56 | 2.02 | 2.01–2.03 | 3.18 | 1.89 |
| gen-chandrasekhar-h-11@babybear | 0.66 | 0.38 | 0.39 | 1.72 | 1.72 | 1.65–1.75 | 1.83 | 1.83 |
| gen-chandrasekhar-h-12@babybear | 3.16 | 1.79 | 1.78 | 1.77 | 1.78 | 1.77–1.80 | 1.74 | 1.73 |
| gen-chandrasekhar-h-13@babybear | 16.04 | 9.54 | 9.60 | 1.68 | 1.67 | 1.66–1.67 | 1.57 | 1.55 |
| gen-chandrasekhar-h-14@babybear | 82.12 | 57.42 | 57.58 | 1.43 | 1.43 | 1.42–1.43 | 1.32 | 1.29 |
| katsura-12@babybear | 1.54 | 0.70 | 0.81 | 2.18 | 1.89 | 1.88–1.91 | 2.11 | 1.82 |
| katsura-13@babybear | 11.86 | 4.75 | 5.49 | 2.49 | 2.16 | 2.16–2.17 | 2.42 | 2.07 |
| mq-full-11-s0@babybear | 0.92 | 0.39 | 0.61 | 2.35 | 1.51 | 1.50–1.51 | 2.39 | 1.55 |
| mq-full-12-s0@babybear | 6.43 | 2.38 | 3.90 | 2.71 | 1.65 | 1.64–1.66 | 2.68 | 1.60 |
| noon-10@babybear | 6.52 | 15.43 | 19.19 | 0.42 | 0.34 | 0.34–0.34 | 0.48 | 0.38 |
| noon-9@babybear | 0.89 | 0.54 | 0.54 | 1.64 | 1.66 | 1.64–1.69 | 1.71 | 1.70 |

Regime geometric means with paired-bootstrap 95% intervals:

| Score | Arms | R1 Chandrasekhar-H | R2 Katsura, Eco | R3 dense MQ | R4 Noon | Verdict |
|---|---|---|---|---|---|---|
| E31 | exact, 1 ÷ grobx `exact_reduction`, 1 | 1.641 (1.624–1.651) | 1.987 (1.984–1.997) | 1.578 (1.572–1.580) | 0.751 (0.745–0.756) | missed on every row but Noon-10 |
| E31 at M37 | exact, 1 ÷ grobx gated (0.155.1) | 1.592 | 1.921 | 1.577 | 0.803 | |
| D31 | exact, 1 ÷ grobx default, 1 | 1.644 (1.637–1.652) | 2.804 (2.798–2.823) | 2.521 (2.494–2.538) | 0.833 (0.828–0.845) | reported; missed |
| D31 at M37 | exact, 1 ÷ grobx default (0.155.1) | 1.604 | 2.681 | 2.531 | 0.906 | |

- **E31 is 1.43–2.16 on every row but Noon-10 (0.34).** M37 read 1.29–2.07 and 0.38. Ten of the
  twelve rows outside Noon-9 are above 1.50; the two that are not are Chandrasekhar-H 14 (1.43)
  and Noon-10.
- **The standing is no better than M37 reported: E31 is higher on 8 of 13 rows, level on one and
  lower on four.** Nothing M38 built is in it. Two things moved. grobx's `exact_reduction` takes
  0.914–1.015 of the gated build's time on these rows and is fastest relative to it on the long
  ones (Chandrasekhar-H 14 0.91, 13 0.96, Eco-14 0.96). Zeebra's own time is 0.945–1.035 of
  M37's on twelve rows and 0.85 on Noon-10. M37's five rows over 60 s had 2 or 3 repetitions from
  a job cut short by machine load; these have 5.
- **D31 is 1.43–3.70, Noon-10 aside (0.42)**; M37 read 1.32–3.58 and 0.48.
- **ZF is 1.0–4.6% slower than Z0, with every switch off.** The control arm ran #1568's Z0
  binary beside ZF's on 11 rows (Eco-14 and Chandrasekhar-H 14 left out for time):

  | Row | ZF (s) | Z0 (s) | ZF ÷ Z0 | 95% | E31 at ZF | E31 at Z0 |
  |---|--:|--:|--:|---|--:|--:|
  | eco-12@babybear | 0.994 | 0.980 | 1.018 | 1.004–1.040 | 1.889 | 1.863 |
  | eco-13@babybear | 6.122 | 6.037 | 1.015 | 1.005–1.018 | 1.951 | 1.924 |
  | gen-chandrasekhar-h-11@babybear | 0.662 | 0.650 | 1.015 | 1.012–1.021 | 1.719 | 1.694 |
  | gen-chandrasekhar-h-12@babybear | 3.157 | 3.091 | 1.031 | 1.015–1.041 | 1.776 | 1.733 |
  | gen-chandrasekhar-h-13@babybear | 16.036 | 15.733 | 1.016 | 0.953–1.026 | 1.667 | 1.639 |
  | katsura-12@babybear | 1.542 | 1.504 | 1.024 | 1.015–1.030 | 1.892 | 1.847 |
  | katsura-13@babybear | 11.856 | 11.682 | 1.015 | 0.964–1.022 | 2.161 | 2.129 |
  | mq-full-11-s0@babybear | 0.921 | 0.916 | 1.010 | 1.001–1.021 | 1.508 | 1.495 |
  | mq-full-12-s0@babybear | 6.428 | 6.341 | 1.014 | 1.007–1.018 | 1.651 | 1.629 |
  | noon-10@babybear | 6.519 | 6.212 | 1.046 | 1.028–1.060 | 0.339 | 0.324 |
  | noon-9@babybear | 0.892 | 0.864 | 1.028 | 1.023–1.064 | 1.664 | 1.591 |

  The basis digests are equal, so "the default engine is Z0's" is true of what it computes. It
  is not true of the binary: every row's median is above 1.00 and nine of the eleven intervals
  exclude it. Between the two commits `src/` gained the six switches of §13.2, each off, and
  nothing was adopted, so the cost is either what the switches leave on the default path or
  code placement (#1488). This read cannot tell them apart, and no pinned read was taken of any
  switch's off arm against Z0 before it merged. Across sessions, and so only as a direction,
  #1569's off arm at `8d5f10b9` reads 1.02–1.04 of A's forced-signature arm at Z0 on the five
  development rows A's stage table lists. With Z0 as the numerator E31 is 1–5% lower on these
  rows and dense MQ-11 sits on the line (1.495, interval 1.472–1.509); eight of the ten rows read
  outside Noon-9 stay above 1.50. The follow-up is #1602.
- No untouched row is at KoalaBear or 2³¹ − 1, and the 64-bit untouched rows were not re-read:
  E64 at this pin is A's, on the development rows (0.24–0.82 on ten rows, Noon-9 1.46).

### 13.4 Multicore (reported, not scored)

Job `86b38ecf7977`: the same 13 rows, 3 repetitions, arm order rotated; Zeebra's exact arm at 4, 8
and 16 workers and both grobx arms at 8 and 16 threads. 13 of its 273 attempts (4.8%) were
flagged, all by the clock rule and all on 16-thread or 16-worker cells (11 of them grobx's), and
are excluded; the session is not void. It stopped once, `mode-refused` at a one-minute load of
4.39 after a 16-thread attempt, and was resumed within a minute. Every arm returns the one-worker
job's digest on every row.

Two limits apply to every figure here. A one-worker or one-thread time is the one-worker job's,
so a ratio that reads one crosses two sessions, and the multicore session's clock was 3.76–3.85
GHz against 4.25–4.28 GHz in the one-worker session. And grobx was not read at 4 threads, where
G found its exact arm fastest on Eco-12, so "grobx at 8" may understate its best. A 16-thread
grobx cell holds one to three samples once the flagged attempts are out.

Median seconds:

| Row | Exact, 1 | 4 | 8 | 16 | grobx exact, 1 | 8 | 16 | grobx default, 1 | 8 | 16 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| eco-12@babybear | 0.99 | 0.92 | 0.87 | 0.92 | 0.53 | 0.36 | 1.28 | 0.34 | 0.13 | 1.16 |
| eco-13@babybear | 6.12 | 5.56 | 4.93 | 4.67 | 3.14 | 1.41 | 5.86 | 1.66 | 0.55 | 5.38 |
| eco-14@babybear | 49.74 | 43.32 | 36.10 | 32.29 | 24.63 | 9.35 | 21.03 | 13.97 | 3.57 | 10.73 |
| gen-chandrasekhar-h-11@babybear | 0.66 | 0.50 | 0.50 | 0.54 | 0.39 | 0.24 | 1.08 | 0.38 | 0.27 | 1.13 |
| gen-chandrasekhar-h-12@babybear | 3.16 | 2.24 | 2.18 | 2.17 | 1.78 | 0.92 | 4.48 | 1.79 | 1.07 | 4.76 |
| gen-chandrasekhar-h-13@babybear | 16.04 | 10.72 | 10.11 | 9.78 | 9.60 | 4.08 | 9.66 | 9.54 | 5.04 | 17.62 |
| gen-chandrasekhar-h-14@babybear | 82.12 | 52.80 | 48.72 | 47.10 | 57.58 | 20.92 | 22.19 | 57.42 | 27.18 | 29.40 |
| katsura-12@babybear | 1.54 | 0.82 | 0.72 | 0.78 | 0.81 | 0.31 | 1.59 | 0.70 | 0.37 | 1.66 |
| katsura-13@babybear | 11.86 | 5.09 | 4.14 | 3.64 | 5.49 | 1.65 | 7.82 | 4.75 | 1.99 | 8.19 |
| mq-full-11-s0@babybear | 0.92 | 0.58 | 0.54 | 0.61 | 0.61 | 0.19 | 1.02 | 0.39 | 0.18 | 0.99 |
| mq-full-12-s0@babybear | 6.43 | 3.32 | 2.92 | 2.83 | 3.90 | 0.92 | 4.22 | 2.38 | 0.77 | 4.01 |
| noon-10@babybear | 6.52 | 6.32 | 6.29 | 6.32 | 19.19 | 15.67 | 18.29 | 15.43 | 6.44 | 10.56 |
| noon-9@babybear | 0.89 | 0.88 | 0.89 | 0.94 | 0.54 | 0.39 | 2.46 | 0.54 | 0.40 | 2.46 |

**Two definitions of best against best, side by side**, Zeebra's exact arm ÷ grobx
`exact_reduction`. *Plan §2b* takes each engine at the faster of 1 and 16. *All counts read*
takes Zeebra at the fastest of 1, 4, 8 and 16 workers and grobx at the fastest of 1, 8 and 16
threads. The counts taken are in brackets, Zeebra's first.

| Row | Plan §2b | All counts read | Exact@4 ÷ grobx@8 | Exact@8 ÷ grobx@8 | Exact@16 ÷ grobx@8 | M37: exact@16 ÷ gated@1 |
|---|--:|--:|--:|--:|--:|--:|
| eco-12@babybear | 1.74 (16, 1) | 2.40 (8, 8) | 2.53 | 2.40 | 2.53 | 1.72 |
| eco-13@babybear | 1.49 (16, 1) | 3.30 (16, 8) | 3.94 | 3.49 | 3.30 | 1.46 |
| eco-14@babybear | 1.54 (16, 16) | 3.46 (16, 8) | 4.64 | 3.86 | 3.46 | 1.23 |
| gen-chandrasekhar-h-11@babybear | 1.40 (16, 1) | 2.06 (8, 8) | 2.08 | 2.06 | 2.23 | 1.52 |
| gen-chandrasekhar-h-12@babybear | 1.22 (16, 1) | 2.36 (16, 8) | 2.43 | 2.37 | 2.36 | 1.20 |
| gen-chandrasekhar-h-13@babybear | 1.02 (16, 1) | 2.40 (16, 8) | 2.63 | 2.48 | 2.40 | 0.94 |
| gen-chandrasekhar-h-14@babybear | 2.12 (16, 16) | 2.25 (16, 8) | 2.52 | 2.33 | 2.25 | 0.73 |
| katsura-12@babybear | 0.97 (16, 1) | 2.35 (8, 8) | 2.68 | 2.35 | 2.55 | 0.89 |
| katsura-13@babybear | 0.66 (16, 1) | 2.21 (16, 8) | 3.08 | 2.51 | 2.21 | 0.59 |
| mq-full-11-s0@babybear | 1.00 (16, 1) | 2.82 (8, 8) | 3.05 | 2.82 | 3.22 | 1.03 |
| mq-full-12-s0@babybear | 0.72 (16, 1) | 3.09 (16, 8) | 3.62 | 3.18 | 3.09 | 0.68 |
| noon-10@babybear | 0.35 (16, 16) | 0.40 (8, 8) | 0.40 | 0.40 | 0.40 | 0.37 |
| noon-9@babybear | 1.65 (1, 1) | 2.25 (4, 8) | 2.25 | 2.28 | 2.41 | 1.80 |

| Definition | Against grobx `exact_reduction` | Against grobx's default |
|---|---|---|
| Plan §2b: each engine at the faster of 1 and 16 | at or behind on 9 of 13 rows (1.00–2.12); ahead on 4 (0.35–0.97) | behind on 11 of 13 (1.02–3.01); ahead on 2 (0.60, 0.77) |
| All counts read | behind on 12 of 13 (2.06–3.46); Noon-10 0.40 | behind on 12 of 13 (1.73–9.05); Noon-10 0.98 |
| Zeebra at 8 ÷ grobx at 8 | behind on 12 of 13 (2.06–3.86); Noon-10 0.40 | behind on 12 of 13 (1.79–10.12); Noon-10 0.98 |
| Zeebra at 4 ÷ grobx at 8 | behind on 12 of 13 (2.08–4.64); Noon-10 0.40 | not tabulated |
| Zeebra at 16 ÷ grobx at 8 | behind on 12 of 13 (2.21–3.46); Noon-10 0.40 | not tabulated |

- **The plan's definition understates the gap on every row.** It lets grobx choose between one
  thread and a count that slows it down: at 16 threads its exact arm takes 0.39–4.54 of its
  one-thread time and is slower than one thread on ten rows. At 8 threads it takes 0.23–0.82 on
  every row. Zeebra's exact arm at its best count takes 0.31–0.87 of its one-worker time on
  eleven rows and gains under 3% on Noon.
- **With grobx at 8 threads the exact dispatcher is 2.1–3.5× behind on twelve of thirteen rows
  at whichever worker count suits it**, and 1.7–9.1× behind grobx's default. The widest rows
  against the default are Eco (6.5–9.1×), where its 8 threads take 0.26–0.39 of its one-thread
  time and Zeebra's best count takes 0.65–0.87.
- **The ratio is higher than at one worker on every row**, Noon-10 included (0.40 against
  0.34): grobx gains more from 8 threads than Zeebra gains from any count read.
- This is reported and not scored. It does not replace #1599, which asks for grobx at 4 threads
  as well, the 22 development rows and the 64-bit rows, in one session.

### 13.5 Stage attribution (package A, at Z0)

Quoted from [`m38-stage-attribution.md`](research/m38-stage-attribution.md): development rows at
2³¹ − 1, one worker, publication mode, at `a70aa22a`. Nothing here was re-read by I, and no
BabyBear row has been attributed.

**It is not a work gap.** On grobx's footing Zeebra's elimination work is 1.00 of grobx's on
Chandrasekhar-H and dense MQ, 0.84–0.92 on Katsura and 1.13–1.14 on Eco
([`m38-31bit-counts.md`](research/m38-31bit-counts.md) §2).

**Where the seconds over grobx's are.** Zeebra − grobx seconds as a share of Zeebra's call, mean
over a family's rows (A §7):

| Stage | Chandrasekhar-H | Katsura | Eco | dense MQ | N's go rule |
|---|--:|--:|--:|--:|---|
| Elimination, the kernels | 19.4% | 32.4% | 25.0% | 7.6% | S's package |
| Symbolic preprocessing | 10.3% | 9.4% | 10.6% | 9.2% | go |
| Bookkeeping | 5.0% | 1.0% | 8.2% | 0.4% | no-go (Eco only) |
| Elimination outside the kernels | 4.3% | 4.1% | 2.6% | 5.3% | no-go (under 10% of the call) |
| Final interreduction | 4.2% | 3.5% | 1.4% | 13.1% | no-go (dense MQ only) |

- **The kernels are the largest gap on three families.** On identical work the sparse arm costs
  0.80–0.98 ns a product and grobx's whole kernel 0.38–0.67 ns a charge: 1.7× on
  Chandrasekhar-H, 1.9–2.1× on Katsura, 1.4–1.5× on Eco, 1.0–1.3× on dense MQ (A §5).
- **The plan's §2c did not survive.** It estimated Zeebra's time outside the kernel at 0.71–1.06
  of grobx's whole call. Re-taken, it is 0.84–0.99 on Chandrasekhar-H, 0.65–0.77 on Eco,
  0.43–0.54 on Katsura and 0.48–0.64 on dense MQ (A §6). The plan made N the main package on
  that estimate.
- **Symbolic preprocessing is 2.4–4.1× grobx's on every row**, 9.2–14.7 ns a matrix entry
  against 2.5–5.4 ns. grobx takes 21–69% of its matrix rows from the previous round's matrix
  where Zeebra builds every row (counts note, §4).
- **B3 holds and is half the picture.** The stages outside elimination cost each engine the same
  at either field. What separates the fields is elimination: grobx's shrinks 3.9–9.7× from
  2⁶⁴ − 59 to 2³¹ − 1 and Zeebra's 1.5–4.3× (A §4).
- **Two ceilings, arithmetic and not measurements** (A §6): with the sparse arm free, seven of
  nine scored rows would be at or under 1.13; with the kernels at grobx's seconds and nothing
  else changed, the rows stay at 1.31–1.47.

### 13.6 Remaining gap

| Gap | Size | Where the evidence is |
|---|---|---|
| The 31-bit field, exact, one worker | E31 1.43–2.16 on BabyBear, Noon-10 aside; regime means 1.64, 1.99 and 1.58 | §13.3 |
| grobx's default at 31 bits, one worker | D31 1.43–3.70, Noon-10 aside; 2.80 on Katsura and Eco, 2.52 on dense MQ | §13.3. What separates it from E31 is zero rows, which a probabilistic test skips (#1496) |
| Multicore at 31 bits | 2.1–3.5× behind grobx's exact arm at 8 threads on twelve of thirteen rows; 1.7–9.1× behind its default | §13.4, reported; #1599 |
| `main` against Z0 | 1.0–4.6% slower at one worker with every switch off | §13.3; #1602 |
| Noon-9 | 1.66 exact and 1.64 default at one worker; 2.25 with grobx at 8 threads, where Zeebra gains nothing from workers | §13.3, §13.4; #1416 |
| The kernel, per product | 1.4–2.1× grobx's per charge on Chandrasekhar-H, Katsura and Eco at 2³¹ − 1; 19–32% of the call | §13.5. No single-row step closes it: the best screened is 1.15× (S). grobx reduces four target rows a pivot read on 99.7–100% of its charges (counts note, §8) |
| The stages outside the kernel | 18–28% of the call over grobx's, spread over four stages; only symbolic passes N's rule alone | §13.5; A §6 and §7 |
| A 16-bit prime | 1.89–2.78 of grobx `exact_reduction`'s time on four rows at GF(65521), worse than the same rows at 2³¹ − 1; ahead of msolve on all four (0.14–0.22 of its exact time) | [`m38-g-reads.md`](research/m38-g-reads.md) §7. The command line serves that prime through `RuntimePrimeField`, not a compiled-in lane |

### 13.7 Negative results and follow-ups

- **No single-row form of the sparse arm's step earns a build** (S, #1572). Tightening the
  scalar loop is worth 1.10× on Zen 3, where the laptop read 1.43–1.49×. The gather with scalar
  stores loses to it (1.02–1.04×), and the Mersenne fold is slower than the corrected step it
  replaces.
- **Short runs do not pay** (R, #1584). Runs of 4 to 7 are too small a share of a too-small arm
  on Katsura and Chandrasekhar-H, whatever a segment costs.
- **Packed monomial keys gain 3–8% and miss a 5% bar** (N, #1569), with the reading question of
  §13.2 open.
- **Bookkeeping and final interreduction each qualify on one family** (N, #1570 and #1571). The
  plan's risk "the remainder may be spread thin" is what A found.
- **The plan's premise was wrong.** §2c put the larger half of the gap outside the kernel. A's
  re-take puts it inside. The hours followed the estimate; S got a screen and N got the builds.
- **grobx is not doing less work at 31 bits** (A, #1567), except about 13% of Eco's elimination.
- **grobx's best thread count is 4 to 8, not 1 or 16** (G, #1566), so the plan's "best against
  best" flatters Zeebra (§13.4).
- **The clock rule voided four sessions with no foreign load recorded on the bench CPUs.**

  | Package | Job | Flagged | What the note records |
  |---|---|---|---|
  | A #1568 | `4866bb130ad1` | 99 of 440 (22.5%), all by the clock rule | The cycle-counted clock fell 3–10% below its arm's median for three stretches of 20 to 60 attempts; no compiler, no foreign time on the bench CPUs, load under 2.5. Re-run as `ff0c8984703a` (14 of 440) |
  | S #1572 | `c08b2010ef63` (dev mode) | 4 of 9 | Clocks 3.3–4.8% off the session median, its attempts interleaved under the lock with #1568's job. Re-run as `a24e1bca2fe7` (1 of 11) |
  | G #1566, checker | `ce209eb3aed6` | 34 of 132 (26%), all by the clock rule | 17 cells, both repetitions of each, 3.0–4.9% off. No rerun inside the budget: #1598 |
  | N #1569 | `69b943e3a44d` | 240 of 396, 239 by the clock rule and one by rest load | A 10% drift across the session (4.17–4.28 GHz early, 3.83 GHz late); inside a pair the arms' clocks agree. Re-run as `8f8344e3a02b` (13 of 306) |

  Where a void session was re-run, its ratios agree with the re-run's. The three
  publication-mode void sessions took 82, 47.8 and 75 minutes: 3.4 of the 6.6 bench hours spent
  before I. Neither of I's sessions was voided: none of 250 attempts was flagged in the
  one-worker job, and 13 of 273 in the multicore job, every one on a 16-thread or 16-worker
  cell. Whether the cause of the voids is the machine's boost clock or the rule's grouping is
  unread (#1598 asks; #954 is the fixed-clock mode).
- **Publication mode's load rule reads the job's own threads.** The multicore job waited 12
  times and was refused once on a one-minute load of 4 or more, each time straight after a
  16-thread or 16-worker attempt. A multicore job should expect it and be sized for the waits.
- **`main` slowed by 1.0–4.6% while nothing was adopted** (§13.3, #1602). M38's guard covered
  adopted changes; six changes merged behind switches with no off-arm read against Z0.
- **Not done:** S's steps 2 and 3 and R's steps 2 and 3 (not entered); pinned reads of
  `syzygy_levels`, `interreduction_lane`, `table_prefetch` and `narrow_columns`; #1496's timing
  gate; a stage attribution at BabyBear; KoalaBear; msolve, Singular or Groebner.jl on the
  untouched rows (§1's msolve column was not read by I, and M37 §13.5 stands unre-read); the
  64-bit untouched rows, which M37 read and this report does not.

**Open follow-ups.**

| Follow-up | Where |
|---|---|
| `main` against Z0 with every switch off: attribute the 1.0–4.6% to a merge or to placement | #1602, filed by this package |
| The bounded checker in one clean session | #1598 |
| Best against best with grobx at 4 and 8 threads and Zeebra at 4 and 8 workers, on the 22 development rows, and the plan's D31 definition | #1599. §13.4 reads the 13 BabyBear rows and does not replace it |
| The monomial-table probes' own 16-worker read and miss counters | #1410 |
| The band traversal: four target rows a pivot read. S priced grobx's band step at 3.1–3.8× the shipped loop per product, outside its rule, on a traversal Zeebra does not make; the figure is bimodal across processes and unexplained | not filed as its own issue; #1196 is the open study of multirow bands on dense batches. Zeebra reduces targets one at a time in signature order, so this is an engine change and not a kernel swap |
| Which reading of "family" the adoption rule carries, and with it `packed_keys` | owner decision; §13.2 |
| Why the clock rule voids quiet sessions | #1598's second item; #954 |
| Bookkeeping on Chandrasekhar-H (25–28% of the call in Zeebra, 36–40% in grobx) and interreduction on dense MQ, each one family short of N's rule | switches merged off (#1570, #1571), unread |
| The sketch zero test's timing gate at 31 bits, the route to D31 | #1496 |
| Eco-13's memory | #1542 |

**Release.** Not cut by this report. The switches and `--engine adaptive` are additive and are
recorded under *Unreleased* in `CHANGELOG.md`. The owner decided on 2026-12-04 that M38 gets no
release.

### 13.8 Budget

Bench-session hours against §8.

| Package | Spent | Budget | Sessions |
|---|--:|--:|---|
| G | 1.59 | 1.5 | four jobs, 95.5 minutes; the checker's 47.8 were a void session ([`m38-g-reads.md`](research/m38-g-reads.md) §8) |
| A | 2.75 | 4 | two sessions of 82 minutes, the first void (A §10) |
| N | 1.9 | 4.5 | #1569 only: 75 minutes void and 40 read ([`m38-n-symbolic.md`](research/m38-n-symbolic.md) §8). #1570, #1571 and #1410 spent none |
| S | 0.4 | 3 | the screen's two dev-mode sessions, the first void; the build's 2 hours were not entered. The figure is the orchestrator's ledger; the note does not total it |
| R | 0 | – | a count on the laptop |
| I | 2.45 | 4 | two jobs, 67.5 and about 79.5 minutes, neither void and neither re-run; I was given 2.5 of its 4 because nothing adopted leaves no integration read |
| **Total** | **9.09** | **17** | |

#1549's read, about 2.1 hours, was spent before the plan was accepted and is outside the 17
(§8). The 7.9 hours left over are S's build, two of N's three stages and the rest of I: packages
whose rules stopped them before their hours were spent.
