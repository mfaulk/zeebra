# M48 S: what one thread holds on bilinear 4×12 at 32 workers, and what #2628 should build (#2627)

**Verdict:** reference: go for #2628, with the batch's two serial maps on the team. At 32 workers the held-out bilinear 4×12 call runs **5.44 s of its 10.59 s with exactly one thread computing** (51%; the panel's seed: 5.14 of 10.26 s). Select holds 1.05 s, the ranked pass 1.34 s, insert 0.74 s, the symbolic stage 0.71 s, setup 0.68 s and the serial pass 0.61–0.83 s. Two of these are serial only because they are written as loops on the calling thread: select (a sort of the degree's pending pairs, then per-signature criteria that read the state as the batch began) and setup (one conversion a row). Run on the team, they **project the held-out call at 0.868 of Z0 at 32 workers** if the team does them 4 wide, 0.847 at 8 wide and 0.831 at full width. That is under #2628's gate of 0.90, and select alone (0.904–0.917) is not. The ranked pass's one thread is a row's tail, and in 99% of the waiting beside it the earlier row's head exists and the guard of the second lane does not let it serve the waiting row. That is the next candidate after the build, and it needs a soundness argument first (§3).

**Measured at:** Zeebra `04571a22` (tag `measured/2627-census`): `651f608f` (the 0.12.0 tree and M48's plan) plus the instrument, feature `research-one-thread`; Z0 is `8c8b6836` (`v0.12.0`, binary `a4b53f90…e387` pinned by #2624). Two binaries of `04571a22`, `m34_matrix --release`: `census` (`83040483…022c`, the feature on) and `base` (`3f31d7e3…8f95`, as the tree ships). Bench host, Threadripper PRO 5995WX, CCDs 1–4 reserved by the drain (CPUs 8–39), `tools/bench-job` publication mode, job `7d8e102222f6`, 2026-12-30 00:58–01:17Z. Records: [`research/2627-one-thread/`](../../research/2627-one-thread/).

**Issue:** #2627; the build it decides is #2628. Plan: [`MILESTONE-PRODUCT-RATE.md`](../MILESTONE-PRODUCT-RATE.md) §3 S. Method: [`m46-c-census.md`](m46-c-census.md). The instrument (`research-one-thread`, `team_idle::start_levels`, `team_idle::Span`, `m34_matrix --one-thread`) left with this study and never reached `main`: `04571a22` (tag `measured/2627-census`) is the commit that carries it. Build from it to rerun a figure that needs the feature.

## Summary

| Question | Answer |
|---|---|
| Wall with one thread computing, held-out row, 32 workers | 5.44 s of 10.59 s (51.2%); at 8 workers 4.74 of 16.45 s (28.8%) |
| The same, `bilinear-4x12-s1` | 5.14 of 10.26 s at 32 (49.9%); 4.74 of 16.46 s at 8 (28.8%) |
| Which stages hold it at 32 | ranked pass 1.34 s, select 1.05, serial pass 0.83 (0.61 without one slow attempt), insert 0.74, symbolic 0.71, setup 0.68 |
| What keeps each serial | §2: select and setup nothing but how they are written; the serial pass partly; insert and the symbolic searches an order their results depend on; the ranked pass the second lane's guard |
| The one build for #2628 | select's sort and criteria, and setup's row conversions, on the team |
| Its projection, held-out, 32 workers | **0.868 of Z0** 4 wide (0.847 8 wide, 0.831 full width); gate ≤ 0.90: **go** |
| Bilinear 8×8 | the build does not change a row, a batch or the basis; it adds one team dispatch a site and a batch (§4) |
| Price of the marks off | `base` ÷ Z0 0.994–1.002 in every cell |

## Method

The kept team-idle recording (`--team-idle`, #1798) charges each thread's seated time to the stage the calling thread was in. With `--one-thread` it also keeps every interval (seat, wait, span) with the thread that made it, and after the call a sweep over the merged intervals charges each instant to its stage by the **number of threads computing**: alive and in no wait. Thread 0 is the calling thread. The census adds marks to the ranked cascade pass, which the one-row pass already had: a wait for work, for the frontier (`Announcement`) and for an earlier row's final row (`Final`). It also adds two spans that are not waits: `Tail`, from a row publishing its head to publishing its final row, and `Guarded`, a finished-row wait during which the earlier row's head exists but does not serve the waiting row (`Shared::pivot_of`: the head carries the least reducer signature not below its row's, and serves no row above it).

Arms, all with `--stages` and M44's wide command line: `z0` (Z0), `base` (the measured tree as it ships), `idle` (census binary, `--team-idle`) and `levels` (`--team-idle --one-thread`). Rows: the held-out `bilinear-4x12-s8014@babybear` and the panel's `bilinear-4x12-s1@babybear`, at 8 and 32 workers, three repetitions, arms rotated. Every arm of a row returned one basis digest. An armed arm reads a clock at every claim and wait, so its `call_ns` is not a timing; `levels` ÷ `base` is 0.990–0.992 in every clean cell and 1.044 in the held-out 32-worker cell, where one of its two clean attempts ran slow in the serial pass (1.06 s against 0.61 s). The census's figures are shares of an attempt's wall.

**Excluded attempts.** The harness flagged five of 48 attempts: a busy SMT sibling (attempts 5 and 37), rest-of-box load 4.04 (31) and compiler processes on the box (42, 47). They stay in the records, flagged. Each 32-worker cell keeps two or three clean attempts an arm. A re-read of the 32-worker cells (`s32r`) and one `levels` attempt on bilinear 8×8 (`s8`) were declared and submitted, and cancelled unstarted: they were queued behind about 2.9 h of other publication jobs, all held on rest-of-box load. Child wall: 695 s (0.19 h) of the 10,800 s budget.

## 1. Wall by the number of threads computing

Held-out `bilinear-4x12-s8014@babybear`, `levels` arm, mean of the clean attempts. "One computing" is wall in which exactly one thread computes; "calling thread" is the part where that thread is the caller.

| Stage | Wall at 8 (s) | One computing at 8 (s) | Wall at 32 (s) | Share at 32 | Computing at 32, mean | One computing at 32 (s) | of it the calling thread |
|---|--:|--:|--:|--:|--:|--:|--:|
| select | 1.02 | 1.02 | 1.05 | 9.9% | 1.00 | **1.05** | 1.05 |
| symbolic (all six parts) | 0.96 | 0.56 | 1.01 | 9.5% | 5.17 | **0.71** | 0.69 |
| setup | 0.79 | 0.79 | 0.68 | 6.4% | 1.00 | **0.68** | 0.68 |
| phase A | 6.65 | 0.01 | 2.26 | 21.3% | 31.24 | 0.01 | 0.00 |
| ranked pass | 3.55 | 1.04 | 3.16 | 29.8% | 5.74 | **1.34** | 0.04 |
| serial pass | 0.57 | 0.57 | 0.83 | 7.9% | 1.00 | **0.83** | 0.83 |
| insert | 2.08 | 0.68 | 1.32 | 12.5% | 10.57 | **0.74** | 0.72 |
| interreduction sweep | 0.78 | 0.01 | 0.20 | 1.9% | 30.22 | 0.00 | 0.00 |
| interreduction rest, other | 0.06 | 0.06 | 0.06 | 0.6% | 1.00 | 0.06 | 0.06 |
| **call** | 16.45 | **4.74** | 10.59 | | 11.02 | **5.44** | 4.10 |

The panel's seed reads the same to 0.05 s in every stage at 8 workers and at 32, apart from the serial pass (0.60 s at 32, three attempts): its call is 10.26 s at 32 with 5.14 s on one thread. The held-out serial pass of 0.83 s is the mean of 0.61 s and 1.06 s; the second attempt is the slow one above.

No stage has an idle team for want of a thread: wall with no thread computing is 0.07 s of the call. The one thread is the calling thread for 4.10 of the 5.44 s. The other 1.34 s is the ranked pass, where the one thread is a worker.

**Engine clocks** (`remainder_stages`, `base` arm, held-out, 32 workers): `selection_ns` 0.90 s, the part of select outside the criteria clocks, so the sort of the degree's pending pairs and the grouping loop. `elimination_setup_ns` 0.76 s, `elimination_settle_ns` 0.38 s.

## 2. What keeps each stage serial, and what it would save on the team

Every stage over 5% of the held-out call at 32 workers (0.53 s). Projection: a stage's one-thread wall *W* run *E* wide saves *W*(1 − 1/*E*), and the call keeps everything else. *E* = 4 is the conservative figure: this call's embarrassingly parallel stages run 30–31 of 32 wide (phase A, the interreduction sweep), and its pair loop, which settles serially between blocks, 10.6. At 8 workers the cap is 8.

| Stage | One thread at 32 (s) | Why it is serial | Saving on the team at 32, *E* = 4 / 8 / 32 (s) |
|---|--:|---|--:|
| select | 1.05 | **Nothing but its loop.** `Engine::batch` sorts the degree's pending pairs by signature (`sort_pending`, a stable sort), then for each signature asks the syzygy store and the rewriter (`reject_by_syzygy`, `rewriter`). Both read the store and basis as the batch began and write only counters; the targets come out in signature order. A stable parallel merge sort and a per-group map with counters summed afterwards give the same targets in the same order. | 0.79 / 0.92 / 1.02 |
| setup | 0.68 | **Nothing but its loop** (`eliminate`, to the `Setup` mark's drop). Each target row is built from its terms, each reducer row is turned into its lane form (`LaneRow::from_shared`), and `reducer_at` is a scatter with one reducer a column. No row reads another; the code's own comment (#1273) says the pass is serial and the products are the team's. | 0.51 / 0.60 / 0.66 |
| serial pass | 0.61 (0.83 mean) | **Partly.** On a ranked batch it is `settle_ranked` (0.38 s), `finish_batch` and dropping the batch's block at `eliminate`'s return. `settle` writes zero rows' signatures to the syzygy store in signature order and keeps that order. The lane-to-field conversion of each row, the terms of each new element and the frees do not depend on one another. | ≤ 0.46 / 0.53 / 0.59 |
| insert | 0.74 | **An order its result depends on.** Each new element is ranked and enrolled before the next (`insert_on_team`), and a block's pairs are settled in the serial loop's order, because a pair the store did not cover as the block began can be covered only by an insert before its turn (`pairs_team.rs`). The pair reads are already on the team (10.6 wide). | none without a new criterion order |
| symbolic | 0.71 | **Partly an order, partly its loop.** The reducer searches (0.26 s) stay on the calling thread because the route each takes reads the running totals of those before it (`symbolic_rounds`). That is a heuristic dependency, not an algebraic one. Building rounds and appending rows (`symbolic_rest`, 0.25 s), the column sort and renumbering (0.11 s) and the merge (0.05 s) are the calling thread's. | ≤ 0.53 / 0.62 / 0.69, of which 0.20 / 0.23 / 0.25 needs the searches' route fixed per round |
| ranked pass | 1.34 | **The second lane's guard** (§3). The one thread is a worker in a row's tail for 1.30 s of the 1.34 s. | bound 1.30, not a team stage |
| phase A | 0.01 | already on the team, 31.2 wide | – |

## 3. The ranked pass: one tail, and heads the guard refuses

| Row | Workers | Pass (s) | 0 / 1 / 2 / 3–8 / 9–31 / all computing (s) | Compute (thread-s) | In tails | Tail-only wall (s) | One computing: in a tail (s) | Beside it: finished-row waits (thread-s) | of which behind a refused head |
|---|--:|--:|---|--:|--:|--:|--:|--:|--:|
| held out | 32 | 3.16 | 0.02 / 1.34 / 0.43 / 0.84 / 0.37 / 0.17 | 18.14 | 5.23 | 1.35 | 1.30 | 34.21 | **33.77** (98.7%) |
| held out | 8 | 3.55 | 0.00 / 1.04 / 0.46 / 0.87 (3–7) / – / 1.17 | 15.08 | 4.59 | 1.21 | 1.01 | 6.65 | 6.55 (98.5%) |
| s1 | 32 | 3.12 | 0.02 / 1.34 / 0.43 / 0.80 / 0.37 / 0.18 | 18.17 | 5.26 | 1.33 | 1.30 | 34.02 | 33.60 (98.8%) |

Beside the one tail, frontier waits are 6.91 thread-s and idle workers 0.29. At 32 workers, then, one thread finishes a row's tail while about 25 others wait for that row's final row. In 98.7% of that waiting the row's head is already published. The lane does not let them use it because `Shared::pivot_of` serves a head only to rows below the least *reducer* signature not below the head's row (§4a of the M46 census). The bound is block-wide, and this batch interleaves about 33,000 reducer rows with its targets (501,603 reducers over 15 batches), so the next reducer signature is almost always closer than the next waiting target.

The guard exists for the case §4a found: a reducer *b* at a column that an earlier batch row *k* leads, with *b*'s signature between the head's row *j* and the waiting row *t*. There *j* reduced the column by *k*, and *t* would reduce it by *b*. A guard that looks only at such columns would compare against *b*'s signature only where *j* reduced by a batch row at a column that has a reducer above *j*'s signature. It would refuse far less often. It is not a build for #2628: it needs a soundness argument and a count of how many of the 33.77 thread-s it would release. Its ceiling is the 1.30 s of tail-alone wall, 0.87 of Z0 if all of it went. This census does not support a figure below that ceiling.

## 4. The decision for #2628

**Build: select and setup on the team.** One mechanism at two call sites, both before the elimination in `Engine::batch` and `eliminate`. Each is a map over independent items on the team, with the counters summed on the calling thread afterwards. Select's sort becomes a stable parallel merge sort. Its per-signature criteria become a map over signature groups, chunked, with targets concatenated in order. Setup's per-row conversions become a map over rows. Both maps stay on the calling thread under a size threshold, as the pair loop does below `TEAM_PAIRS`. The serial pass's conversions and frees can join as a third site if the after-read wants margin. Its settle stays serial.

| | Held-out, 32 workers | s1, 32 workers | Held-out, 8 workers |
|---|--:|--:|--:|
| Z0 call (s), median | 10.43 | 10.44 | 16.60 |
| `base` call (s), median | 10.35 | 10.41 | 16.59 |
| Select alone, *E* = 4 / 8 | 0.917 / 0.904 | 0.924 / 0.911 | 0.953 / 0.945 |
| **Select and setup, *E* = 4 / 8 / 32** | **0.868 / 0.847 / 0.831** | 0.876 / 0.856 / 0.841 | 0.917 / 0.904 / – |
| With the serial pass (0.61 s), *E* = 4 / 8 | 0.824 / 0.796 | 0.833 / 0.806 | 0.892 / 0.874 |

Fractions of Z0: (`base` − saving) ÷ Z0, with Z0 and `base` read in the same job, one attempt apart. **Go**: the held-out call projects at 0.868 of Z0 at 32 workers at a 4-wide team, against the gate of 0.90. The build needs 0.96 s saved of the 1.73 s the two stages hold, an effective width of 2.3. Select alone does not clear the gate at 4 or 8 wide. Against the plan's tiers, *Successful* asks for 0.85 of Z0. The build reaches it only at 8 wide or more, or with the serial pass added (0.824 at 4 wide).

**Bilinear 8×8 would not regress.** The build changes no arithmetic. A stable sort gives the same targets in the same order, and a per-row map gives the same rows, so 8×8's batches, its elimination, which holds about three quarters of its call (392 of 512 s in M46 census §4b), and its basis are those of today, by digest. The new costs are a team dispatch per site and per batch, tens of microseconds a batch against a 482 s call, and the parallel merge's scratch buffer, one more copy of a degree's pending list. Neither stage runs beside other work, because the calling thread runs them while the team waits, so the team's maps take no bandwidth from a stage in flight. The scratch buffer is the one cost to read in the after-read, against the plan's median paired peak ratio of 1.10. 8×8 was not measured in this census (the `s8` job was cancelled unstarted). #2628's after-read reads it, as §3 S requires.

## Limits

- The projection's *E* is assumed, not measured: 4 is under every width this call's maps reach today, but select's sort is a merge, whose last rounds are narrower than its first.
- `--stages` is on in every arm. It costs 4–12% of a call (`F4Diagnostics::measure_stages`) and inflates select's stage wall by its per-group clock reads. Z0 and `base` pay it alike, so `base` ÷ Z0 is a ratio of like attempts. The stage walls the projection subtracts may be slightly larger than unstaged ones, which overstates the saving by at most the clocks' share of the two stages.
- The 32-worker cells have two or three clean attempts an arm. The held-out serial pass varies 0.61–1.06 s across two attempts, and the build does not lean on it.
- That 0.90 s of select is the sort is read from the engine's clocks as select outside its criteria clocks, so it includes the grouping loop. No profile separates the two.
- The census covers the signature engine's stages and the ranked pass. Bilinear 8×8 and Goldilocks 4×12 are not read here.
