# M46 C: who computes in the ranked cascade, and what #2457 should build (#2443, #2444)

**Verdict:** reference: build neither candidate as posed. In the signature engine's ranked cascade pass **one worker of 32 computes for 72.5% of the pass's wall** on bilinear 8×8 at BabyBear and 3.09 compute on average; the pass is 524 s of the 817 s call. The other workers are not short of rows: 31.7 of 32 hold one and wait in `claim::backoff` for an earlier row. Parking them (a) is worth **1.00×** on the call, measured with sleeping waits, and saves 61% of the CPU. Wider claims (b) are worth **1.00×**: 24 more held rows on bilinear 4×12 add 0.38 computing workers and no wall. Neither meets #2457's 1.25× build gate. What bounds the pass is a chain: a row waits for the *finished* (tail-reduced) row of each earlier pivot, and the compute a claim does after its first wait runs 1.18 wide. The one build with headroom is a second lane that lets a row be used as a pivot from its announcement; its bound on the 8×8 call is 1.64× and its gate needs a count this census does not take (§4). **Added for #2457 (§4a, §4b):** the counts were taken. For 325.85 s of the 817.72 s call the pass advances by tail reductions alone, which projects 1.66× at most; an unguarded head is unsound and a guarded one keeps every digest; the guarded build reads 0.621 of `main` on the 8×8 call in one development pair and 0.904 on 4×12 at 32 workers. No scored read yet.

**Measured at:** Zeebra `f23bc525` (tag `measured/2443-census`); §4a at `5ac5df89` and `4411b04b` (tags `measured/2457-gate`, `measured/2457-tail`); §4b, development, at `17ea5556` against `0c7f205a` (tag `measured/2457-lane-dev`). The first: `main` at `228a1463` plus the instrument, feature `research-cascade-census`. Two binaries of that commit, `m34_matrix --release`: `census` (SHA-256 `eea49f22…5c2f`, the feature on) and `base` (`7886c1bc…a80f`, as the tree ships). Bench host, Threadripper PRO 5995WX, CCDs 1–4 reserved (CPUs 8–39), `tools/bench-job` publication mode, 2026-12-27. Records: [`research/2443-census/`](../../research/2443-census/).

**Issue:** #2443 and #2444; the build this decides is #2457. Plan: [`MILESTONE-WORKING-CORES.md`](../MILESTONE-WORKING-CORES.md) §3 C. The instrument (`research-cascade-census`, `sigf4::census`, `m34_matrix --cascade-census` and `--cascade-sleep-us`) left the tree with this study. `335808eda7405e722433c5d10068c023252968d3` is the last commit of `main` that carried it; `54ab064d`, the second lane's merge, already has every field §4a reads. Build from either to rerun a figure that needs one.

## Summary

| Question | Answer |
|---|---|
| How many workers compute in the cascade pass? | 3.09 of 32 on 8×8 BabyBear (median 1); 2.89 of 32 and 2.51 of 8 on 4×12 BabyBear |
| Where are the others? | Holding a row and yielding in `claim::backoff`: 90.3% of the pass's thread-seconds on 8×8. Idle with nothing to take: 0.8% |
| Is a row no worker holds reducible by a waiting worker? | No. The held rows are that experiment: 31.7 are held and 3.1 compute. A row of later rank waits on the same pivots |
| (a) Park and wake | 1.00× on the 8×8 call (sleeping waits, measured); 0.97× on 4×12. CPU 23,563 → 9,108 s on 8×8 |
| (b) Wider claims | 1.00×: 8 → 32 held rows on 4×12 moves the cascade from 4.59 s to 4.68 s |
| (b′) Second lane, pivots usable from announcement | §4: bound 1.64×. §4a: the tail count projects 1.66× at most. §4b: 0.621 of `main` on 8×8 (one development pair), 0.904 on 4×12 at 32 |
| #2444: 4×12 from 8 to 32 workers | Phase A scales 3.0× (6.67 → 2.22 s); the cascade does not (4.59 → 4.68 s) and is the largest stage at 32 |
| Price of the marks in the default build | `plain` ÷ `base` 1.005 at 32 and 1.006 at 8 on 4×12 |

## Method

The census (`sigf4::census`, read by `m34_matrix --cascade-census`) logs, per worker and on one clock, every claim, release, wait and the round at which a wait stops spinning and starts yielding; a row given to the pool or left untaken counts as unheld. After the batch the logs are merged and each instant is charged to one of nine states a worker. Fields: [`docs/guide/benchmarking.md`](../guide/benchmarking.md), *Who computes in the ranked cascade*. Three additions were made for the decision:

- **Prompt compute.** The compute of a claim before its first wait, and the count of claims that never wait.
- **Sleeping waits** (`--cascade-sleep-us 50`, arm `sleep`). A wait past its 63 spins sleeps 50 µs where it would `sched_yield`. It frees the core as a parked worker would and wakes later than a condition would, so it reads the clock effect of freeing the cores and overstates the wake latency.
- **Arms.** `base` (default binary), `plain` (census binary, nothing armed), `idle` (`--team-idle`), `census` (`--team-idle --cascade-census`), `sleep`. Arm order rotates by repetition.

Jobs, in order: `c412` (bilinear 4×12, BabyBear held-out seed and Goldilocks, 8 and 32 workers, 3 repetitions), `c8bb` (8×8 BabyBear at 32, one attempt an arm), `c8gl` (8×8 Goldilocks at 32, the census arm once). Every arm of a row returned one basis digest, the same as M45's records.

**Excluded attempts.** Other sessions ran on the bench CPUs during `c412`: a 16-thread process on CPUs 8–23 (00:50:54Z–00:51:15Z), an 8-thread A/B on CPUs 8–15 (about 00:54Z–00:58Z) and a burst of compiler processes (reported around 01:10Z; the harness saw 27 at 00:59:36Z–01:00:28Z). Every attempt that ran in 00:50:23Z–00:58:30Z or 01:09:00Z–01:11:30Z, and every attempt the harness flagged, is excluded: `c412` attempts 0–9, 11 and 26–31. Each cell was re-read once (`c412r`, `c412g`), and no re-read was flagged. The excluded attempts stay in the records, flagged with the reason. Child wall over the five jobs: 6,464 s (1.80 h) of the 7,200 s budget.

## 1. Sweeps against `claim::backoff`

Thread-seconds of the cascade pass by state, clean `census` attempts. "Compute" is time inside a claim and outside a wait.

| Row | Workers | Cascade wall (s) | Share of call | Compute | Waiting on the frontier | Waiting on a finished row | Idle | Compute share |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| 8×8 BabyBear | 32 | 524.38 | 64.2% | 1,622.8 | 5,831.3 | 9,184.4 | 137.7 | 9.7% |
| 4×12 BabyBear | 32 | 4.68 | 39.7% | 13.5 | 53.7 | 78.9 | 3.1 | 9.0% |
| 4×12 BabyBear | 8 | 4.59 | 26.3% | 11.5 | 7.9 | 17.2 | 0.1 | 31.3% |
| 8×8 Goldilocks | 32 | 1,846.37 | 69.1% | 5,861.5 | 13,948.6 | 39,175.7 | 91.9 | 9.9% |

Nearly all of a wait is past its spins: 1.45 thread-s spinning against 15,151.9 yielding on 8×8. Per worker the compute is even, 48.3 to 53.2 s a seat on 8×8, so no worker is the computing one; the turn passes with the rank.

Two batches of 16 hold 459 s of the 524 s on 8×8:

| Batch | Targets | Columns | Promoted | Cascade (s) | Computing | Frontier waits (thread-s) | Finished-row waits (thread-s) | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 7 | 16,076 | 98,910 | 0 | 197.36 | 1.63 | 5,285.6 | 618.3 | 25.8% |
| 8 | 19,284 | 182,828 | 1,254 | 261.49 | 2.54 | 406.9 | 7,250.9 | 54.9% |
| 9 | 29,832 | 214,899 | 0 | 47.86 | 11.68 | 98.0 | 873.5 | 89.5% |

Batch 7 is bound by announcements: a row may not lead a column until every row of smaller signature has announced. Batch 8 is bound by finished rows. Batch 9, larger than either, computes 11.7 wide because nine tenths of its compute needs nothing pending.

Goldilocks 8×8 has the same three batches in the same shape: batch 7 568.2 s at 1.91 computing, batch 8 1,071.8 s at 2.37, batch 9 170.3 s at 11.81. Its cascade is 1,846 s of a 2,672 s call.

## 2. Workers computing, time-weighted

Share of the cascade wall with exactly *k* workers computing:

| Row | Workers | 1 | 2 | 3–8 | 9–31 | All | Mean | Inside a claim |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| 8×8 BabyBear | 32 | 72.5% | 19.1% | 1.6% | 1.9% | 4.9% | 3.09 | 31.73 |
| 8×8 Goldilocks | 32 | 66.2% | 25.0% | 2.5% | 1.0% | 5.2% | 3.17 | 31.95 |
| 4×12 BabyBear | 32 | 62.3% | 14.0% | 16.6% | 6.2% | 0.9% | 2.89 | 31.24 |
| 4×12 BabyBear | 8 | 56.7% | 14.7% | 17.8% (3–7) | – | 10.8% | 2.51 | 7.96 |

If the same compute seconds ran on every worker the 8×8 cascade would take 50.7 s: 10.3× on the pass and 2.38× on the call. That is the ceiling for any schedule, and the rest of this note is about why the schedule candidates do not approach it.

## 3. The decision for #2457

**Is an unheld row reducible by a waiting worker at that instant?** No, and the held rows show it. A row of some rank existed that no worker held for 98.3% of the 8×8 cascade wall, and 99.1% of the waiting inside a claim fell in that time, which is what prompted the question. But a free worker takes a row at once: idle time is 0.8% of the pass, and none of it falls while a row is unheld. So 31.7 rows are held at any instant, each was an unheld row a moment before, and 3.1 of them compute. A row still unheld has a larger signature than every held row. At its first column without a reducer pivot it needs either the finished row of an earlier owner or the frontier to have passed its own signature (`ranked_finish`, the `known` test), and both wait on the held rows. The census's direct count agrees: 61.9% of compute precedes a claim's first wait and 47.9% of claims never wait, but only because they were taken in rank order, after their predecessors finished.

**(b) Wider claims, measured.** Bilinear 4×12 at 8 and at 32 workers is this experiment at two widths. Rows held go from 7.96 to 31.24. Workers computing go from 2.51 to 2.89, compute seconds from 11.5 to 13.5, and the cascade wall from 4.59 s to 4.68 s. The 23.3 added held rows bought 0.38 computing workers and no time: the 2.0 thread-s of compute they added did not shorten the pass. On 8×8 the window is already 31.7 rows. Projection for more: **1.00×**.

**(a) Park and wake, measured by its stand-in.** The 32 workers are pinned one to a core, so a yielding worker takes nothing from a computing one but clock. Sleeping waits give that back:

| Row | Workers | `sleep` ÷ `plain`, call | Cascade wall, `census` → `sleep` (s) | CPU, `plain` → `sleep` (s) |
|---|--:|--:|--:|--:|
| 8×8 BabyBear | 32 | 1.000 (1 pair) | 524.38 → 524.77 | 23,563 → 9,108 |
| 4×12 BabyBear | 32 | 1.028 (3 pairs, 1.026–1.039) | 4.68 → 5.11 | 237 → 116 |
| 4×12 BabyBear | 8 | 1.026 (2 pairs) | 4.59 → 5.07 | 113 → 89 |

On 8×8, where a claim computes 54 ms, freeing 29 cores changes the call by nothing. On 4×12, where a claim computes 0.7 ms, the 50 µs wake costs 9% of the pass. A condition variable wakes sooner than 50 µs and later than a yield, so parking lands between 0.97× and 1.00× on 4×12 and at **1.00×** on 8×8. It is a CPU saving (61% on 8×8) and not a wall saving.

**Decision.** Build neither as posed. Both candidates assume the waiting workers have something to do, and they do not: the pass is a dependency chain, and the schedule already runs it as wide as it goes. #2457's build should be the second lane in the form §4 gives, behind the count §4 names. If the owner wants the CPU saving for its own sake, parking is safe to build at 8×8 and costs 0–3% at 4×12; it scores nothing against the 1.25× gate.

## 4. Projected saving on the 8×8 BabyBear call

The gate: 817.15 s ÷ 1.25 = 653.7 s, so a build must save **163.4 s**, 31.2% of the cascade wall.

| Candidate | Arithmetic | Call (s) | × | Gate (1.25×) |
|---|---|--:|--:|---|
| (a) park and wake | `sleep` 817.11 s against `plain` 817.31 s | 817 | 1.00 | not met |
| (b) wider claims | 4×12: +23.3 held rows → cascade 4.59 → 4.68 s; 8×8 window already 31.7 | 817 | 1.00 | not met |
| (b′) pivots usable from announcement, bound | cascade wall behind finished-row waits ≈ 524.4 × 9,184 ÷ (9,184 + 5,831) = 320.8 s; all of it saved | 496.4 | 1.64 | bound only |
| (b′) at the gate | needs 163.4 of those 320.8 s | 653.7 | 1.25 | needs 51% |
| every worker computing | 1,622.8 ÷ 32 = 50.7 s of cascade | 343.5 | 2.38 | ceiling |

**Why the chain is the wall.** Of the 1,622.8 thread-s of compute, 1,003.9 precede a claim's first wait. The other 618.9 thread-s run in 524.4 s of wall: **1.18 wide** (Goldilocks 8×8: 2,010.9 thread-s in 1,846.4 s, 1.09 wide). The compute a row does after it has waited is, to a good approximation, the pass's wall, laid end to end.

**What a row waits for.** At its lead column a row claims the column and announces, then goes on reducing its tail, and publishes itself (`finals[slot]`) only when the tail is done. A later row that meets that column waits for the published row. So the chain carries every row's tail reduction, though a later row only needs a row with that lead and the smaller signature.

**(b′), the second lane.** Publish a row's head-reduced form at its announcement, and let a later row reduce by it at once; the owner still finishes its tail and publishes the final row for the basis. The split of 320.8 s is by waiting thread-seconds and assumes wall follows them, which batch 7 (frontier-bound, 197 s) and batch 8 (finished-row-bound, 261 s) roughly bear out: 261.5 ÷ 458.9 = 57% against 61%. It is a bound and not a projection, for two reasons the census cannot settle:

1. A later row reducing by a head-reduced pivot inherits that pivot's unreduced tail and must reduce it itself. On dense rows this is work it would do anyway; on sparse ones it is new.
2. The frontier chain (batch 7's 5,286 thread-s) is untouched, and rows freed from finished-row waits may only reach it sooner.

**The count to take first** (one field on the existing instrument, one 8×8 attempt, about 0.25 h): split the compute after a claim's first wait by the kind of the wait it followed. Compute that follows a finished-row wait is what the second lane takes off the chain. The gate is met if that compute, divided by 1.18, is at least 163.4 s, that is at least 193 of the 618.9 thread-s.

**Sketch of the build.**

- `src/grobner/sigf4/claim.rs`: `Shared` gains `heads: Vec<OnceLock<Outcome>>` beside `finals`, set once at announcement.
- `src/grobner/sigf4/claim/ranked.rs`, `ranked_finish` and `ranked_band`: at the lead column, after `owner[c]` is stored and before `ranked_announce`, snapshot the workspace row from `c` rightwards, normalised, into `heads[slot]`. In the earlier-owner branch, take `finals[j]` if set, else `heads[j]`, and wait only if neither is.
- `src/grobner/sigf4/engine.rs`, `Workspace::reduce_pivots`: a snapshot of the row in progress, charged to the live budget as a final row is.
- Invariants. The basis is identical by digest on every row and worker count (`ranked_tests`, and the census arm before and after). The argument: a row's remainder against the pivots of smaller signature is unique, and a head-reduced pivot differs from its final form by pivots of still smaller signature, so the span is the same. Only `finals` feed the basis. A lead is still claimed only once `known`, so the frontier rule and promotions (#2156) are unchanged. A band row that is frozen or abandoned withdraws nothing, since its announcement already stands today.
- Off by default behind a `SignatureTuning` switch until the after-read; the census reads the same fields before and after.

## 4a. The second lane's gate (#2457)

Two counts were added to the census after the reading above, each read once on 8×8 BabyBear and on 4×12 BabyBear at 32 workers (jobs `gate` at `5ac5df89` and `tail` at `4411b04b`, tags `measured/2457-gate` and `measured/2457-tail`; census binaries `e6761e1d…de68` and `39c68581…f619`; 0.24 h and 0.24 h of child wall).

**Count 1: compute after a wait, by the wait it followed.** This is the count §4 named.

| Row | Cascade wall (s) | Compute | Before a first wait | After a frontier wait | After a finished-row wait | Wall with computing workers behind a finished-row wait only |
|---|--:|--:|--:|--:|--:|--:|
| 8×8 BabyBear | 527.59 | 1,648.9 | 1,026.95 | 64.25 | 557.68 | 438.64 s (83.1%) |
| 4×12 BabyBear | 4.77 | 13.66 | 6.85 | 0.30 | 6.51 | 4.38 s (91.8%) |

§4's condition (at least 193 of the thread-seconds after a first wait sit behind finished-row waits) holds with 557.68. §4's apportioning by waiting thread-seconds understated it: batch 7 waits mostly on the frontier but computes mostly after finished-row waits (178.4 of 239.9 thread-s). The bound moves from 1.64× to 820.77 ÷ (820.77 − 438.64) = **2.15×**.

**The condition was necessary and is not sufficient.** Compute after a finished-row wait is the waiting row's own work: applying the pivot it waited for and going on. The lane does not remove that work. It removes the wait for the earlier row's *tail*, so what leaves the chain is the tail compute of each row, and only where the pass is advancing by tails alone.

**Count 2: tails.** A claim's compute after every row of it has announced is tail compute (for a band of four, after the fourth announces, which undercounts). `tail_only_wall_ns` is the wall in which some worker computes and every computing worker is in a tail. In that wall every other worker waits on a row whose lead is already claimed, which is the wall the lane can return. The projection was fixed before this count was read: call ÷ (call − tail-only wall), an upper figure that assumes a later row loses nothing by inheriting an unreduced tail.

| Row | Call (s) | Cascade wall (s) | Compute | Tail compute | Tail-only wall | Projected call (s) | Projected × | Saving the gate needs |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| 8×8 BabyBear | 817.72 | 526.32 | 1,637.3 | 440.7 (26.9%) | **325.85 s** (61.9%) | 491.87 | **1.66** | 163.5 s, 50.2% of the tail-only wall |
| 4×12 BabyBear | 11.83 | 4.74 | 13.52 | 4.29 (31.7%) | **2.69 s** (56.8%) | 9.14 | **1.29** | 2.37 s, 88% |

By batch on 8×8: batch 7, 101.9 s of 198.0 s tail-only; batch 8, 188.7 s of 262.5 s; batch 9, 25.2 s of 48.2 s. For 325.85 s of the 817.72 s call the 32 workers advance by reducing tails that no lead depends on, 1.35 at a time (440.7 ÷ 325.85).

**What the prototype found** (branch `feat/2457-second-lane`, `be4bb144`; not timed):

- *An unguarded head is unsound.* With heads served to every later row, `test_synthetic_ranked_claims_match_the_serial_pass_with_promotions` fails at its first promoting batch (seed 1, 5 targets, 2 workers, field rows, no adverse schedule). The cause is the one case the uniqueness argument of §4 misses: a reducer row *b* at a column that an earlier batch row *k* leads, with the head's row *j* below *b*'s signature and the later row *t* above it. Row *j* reduced that column by *k*; row *t* reduces it by *b*. The two remainders differ by a multiple of *b* − *k*, which is in the span of *t*'s pivots only if *b*'s own remainder is an element. Where it is singular, or where a target holds *b*'s signature and *b* is not promoted, it is not.
- *A guarded head passes.* A head carries the least reducer signature not below its row's, and serves a later row only up to that signature. With the guard all 24 ranked and cascade identity tests pass, among them the synthetic batches with promotions, eco under adverse schedules at 1–32 workers, and the 31-bit lane, small-field and wide-field families; reductions by a head occur in them (`claim_head_pivots > 0`).
- *The prototype covers one-row claims only.* It snapshots a row by ending the reduction at the announcement and starting it again from the head, which needs no kernel change. On 8×8 BabyBear batches 7 and 8 are claimed four rows at a time (4,019 claims for 16,076 rows; 6,077 for 20,538), and a band publishes nothing until its sweep ends. A build that moves the gate rows needs the band sweep (`linalg::lane`, `LaneBand::sweep`) to publish each row at its lead.

**Gate.** The projection is 817.72 ÷ (817.72 − 325.85) = **1.66×** on the 8×8 BabyBear call, written here before any timing of the prototype; the gate of 1.25× is met as an upper figure and needs half of the tail-only wall in practice. Against the milestone's targets: 0.80 of Z0 on 8×8 (653.9 s) needs 50% of that wall, 0.67 of Z0 (547.7 s) needs 83%, and 0.80 of Z0 on 4×12 (9.19 s) needs 98%. Three things stand between the upper figure and the build's own:

1. the guard, which sends a later row back to waiting where a reducer signature lies between the head's row and it; how often is not counted yet;
2. the band sweep, which the prototype does not cover (above);
3. the inherited tail: a row reduced by a head does the head's unfinished reductions itself.

## 4b. The second lane, development A/B (#2457)

The build (branch `feat/2457-second-lane`, `17ea5556` on `main` at `0c7f205a`) is the guarded head of §4a with one change that makes it reach the gate rows without touching the band kernel: **a ranked pass takes one row to a claim**, as it already did where candidate signatures repeat (#2242); phase A stays banded. It is the tree's default, behind no flag.

**Development figures, not scored.** `tools/bench-job` dev mode on CCDs 1–4 with other sessions on the box (five of the eleven pairs below carry the harness's contamination flag on one arm); `main` against the branch, arms rotated; 0.52 h of child wall. Records and scripts: [`research/2457-second-lane/`](../../research/2457-second-lane/).

| Row | Workers | Pairs | `lane` ÷ `base`, median | Range | `base` (s) | `lane` (s) | Digest |
|---|--:|--:|--:|---|--:|--:|---|
| Bilinear 8×8 BabyBear | 32 | 1 | **0.621** | – | 825.65 | 512.34 | same |
| Bilinear 4×12 BabyBear, held out | 32 | 5 | 0.904 | 0.877–0.917 | 12.38 | 11.04 | same |
| Bilinear 4×12 BabyBear, held out | 8 | 5 | 0.946 | 0.923–0.957 | 18.46 | 17.04 | same |

On 8×8 the one pair reads 1.61× against the 1.66× projected: elimination 713.8 s → 392.2 s, CPU 23,744 s → 13,465 s, peak RSS 27.59 → 27.56 GiB. Against Z0 that is 512.34 ÷ 817.4 = 0.63. On 4×12 the saving is 1.34 s of the 2.69 s tail-only wall, and 11.04 s is 0.96 of Z0's 11.49 s: the lane does not reach 0.80 there. What is left on 4×12 is the single-threaded stages of §5 and the part of the chain the lane does not touch.

**Guards.** M40's 24 guard rows at 8 workers, one attempt an arm: every row complete on both arms with the same basis digest; single-pair call ratios 0.941–1.033.

**What the build costs.**

- *Products depend on the schedule.* A row reduced by a head does what was left of that row's tail reduction, so `coefficient_products` and its two parts vary from run to run on ranked batches above one worker. They were a function of the input before. The wide-lane test that compared them across working rows leaves them out there. Rows, outcome counters and bases are unchanged.
- *The band sweep leaves the ranked pass.* The one-row pass does 23% more compute on 4×12's cascade than the banded one (16.8 against 13.7 thread-s, development reads), which the lane more than pays back. The ranked band code (`ranked_band`) is now reached only by the claim-level tests; publishing a row from inside the sweep would bring the band back and is the next step if 4×12 is to move further.
- *Heads are charged to the live budget* like final rows, and are freed with the batch. Peak RSS did not move on 8×8.

**Not done.** No scored read. One 8×8 pair, flagged. Goldilocks 8×8 is not read. The guard's refusals are not counted, so how much of the remaining tail-only wall is the guard's is unknown.

## 5. #2444: the stage split on bilinear 4×12 at 8 and 32

BabyBear held-out seed, `census` arm, wall seconds a stage; "threads" is busy thread-seconds over wall, and "one thread" the part of the stage's wall a single thread holds while the team has nothing to do.

| Stage | Wall at 8 | Threads at 8 | Wall at 32 | Threads at 32 | 8 ÷ 32 | One thread at 32 (s) |
|---|--:|--:|--:|--:|--:|--:|
| Phase A | 6.67 | 7.96 | 2.22 | 31.28 | 3.00 | 0.01 |
| Cascade | 4.59 | 2.51 | 4.68 | 2.91 | 0.98 | 0.02 |
| Insert | 2.06 | 5.45 | 1.32 | 10.55 | 1.56 | 0.91 |
| Select | 1.01 | 1.00 | 1.02 | 1.00 | 0.99 | 1.02 |
| Setup | 0.86 | 1.00 | 0.75 | 1.00 | 1.15 | 0.75 |
| Interreduction sweep | 0.78 | 7.78 | 0.20 | 30.10 | 3.90 | 0.01 |
| Serial pass | 0.48 | 1.00 | 0.52 | 1.00 | 0.92 | 0.52 |
| Symbolic (scan, search, rest, order) | 0.93 | – | 0.91 | – | 1.02 | 0.78 |
| Call | 17.47 | | 11.78 | | 1.48 | |

The 24 added workers take 4.45 s out of Phase A and 0.58 s out of the interreduction sweep, 0.74 s out of insert, and nothing out of anything else. At 32 workers the cascade is the largest stage, 39.7% of the call, and it is the same 4.6 s it was at 8. What one thread holds at 32: select (1.02 s), insert's serial part (0.91 s), setup (0.75 s), the serial pass (0.52 s) and the symbolic stages (0.78 s), 3.98 s together, a third of the call. So T32 ÷ T8 = 0.675 has two floors of similar size: the cascade chain (4.68 s) and the single-threaded stages (3.98 s). Phase A, the stage the claim schedule was built for, is done scaling.

On Goldilocks 4×12 the same holds with a longer Phase A: 31.39 → 8.23 s (3.81×) and the cascade 12.14 → 11.57 s; the call is 49.13 s at 8 and 24.11 s at 32.

## 6. The price of the marks in the default build

The marks are zero-sized with the feature off, and the default binary still differs from its predecessor by 0.22% of `.text` (inlining and code placement; `ConcurrentJob::run` reads its two clocks once, which is the only source change on the default path).

| Row | Workers | `plain` ÷ `base` | `idle` ÷ `plain` | `census` ÷ `plain` |
|---|--:|--:|--:|--:|
| 4×12 BabyBear | 8 | 1.006 (2 pairs) | 1.004 | 0.997 |
| 4×12 BabyBear | 32 | 1.005 (3 pairs, 1.004–1.005) | 1.004 | 1.004 |
| 4×12 Goldilocks | 8 | – | – | 1.000 |
| 4×12 Goldilocks | 32 | – | – | 1.000 |
| 8×8 BabyBear | 32 | – | – | 1.000 |

`plain` ÷ `base` compares the census binary, nothing armed, with the binary the tree ships, so it is the price of compiling the feature in and an upper bound on what the off-build marks cost. Against Z0 (16.95 s at 8, 11.49 s at 32, 817.4 s on 8×8) `base` reads 17.40 s and 11.67 s on 4×12, and `plain` 817.31 s on 8×8. Armed, the census costs under 1% of the call at every cell; its tally (0.07 s on 8×8) runs after the batch's clocks stop.

## Limits

- One attempt an arm on the two 8×8 rows, and on Goldilocks 8×8 the census arm alone (2,671.54 s; Z0 read 2,674 s). The 8×8 ratios are single pairs; the three arms agree to 0.03%.
- Sleeping waits are a stand-in for parking, not parking. The stand-in overstates wake latency, so the 4×12 figure is a floor for (a) and the 8×8 figure, where latency is 0.1% of a claim, is the estimate.
- §4's bound for the second lane apportions wall by waiting thread-seconds. The count named there replaces the assumption.
- The digest argument in the sketch is an argument. The build's test is the digest on the ranked tests and on these rows.
- The census covers the ranked cascade. A batch that runs the one-row pass without ranks is not in it; none of these rows has one.
