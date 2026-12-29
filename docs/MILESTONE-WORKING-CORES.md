# M46 — Working Cores

**Status:** complete; scored Minimum with one guard cell over its bar ([§6](#6-integration-report-2460)). Planned 2026-12-26. Tracker [#2461](https://github.com/mfaulk/zeebra/issues/2461).

**Measured at:** `1d0cf1e0` (M45's final tree) beside Z0 `7c194615` for the
[combined read](research/m45-s-combined.md), the [matched cells](research/m45-l-matched-cells.md)
and the [standing panel](research/m45-l-panel.md); `5eb4e3a7` for the
[M45 integration read](research/m45-i-integration.md); `f9e3459f` and `2d4b8e75` (development
mode) for the [band kernel](research/m45-k-band-kernel.md); `dc6cdf88` for the switch reads
([signature](research/m45-s-signature.md), [conventional](research/m45-s-conventional.md),
[dispatch](research/m45-s-dispatch.md), [point](research/m45-s-point.md)); `5c678e6d`
(development mode) for the [point probe's cost](research/2329-point-probe-cost.md). grobx 0.202.2
`4062aef6`, msolve 0.12.0 `ee8e27aa`. Every measurement quoted below comes from those notes, and
the M46 figures here are targets and budgets.

## 1. Objective

Put the cores that are reserved to work, and stop paying for variables that are zero: **a
signature cascade whose workers compute instead of spinning, a conventional F4 whose bookkeeping
does not walk every exponent of a wide ring, and a count of where msolve's F4 does less.**

M45 scored Minimum. It settled the switches and re-read the standing; what it measured points at
three places, each with a cause named or one count away from it:

| M45 observation | Decision for M46 |
|---|---|
| On bilinear 8×8 at 32 workers the team runs at an effective 1.35 GHz a worker on a 3.56 GHz clock. A waiting cascade worker spins and yields; the scatter kernel is 51.6% of user cycles and 18–21% of worker time. A kernel 2.45× faster on the replay read 0.988 on the call. | Count who computes, then raise it (C). No kernel work before that. |
| Held-out bilinear 4×12 reads T32 ÷ T8 = 0.675 with the ranked cascade on, against 0.60. Both counts got 1.8–1.9× faster, so the ratio hid the gain. | Same package. Targets are set on T32 against Z0; the ratio is reported beside it. |
| The AIR chain's basis is 1.4–10.9× behind all three comparand arms at every worker count, the only family behind everyone. The point task on the same input was three dense reads; removing them took it from behind grobx to 0.45–0.50 of it. | Wide-ring bookkeeping in conventional F4 (W), with #1916's counts first. |
| msolve 0.12.0's conventional F4 arm leads Zeebra by 2.3–4.0× on planted MQ-20 and 1.5–3.3× on bilinear 4×12, and is ahead on the panel mean at every count (1.35–1.52). Zeebra's conventional F4 does 5.2–20× the coefficient products of msolve's default run ([`msolve-012-work.md`](research/msolve-012-work.md)). | A product count by stage on those rows (F). A study with a go rule, not a build. |
| Nineteen switches stay opt-in, each with one blocking row; the ranked cascade failed as a global default and passed as a rule on bilinear shapes. | Give the largest of them a shape rule and read the set together (R). |
| `scripts/preflight` compiled beside publication jobs in four sessions; the drain runs a checkout that cannot read pinned manifests; the panel's 32-worker columns are one session. | Phase 0, before any scored read. |

## 2. Work and budget

**Phase 0.** Before any scored read: `preflight` refuses or queues beside a live publication job
([#2442](https://github.com/mfaulk/zeebra/issues/2442)), the drain runs current tooling and
reserves what a job asks for ([#2421](https://github.com/mfaulk/zeebra/issues/2421)), and the
lockfile drops its yanked versions ([#2449](https://github.com/mfaulk/zeebra/issues/2449)).
Laptop work in C, W, F and R starts immediately.

| Package | Priority | P620 hours | Laptop development | P620 validation |
|---|---|---:|---|---|
| 0 + A · Baseline, tooling, the panel's second session | P0 | 4 | [#2442](https://github.com/mfaulk/zeebra/issues/2442), [#2421](https://github.com/mfaulk/zeebra/issues/2421), [#2449](https://github.com/mfaulk/zeebra/issues/2449) | [#2456](https://github.com/mfaulk/zeebra/issues/2456), [#2439](https://github.com/mfaulk/zeebra/issues/2439) |
| C · Cascade concurrency | P0 | 18 | [#2443](https://github.com/mfaulk/zeebra/issues/2443), [#2444](https://github.com/mfaulk/zeebra/issues/2444) | the same two, then [#2457](https://github.com/mfaulk/zeebra/issues/2457) |
| W · Wide rings in conventional F4 | P0 | 6 | [#1916](https://github.com/mfaulk/zeebra/issues/1916), [#2339](https://github.com/mfaulk/zeebra/issues/2339) | [#1916](https://github.com/mfaulk/zeebra/issues/1916) |
| F · Where msolve's F4 does less | P1 | 4 | [#2458](https://github.com/mfaulk/zeebra/issues/2458) | [#2458](https://github.com/mfaulk/zeebra/issues/2458) |
| R · Rules for the opt-in switches | P1 | 10 | [#2374](https://github.com/mfaulk/zeebra/issues/2374), [#2325](https://github.com/mfaulk/zeebra/issues/2325), [#2326](https://github.com/mfaulk/zeebra/issues/2326), [#997](https://github.com/mfaulk/zeebra/issues/997) | [#2459](https://github.com/mfaulk/zeebra/issues/2459) |
| I · Integration, report, release 0.12.0 | P0 | 6 | — | [#2460](https://github.com/mfaulk/zeebra/issues/2460) |

The packages sum to 48 hours under a ceiling of 60 P620 child-wall hours across all solvers;
twelve are held in reserve (M45 used 43.03 of 72). Return unused time to C. A is first. C's
census, W, F and R's rules depend on nothing but A. C's build waits on its census. R's read and
C's scored read share one final tree. I closes the measured tree.

## 3. Experiments and decisions

### A · Baseline, tooling and the second session

Z0 is the 0.11.0 tree, tag `v0.11.0`, with M45's guard rows and held-out seed, built once and
put in the pinned store. The comparand pins stay at grobx 0.202.2 and msolve 0.12.0 unless a
stable release has moved; a bump is recorded before any cell is allocated. Then, on a day other
than 2026-12-26, repeat the panel's three 32-worker jobs from the same binaries
([#2439](https://github.com/mfaulk/zeebra/issues/2439)) so that M45's 32-worker columns rank or
are marked unstable. No scored read starts before #2442 and #2421 are merged.

### C · Cascade concurrency

**Census (#2443).** Per worker and per batch on bilinear 8×8 at BabyBear and Goldilocks at 32
workers, and on held-out bilinear 4×12 at 8 and 32: time in sweeps against time in
`claim::backoff`, and the number of workers holding a claim at each instant. The stage split of
#2444 comes from the same runs, with what one thread holds in each stage.

**One build ([#2457](https://github.com/mfaulk/zeebra/issues/2457)), chosen by the census.** If workers wait while claimable rows exist, the
wait is the defect: park on a condition and wake on promotion. If the rank order admits only a
few claims at a time, the order is the limit: wider or speculative claims, or a second lane of
rows that do not depend on the pending pivots. The note states the projected saving on the 8×8
call before anything is built, and the build proceeds only at 1.25× or more. Bases are identical
by construction and by digest.

**After a go.** Re-read the blocked two-pass sweep of [K](research/m45-k-band-kernel.md) on the
new scheduler, one pair on the 8×8 call: its live loss was attributed to the same starvation, and
that attribution is an inference this read tests. Do not contradict #1972, #2250 or
[`2149-elimination-reuse.md`](research/2149-elimination-reuse.md).

### W · Wide rings in conventional F4

Counts first ([#1916](https://github.com/mfaulk/zeebra/issues/1916)): divisor queries and scan
steps, the pair update's work and the sort's on AIR chain heights 1 and 2, and what share of each
touches exponents that are zero. Then, in the issue's order: a divisibility test that writes
nothing unless it succeeds, a support prefilter on the reducer scan if the counts say it decides
most negative tests, and only then the pair update and the sorts. The point probe's two remaining
dense reads ([#2339](https://github.com/mfaulk/zeebra/issues/2339)) share the representation
question and are settled in the same package. Narrow rings must not pay: Katsura-7, Cyclic-5,
planted MQ-20 and the guards stay inside 1.02.

### F · Where msolve's F4 does less

On planted MQ-20 and bilinear 4×12 ([#2458](https://github.com/mfaulk/zeebra/issues/2458)), count coefficient products by stage and by degree
for Zeebra's shipped route and for msolve 0.12.0 `--signature-f4 0`, with the method of
[`msolve-012-work.md`](research/msolve-012-work.md), and name the mechanism behind the largest
gap: pair selection, the symbolic step, reducer choice, or the echelon form. A mechanism becomes
a build issue only if it projects 1.5× on planted MQ-20 at 8 workers; otherwise the table is the
result. Nothing from F is built in M46. The rejections of the row cache, linear substitution and
the hand-over probe stand.

### R · Rules for the opt-in switches

M45's combined read is the template ([#2459](https://github.com/mfaulk/zeebra/issues/2459)). Candidates, by claimed gain: the F4 lanes
(Katsura-11 at 0.578; blocked by one attempt's peak, #2326), `interreduction_lane` (MinRank at
0.745), `coprime_stop` (planted 16×29 at 0.755), `dense_quadratic_fewest_fl` (0.758; #997),
`promote_first` (Katsura-12 at 0.795; #2325), the dependence team's size rule (#2374) and
`sparse_bilinear_conventional` (one row at 2.1×). Each gets a rule stated on the input's shape or
size, a route census showing where it fires, and the same verdicts as M45: default, kept opt-in
with its blocking row, or removed. A rule that fires on a guard row is read on it. The three
entries M45 left unread (R3, R5, P7) are read or struck here. The adopted rules are built into
one binary with C's change and read together before any flip lands.

### Scope decisions

- **No four-hour attempt on bilinear 9×9 or Poseidon2 R_P = 4** unless C's scored read projects
  9×9 inside the tier. #2136 and #2137 stay open and unscheduled.
- **No lead hunt.** grobx completes most matched cells; M46 reports ratios with a second
  comparand attempt where a ratio is published.
- **32 workers stays the primary count**, and a 32-worker ranking is published only from two
  sessions on different days (protocol §7.5): every scored 32-worker cell is scheduled twice.
- **The hand-over boundary is not reopened.** `LeadFall` is 1.8× the per-row oracle and no
  candidate rule exists.
- The wider algebra API ([#2345](https://github.com/mfaulk/zeebra/issues/2345)) continues on the
  laptop track and is not scored here.
- Deferred: GF(2) and GF(256) kernels (#2259, #2363), block Wiedemann (#1964), off-shape
  conversion (#1967), the workspace split (#1302), moving the records (#1301).

## 4. Adoption and scoring

Carry forward [M45 §4](MILESTONE-DEFAULTS-AND-LEADS.md#4-adoption-and-scoring): no guard slower
than 1.02× Z0, no completed rung regressing to a stop, median paired peak ratio ≤ 1.10 with every
attempt ≤ 1.25, one basis digest a row, verified points only, nine clean pairs on a held-out row
for a speed claim. Two changes:

- **A scaling target is a time, not a ratio of two of our own times.** Each clause below is
  T ÷ Z0's T at the same worker count; T32 ÷ T8 is reported beside it and scores nothing.
- **A long row may carry a claim on five pairs** when one pair costs more than 20 minutes, if
  every pair falls on the same side of the bar.

Targets are reported independently, and a package can close with a measured rejection.

| Tier | Required evidence, on the no-flag final tree with all guards passing |
|---|---|
| Minimum | The cascade census is published with the projected saving of each candidate. #1916's counts are published. The panel's 32-worker columns have their second session. Phase 0 is merged and no scored read was taken beside a compile. |
| Successful | Held-out bilinear 4×12 at 32 workers ≤ 0.80 of Z0 (11.4 s today), nine pairs, and bilinear 8×8 at BabyBear at 32 workers ≤ 0.80 of Z0 (811 s today), five pairs. AIR chain basis heights 1 and 2 at least 2× faster than Z0 at 8 workers with digests unchanged. |
| Strong | Bilinear 8×8 ≤ 0.67 of Z0 at BabyBear and at Goldilocks. AIR chain basis heights 1–4 at least 4× faster than Z0 and no longer behind msolve as it ships. At least three opt-in switches leave R as rule-gated defaults. |
| Exceptional | Bilinear 9×9 at BabyBear completes inside 4 h at 32 workers, or F's go rule is met and the panel's geometric mean against msolve `--signature-f4 0` is projected at or below 1.0 at 32 workers. |

## 5. Integration report

[#2460](https://github.com/mfaulk/zeebra/issues/2460) will append the frozen revisions and pins, the census and what was built from it, the
wide-ring counts and gains, F's table, R's switch table with one verdict a row, the guards and
memory results, both sessions of every 32-worker ranking, the budget ledger and the deviations.
It rewrites the standing paragraph of the [status page](guide/status.md), regenerates the
research index, tags the measured commits and releases 0.12.0.

## 6. Integration report (#2460)

**Measured at:** the final tree `fdc3dc22f6ebabe0b97a06c65af65274c140dca4` (tag `measured/m46-final-tree`, `m34_matrix` SHA-256 `1203e360e17b63af960f9c395a48d544d50799a14064ae05639d9634f45b7d77`) beside Z0 `4d6333aef628e448ea94102e3d7349cbfdd85b01` (tag `v0.11.0`, `13aef68b…441b`); the bench host, `--release`, `tools/bench-job` publication mode, CCDs 1–4 reserved, unattended; grobx 0.202.2 `4062aef6`, msolve 0.12.0 `ee8e27aa`. Session 1 on 2026-12-28, session 2 on 2026-12-29. The packages' own figures are measured at the commits their notes name. Every figure below is from [`m46-i-integration.md`](research/m46-i-integration.md) or the note cited beside it.

**M46 scores Minimum, with one guard cell over its bar.** The cascade got a second lane and bilinear 8×8 runs at 0.59 of Z0 at BabyBear and 0.43 at Goldilocks at 32 workers; the AIR chain's basis is 2.4–2.7 times faster at 8 workers; five opt-in switches became defaults behind a rule. Held-out bilinear 4×12 at 32 workers reads 0.886 and 0.886 against a bar of 0.80, which is the one clause *Successful* misses.

### 6.1 Frozen revisions and pins

| What | Commit | `m34_matrix` SHA-256 | Tag |
|---|---|---|---|
| Z0, 0.11.0 | `4d6333ae` | `13aef68b…441b` | `v0.11.0`, `measured/2456-z0` |
| Final tree, released as 0.12.0 | `fdc3dc22` | `1203e360…7d77` | `measured/m46-final-tree` |
| First final tree, a preview (§6.10) | `7dcccdeb` | `ea81fd79…59b7` | `measured/m46-first-final-tree` |
| R's rule read | `4110063b` | [`m46-r-rules.md`](research/m46-r-rules.md) | `measured/2459-rules-read` |
| The gate fix's read | `b921a3f3` | `43428bd5…630e` | `measured/2555-setup-peak` |

Comparands: grobx 0.202.2 `4062aef6` through the scored driver `eba286ec…456d`; msolve 0.12.0 `ee8e27aa` (`dd49faeb…242f`); `comparand_arm` `7256d4c4…548e`. Both were still the latest stable releases when Z0 was frozen ([`m46-a-baseline.md`](research/m46-a-baseline.md)). `335808ed` is the last commit of `main` that carried the cascade census instrument (#2523).

### 6.2 The census and what was built from it (C)

[`m46-c-census.md`](research/m46-c-census.md): in the ranked cascade pass on bilinear 8×8 at BabyBear **one worker of 32 computes for 72.5% of the pass's wall** and 3.09 compute on average; the pass is 524 s of the 817 s call. The waiting workers hold rows and wait for an earlier row to finish.

| Candidate | Projected on the 8×8 call | Built |
|---|--:|---|
| (a) park the waiting workers | 1.00× (measured with sleeping waits; saves 61% of the CPU) | no |
| (b) wider claims | 1.00× (24 more held rows add 0.38 computing workers) | no |
| a second lane: a row serves later rows from its announcement | 1.64× bound; 1.66× at most by the tail count | **yes**, #2518 |

Neither posed candidate met the 1.25× build gate. The second lane did, was built with a guard that keeps every digest, and read 0.621 of `main` on the 8×8 call in development. Scored (§6.7): 0.592 and 0.592 at BabyBear, 0.427 and 0.433 at Goldilocks, 0.886 and 0.886 on held-out 4×12. K's blocked sweep, re-read once on the new scheduler, is 0.993 of the shipped sweep: no kernel lands, and K's attribution to starved workers is neither confirmed nor refuted, because the lane removed the ranked band sweep it was measured on.

### 6.3 Wide rings in conventional F4 (W)

[`1916-wide-ring-counts.md`](research/1916-wide-ring-counts.md): on the AIR chain the reducer search and the pair update already work on supports (the mask decides 99.1–99.2% of scan steps); what was left is 3.0–24.1 million passes over full-width monomials a call, 99.33–99.85% of whose exponents are zero. [`1916-wide-ring-builds.md`](research/1916-wide-ring-builds.md): six changes follow that ranking (kept leads by degree and support, the column sort on support keys, setup on the caller's team, the pending pair behind a pointer, the coprime pair's lcm left unmerged, deleted pairs purged from the heap), and a seventh was measured and closed unmerged (#2474).

| AIR chain basis, 8 workers | Height 1 | Height 2 | Height 3 | Height 4 |
|---|--:|--:|--:|--:|
| Final ÷ Z0, pinned | 0.426 | 0.391 | 0.377 | 0.369 |
| Times faster | 2.35 | 2.56 | 2.65 | 2.71 |
| Peak ratio, median | 0.999 | 0.997 | 1.000 | 0.996 |
| Final ÷ msolve as it ships | 1.433 | 1.010 | 0.626 | 0.590 |
| Final ÷ grobx | 2.377 | 3.477 | 3.369 | 3.975 |

Digests unchanged. The point probe on the team (#2339, #2517) is 3.46 and 3.57 times faster on the chain's point at heights 1 and 2, with both Katsura rows inside 1.02.

### 6.4 Where msolve's F4 does less (F)

[`m46-f-msolve-f4-products.md`](research/m46-f-msolve-f4-products.md):

| Question | Answer |
|---|---|
| Does msolve's F4 do fewer coefficient products? | No: Zeebra does 0.94× of msolve's on planted MQ-20 and 0.62× on bilinear 4×12. |
| Why is it 1.5–4.0× ahead? | Products a second: 2.4–2.7× Zeebra's at 2³¹ − 1 on planted MQ-20, 4.2–4.3× at GF(31), 2.5× rising to 5.4× at 32 workers on bilinear. |
| Largest product gap by mechanism | Pair selection on planted MQ-20: one degree-6 round after the basis is complete, 185.3 of 329.0 billion products, every row zero. |
| Go rule | Met by the stop that exists: `coprime_stop` reads 2.92× at 8 workers on planted MQ-20 at 2³¹ − 1 (development pairs). R made it a default by rule. |

### 6.5 The switch table (R)

[`m46-r-rules.md`](research/m46-r-rules.md), read on `4110063b` with the rules off and on against Z0:

| Switch (M45 id) | Verdict |
|---|---|
| `coprime_stop` (S3) | **default by rule** (`coprime_stop_on_overdetermined`); the unconditioned switch stays opt-in |
| `interreduction_lane` (S2) | **default by rule** (`interreduction_lane_by_occupancy`); the unconditioned switch stays opt-in |
| `sparse_bilinear_conventional` (R2) | **default by rule** (`sparse_bilinear_parallel`, from 8 workers); the unconditioned switch stays opt-in |
| `promote_first` (F3) | **default by rule** (`promote_first_on_quadratic`); the unconditioned switch stays opt-in, blocking row Poseidon2 R_P = 3 |
| `uncounted_forward` (F4) | **default**, no rule needed |
| forward lanes (F5) | **default**, no rule needed |
| dependence team (P5) | **default by rule** (`DependenceTeam::Sized`, #2374); a fixed team stays opt-in |
| `dense_quadratic_fewest_fl` (F2) | **kept opt-in**, no rule found; blocking row `mq-random-10-s3` |

Eight options became defaults, five of them behind a rule on the input; nothing was removed. R's own read had no guard over 1.02 with the rules off (worst 1.019) or on (worst 1.015).

### 6.6 Guards and memory on the final tree

| Workers | Session | Cells | Lowest | Median | Highest | Over 1.02 |
|--:|--:|--:|--:|--:|--:|--:|
| 1 | 1 | 24 | 0.880 | 0.994 | 1.015 | 0 |
| 8 | 1 | 24 | 0.913 | 0.996 | 1.020 | 1 |
| 32 | 1 | 24 | 0.963 | 1.000 | 1.010 | 0 |
| 32 | 2 | 24 | 0.981 | 0.998 | 1.015 | 0 | |

- **71 of 72 cells pass; `katsura-13@babybear` at 8 workers is over by median, 1.0204 [1.014, 1.024]** on nine pairs. Its interval reaches below the bar, so it is over and not a whole-interval fail. The same row is 1.010 at one worker and 1.005 at 32. The first final tree had a different row over at the same count (`katsura-12@babybear`, 1.021), which reads 0.977 here, and [`2555-setup-peak.md`](research/2555-setup-peak.md) saw that row move by 1.019 for a change off its route: the excess is the size of a binary-layout move. That is an inference; the row also read 1.015 on the first tree's three pairs, and no build varied layout alone (#2590).
- **Memory.** Worst median paired peak ratio 1.036 on the guards, 1.003 on the scored bilinear cells at BabyBear, 1.023 at Goldilocks (worst pair 1.062) and 1.000 on the AIR chain: inside 1.10. One guard pair is above 1.25, the executable-mapping excursion of #2470 (the solver's own peak unchanged), on a cell whose median is 1.026.
- **Digests.** One basis digest a row on every row of every job, both arms, both sessions. No completed rung regresses to a stop.

### 6.7 Both sessions of every 32-worker ranking

Final ÷ Z0, session 1 on 2026-12-28 and session 2 on 2026-12-29:

| Cell at 32 workers | Pairs a session | Session 1 [95%] | Session 2 [95%] | Bar | Same side in both |
|---|--:|--:|--:|---|---|
| held-out bilinear 4×12 s8014, BabyBear | 9 | 0.886 [0.883, 0.892] | 0.886 [0.885, 0.889] | 0.80 | yes: missed |
| bilinear 8×8 s1, BabyBear | 5 | 0.592 [0.588, 0.594] | 0.592 [0.589, 0.595] | 0.80, 0.67 | yes: inside |
| bilinear 8×8 s1, Goldilocks | 3 | 0.427 [0.425, 0.428] | 0.433 [0.431, 0.434] | 0.67 | yes: inside |
| the 24 guard rows | 3 | highest 1.010, none over | highest 1.015, none over | 1.02 | yes: none over |

Held-out 4×12 at 8 workers reads 0.960 and 0.957; T32 ÷ T8 on that row is 0.625 on the final tree and 0.678 on Z0 and scores nothing. The standing panel's 32-worker cells had their second session in A (#2439): every one of the twenty cells ranks the same in both.

### 6.8 Tier clauses

§4 conditions every tier on all guards passing. One cell of 72 is over (§6.6), so by the letter each clause below is met or missed with that exception outstanding; it is not rounded away.

| Tier | Clause | Result |
|---|---|---|
| Minimum | census published with each candidate's projected saving | met |
| Minimum | #1916's counts published | met |
| Minimum | the panel's 32-worker columns have their second session | met, the AIR rows' 32-worker panel cells excepted (§6.10) |
| Minimum | Phase 0 merged, no scored read beside a compile | met |
| Successful | held-out 4×12 at 32 workers ≤ 0.80, nine pairs | **missed**: 0.886 and 0.886 |
| Successful | 8×8 at BabyBear at 32 workers ≤ 0.80, five pairs | met: 0.592 and 0.592 |
| Successful | AIR heights 1 and 2 at least 2× at 8 workers, digests unchanged | met: 2.35× and 2.56× |
| Strong | 8×8 ≤ 0.67 at BabyBear and at Goldilocks | met: 0.592 and 0.592; 0.427 and 0.433 |
| Strong | AIR heights 1–4 at least 4× and not behind msolve as it ships | **missed**: 2.35–2.71×; behind at height 1, level at 2, ahead at 3 and 4 |
| Strong | three switches leave R as rule-gated defaults | met: five |
| Exceptional | 9×9 inside 4 h, or F's go rule with the panel mean projected at or below 1.0 | not attempted |
| every tier | all guards passing | **71 of 72**; `katsura-13@babybear` at 8 workers 1.0204 [1.014, 1.024] |

**Scored: Minimum**, with the guard exception named. *Successful* fails on the 4×12 clause alone: the second lane gives the 4×12 call 11–12% at 32 workers where the plan asked for 20%.

### 6.9 Budget ledger

Child wall on the bench host, each attempt counted once, against a ceiling of 60 hours (48 planned, 12 in reserve):

| Item | Planned (h) | Used (h) |
|---|--:|--:|
| A: Z0, the baseline cells, the panel's second session | 4 | 2.50 |
| C: the census | | 1.80 |
| C: the gate counts and the lane's development A/B | | 1.00 |
| W: development jobs | 6 | about 4 |
| F | 4 | no publication job; its development reads are not itemised |
| R: the rule read | 10 | 4.52 |
| I: the first final tree's session (a preview, §6.10) | | 9.06 |
| I: the gate fix's read (#2555) | | 0.52 |
| Re-reads after the three overlap incidents, and smaller reads | | about 3.1 |
| **Before the final tree's sessions** | | **about 26.5** |
| I: session 1 on the final tree | | 6.59 |
| I: session 2 on the final tree | | 5.41 |
| **M46** | 48 of 60 | **about 38.5** |

C with its scored sessions and I together are over their planned 24 hours because the scored read was taken twice; the milestone is inside the ceiling.

### 6.10 Deviations

- **Three overlaps with job `5c2f6013bab0`** (the census's 4×12 job): other sessions ran a 16-thread process, an 8-thread A/B and a burst of compilers on the bench CPUs during it. Every attempt in the two windows and every flagged attempt was excluded and each cell re-read once ([`m46-c-census.md`](research/m46-c-census.md), *Excluded attempts*). A's guards had four attempts excluded by hand for the same reason and re-read ([`m46-a-baseline.md`](research/m46-a-baseline.md)). No scored job of this report had a compiler on the machine.
- **The refreeze.** The first final tree, `7dcccdeb`, missed the peak gate on the AIR chain (1.107–1.174 of Z0) and had one guard cell over (`katsura-12@babybear` at 8 workers, 1.021). Both were traced and removed in #2555, the tree was frozen again one commit after it, and both scored sessions were retaken. The first tree's session is a preview: 9.06 hours that score nothing.
- **One guard cell is over on the released tree** and the tree was not frozen a third time: `katsura-13@babybear` at 8 workers, 1.0204 by median. #2590 carries a guard protocol that separates a layout move from an engine regression, and the cell's re-read on the next baseline. The 0.12.0 changelog names the reading.
- **#2474 was closed unmerged**: degree before the probe and the support walks read 1.001, 1.051, 0.942 and 1.017 on the chain.
- **R's cuts** to fit seven hours: fewer planted and Kipnis–Shamir rows, three pairs where nine were planned on the forced guards and point controls, and one re-read stopped on its own wall limit at 295 of 324 attempts ([`m46-r-rules.md`](research/m46-r-rules.md) §6.5).
- **The AIR rows' 32-worker panel cells are still one session.** A's second session repeated the three panel jobs of M45; the AIR rows were not in them. This report reads the chain at 8 workers only.
- **Goldilocks 8×8 is three pairs a session**, six in all, where §4's five-pair rule was written for one session: a pair is 64 minutes, and all six are on one side of the bar.
- **The census instrument left before the freeze** (#2523), not after the read, so that the released tree is the measured tree.
- **The bilinear cells read 1.4–2.5% slower on the final tree than on the first** (8×8 at BabyBear 481.6 s against 469.5 s, Z0 unchanged). Not explained.
- **F filed no issue**: its go rule is met by `coprime_stop`, which R made a default by rule.
- **The release tree is the measured tree plus one test pin.** 0.12.0 is cut from `fdc3dc22` with this report's documents, not from `main` at the report's merge, which had moved 20 commits past the measured tree. The ignored nightly test of MQ10's serial live-entry count pinned 1,145,545 and the tree reads 728,462: with `promote_first_on_quadratic` off (a `conventional` default since `fe51d5a6`, #2459) it reads 1,145,545 again, and `uncounted_forward` and the forward lanes do not move it. The constant is re-pinned on the release branch (#2622); `git diff fdc3dc22 v0.12.0 -- src` is that test alone.
- **The nightly-only jobs were red on the release commit and did not hold it**: the default research set fails on a module #2533 removed (#2621), and four research sets ended in a runner shutdown (exit 143) and pass on the bench host. Both are red on `main` since before the freeze (#2386). Every job a pull request runs passed.
- **Session 2 added one job after staging**, `guards-reread-s2`, the once-more read of four cells with a flagged attempt.

### 6.11 Release

0.12.0 is cut from the measured tree `fdc3dc22` with this report's documents and one test pin (§6.10), per [`guide/development.md`](guide/development.md#releasing). The standing paragraph of [`guide/status.md`](guide/status.md) is rewritten and the research index regenerated.
