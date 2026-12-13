# M43 V: one team for the dependence stage (#1845)

**Verdict:** rejected as a default: the pinned read ([`m43-v-adoption.md`](m43-v-adoption.md)) rejects the flip under the plan's gate, whose row the switch does not reach; the switch stays. Built behind `FglmOptions::dependence_workers`, which stays 1 in every preset. The stage formed 5,744 teams and spawned 38,161 threads a call on Katsura-12 at eight workers; it now forms one. On development reads the stage on one team takes 0.67 of its per-product time at 8 workers and 0.62 at 16 on Katsura-12 (D = 2,048), and 0.79–0.86 and 0.71–0.73 on Katsura-13 (D = 4,096), where sixteen members now take 0.75–0.78 of eight's time. The lex basis and every counter are unchanged. On the pinned read the stage on its team takes 0.25 of one thread's time on Katsura-13, and sixteen members 0.72 of eight's.

**Status:** laptop stage of package V done, 2026-12-12: the count, the build, the equality tests and development reads. The pinned read (§7) is done, 2026-12-13 ([`m43-v-adoption.md`](m43-v-adoption.md)); the routing rule's walk term (§6) remains.

**Measured at:** Zeebra `d1f9d710` (the count, and the per-product arm of every pair; tag `measured/1845-team-count`) and `7e41225f` (the one-team arm; tag `measured/1845-dependence-crew`), `--release`, `CARGO_INCREMENTAL=0`, one target directory that was empty at the first build. Threadripper PRO 5995WX (64 cores, 502 GB), 2026-12-12. **Development figures**: unpinned, no reservation, with five other sessions building and testing (load average 9–50 of 128 hardware threads). A ratio is between interleaved processes of the two binaries; absolute seconds are beside other sessions.

## 1. The question

`dependence_workers` (#1779, [M42 S](m42-s-dependence-stage.md)) runs the classical walk's dependence stage on a team. Each candidate is one operator application and one reduction; the reduction is a forward substitution cut into up to eight panels, then an update. Every one of those products spawned and joined its own team through `util::team::run`. S's pinned read found that the second eight workers add 16% on Katsura-13 (30.7 s to 25.8 s, [M42 S adoption](m42-s-adoption.md) §2), and S's note named the per-product teams as what is left.

The plan asks for a count before a build (§4, package V): how many teams a call forms, and what they cost.

## 2. The count

`examples/dependence_stage_count` replays the walk and applies the gates of the per-product form to every candidate: a product takes a team when it holds 50,000 cells a member, a reduction is cut into one panel per 2.5 members' worth of cells in a panel's triangle, and each panel but the last and the update take a team. It also times an empty team of the same size, spawned and joined as `util::team::run` does, as the median of 2,001.

```bash
cargo run --release --example dependence_stage_count -- --workers 8 11 12
```

| Row | D | Reductions | Workers | Teams a call | A reduction | Threads spawned | Empty team (µs) | Formation, estimated (s) | Stage on that team (s) | Share |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Katsura-11 | 1,024 | 1,035 | 8 | 2,002 | 1.94 | 10,841 | 179 | 0.36 | 1.05 | 0.34 |
| Katsura-11 | 1,024 | 1,035 | 16 | 2,002 | 1.94 | 14,276 | 342 | 0.68 | 1.06 | 0.64 |
| Katsura-12 | 2,048 | 2,060 | 8 | 5,744 | 2.79 | 38,161 | 180 | 1.03 | 4.97 | 0.21 |
| Katsura-12 | 2,048 | 2,060 | 16 | 5,744 | 2.79 | 71,992 | 354 | 2.03 | 5.26 | 0.39 |

- **The thread counts are exact.** An interposed `pthread_create` counter on the library's own call (`--read`) reads 560 threads at one dependence worker, 38,721 at eight and 72,552 at sixteen on Katsura-12: 38,161 and 71,992 more, the replay's figures to the thread.
- **A team of sixteen costs twice a team of eight** and the stage's work does not grow with it, which is why sixteen workers were no faster than eight at this size (5.26 s against 4.97 s).
- The empty-team cost was taken on a loaded host (load average 18–27) and is a development figure; 23–26 µs a thread.
- Katsura-13 was not replayed (the two-phase replay is minutes at D = 4,096). By the same gates it is 4,109 reductions at up to nine teams each, eight panels from a rank of 4,096.

**Go:** a fifth to two-thirds of the stage is forming teams, on a count that is exact. The build is entered.

## 3. The build

`src/grobner/fglm/crew.rs` is a team that outlives a job. Its members are spawned once, through `util::team::spawn`, and joined before the call returns. The state the jobs read sits behind a read-write lock: the calling thread holds it for writing between jobs and every member for reading during one, so the state can change between jobs with no `unsafe`. A job is posted by writing its description into the state and bumping a counter. A member polls the counter 2,000 times and then sleeps on a condition variable; the caller is member 0 of every job and collects the others' parts from a channel. A member's panic is resumed on the caller, and a caller that unwinds dismisses the crew.

`src/grobner/fglm/dependence_team.rs` runs the stage on it. The span, the accepted vectors and the candidate live in the crew's state. The three kinds of job are the ones #1779 built: the operator's column blocks scattered and summed (#1828), a panel's rows subtracted from the later multiples, and the update's blocks of the residue and the combination. What changed is only who runs them.

- **Unchanged:** the gates (50,000 cells a member, a reduction under the gate keeps the forward pass), the panel rule, the block boundaries and the order in which every cell accumulates its terms. So the registers, the verdict and `span_row_operations` are the serial walk's at every count, as before.
- **Unchanged at one worker:** the walk runs the code it ran. The serial stage is one arm of an enum the walk matches on.
- **No team for a small quotient.** The crew's size is the largest team any of the call's products can take, from `D (D + 1)` and the densest operator. Below two the walk is the serial one and nothing is spawned.
- **Cut once.** An operator's column blocks were cut on every application, which walks every column (#1864). They are cut once a call.
- `IncrementalSpan` lost its own team (`on_team`): its two-phase steps are methods the stage calls between jobs.

One thread is spawned per member less one, a call: 7 at eight workers and 15 at sixteen on Katsura-12, by the same interposed counter.

## 4. Equality

- `test_reductions_on_one_crew_are_the_serial_reductions`: 70 vectors with pivots out of order, zero multiples and dependences, at 2, 3, 8 and 16 workers. Each verdict, each combination, `row_operations` and the stored cells are the serial span's, and the census counts `members − 1` threads for all 70 reductions.
- `test_the_dependence_stage_on_a_team_is_the_serial_walk` (#1779's, tightened): the lex basis and the whole `FglmStatistics` at 2, 3 and 16 workers on Katsura-5, Cyclic-5 and a system not in shape position, on exactly `members − 1` threads a call where it asserted "some".
- `test_the_dependence_team_returns_the_default_routes_basis`: at 1, 2 and 8 workers, with the gate lowered to one cell and at the shipped gate, the forced classical walk and the routed conversion each return `FglmOptions::recommended()`'s lex basis on Katsura-4 to -7, Cyclic-5, Eco-5, Reimer-3, a planted point, a system not in shape position and a non-radical ideal.
- `crew.rs`: 200 jobs of varying team size on three spawned threads; a member's panic reaches the caller; a crew of one spawns nothing.
- **At D = 512 to 2,048**, in release: `--read 1,2,8` on Katsura-10, -11 and -12 asserts that each count returns the one-worker lex basis and counters, and that the one-worker basis is the default route's (the Wiedemann route on these rows). All nine conversions agree; Katsura-10 takes the walk by default (`DenseOperator`), so there the default route is the stage itself.

The crew's tests were written with the build and the one-team assertions against the per-product code were not run red; the count in §2 is the record of what they would have read.

## 5. The development read

```bash
cargo run --release --example dependence_stage_count -- --workers 8 --read 1,8,16 12
```

Two binaries of that example: `d1f9d710` with a team a product, and `7e41225f` with one team a call. A process builds the grevlex basis once and converts at each dependence count in turn, asserting the one-worker lex basis and counters at each. Processes of the two binaries alternate (per-product, one-team, one-team, per-product, …) and a pair is two neighbours. `--workers` is the operators' team. Seconds are `FglmStageTimings::dependence`, the stage's own clock; medians of the pairs, or both pairs where there are two.

**One team against a team a product**, the stage in seconds:

| Row | D | Operator workers | Dependence workers | Per-product (s) | One team (s) | One team ÷ per-product, by pair | Median |
|---|--:|--:|--:|--:|--:|---|--:|
| Katsura-11 | 1,024 | 8 | 1 | 1.84 | 1.80 | 0.970, 1.003, 0.983 | 0.983 |
| | | | 8 | 1.05 | 0.70 | 0.666, 0.757, 0.612 | **0.666** |
| | | | 16 | 1.06 | 0.69 | 0.652, 0.664, 0.642 | **0.652** |
| Katsura-12 | 2,048 | 8 | 1 | 14.75 | 14.34 | 0.991, 0.895, 0.972 | 0.972 |
| | | | 8 | 5.43 | 3.65 | 0.672, 0.617, 0.679 | **0.672** |
| | | | 16 | 4.90 | 3.01 | 0.576, 0.691, 0.618 | **0.618** |
| Katsura-12 | 2,048 | 1 | 1 | 14.38 | 14.37 | 1.760, 0.993, 1.020, 1.003 | 1.011 |
| | | | 8 | 5.34 | 4.10 | 0.816, 1.190, 0.720, 0.680 | 0.768 |
| Katsura-13 | 4,096 | 8 | 1 | 112.3, 110.4 | 113.4, 111.7 | 1.010, 1.012 | – |
| | | | 8 | 34.8, 33.2 | 30.0, 26.0 | 0.862, 0.785 | – |
| | | | 16 | 32.2, 27.3 | 23.4, 19.4 | 0.727, 0.711 | – |

**The switch on against off**, on the one-team binary, the stage and the conversion call as a share of the same process's one-worker conversion:

| Row | D | Operator workers | Dependence workers | Stage ÷ one worker | Call ÷ one worker |
|---|--:|--:|--:|---|---|
| Katsura-11 | 1,024 | 8 | 8 | 0.388, 0.421, 0.365 | 0.496, 0.519, 0.480 |
| | | | 16 | 0.382, 0.383, 0.374 | 0.491, 0.491, 0.480 |
| Katsura-12 | 2,048 | 8 | 8 | 0.260, 0.273, 0.253 | 0.403, 0.406, 0.396 |
| | | | 16 | 0.201, 0.241, 0.210 | 0.358, 0.386, 0.363 |
| Katsura-12 | 2,048 | 1 | 8 | 0.440, 0.275, 0.254 (the fourth process is the outlier below) | 0.765, 0.702, 0.713 |
| Katsura-13 | 4,096 | 8 | 8 | 0.265, 0.233 | 0.439, 0.398 |
| | | | 16 | 0.206, 0.174 | 0.380, 0.351 |

- **The gain is the count's.** §2 estimated 1.03 s and 2.03 s of team formation on Katsura-12 at 8 and 16; the stage fell by 1.78 s and 1.89 s. At 8 it fell by more than the estimate, which the blocks cut once and the members found already awake would explain; neither was measured apart.
- **Sixteen members now count.** On Katsura-13 the one-team stage at 16 is 0.78 and 0.75 of its time at 8; per product it was 0.92 and 0.82 in the same processes, and 0.84 on S's pinned read. On Katsura-12 it is 0.82 (3.01 s against 3.65 s) where per product it was 0.90.
- **The gain narrows with the dimension**, 0.67 at 8 on Katsura-11 and -12 and 0.79–0.86 on Katsura-13: a reduction's cells grow as `D²` and its teams do not grow past nine. The pinned rows at D ≥ 8,192 should expect less at 8 and should look at 16 and 32.
- **One worker is unmoved**, as it must be: the serial walk is the same code. The one-worker ratios are 0.97–1.01, which is the reads' noise floor, and one arm of 25.3 s against 14.4 s is the host (load average 25 rising to 50 while it ran) and is kept in the table as the 1.760.
- **The one-team arm read worse under load twice.** At one operator worker a pair read 1.19 (6.31 s against 5.30 s) with the load average at 50, and an earlier Katsura-12 run, discarded because this session's own script suite was running beside it, read 9.87 s for the one-team stage at 8 against 6.46 s per product in the next process. A job on a crew waits for its slowest member, and a member that is descheduled while it polls is slow to start. Two observations on an unpinned host are not a finding; it is the first thing the pinned read at 32 members should look for.
- **With one operator worker** the call's share is larger (0.70–0.77) because the operators' construction is then on one thread and is most of the call.
- **Every answer is an equality.** Each conversion returned the first one's lex basis and counters, and the one-team binary's first is asserted to be the default route's.

These are development reads: the seconds are beside five other sessions and the ratios are of neighbouring processes, not of a pinned pair. They support the build and say nothing about the default.

## 6. The walk's term in the routing rule (not built)

`DenseOperatorRule::OperationCount` (#1233) declines the Wiedemann route when `c · (1 + 4 / team) > D² / 2 + (N − 1) · c / (4 · border)`, in operations of length `D`, with `c` the last operator's cells. The left side has a team; the walk's `D² / 2` is priced on one thread.

**The term.** By S's count the two-phase stage is 1.25 times the forward pass on one thread and 0.80 of it splits. On the rule's convention that a member is half a thread, a walk on `t ≥ 2` dependence members costs `(D² / 2) · (1/4 + 2/t)`: 0.50 of the one-thread walk at 8 and 0.375 at 16. S's pinned read has 0.29 and 0.22 on Katsura-13, so a member is nearer a whole thread there and `1/4 + 1/t` (0.375 and 0.31) is the closer form.

**Why it is not a contained change.** The rule counts both routes at one rate, and they do not run at one rate. On Katsura-13 (`D` = 4,096, `c` = 4,887,884, 13 variables) at 8 workers the rule's two sides are 7.3 and 10.2 million operations, and the pinned conversions are 18.2 s on the Wiedemann route and 155.0 s on the walk ([M42 S adoption](m42-s-adoption.md) §2): the walk's operation is about six times the cost the rule gives it. The rule is right today because it errs towards the route that is faster on every dense row measured. With either form of the term the walk's side falls to 5.0–6.0 million at eight dependence workers, the rule declines, and Katsura-13 goes to a walk that converts in 79.7 s where the Wiedemann route takes 18.2 s. Adding the term alone would be a regret of 4× on the one row it has been read on.

So the term needs the two sides at their own rates first: a walk coefficient from the pinned stage clocks of §7 (seconds per `D²/2` operations of length `D`, on one thread and on the team) beside the sequence's. That is a re-derivation of W's rule against pinned rows and belongs with the read. Until then, a caller that sets `dependence_workers` on `Adaptive` gets W's routing unchanged, which on dense rows is the Wiedemann route, and the team is reached only where the rule already declines or the strategy is `Classical`.

## 7. What the pinned read needs

Nothing here was run on the bench host's queue; the command lines below are proposals and were not submitted. The switch to flip, if the read supports it, is one line: `dependence_workers: 1` to `16` in `FglmOptions::recommended()` (`src/grobner/fglm/options.rs`). The adapter already caps it at the call's workers.

**The bar, stated before the read** (plan §6, *V's adoption*): conversion at D = 16,807 at 32 workers takes at most 0.75 of its 16-worker time; the lex digest is the default route's; no conversion row is slower than 1.02× of Z0. For the team itself: on the forced walk, the dependence stage at 16 members is at most 0.85 of its time at 8 on Katsura-13 and -14, where S's per-product read was 0.84 (25.8 s against 30.7 s) and the plan wants the second eight to count.

**The rows and their cells**, each cell one `m34_matrix` process from a `git archive` build of the merged commit (`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --example m34_matrix -j24`), paired with the Z0 binary in the same job, `W` in 8, 16, 32:

```sh
# Katsura-13 (D = 4,096): the default route, the walk on one thread, the walk on the team
m34_matrix --catalog <A's record> --id conv-katsura-13@wide64 --task lex --stages --workers W
m34_matrix --catalog <A's record> --id conv-katsura-13@wide64 --task lex --stages --workers W --conversion classical
m34_matrix --catalog <A's record> --id conv-katsura-13@wide64 --task lex --stages --workers W --conversion classical --dependence-workers W

# Katsura-14 (D = 8,192): the same three arms under the border ceiling, which is what lets the row finish in the tier
m34_matrix --catalog <A's record> --id conv-katsura-14@wide64 --task lex --stages --workers W --memory-ceiling 64G --border-ceiling 64G [--conversion classical [--dependence-workers W]]

# D = 16,807: the default route at 8, 16 and 32 (the plan's 0.75 bar), and the forced walk on the team at 32 under the selected tier's wall
m34_matrix --catalog <A's record> --id pt-poseidon2-rf2-rp3-s1@goldilocks --task point --stages --engine f4 --workers W
m34_matrix --catalog <A's record> --id pt-poseidon2-rf2-rp3-s1@goldilocks --task point --stages --engine f4 --workers 32 --conversion classical --dependence-workers 32
```

The manifest is derived from package A's conversion job as S's and O's were:

```sh
python3 research/1805-r-adoption/adoption_manifest.py --base <A's M43 conversion job> \
  --issue 1845 --label v-dependence --agent "$(scripts/agent/zb-claim.sh id)" \
  --budget-s 28800 --repetitions 3 --workers 8,16,32 \
  --row conv-katsura-13@wide64 --row conv-katsura-14@wide64 \
  --arm 'z0|<Z0 m34_matrix>|<Z0 commit>||' \
  --arm 'default|<m34_matrix>|<commit>||' \
  --arm 'walk|<m34_matrix>|<commit>||--conversion classical' \
  --arm 'walk-team|<m34_matrix>|<commit>||--conversion classical --dependence-workers 32' > job.json
tools/bench-job submit job.json && tools/bench-job run <job id>
python3 research/1805-r-adoption/adoption_tables.py extract /buildcache/bench-jobs/<job> --out v.jsonl.gz
python3 research/1805-r-adoption/adoption_tables.py tables v.jsonl.gz --baseline z0 --clock conversion_ns
```

`--dependence-workers 32` is capped at each cell's `--workers`, so one arm reads the team at 8, 16 and 32. Katsura-14's arms add `--memory-ceiling 64G --border-ceiling 64G`.

- **What to read off.** The stage clock `fglm.timings.dependence` of the walk arms (the team against one thread, and 16 against 8); the conversion clock of every arm against Z0; the lex digest; peak RSS.
- **The walk at D = 16,807 may not fit.** It builds every operator, where the Wiedemann route builds one, and by the cube of the dimension from Katsura-13 its dependence stage is of the order of half an hour on a team of 16. It is asked once, at 32, to say whether the walk is a route at all at that size; the plan's 0.75 bar is read on the default route, which the dependence team does not touch.
- **The border ceiling's last read** (#1778): `conv-katsura-14@wide64 --workers 8 --memory-ceiling 64G --border-ceiling 64G` against the same line without `--border-ceiling`, three repetitions, judged as O's read was: peak RSS at most 6× the operators' bytes (6.24× at the last read, [M42 O adoption](m42-o-adoption.md)), the row completing in the discovery tier, construction at most 1.05× slower.
- **Which rows the flip moves.** Since #1835 the default route sends Katsura-13 to the Wiedemann route, so the dependence team is reached by default only on rows the rule declines. The read should name those rows in A's conversion set before the flip is argued; if there are none, the flip changes no default caller on the panel and the verdict is on the forced arms alone.

## 8. What remains

- **The pinned read** of §7, and with it the default.
- **The routing rule's walk term**, re-derived at pinned rates (§6).
- **The spin count.** A member polls 2,000 times before it sleeps. It was not tuned; the pinned read at 16 and 32 members is where a wrong value would show, as time in the stage that the stage's cells do not explain.
- **The copies.** A member returns its block in a fresh vector and the caller copies it into the register: `D` cells an update, against the `D²/2` the update reads. Not measured apart.
- **The border ceiling's last read** on Katsura-14 (#1778) is the bench host's and is not touched here.
- **The instrument:** `examples/dependence_stage_count` stays while #1845 is open and goes with the pull request that lands the pinned read.
