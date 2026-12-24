# A bounded race of conventional F4 against the signature route, at harness level (#1946)

**Verdict:** pending. At 8 workers on the laptop a probe of 3 s or more holds the documented failures to 1.43 of the faster route, where the dispatcher is 9.9 to 297, and no probe length keeps the controls under 1.10: the race costs 1.11 to 1.74 there, the halving of the winner's team or the probe a restart throws away; the scored read at 32 workers is the bench host's.

**Measured at:** Zeebra `a1476c3476f75a8e6a80996cda54722f8dde35b1` (tag
`measured/1946-bounded-race`; its `src/` is `main` `e924fecb`'s), 2026-12-24. Apple M4 Pro (10
performance and 4 efficiency cores, 48 GB), macOS 15.7.3 arm64, rustc 1.95.0, `--release` with
`research-sigf4`. **Development figures, unpinned, laptop; 4 + 4 workers on 10 performance
cores**, beside another session's timing and builds (one-minute load 4.5 to 12.4, median 8.3).
[Records, harness and reproduction](../../research/1946-bounded-race/README.md) ·
[every table](../../research/1946-bounded-race/tables.md)

This is the laptop stage: steps 1 to 3 of the issue as development reads, harness code only.
Nothing in the library changed and no route changed. The figures quoted from M42 in §5 are that
report's own.

## What was asked, and what the laptop says

The hypothesis: give each route half the workers for a probe of k seconds, then all workers to
the route that is ahead, and the worst regret on the documented failures stays under 3 at a cost
under 1.10 on rows the dispatcher already routes correctly.

- **The failures are bounded.** With k of 3 s or more the race's worst regret is 1.43 on the
  four sparse bilinear rows and 1.21 on the three held-out Kipnis–Shamir rows. The dispatcher
  alone is 9.9 to 153 on the first and 60 to 297 on the second, with three timeouts.
- **The controls are not.** Every control row costs 1.11 to 1.46 under `continue` and 1.11 to
  1.74 under `restart`, at every k; the worst cell is 1.43 to 1.74 on the fitted families and
  1.36 to 1.67 on the held-out one. No k holds both bounds, fitted or held out.
- **The cost is the halving, not the rival.** The dispatcher alone at 4 workers is 1.07 to 1.42
  of itself at 8 on the controls; the second route's four threads add 1 to 5 percent (§5).
- **"Ahead" could only be "finished".** Nothing a route reports while it runs compares with what
  the other reports (§3), so the race is the issue's degenerate rule.
- **The stops that bind are the outer ones.** An engine's own wall check is between batches and
  one batch outlasted every grace tried; `m34_matrix`'s bound and a signal from outside both
  held (§1).

## 1. Do the stops bind?

`m34_matrix --wall-s L` on two rows where a route does not finish: AIR chain 1 (the signature
route; conventional F4 and the dispatcher finish it in 1.3 s, so they have no stop to test
there) and the square bilinear row `bilinear-7x7-s3-m14-d150` (all three). One attempt a cell.
The overrun is the process wall, start to exit, less L. `--wall-grace-s` is its default 10 s.

| Row | Engine | Workers | L = 5 | L = 15 | L = 60 |
|---|---|--:|--:|--:|--:|
| chain 1 | `sig` | 8 | +9.28, engine | +0.88, engine | +10.66, harness |
| chain 1 | `sig` | 4 | +10.24, engine | +0.84, engine | not run |
| bilinear 7×7 | `sig` | 8 | +0.03, engine | +10.02, harness | +10.03, harness |
| bilinear 7×7 | `sig` | 4 | +0.03, engine | +10.02, harness | not run |
| bilinear 7×7 | `f4` | 8 | +0.04, engine | +0.05, engine | +10.04, harness |
| bilinear 7×7 | `f4` | 4 | +0.03, engine | +2.40, engine | not run |
| bilinear 7×7 | dispatcher | 8 | +0.03, engine | +10.02, harness | +10.04, harness |
| bilinear 7×7 | dispatcher | 4 | +0.03, engine | +10.02, harness | not run |

`engine`: the route stopped itself at a batch boundary. `harness`: `m34_matrix`'s own thread
ended the process at the wall plus the grace (#1870). The 4-worker cells were read at 5 and 15 s
only.

- **The engine's own stop does not bind.** A batch in flight is not interrupted. The signature
  route ran 9.3 and 10.2 s past a 5 s limit on chain 1, and on the bilinear row one batch
  outlasted the whole 10 s grace at L = 15 (signature, dispatcher) and at L = 60 (all three).
  Conventional F4 ran 2.4 s past L = 15 at 4 workers.
- **The harness bound held in every attempt under a limit, 26 of them.** No process outlived
  the limit plus the grace by more than 0.04 s on the bilinear row or 0.69 s on chain 1. The
  0.69 s matches what the process spends before its clock starts, reading a 129 MB catalog
  record: a `--route-only` call on that record takes 0.8 s. With `--wall-grace-s 1` the signature
  route on chain 1 was ended at +1.69 s; on the bilinear row each engine stopped itself at
  +0.03 to +0.04.
- **A slack that held, per engine:** the limit plus the grace plus 0.04 s, and on chain 1 plus
  the record's parse (0.7 s here). Nothing like #1855's 84 to 122 s recurred: #1870's bound is
  what closed it. No attempt needed the probe's own kill.
- **A signal from outside costs milliseconds.** SIGTERM or SIGKILL at 5 s, with 1.1 to 3.2 GiB
  resident: 6.9 to 19.1 ms from the signal to the reaped process, the same for both signals
  (no handler is installed), and nothing resident after. In the race itself 432 children were
  killed: median 2.0 ms, largest 14.4 ms, all inside the race's clock.

So a race at harness level stops its loser by SIGKILL and bounds itself by its own clock. It
does not rely on `--wall-s`, which each child is still given.

## 2. The race

`research/1946-bounded-race/race.py`, two `m34_matrix` processes, no library code. One clock
starts before the static choice is read and stops when the last child is reaped.

1. The dispatcher's route at the full count is read by `--engine adaptive --route-only`
   (median 4 ms; 0.83 s on chain 1, a third parse of its record).
2. `--engine f4` and `--engine sig` start at 4 workers and `--memory-ceiling` 8 GiB each.
3. The first to print a complete reply inside k seconds wins; the other is killed.
4. Otherwise the dispatcher's route is kept and the other killed. A running process cannot be
   given workers, so "then all workers" is one of two things:
   - **continue**: the kept route runs on at 4 workers and 8 GiB;
   - **restart**: it is killed too and started again at 8 workers and 16 GiB, its probe lost.
5. A route that stops or fails is out and the other is the survivor. The wall (60 s) is the
   whole attempt's, and the live children's resident sets are summed against 16 GiB.

A forced arm or the dispatcher alone is the same function with one contestant, so every arm is
on one clock: the process wall, record parse included, and not the reply's `call_ns`.

Of 408 races, 360 were decided by a finish inside the probe and 48 by the static choice. In 402
the survivor was the faster forced route at 8 workers. The six that were not are
`bilinear-7x7-s3-m17-d150` at k = 1: conventional F4 needs 1.5 s at 4 workers, so the probe
ended first and the dispatcher's signature route was kept.

## 3. What "ahead" could be

The issue names three candidates. Only the first is observable from outside in a form that
compares the two routes.

- **Completion inside the probe:** implemented; it is the rule above.
- **Degree reached with pending pairs:** the stage heartbeat (`--heartbeat`, #1907) is the one
  thing a running `m34_matrix` emits. A signature beat carries `batches`, `degree`,
  `basis_elements`, `pending` and `targets`. A conventional F4 beat carries `batches`,
  `basis_elements` and `max_matrix_rows`: no degree and no pending pairs. The interval is whole
  seconds, at least one.
- **#1944's signal:** that census rejected every first-batch reading it tried, 215 tests with
  none error-free ([`early-batch-signals.md`](early-batch-signals.md)).

`race.py observe` recorded the beats of each route alone at 4 workers at each k
([tables §6](../../research/1946-bounded-race/tables.md)). Three rows show why no second rule
was written:

| Row | Route | At 3 s | Finished |
|---|---|---|--:|
| `bilinear-7x7-s3-m17-d150` (F4 wins) | `sig` | 11 batches, degree 7, 4,387 elements, 1,171,349 pending | 13.7 s |
| `gen-chandrasekhar-h-13` (signature wins) | `sig` | 8 batches, degree 9, 5,811 elements, 1,512,400 pending | 5.6 s |
| `gen-chandrasekhar-h-13` | `f4` | 5 batches, 4,095 elements, 39,695 rows | stopped at 12.7 s |
| `katsura-13` (signature wins) | `f4` | 5 batches, 606 elements, 16,572 rows | not in 30 s |

- The signature route's own beat at 3 s is no nearer its end on the row it wins than on the row
  it loses by 9.9: more pending pairs, a higher degree, more elements.
- The two routes share `batches` and `basis_elements` only, and a batch is not a unit of
  progress in either: on Chandrasekhar-H 13 the route with more of both at 3 s wins, and on
  `m17-d150` the signature route has 11 batches and 4,387 elements when F4 has already finished.
- At k = 1 no beat with counts had been written by any route on any row.

So a second rule would compare unlike progress, and none is defensible from what a process
shows. That is a finding, and it matches #1944's verdict that #1946 is a budget protection and
not a selector.

## 4. k against regret and cost

Three repetitions a cell, the 11 arms of a row rotated one place per repetition. Regret is the
race over the faster completed forced route at 8 workers; cost is the race over the dispatcher
at 8; both are medians of ratios paired by repetition. A stop costs twice the wall (PAR-2).
Every completed attempt of a row returned one `reduced-basis-v1` digest, 17 rows.

**The routes alone**, outer clock in seconds:

| Row | Role | `f4` | `sig` | Dispatcher | Dispatcher ÷ faster |
|---|---|--:|--:|--:|--:|
| `bilinear-7x7-s4-m21-d100` | failure | 0.094 | 3.57 | 3.55 | 37.7 |
| `bilinear-7x7-s3-m28-d150` | failure | 0.025 | 3.77 | 3.80 | 153 |
| `bilinear-7x7-s3-m17-d150` | failure | 1.15 | 11.83 | 11.75 | 9.88 |
| `bilinear-7x7-s6-m20-d150` | failure | 0.161 | 5.53 | 5.58 | 34.7 |
| `minrank-ks-m9-n9-k4-r5-s1@gf31` | failure, held out | 0.102 | 6.26 | 6.32 | 59.9 |
| `minrank-ks-m8-n8-k5-r4-s1@m31` | failure, held out | 0.082 | 13.83 | 11.59 | 145 |
| `minrank-ks-m8-n8-k6-r4-s1@gf31` | failure, held out | 0.404 | 3 timeouts | 3 timeouts | 297 (PAR-2) |
| `poseidon2-rf2-rp3-s0@koalabear` | fixed | 3.29 | 10.23 | 3.26 | 0.99 |
| `poseidon2-air-chain-1@babybear` | fixed | 1.35 | 3 timeouts | 1.36 | 1.01 |
| eight controls | control | 1.10 to 57.8 | 0.26 to 4.49 | 0.26 to 4.49 | 0.99 to 1.01 |

**The k table.** Worst cell of each group; the geometric mean is in
[tables §4](../../research/1946-bounded-race/tables.md).

| k (s) | After the probe | Failures, fitted: regret | Failures, held out: regret | Controls, fitted: cost | Controls, held out: cost | Fixed rows: cost |
|--:|---|--:|--:|--:|--:|--:|
| – | dispatcher alone | 153 | 297 | 1.00 | 1.00 | 1.00 |
| 1 | continue | 12.14 | 1.20 | 1.43 | 1.36 | 1.72 |
| 1 | restart | 10.79 | 1.20 | 1.74 | 1.36 | 1.72 |
| 3 | continue | 1.38 | 1.19 | 1.44 | 1.37 | 1.74 |
| 3 | restart | 1.38 | 1.20 | 1.45 | 1.67 | 1.95 |
| 10 | continue | 1.38 | 1.19 | 1.45 | 1.37 | 1.77 |
| 10 | restart | 1.40 | 1.20 | 1.45 | 1.37 | 1.77 |
| 30 | continue | 1.38 | 1.21 | 1.46 | 1.37 | 1.77 |
| 30 | restart | 1.43 | 1.20 | 1.46 | 1.36 | 1.76 |

- **Regret under 3 needs the right route to finish inside the probe.** It does on six of the
  seven failure rows at every k, since conventional F4 takes 0.03 to 0.5 s there at 4 workers.
  On the seventh it takes 1.5 s, so k = 1 leaves the dispatcher's choice: 12.1 under `continue`
  and 10.8 under `restart`. When the probe misses, the race has no bound of its own.
- **Regret is 1.1 to 1.4 when it works**, not 1.0: the winner ran at 4 workers beside a rival,
  and on rows of 30 to 160 ms the two process starts are a visible share.
- **Cost under 1.10 is met by no row at any k.** The cheapest control cell is Noon-9 at 1.11;
  dense MQ-12 is 1.43 to 1.46 under `continue` and 1.74 under `restart` at k = 1.
- **A restart costs what the probe took.** Where the probe ended with no finisher, the race is
  the dispatcher plus k: Chandrasekhar-H 13 at k = 1 is 1.217 where 1 + k/T gives 1.223, at
  k = 3 it is 1.667 against 1.668; Katsura-13 at k = 1 is 1.518 against 1.517. So `restart`
  costs under 1.10 only on a row at least ten times as long as the probe.
- **The fixed rows cost 1.32 to 1.95.** On Poseidon2 at KoalaBear the race still ends on
  conventional F4, the faster route at 8, though it is not the faster at one worker
  (`1878-poseidon2-koalabear-dispatch.md` §3). Its halving alone is 1.69. On chain 1 the halving
  is 1.005 and the 1.6 is the harness: three processes each parse the 129 MB record.

**The choice of k.** `minrank-ks` and `chandrasekhar-h` were held out in `race.py` in commit
`7c15b72f`, and the rule that chooses k in `tables.py` in `104d886f`, both before any race had
run. The fixed rows enter neither bound. On the fitted families no candidate holds both bounds,
so the rule's second clause picked the cheapest candidate that bounds the failures:
**k = 3 s, `continue`**.

| Read | Worst failure regret | Worst control cost | Hypothesis |
|---|--:|--:|---|
| Fitted families (sparse bilinear; Katsura, Eco, dense MQ, Noon) | 1.38 | 1.44 | not met |
| Held-out families (Kipnis–Shamir; Chandrasekhar-H) | 1.19 | 1.37 | not met |

**No k on the laptop keeps regret under 3 with control cost under 1.10.** By the issue's
rejection rule this is the reject side, at 8 workers on this machine: the cost on the controls
exceeds 1.10 at every k that bounds the failures. It is a development read, three repetitions on
a shared laptop, and it is not the scored read.

## 5. The footprint, and where the cost comes from

Every attempt is charged what `online-dispatch.md` §1 asks. The clock covers the static choice,
the probe, a restart and the joining of every child. `thread_seconds` is each child's workers
times the time from its start to its reaping, a killed loser and a discarded probe included.
`cpu_seconds` is each child's user and system time from `wait4`. `peak_workers` never passed 8:
a restart starts only once both probe children are reaped. The resident sum is polled every
0.2 s, and each child's own high-water mark is kept, since a poll misses a child of 30 ms.

Geometric mean of the race over the dispatcher, thread-seconds / CPU-seconds:

| Candidate | Failures | Controls | Fixed rows |
|---|--:|--:|--:|
| k = 1, continue | 0.02 / 0.03 | 1.10 / 1.60 | 0.77 / 1.13 |
| k = 3, continue | 0.02 / 0.03 | 1.23 / 1.80 | 1.17 / 1.65 |
| k = 3, restart | 0.02 / 0.03 | 1.32 / 1.91 | 1.43 / 2.01 |
| k = 30, continue | 0.02 / 0.03 | 1.28 / 1.84 | 1.36 / 1.83 |

- On the controls the race spends 1.6 to 1.9 times the dispatcher's CPU for 1.3 times its wall:
  the losing route burns four threads until the winner finishes.
- Peak resident memory, each child's own high-water mark with the probe's two summed, is 1.0
  to 2.9 times the dispatcher's on the controls and the fixed rows (two copies of the record on
  chain 1), and 0.05 to 1.2 on the failures. The largest polled sum was 6.0 GiB of the 16 GiB ceiling.
- **Halving the ceiling changed one loser's outcome.** Forced F4 on Chandrasekhar-H 13 finishes
  in 28 s at 8 workers under 16 GiB and stops at 12.7 s with `TooManyNonzeros` at 4 workers under
  8 GiB, a limit `ResourcePolicy` derives from the ceiling. It was the loser, so no race changed.
  A winner that needs more than half the ceiling would be stopped the same way under `continue`.

**Halving against rivalry.** The dispatcher alone at 4 workers and 8 GiB, a separate pass, so
ratios of medians:

| Row | Dispatcher at 8 (s) | At 4, alone (s) | Race, k = 3 continue (s) | Halving | Rival and harness |
|---|--:|--:|--:|--:|--:|
| `katsura-12` | 0.439 | 0.529 | 0.550 | 1.20 | 1.04 |
| `katsura-13` | 1.93 | 2.43 | 2.54 | 1.26 | 1.05 |
| `eco-12` | 0.304 | 0.348 | 0.366 | 1.14 | 1.05 |
| `mq-full-11-s0` | 0.298 | 0.392 | 0.400 | 1.31 | 1.02 |
| `mq-full-12-s0` | 1.36 | 1.93 | 1.96 | 1.42 | 1.02 |
| `noon-9` | 0.657 | 0.705 | 0.730 | 1.07 | 1.04 |
| `gen-chandrasekhar-h-11` | 0.262 | 0.341 | 0.359 | 1.30 | 1.05 |
| `gen-chandrasekhar-h-13` | 4.49 | 5.63 | 5.68 | 1.25 | 1.01 |
| `poseidon2-rf2-rp3-s0@koalabear` | 3.26 | 5.52 | 5.62 | 1.69 | 1.02 |
| `poseidon2-air-chain-1@babybear` | 1.36 | 1.37 | 2.20 | 1.00 | 1.61 |

So under `continue` the cost on a control is its 4-to-8 scaling, which the race cannot change,
and under `restart` it is 1 + k/T. Both bounds hold only for a k longer than the right route
takes at half width on every failure, and under a tenth of every control. On this machine the
first is 1.5 s and the second 0.03 to 0.45 s.

What that says of 32 workers is arithmetic on another note's figures, not a measurement. M42
§13.4's panel reads 16 workers at 1.07 to 1.74 of 32 on its six rows (bilinear 4×12 30.5 against
28.6 s; MinRank q = 8 32.8 against 18.8 s). If the rival adds as little there as here,
`continue` costs that much on those rows, and `restart` costs under 1.10 only for a k under a
tenth of rows that take 5.8 to 28.6 s. The bench read should expect the same shape and is where
it is decided.

## 6. Does the loser's work carry?

No, and it is not reopened here.

- **What exists.** `sigf4/carry.rs` (#1076, behind `research-sigf4`) ends a signature run after
  a finished degree and starts conventional F4 from the inputs plus the elements at minimal
  leads, in one process, with the engine's state dropped first. `handover.rs` (#1324) is the
  same prefix into Monte Carlo F4, which is not exact. Both go one way, signature to F4.
- **What #1076 found.** The exact carry failed its held-out read: Cyclic-8 at 1.67, Cyclic-7 at
  0.72 and Reimer at 0.30 to 0.40, and it was rejected as a default
  (`docs/MILESTONE-FINITE-FIELD-COMPETITIVENESS.md` §9.3).
- **What a harness-level carry would need.** The loser would have to write its elements at a
  boundary where they are a sound seed, and a killed process writes nothing: `--write-basis` is
  a finished basis only. Asking it to stop first is step 1's problem, since an engine stops
  between batches and one batch outlasted a 10 s grace. The survivor cannot take ideal members
  while it runs, so the carry is a restart from a seeded input: the `restart` variant, plus an
  export, plus F4's `Continue` seeding across a file.
- **Where it could apply at all.** On the seven failure rows the loser is the signature route
  and F4 has finished in 0.03 to 1.5 s, so there is nothing left to seed. On the controls the
  loser is F4, and nothing carries F4's elements into a signature run: they have no signatures.

## Rows

The read is 17 rows that fit a laptop, declared in `race.py` before any race ran:

- **Failures (7):** four of #1858's 23 seeded sparse bilinear rows (one of them,
  `7x7-s6-m20-d150`, from its held-out seed) and three of #1850's 13 Kipnis–Shamir rows.
- **Fixed (2):** Poseidon2 R_P = 3 at KoalaBear and AIR chain 1. The dispatcher is documented as
  wrong on both and `sparse_cubic` (#1906) now sends both to conventional F4, so they are read
  both ways and decide nothing.
- **Controls (8), all at BabyBear:** Katsura-12 and -13, Eco-12, dense MQ-11 and -12, Noon-9,
  Chandrasekhar-H 11 and 13. M40's guards and M41's panel are larger; none of M41's rows was
  run.

Not read: the 8×8 bilinear rows and the Kipnis–Shamir rows whose faster route takes seconds
(`m9-n9-k6-r5`, `m7-n7-k6-r4`), where a short probe would miss as it did on `m17-d150`; AIR
chain 2; any count but 8; any field but the rows' own. The declared plan ran whole, in 48
minutes of child wall. The equality corpus of `online-dispatch.md` §1 was not run as a separate
set: the check here is one digest a row over every completed attempt.

## What remains

The bench host's stage: the scored read at 32 workers, two teams on disjoint CCDs, one memory
ceiling split, scored under #1945.

**What the tooling supports today.** One race is one command with one reply line, and
`--split-cpus` pins each contestant to half of the affinity mask it was started under, in CPU
order. Under a reservation of CCDs 1 to 4 that is CCDs 1 and 2 against CCDs 3 and 4:

```sh
tools/bench-job quiet-needed          # exit 1: nothing a build or a read would disturb
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-reserve.sh run "$(scripts/agent/zb-claim.sh id)" 8-39 \
    python3 research/1946-bounded-race/race.py one --matrix "$M34" --catalog "$RECORD" --id "$ID" \
    --workers 32 --memory-ceiling $((64 << 30)) --wall-s 300 --k 3 --variant restart --split-cpus
tools/bench-reserve.sh release
```

`$M34` is `m34_matrix` built `--release` from a `git archive` of the read's commit and kept in
the pinned store; `$RECORD` is a row's catalog from the store, as #2275's `inputs.json` lists
the bilinear and Kipnis–Shamir rows. That command was not run: `--split-cpus` uses
`sched_setaffinity`, which macOS does not have, and only its arithmetic is tested.

**Gaps, each to close before the read is scored:**

1. **`race.py run` is the laptop's plan.** Its count, ceiling, wall and ladder are constants (8
   workers, 16 GiB, 60 s, 1 to 30 s) and its solo arms are not pinned. The bench read needs them
   as arguments, the M41 panel and M40 guards as controls, and a ladder that reaches below a
   tenth of the shortest control.
2. **No `bench-job` manifest for a race arm.** `bench-job` starts one child an attempt under
   `taskset` and `timeout --signal=INT`. A race arm would be `race.py one` as the arm's binary
   with `m34_matrix` under `arms[].pinned`. That shape was read in `tools/bench-job` and not
   validated or submitted, so whether publication mode accepts it is open. `race.py` reaps both
   children on an interrupt, which `race_test.py` covers.
3. **The memory guard watches one process.** `tools/rss-guard.sh` finds the solver by name and a
   race has two of that name. The race sums its own children against the ceiling; the attempt's
   cgroup (`tools/attempt_cgroup.py`) is the bound that covers the tree.
4. **Contamination and placement are judged for one team.** An attempt's record describes one
   mask of w CPUs. Two teams of w/2 on disjoint CCDs, then a restart on all of them, need the
   two masks recorded, which `race.py one` does not yet print.
5. **The scorer wants four counts.** `tools/online_dispatch.py` refuses a plan that lacks 1, 8,
   16 or 32 workers for any row: run on this read's 8-worker records it exits 1 with `missing`
   at one worker. The issue's bench stage names 8 and 32. Either the read covers four counts or
   the scorer learns a plan's counts; `tables.py` here applies the protocol's rules at 8 only.
6. **A row long enough to test `restart`.** By §4, `restart` can meet 1.10 only on controls at
   least ten times the probe. The laptop's controls are 0.3 to 4.5 s; the panel's are 5.8 to
   28.6 s at 32 workers.
7. **Held-out families at the bench.** The choice of k there must again be made with
   `minrank-ks` and `chandrasekhar-h` unread, or with a fresh pair declared first.
