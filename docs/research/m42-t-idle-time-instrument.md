# M42 T: the idle-time instrument (#1798)

**Verdict:** reference. The instrument for package T's count; the count on the workstation rows
is #1806's and is not taken here.
**Status:** done, 2026-12-10. `sigf4::team_idle` (feature `research-team-idle`) splits a
signature call's thread-seconds by stage into busy and idle, and the idle ones by cause: seats
no thread filled, and each wait. On three small rungs at 8, 16 and 32 workers its busy seconds
plus the waits that spin are 0.98–1.01 of the process CPU clock. Each rung returns one basis
digest in all of its attempts, 54 in all, with and without the recording. Recording moves the
call by less than this read resolves: −0.3% to +1.3% against a build without the feature,
inside a 6–12% spread between attempts.
**Measured at:** Zeebra `9b5317b0` (tag `measured/1798-team-idle`), `m34_matrix` built
`--release --locked --features research-team-idle` in an empty target directory with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`;
the cost read's `off` arm is the same tree built with `--features research-sigf4`. Threadripper
PRO 5995WX (64 cores, 8 CCDs, 502 GB), 2026-12-10. **A development read**: unpinned, no
reservation, beside other sessions' builds (load 9–37, the read's own workers included). Its
figures show that the instrument reads sensibly and are not timing records.
**Records:** [`research/1798-team-idle/`](../../research/1798-team-idle/README.md).
**Retired** with #1806's count ([`m42-t-team-idle-count.md`](m42-t-team-idle-count.md)): the
module, its marks, the feature, `--team-idle` and the nightly set are gone from `main`. The last
commit that carries them is `d3a2bfdb` (tag `measured/1806-pairs-team`); on `main`, the parent of
#1873's merge. `research/1798-team-idle/table.py` stays, to read the committed records.

## 1. What it measures

M41's stage table has one occupancy figure a call, the process's CPU seconds over call seconds
× threads ([`m41-c-stage-table.md`](m41-c-stage-table.md) §2), and ten stage clocks that do not
say how many threads a stage used. The instrument records three kinds of interval and lays them
over each other:

- **The stage timeline.** The calling thread marks each stage it enters, so its time is cut
  into stages whose walls sum to the call.
- **Seats.** Every thread spawned through `util::team` records the interval it was alive.
- **Waits.** Every instrumented wait records the interval it lasted, on whichever thread
  waited.

A seat or a wait that spans a stage change is charged to each stage for the part that fell in
it. For a stage of wall `W` on `w` workers, with `S` its seat-seconds and `Q` its wait-seconds:

| Quantity | Is |
|---|---|
| available | `W × w` |
| busy | `W + S − Q` |
| idle | available − busy = empty seats + `Q` |
| empty seats | `W × (w − 1) − S`: thread-seconds no thread existed to use |
| one-thread seconds | (empty seats + waits for work) ÷ `(w − 1)`: the wall for which the seats beside the calling thread had nothing to do |
| idle-seat seconds | idle ÷ `(w − 1)`: the wall for which those seats did no work, whatever the cause (computed by `table.py`) |

The waits:

| Wait | Who | Parks or spins |
|---|---|---|
| `work` | a symbolic helper with no phase to run, while the calling thread merges, searches or builds a piece | parks after a short spin |
| `barrier` | a claim worker that finished phase A before the slowest did | parks |
| `announcement` | a cascade target waiting for every earlier target to announce its lead | spins, then yields |
| `final` | a cascade target waiting for an earlier target's final row | spins, then yields |
| `helpers` | the calling thread waiting for the symbolic helpers to finish a scan or a fix | spins, then yields |
| `join` | a thread joining the ones it spawned, with no work of its own left | parks |

The stages split M39 T's ten parts further where the calling thread and the team alternate
inside one clock:

| Clock | Stages |
|---|---|
| bookkeeping | `select`, `insert` |
| symbolic | `symbolic_scan` (the team reads a piece), `symbolic_merge` (the lookups the scan deferred, on the calling thread), `symbolic_fix`, `symbolic_search` (the reducer searches, on the calling thread), `symbolic_order` (the column sort and the renumbering), `symbolic_rest` |
| elimination | `setup`, `phase_a`, `cascade`, `promoted`, `prereduce`, `serial_pass`, `settle` |
| interreduction | `interreduction_sweep`, `interreduction_rest` |
| none | `other`: input preparation, the loop between batches, the tail |

A one-thread stage appears with every seat but one empty. A team stage whose workers wait on
each other appears with `announcement`, `final` or `barrier` seconds. A team stage that ends
early on some workers appears with `barrier` seconds in the claim elimination, and with empty
seats in a team that joins as each member runs out of work (the interreduction sweep, the
renumbering, design 2's pass).

## 2. How to run it

```bash
RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked \
    --features research-team-idle --example m34_matrix
m34_matrix --catalog catalog.json --id ID --engine sig --workers 32 --team-idle > reply.json
python3 research/1798-team-idle/table.py collect reply.json ... > records.jsonl
python3 research/1798-team-idle/table.py table records.jsonl
```

`--team-idle` is accepted on the `sig` and `adaptive` arms. Only the signature engine is
marked: under `adaptive` the time of a conventional F4 leg is in `other`, and so is everything
of an attempt the dispatcher abandons that the signature engine does not mark. The reply's
`team_idle` object was described in the guide's *Idle thread-seconds by stage* section of
`docs/guide/benchmarking.md`, which left with the instrument (read it at the tag above);
`table.py table` prints the four tables of §4.

The feature compiles nothing when it is off: every mark is a `cfg` line. With it on and no
recording open, a mark is a thread-local read.

## 3. The check on the instrument

**The accounting.** Tests in `sigf4::team_idle` hold, on a synthetic team with a known split,
that the seat, wait and one-thread seconds read back are the ones slept; that a wait spanning a
stage change is split at it; and that busy plus idle is wall × workers in every stage. On
Katsura-8 at three workers the marked stages reproduce the engine's own clocks (bookkeeping,
symbolic, setup, phase A, cascade, settle, elimination, interreduction, the call) within 10% +
3 ms each, and the basis is the one an unrecorded call returns. `m34_matrix`'s test holds the
same sums on a reply and that the basis digest is unchanged by `--team-idle`.

**Against the CPU clock.** The reply's `call_cpu_ns` is the occupancy figure M41 used. A spinning
wait burns CPU, so the comparison is busy plus the waits that spin, over the CPU clock: the
last column of §4's first table. It is 0.98–1.01 in the nine cells, on a clock that ticks at
10 ms. The busy share alone is below the CPU share by exactly those waits: 0.13 against 0.27
on the bilinear rung at 32 workers, where the cascade's targets spin on each other.

**Its own cost.** Dense MQ-13 over BabyBear, three arms interleaved with the arm order
rotated, six attempts an arm: `off` is the tree built without the feature, `compiled` has the
marks built and no recording open, `recording` passes `--team-idle`. Median library call:

| Row | Workers | Arm | Attempts | Median call s | Against `off` |
|---|--:|---|--:|--:|--:|
| mq-full-13-s0@babybear | 8 | off | 6 | 8.96 | 1.000 |
| mq-full-13-s0@babybear | 8 | compiled | 6 | 9.16 | 1.022 |
| mq-full-13-s0@babybear | 8 | recording | 6 | 9.08 | 1.013 |
| mq-full-13-s0@babybear | 32 | off | 6 | 4.06 | 1.000 |
| mq-full-13-s0@babybear | 32 | compiled | 6 | 4.07 | 1.003 |
| mq-full-13-s0@babybear | 32 | recording | 6 | 4.05 | 0.997 |

The arms are within 2.2% of each other at 8 workers and 0.6% at 32, and not in the order the
instrument's cost would put them; the attempts of one arm spread 6–12% (39% for `compiled` at 8
workers, which has one attempt at 12.1 s). So the cost is not resolved by an unpinned read: it
is under 3% on this row, which is small against every share the tables report. The reply is
still a count and never a timing record: its shares are ratios inside one attempt, and a call
time quoted for a row comes from a build without the feature.

## 4. The small-rung read

Three rungs below the workstation rows, the signature route forced
(`--engine sig`) under the discovery tier's flags, two attempts a cell; the tables read the
lower-median attempt, here the faster of the two. Every table is `table.py table` on the records
([`tables.md`](../../research/1798-team-idle/tables.md) has all nine stage tables).

| Rung | Stands below |
|---|---|
| `bilinear-7x7-s1@babybear` | bilinear 4×12 |
| `mq-full-13-s0@babybear` | dense MQ-14 |
| `gamba-minrank_d_3_p_2_q_7_r_2-15` | MinRank d=3 q=8 |

**The call.** Thread-seconds are wall seconds × workers.

| Row | Workers | Call s | Thread-s | Busy | Idle | Busy share | CPU share | (busy + spin) / CPU |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| bilinear-7x7-s1@babybear | 8 | 62.62 | 500.93 | 190.21 | 310.71 | 0.38 | 0.49 | 1.01 |
| bilinear-7x7-s1@babybear | 16 | 57.41 | 918.55 | 214.05 | 704.51 | 0.23 | 0.37 | 1.00 |
| bilinear-7x7-s1@babybear | 32 | 56.43 | 1805.90 | 236.53 | 1569.37 | 0.13 | 0.27 | 1.01 |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 8 | 2.32 | 18.56 | 16.46 | 2.10 | 0.89 | 0.90 | 1.00 |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 16 | 1.26 | 20.14 | 15.75 | 4.38 | 0.78 | 0.82 | 0.99 |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 32 | 0.90 | 28.66 | 16.82 | 11.84 | 0.59 | 0.68 | 0.98 |
| mq-full-13-s0@babybear | 8 | 8.68 | 69.48 | 58.54 | 10.94 | 0.84 | 0.85 | 1.01 |
| mq-full-13-s0@babybear | 16 | 5.49 | 87.82 | 67.19 | 20.64 | 0.77 | 0.79 | 1.00 |
| mq-full-13-s0@babybear | 32 | 3.84 | 122.89 | 71.94 | 50.95 | 0.59 | 0.65 | 0.99 |

**Idle thread-seconds by cause**, as shares of the call's thread-seconds:

| Row | Workers | Idle | Empty seats | Work | Barrier | Announcement | Final | Helpers | Join |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| bilinear-7x7-s1@babybear | 8 | 62% | 50% | 1% | 0% | 4% | 7% | 0% | 0% |
| bilinear-7x7-s1@babybear | 16 | 77% | 62% | 1% | 0% | 6% | 8% | 0% | 0% |
| bilinear-7x7-s1@babybear | 32 | 87% | 72% | 1% | 0% | 7% | 7% | 0% | 0% |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 8 | 11% | 5% | 3% | 1% | 1% | 1% | 0% | 0% |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 16 | 22% | 10% | 7% | 2% | 0% | 3% | 0% | 0% |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 32 | 41% | 19% | 11% | 4% | 1% | 7% | 0% | 0% |
| mq-full-13-s0@babybear | 8 | 16% | 11% | 2% | 1% | 0% | 1% | 0% | 0% |
| mq-full-13-s0@babybear | 16 | 23% | 16% | 4% | 1% | 0% | 3% | 0% | 0% |
| mq-full-13-s0@babybear | 32 | 41% | 26% | 7% | 2% | 0% | 6% | 0% | 0% |

**The stages of dense MQ-13 at 32 workers.** One-thread seconds are defined in §1; idle-seat
seconds are the stage's idle thread-seconds over `w − 1`, the wall for which the other seats
did no work whatever the cause.

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| other | 0.01 | 0% | 0.03 | 0.16 | empty seats (100%) | 0.01 | 0.01 |
| select | 0.01 | 0% | 0.03 | 0.34 | empty seats (100%) | 0.01 | 0.01 |
| insert | 0.12 | 3% | 0.03 | 3.58 | empty seats (100%) | 0.12 | 0.12 |
| symbolic_rest | 0.15 | 4% | 0.03 | 4.81 | work (92%) | 0.15 | 0.16 |
| symbolic_scan | 0.25 | 6% | 0.64 | 2.86 | work (97%) | 0.09 | 0.09 |
| symbolic_merge | 0.01 | 0% | 0.03 | 0.43 | work (100%) | 0.01 | 0.01 |
| symbolic_fix | 0.01 | 0% | 0.09 | 0.17 | work (99%) | 0.01 | 0.01 |
| symbolic_search | 0.02 | 0% | 0.03 | 0.55 | work (100%) | 0.02 | 0.02 |
| symbolic_order | 0.04 | 1% | 0.29 | 0.87 | empty seats (100%) | 0.03 | 0.03 |
| setup | 0.55 | 14% | 0.03 | 17.07 | empty seats (100%) | 0.55 | 0.55 |
| phase_a | 1.79 | 47% | 0.93 | 3.84 | barrier (70%) | 0.04 | 0.12 |
| cascade | 0.35 | 9% | 0.32 | 7.70 | final (96%) | 0.01 | 0.25 |
| serial_pass | 0.01 | 0% | 0.03 | 0.20 | empty seats (100%) | 0.01 | 0.01 |
| settle | 0.16 | 4% | 0.03 | 4.88 | empty seats (100%) | 0.16 | 0.16 |
| interreduction_rest | 0.10 | 3% | 0.03 | 3.09 | empty seats (100%) | 0.10 | 0.10 |
| interreduction_sweep | 0.27 | 7% | 0.96 | 0.39 | empty seats (98%) | 0.01 | 0.01 |

**The stages of the bilinear rung at 32 workers:**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 1.16 | 2% | 0.03 | 36.11 | empty seats (100%) | 1.16 | 1.16 |
| insert | 13.84 | 25% | 0.03 | 429.06 | empty seats (100%) | 13.84 | 13.84 |
| symbolic_rest | 0.24 | 0% | 0.03 | 7.58 | work (94%) | 0.24 | 0.24 |
| symbolic_scan | 0.24 | 0% | 0.74 | 2.03 | work (97%) | 0.06 | 0.07 |
| symbolic_search | 0.13 | 0% | 0.03 | 4.15 | work (100%) | 0.13 | 0.13 |
| symbolic_order | 0.06 | 0% | 0.23 | 1.51 | empty seats (100%) | 0.05 | 0.05 |
| setup | 0.79 | 1% | 0.03 | 24.37 | empty seats (100%) | 0.79 | 0.79 |
| phase_a | 2.70 | 5% | 0.97 | 2.48 | empty seats (54%) | 0.04 | 0.08 |
| cascade | 9.03 | 16% | 0.07 | 267.67 | final (50%) | 0.30 | 8.63 |
| prereduce | 2.14 | 4% | 0.99 | 0.62 | join (100%) | 0.00 | 0.02 |
| serial_pass | 24.41 | 43% | 0.03 | 756.73 | empty seats (100%) | 24.41 | 24.41 |
| settle | 0.99 | 2% | 0.03 | 30.68 | empty seats (100%) | 0.99 | 0.99 |
| interreduction_rest | 0.08 | 0% | 0.03 | 2.56 | empty seats (100%) | 0.08 | 0.08 |
| interreduction_sweep | 0.50 | 1% | 0.97 | 0.55 | empty seats (98%) | 0.02 | 0.02 |

**The two largest terms**, by one-thread seconds and by idle-seat seconds, with their share of
the call. A term is a stage clock: `select` and `insert` are `bookkeeping`, the `symbolic_*`
stages `symbolic`.

| Row | Workers | All one-thread | First | Second | All idle-seat | First | Second |
|---|--:|--:|---|---|--:|---|---|
| bilinear-7x7-s1@babybear | 8 | 58% | serial_pass 19.26 (31%) | bookkeeping 14.54 (23%) | 71% | serial_pass 19.26 (31%) | bookkeeping 14.54 (23%) |
| bilinear-7x7-s1@babybear | 16 | 67% | serial_pass 20.57 (36%) | bookkeeping 15.14 (26%) | 82% | serial_pass 20.57 (36%) | bookkeeping 15.14 (26%) |
| bilinear-7x7-s1@babybear | 32 | 75% | serial_pass 24.41 (43%) | bookkeeping 15.01 (27%) | 90% | serial_pass 24.41 (43%) | bookkeeping 15.01 (27%) |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 8 | 10% | symbolic 0.10 (4%) | interreduction 0.05 (2%) | 13% | symbolic 0.10 (4%) | interreduction 0.05 (2%) |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 16 | 18% | symbolic 0.11 (8%) | interreduction 0.05 (4%) | 23% | symbolic 0.11 (8%) | interreduction 0.05 (4%) |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 32 | 31% | symbolic 0.13 (15%) | interreduction 0.05 (5%) | 43% | symbolic 0.13 (15%) | cascade 0.08 (9%) |
| mq-full-13-s0@babybear | 8 | 15% | setup 0.68 (8%) | symbolic 0.22 (2%) | 18% | setup 0.68 (8%) | symbolic 0.23 (3%) |
| mq-full-13-s0@babybear | 16 | 21% | setup 0.48 (9%) | symbolic 0.23 (4%) | 25% | setup 0.48 (9%) | symbolic 0.24 (4%) |
| mq-full-13-s0@babybear | 32 | 34% | setup 0.55 (14%) | symbolic 0.31 (8%) | 43% | setup 0.55 (14%) | symbolic 0.31 (8%) |

What the read shows about the instrument, not about the workstation rows:

- **It separates the three cases the issue names.** A one-thread stage reads a busy share of
  1/w with every other seat empty (`insert`, `setup`, `settle`, `serial_pass`). Workers waiting
  on each other read as `final` and `announcement` seconds: the bilinear rung's cascade is 16%
  of its call at a busy share of 0.07, its targets waiting on earlier targets' rows. An uneven
  end reads as `barrier` seconds in phase A (70% of that stage's idle seconds on MQ-13).
- **It splits the symbolic clock.** On MQ-13 at 32 workers the stage is 0.48 s, of which the
  team's scan is 0.25 s at a busy share of 0.64 and the rest runs on the calling thread while
  31 helpers wait for work.
- **The team's own stages lose seats as the count grows.** Phase A's busy share on MQ-13 goes
  0.99 → 0.93 from 8 to 32 workers and the cascade's 0.71 → 0.32.
- **The two rankings differ only where a team stage waits.** On these rungs the first two
  terms are the same under both, except MinRank at 32 workers, where the cascade's idle seats
  pass interreduction.
- These are rungs of seconds, read beside builds. The shares on the workstation rows are
  #1806's to read: nothing here says which term holds 20% there.

## 5. What #1806's count must run

The count is taken after package R (#1805) merges, at that `main`: R changes the team cap and
the abandoned attempt, and a count before it would measure both.

- **Build.** From a `git archive` of the commit, in an empty target directory:
  `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --features
  research-team-idle --example m34_matrix --example m33_qualify --example sig_f4_study`.
- **Rows.** Package C's four: `bilinear-4x12-s1@babybear`, `mq-full-14-s0@babybear`,
  `gamba-minrank_d_3_p_2_q_8_r_2-15`, `mq-full-13-s0@goldilocks`; their records from
  `tools/campaign_manifest.py catalog --row ...`.
- **Arms.** `--engine sig --team-idle` at 8, 16 and 32 workers under the discovery tier's
  flags (`tools/campaign_manifest.py flags --tier discovery --engine sig`), two attempts a
  cell: the route M41's stage table read. And `--engine adaptive --team-idle` at 32 workers on
  every row where R's dispatcher does not make the forced call (MinRank's team cap is the known
  one), so the count is of the route the default takes.
- **Session.** Through `tools/bench-job` in dev mode, 32 workers on four CCDs, never whole-box
  (plan §5). The reply is a count: the 32-worker call the go rule's 20% is a share of is the
  recording's own wall, a ratio inside one attempt, and the adoption read's call times come
  from binaries built without the feature.
- **Read.** `table.py collect` over the attempts' replies, then `table.py table`. Its last
  section lists every term that holds at least 20% of a 32-worker call and the rows it holds it
  on, once by one-thread seconds and once by idle-seat seconds. **The go rule is met when one
  term is listed with two workstation rows.** The plan's candidates (the symbolic stage's
  remainder, bilinear's serial pass and bookkeeping) are one-thread terms; a term that passes
  only by idle-seat seconds is a team stage whose workers wait on each other, and a build on it
  is a different build. The note for #1806 says which ranking its verdict uses.
- **Check each cell** against the first table's last column before reading its shares: a value
  far from 1 means the box was loaded or a wait is unmarked.

The count was taken and the instrument retired: the header names the last commit that carries
it.

## 6. What it does not measure

- **Per-worker rows.** The sums are over threads. Teams are spawned a batch, so "worker 7" is
  not one thread across a call; the split the issue asks for (one thread working, workers
  waiting on each other, an uneven end) is carried by the causes instead.
- **Lock waits.** A thread blocked on a mutex counts as busy. The teams' mutexes are one a
  chunk or a slot and are meant to be uncontended; a contended one parks its waiter, and would
  show as the last column of §4's first table rising above 1.
- **Descheduled threads.** Busy is wall-clock. On a box with other load, or with more threads
  than cores, a thread that is runnable and not running still counts as busy; the last column
  of §4's first table is the check.
- **Other teams.** Only threads spawned through `util::team` take a seat. Code outside the
  signature engine that spawns through it is seated too, but none of its stages is marked: its
  time is in `other`.
- **Nested teams.** A team spawned from a team member is seated beside its parent's team, and
  a stage can then hold more than `w` threads; its empty seats read negative. No signature
  stage does this today.
