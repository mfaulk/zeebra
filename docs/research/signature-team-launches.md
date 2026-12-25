# How often does the signature engine launch workers? (#1961)

**Verdict:** reference: a census or count, not a switch ([`m45-a-baseline.md`](m45-a-baseline.md) §4). At eight workers the caller spent at most 0.61% of each large solve inside thread creation. Keep the current teams pending the 32-worker measurement.

**Measured at:** `210871a29184f3bdf7d8620fee489ba18da00c85`, 2026-12-13.
Apple M4 Pro, macOS 15.7.3, rustc 1.95.0, release with LTO off and
`research-sigf4`. Single unpinned development calls.
[Reproduction and scope](../../research/1961-launch/README.md) ·
[Per-stage counts and latencies](../../research/1961-launch/tables.md).

## Launches after the pair-team default changed

The [earlier census](m42-t-team-idle-count.md) counted blocks in pair processing.
This run counts actual scoped thread launches across six stages of the forced
signature route. A launch is a group of one or more newly spawned threads.
The caller usually participates, so a full eight-worker group usually spawns
seven threads. The fallback prereduction in `engine.rs` instead spawns all
participants and waits for their results. The symbolic team can serve many
pieces in one launch.

| Fixture | Launches | Pair launches | Spawned threads | Caller share |
|---|---|---|---|---|
| Affine bilinear 4×12, BabyBear, seed 1 | 198 | 130 | 1,389 | 0.052% |
| Planted dense MQ-20, 40 equations, M31, seed 20 | 92 | 78 | 644 | 0.034% |
| Eco-13, BabyBear | 138 | 57 | 960 | 0.609% |

The pair counts agree with `pairs_team_blocks`. Pair processing accounts for
the largest number of launches on each row. The fastest solve, Eco-13, pays
the highest share. Counting launches alone would put bilinear first.

## What the clocks say

The caller share sums the time to issue each spawn and receive its handle,
divided by solve wall. The helper clock runs from that same request until the
new thread enters its worker closure. These intervals overlap each other
and productive work. Even summing helper latencies gives just 0.16%, 0.10%
and 1.80% of call wall respectively. Adding them to caller time would count
the same intervals twice. Neither clock measures join overhead, time waiting
for later jobs, or the effect of processor frequency on serial stages.
The [workstation dispatch timings](worker-pool.md) include different work
on different hardware. Multiplying them by these counts would mix the two
experiments.

## Guards and the remaining decision

All four serial solves spawned zero helpers. Each eight-worker solve reproduced
the ordered basis digest of its serial control.

Eco-3 on BabyBear already fails the proposed small-input guard at eight
workers. The existing forced route creates one helper for prereduction and
two for final interreduction. The first site can spawn even when the job has
only one target. A new persistent team would need a separate small-work check
before construction. This result says nothing about which route an adaptive
call on that input would take.

The issue sets its 3% screen at **32 workers**. Repeat the census on the
bench host before building a pool. If that screen passes, start with pairs
and measure the complete call including joins. The
[Wiedemann crew](parked-wiedemann.md) parks threads over shared state of a
single type. A pair job borrows a different basis and syzygy snapshot each
block. Any adaptation must keep these borrows scoped and preserve panic
propagation. Adoption requires 1.03× on two rows and both guards.
