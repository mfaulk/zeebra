# Symbolic preprocessing by round at 1 and 8 workers (#1960)

**Verdict:** pending. On the laptop at 8 workers the two terms the issue names are small: the commit is 0.4–2.2% of the stage and the rounds under the floor 0.0–1.3%, the team's scan is the largest term at 34–82%, and no one-thread term holds half; 16 and 32 workers on the bench host decide.

**Measured at:** `4bd232d1c8e6c4035d8a98d0aeb901308c3c924e` (tag
`measured/1960-symbolic-rounds`), 2026-12-24. Apple M4 Pro (10 performance and 4 efficiency
cores), 48 GiB, macOS 15.7.3 arm64, rustc 1.95.0, `--release`, feature
`research-symbolic-rounds`. **Development figures: unpinned, laptop, beside other sessions'
builds.** Eight workers are eight threads on ten performance cores. Counts are exact.
[Reproduction and records](../../research/1960-symbolic-rounds/README.md) and
[every table](../../research/1960-symbolic-rounds/tables.md).

This is step 1 of #1960, the count, on the laptop. It is not the build, and it is not the
issue's go rule, which is read at 32 workers on the bench host.

## 1. The question and the instrument

Symbolic preprocessing in the signature engine stops gaining past 8 workers: 2.16, 1.89 and
1.91 s at 8, 32 and 64 workers on dense MQ-14 ([`m41-c-stage-table.md`](m41-c-stage-table.md)).
The issue's hypothesis is that past 8 the stage is bounded by the calling thread's commit and
renumbering between rounds and by rounds under the 16,384-term floor, not by the lookups.

The existing instruments do not answer it. `research-team-idle` (#1953) gives the call's
thread-seconds by stage, with the scan, merge, fix, searches and ordering apart, but one figure a
call: it has no rounds, and allocation, the piece copy and the rounds under the floor are all
inside its `symbolic_rest`.

`research-symbolic-rounds` adds a clock (`sigf4::round_clock`, hooked through
`RoundClock` in `sigf4/recorder.rs`). The calling thread laps at every part of every round of
`Engine::symbolic_rounds` and `Team::read`, each lap charging the time since the one before, so
a batch's parts sum to its wall to the nanosecond. A scan and a fix also add every worker's time
inside the phase. `examples/signature_symbolic_rounds.rs` prints one line per round.

| Part | What the calling thread is doing |
|---|---|
| team scan | a piece's scan, from its start to the last helper's end |
| fix | writing the commit's answers into the scanned rows, on the team above 4,096 placeholders |
| commit | the lookups a scan deferred, on the shipped lookups, in row order |
| allocation | cutting a piece into chunks and allocating its rows' storage |
| piece copy | copying a piece's ids out of the basis |
| append | moving a piece's rows into the batch |
| serial rounds | a round built on the calling thread, and every round's sizing |
| searches | the reducer searches of the columns a round was first to hold |
| helpers | spawning the batch's helpers and joining them |
| column sort, renumber, column list | after the last round; the renumbering has a team of its own above 65,536 terms |

Everything but the scan and the fix is one thread at every worker count.

Rows, all at 2³¹ − 1 in graded reverse lexicographic order, the signature route forced with
the dispatcher's settings: `mq-full-12-s0` and `mq-full-14-s0` (dense MQ), Katsura-12 and -13,
and Eco-13, the issue's row with many small rounds. There is no MinRank row:
`benchmark_systems.rs` has no generator, and the issue's d = 3, q = 8 instance is bench-host
size.

The machine was never quiet, so each cell was attempted six times (MQ-14 once at one worker and
three times at eight) and is read from its attempt with the shortest call; every figure of a
cell is that one attempt's. The longest eight-worker call of a cell is up to 4.5× its shortest.

## 2. The count at 8 workers

Shares of the stage's wall.

| Row | Stage ms | Team scan | Commit | Serial rounds | Renumber | Allocation | Piece copy | Searches | Column sort | Rest | One thread |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| MQ-12 | 79.8 | 51.1% | 1.6% | 0.4% | 4.2% | 12.9% | 14.0% | 5.6% | 6.1% | 4.0% | 47.3% |
| MQ-14 | 1,221.1 | 81.6% | 0.4% | 0.0% | 3.6% | 1.0% | 8.4% | 2.4% | 1.8% | 0.8% | 18.1% |
| Katsura-12 | 176.1 | 48.0% | 1.4% | 0.8% | 3.1% | 8.1% | 12.8% | 11.6% | 10.2% | 4.1% | 50.2% |
| Katsura-13 | 650.6 | 57.8% | 1.1% | 0.2% | 2.9% | 6.8% | 11.1% | 10.2% | 6.9% | 3.0% | 40.3% |
| Eco-13 | 156.7 | 33.5% | 2.2% | 1.3% | 3.2% | 8.0% | 12.8% | 17.0% | 15.2% | 6.9% | 63.2% |

*Rest* is the fix, the append, the helpers and the column list. *One thread* is everything but
the scan and the fix.

- **The commit is 0.4–2.2% of the stage.** It is the lookups the scans deferred: 1.3 ms on
  MQ-12 and 7.3 ms on Katsura-13.
- **The rounds under the floor are 0.0–1.3%.** §3 counts them.
- **The renumbering is 2.9–4.2%.** The three terms the hypothesis names are together 4.1–6.7%.
- **The team's scan is the largest term on every row**, 34–82%. It is the only term a wider
  team shortens, with the fix.
- **No one-thread term holds half.** The largest is the piece copy on four rows (8.4–14.0%) and
  the searches on Eco-13 (17.0%). The one-thread total is 18–63%, spread over the piece copy,
  allocation, the searches and the column sort.

In milliseconds, with the one-worker split beside it:

| Row | Workers | Stage | Team scan | Fix | Commit | Allocation | Piece copy | Serial rounds | Searches | Column sort | Renumber |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| MQ-12 | 1 | 431.9 | — | — | — | — | — | 405.2 | 4.3 | 5.0 | 17.2 |
| MQ-12 | 8 | 79.8 | 40.8 | 1.3 | 1.3 | 10.3 | 11.2 | 0.3 | 4.5 | 4.9 | 3.4 |
| MQ-14 | 1 | 7,705.2 | — | — | — | — | — | 7,376.8 | 29.2 | 22.2 | 275.9 |
| MQ-14 | 8 | 1,221.1 | 996.2 | 3.3 | 5.2 | 11.6 | 103.0 | 0.5 | 29.4 | 22.1 | 44.0 |
| Katsura-12 | 1 | 876.6 | — | — | — | — | — | 808.1 | 20.0 | 17.7 | 30.0 |
| Katsura-12 | 8 | 176.1 | 84.5 | 3.2 | 2.4 | 14.3 | 22.5 | 1.4 | 20.5 | 17.9 | 5.5 |
| Katsura-13 | 1 | 4,008.9 | — | — | — | — | — | 3,761.1 | 67.5 | 45.9 | 132.1 |
| Katsura-13 | 8 | 650.6 | 376.4 | 11.8 | 7.3 | 44.6 | 72.0 | 1.1 | 66.5 | 44.6 | 19.1 |
| Eco-13 | 1 | 518.1 | — | — | — | — | — | 450.9 | 25.3 | 23.5 | 17.6 |
| Eco-13 | 8 | 156.7 | 52.5 | 5.1 | 3.5 | 12.5 | 20.0 | 2.0 | 26.7 | 23.8 | 5.0 |

At one worker every round is a serial round, so that column is all of the stage's lookups.

## 3. Rounds under the floor, exact

The rounds do not depend on the worker count, and the record asserts it: every attempt of a row,
at 1 and at 8 workers, has the same rows, terms and columns in every round of every batch.

| Row | Batches | Rounds | Under the floor | Their terms | Share of all terms | Their columns | Their lookups at 8, ms | Their searches at 8, ms |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| MQ-12 | 12 | 34 | 6 | 25,359 | 0.04% | 545 | 0.2 | 0.0 |
| MQ-14 | 14 | 39 | 4 | 9,507 | 0.00% | 510 | 0.1 | 0.0 |
| Katsura-12 | 15 | 75 | 27 | 108,649 | 0.10% | 8,313 | 1.1 | 0.4 |
| Katsura-13 | 15 | 75 | 18 | 42,858 | 0.01% | 1,498 | 0.4 | 0.1 |
| Eco-13 | 27 | 154 | 51 | 154,917 | 0.26% | 14,476 | 1.6 | 1.2 |

A third of Eco-13's rounds are under the floor, and they hold a quarter of a percent of its
terms and 1.6 ms of a 157 ms stage. A round under the floor costs 23–40 µs. Lowering the floor
or batching these rounds has at most that to gain on these rows. Every round at or above the
floor was read by the team: no row has a wide round with a row that is not id-backed.

## 4. From 1 to 8 workers, by term

| Row | Shipped stage, plain | Armed stage | Lookups of the rounds the team reads | Searches | Column sort | Renumber |
|---|--:|--:|--:|--:|--:|--:|
| MQ-12 | 325.2 → 79.0 ms (4.12×) | 5.41× | 405.0 → 66.7 ms (6.07×) | 0.96× | 1.02× | 5.09× |
| MQ-14 | 5,781.3 → 1,294.6 ms (4.47×) | 6.31× | 7,376.7 → 1,124.2 ms (6.56×) | 0.99× | 1.00× | 6.26× |
| Katsura-12 | 687.7 → 178.8 ms (3.85×) | 4.98× | 807.2 → 130.2 ms (6.20×) | 0.98× | 0.99× | 5.42× |
| Katsura-13 | 3,043.4 → 658.4 ms (4.62×) | 6.16× | 3,761.0 → 518.0 ms (7.26×) | 1.02× | 1.03× | 6.91× |
| Eco-13 | 409.0 → 154.3 ms (2.65×) | 3.31× | 449.4 → 98.8 ms (4.55×) | 0.95× | 0.99× | 3.52× |

The lookups at 8 are the scan, commit, fix, allocation, piece copy, append and the helpers. The
searches and the column sort do not move, as one thread should not. The rounds under the floor
take the same time at both counts (0.92–0.95×).

**The one-worker split overstates the shipped stage.** Armed, a one-worker run takes the round
loop with every round on the shipped lookups, because the shipped one-worker stage is a
first-in first-out closure with no rounds to clock. That loop's stage is 1.27–1.33× the shipped
closure's on every row (432.0 against 325.2 ms on MQ-12). The clocks are not the cause: a
one-worker round has three laps. The cause was not attributed. So the first column is the speedup of the
shipped stage, and the per-term columns are against the round loop. At 8 workers the armed
stage is 0.94–1.02× the plain one: the instrument does not move the 8-worker figures.

**Inside the scan** the eight workers are busy 85–89% of the scan's wall: 280.7 thread-ms over
40.8 ms on MQ-12, 6,816.5 over 996.2 ms on MQ-14. The scan's thread-seconds are 0.69–0.92 of
the one-worker round loop's lookups of the same rounds, so the readers show no contention at 8
on this machine.

## 5. What this predicts for 32 workers

**A prediction from laptop figures, not a measurement.** Keep every one-thread term at its
8-worker wall and spread the scan's 8-worker thread-seconds over the wider team without loss.
Both assumptions favour the wider team, so the ratio is a floor.

| Row | Stage at 16 ÷ at 8 | Stage at 32 ÷ at 8 | Largest term at 32 | Largest one-thread term at 32 |
|---|--:|--:|---|---|
| MQ-12 | 0.71 | 0.60 | piece copy 23.4% | piece copy 23.4% |
| MQ-14 | 0.53 | 0.36 | team scan 48.6% | piece copy 23.5% |
| Katsura-12 | 0.73 | 0.63 | piece copy 20.4% | piece copy 20.4% |
| Katsura-13 | 0.68 | 0.55 | team scan 23.3% | piece copy 20.1% |
| Eco-13 | 0.81 | 0.74 | searches 23.1% | searches 23.1% |

- Under this model no term holds half of the stage at 32 on any row, so the go rule ("one term
  holds half of the stage at 32") would not be met and the issue's instruction would be to
  record the split and stop.
- The bench host's MQ-14 stage falls only to 0.88 of its 8-worker time at 32 (1.89 against
  2.16 s). The model's floor for the laptop's MQ-14 is 0.36. If the bench host's one-thread
  terms have the laptop's shares, the difference is the scan itself failing to scale there, and
  neither of the issue's two builds touches the scan. The bench-host count has to show the
  scan's thread-seconds at 8, 16 and 32 to say so; this note cannot.

## 6. Which build

Neither, on the laptop count.

- **A partitioned commit** addresses a term of 0.4–2.2%.
- **A lower floor with batched small rounds** addresses a term of 0.0–1.3%.

If a one-thread term is to be removed, the count points at the **piece copy** (8.4–14.0% at 8,
about a fifth at 32 under §5's model), then allocation (1.0–12.9%), the searches (2.4–17.0%) and
the column sort (1.8–15.2%). The piece copy exists so that nothing borrowed from the basis
crosses a thread (`symbolic_team.rs`): the calling thread copies each piece's ids, up to 2²⁰
terms, before its scan. The searches stay on the calling thread by design (#1669). None of
these is a build the issue proposes, and none is proposed here before the bench-host count.

## 7. Limits

- Laptop, unpinned, never quiet: shares inside one attempt are firmer than any absolute time.
- 8 workers only. Nothing here is a 16- or 32-worker read, and the M4's memory system is not
  the bench host's.
- 2³¹ − 1 only. M41's MQ-14 row is at BabyBear.
- No MinRank row.
- MQ-14 has one attempt at one worker.
- The one-worker split is of the round loop, 1.27–1.33× the shipped stage (§4).
- A worker's time inside a scan is wall time: a descheduled worker counts as busy.

## 8. What remains

The bench-host stage, at the tag or later, with the instrument still in the tree:

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1960 RUSTC_WRAPPER=""
tools/bench-job quiet-needed          # exit 1: no publication job a build would hold
tools/bench-job build-lock -- cargo build --release \
    --features research-symbolic-rounds --example signature_symbolic_rounds
driver="$CARGO_TARGET_DIR/release/examples/signature_symbolic_rounds"
study=research/1960-symbolic-rounds
tools/bench-reserve.sh reserve        # CCDs 1-2: CPUs 8-23
for row in mq-full-14 katsura-13 eco-13; do
    for rep in 1 2 3; do
        tools/bench-reserve.sh run zb-1960 8-15 python3 "$study/collect.py" "$driver" \
            "$row/8/plain/$rep" "$row/8/armed/$rep" >> /buildcache/zb-1960-runs.jsonl
        tools/bench-reserve.sh run zb-1960 8-23 python3 "$study/collect.py" "$driver" \
            "$row/16/plain/$rep" "$row/16/armed/$rep" >> /buildcache/zb-1960-runs.jsonl
    done
done
tools/bench-reserve.sh release
python3 "$study/summarize.py" /buildcache/zb-1960-runs.jsonl
```

These commands were not run: they follow `docs/guide/benchmarking.md`, *Reserved CCDs*.
32 workers take four CCDs, which is a whole-box session: it runs only inside a window the owner
declares (`tools/bench-job window declare`, `docs/guide/benchmarking.md`, *Whole-box sessions*),
as a `bench-job` manifest whose arm is the same command line with `--workers 32` and whose run
keys come from `tools/bench_placement.py plan --workers 8,16,32`. That manifest is not written
here.

Before those reads:

1. Add the issue's two fixtures to the driver, which has neither: MQ-14 at BabyBear (M41's row)
   and MinRank d = 3, q = 8 at GF(32003), read from the gamba fixture as
   `examples/signature_matrix.rs` reads it.
2. `summarize.py` compares the lowest worker count of a record with the highest; give it 8 and
   16, then 8 and 32.

What the bench host has to settle: the share of each term at 32, and whether the scan's
thread-seconds grow from 8 to 32. Then the go rule.

The instrument (`research-symbolic-rounds`, `sigf4::round_clock`, the `RoundClock` hook and
`examples/signature_symbolic_rounds.rs`) stays until #1960 closes, and leaves with the pull
request that closes it. It was first carried by `4bd232d1`.
