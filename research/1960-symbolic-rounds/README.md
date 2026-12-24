# Symbolic preprocessing by round (#1960)

**Measured at:** `4bd232d1c8e6c4035d8a98d0aeb901308c3c924e` (tag
`measured/1960-symbolic-rounds`), 2026-12-24. Apple M4 Pro (10 performance and 4 efficiency
cores), 48 GiB, macOS 15.7.3 arm64, rustc 1.95.0, `--release` (no LTO override), feature
`research-symbolic-rounds`. **Development figures: unpinned laptop processes, beside other
sessions' builds** (the one-minute load average before each attempt is in the record: 4.5 to
25).
[Finding](../../docs/research/1960-symbolic-rounds.md) · [Tables](tables.md)

This is the laptop stage's count, step 1 of #1960. The bench host's 16 and 32 workers are not
read here.

## What ran

`examples/signature_symbolic_rounds.rs`: the signature engine through `sig_f4_reported` with
the dispatcher's settings for the route (default tuning, the parallel cascade above one worker),
graded reverse lexicographic order, at 2³¹ − 1 (`Mersenne31`), with `sigf4::round_clock`
armed. One fresh process per attempt, never two at once.

| Row | Input | Attempts a cell |
|---|---|---|
| `mq-full-12` | `examples/m33_qualify.rs`'s `full_mq::<12>` at seed 0 (`mq-full-12-s0`) | 6 |
| `mq-full-14` | the same at 14 variables (`mq-full-14-s0`) | 1 at one worker, 3 at eight |
| `katsura-12`, `katsura-13` | `benchmark_systems::katsura` in 13 and 14 variables | 6 |
| `eco-13` | `benchmark_systems::eco` in 13 variables | 6 |

Each cell is run at 1 and 8 workers, **plain** (unarmed: the shipped stage, whose only clock is
the engine's `symbolic`) and **armed**. Armed at one worker, the stage takes the round loop with
every round built by the shipped lookups, so that one worker has rounds to clock; the plain run
beside it is the shipped serial closure, and `tables.md` §1 holds the two against each other.

**The machine was never quiet**: another session's `rustc` and measurements ran throughout, and
the first pass's eight-worker calls range up to 4.5× their shortest. So the record has two
passes of three repetitions (repetitions 1 to 3, then 4 to 6; `mq-full-14` once, then twice more
at eight workers), and `summarize.py` reads each cell from its attempt with the shortest call,
taking every figure of the cell from that one attempt. `tables.md` §1 shows the longest call
beside it. All 104 attempts are in the record.

No MinRank row: `benchmark_systems.rs` has no MinRank generator, and the issue's
`gamba-minrank_d_3_p_2_q_8_r_2-15` is bench-host size. It is left to the bench-host stage.

## Reproduce

From the measured commit, with a target directory outside the checkout:

```sh
set -eu
export CARGO_TARGET_DIR="$(mktemp -d)" RUSTC_WRAPPER=""
cargo build --release --features research-symbolic-rounds --example signature_symbolic_rounds
study="$PWD/research/1960-symbolic-rounds"
driver="$CARGO_TARGET_DIR/release/examples/signature_symbolic_rounds"
{
    bash "$study/run.sh" "$driver"
    ROWS=mq-full-14 REPS=1 bash "$study/run.sh" "$driver"
    FIRST=4 bash "$study/run.sh" "$driver"
    ROWS=mq-full-14 FIRST=2 REPS=2 WORKERS=8 bash "$study/run.sh" "$driver"
} > "$CARGO_TARGET_DIR/runs.jsonl"
gzip -nc "$CARGO_TARGET_DIR/runs.jsonl" > "$CARGO_TARGET_DIR/runs.jsonl.gz"
python3 "$study/summarize.py" "$CARGO_TARGET_DIR/runs.jsonl.gz"
```

Check the committed record with `python3 summarize.py | diff - tables.md`.

## Files

- `run.sh`, `collect.py`: the campaign. `collect.py` runs one attempt under `/usr/bin/time` and
  prints one JSON line for it.
- `runs.jsonl.gz`: the record, one line per attempt. The driver's summary (`call_ns`, the
  engine's `symbolic_ns`, the armed stage's `stage_ns`, `parts_ns` and `team_ns` by part,
  `classes`, input and basis digests), `batch_records` with each batch's `wall_ns`, `tail_ns` and
  `rounds`, and `binary`, `peak_bytes`, `load_before`, `repetition`. Times are nanoseconds.
- `summarize.py`: validates the record and prints `tables.md`.

A round's `ns` is the calling thread's wall by part; with its batch's `tail_ns` it sums to the
batch's `wall_ns` to the nanosecond, which `summarize.py` asserts. `team_ns` is every worker's
time inside a scan or a fix, the calling thread's included. The parts are documented on
`RoundPart` in `src/grobner/sigf4/recorder.rs`.

`summarize.py` also asserts what is exact: one binary; one input digest and one basis digest per
row over every attempt; the same batches and reducer rows; the same rounds (rows, terms and
columns of every round of every batch) over every armed attempt at both worker counts; a round
is under the floor exactly when it has fewer than 16,384 terms; at eight workers a round is read
by the team exactly when it is not under the floor (no row here has an unreadable round that
wide).
