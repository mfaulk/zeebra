# #1973: elimination by term from 1 to 8 workers against grobx, laptop stage

The note is
[`docs/research/1973-elimination-scaling.md`](../../docs/research/1973-elimination-scaling.md).
This directory holds the laptop's development run and the script that plans the read and renders
its tables. The pinned read (planted MQ-20 and dense MQ-14 on one CCD and on two) is the bench
host's and has not run.

**Measured at:** Zeebra `66f5eefd` (tag `measured/1973-elimination-scaling`), 2026-12-24. Every
binary was built from one `git archive` of that commit, outside the checkout, with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked` (rustc 1.95.0; `release` is
thin LTO and 16 codegen units). grobx 0.202.2 `4062aef6` runs through
`tools/external/grobx-driver` at that commit, built with `--release` under its pinned rustc
1.99.1. Apple M4 Pro (10 performance and 4 efficiency cores, 48 GB), macOS 15.7.3 arm64.
**Development figures:** direct invocation, unpinned, on a machine other sessions were building
on; the one-minute load at an attempt's start was 2.9–10.8, part of it this run's own previous
attempt. An 8-worker attempt has 8 threads on 10 performance cores beside that load.

Everything a run needs is #1970's harness
([`../1970-31bit-reattribution/`](../1970-31bit-reattribution/README.md)): its `manifest.py`
writes the inputs and the manifest and validates it, its `run.py` runs it on macOS, and its
`tables.py extract` reads a bench-job journal into records. Only `scaling.py` is new.

| File | What |
|---|---|
| `scaling.py` | `plan` is #1970's `manifest.py` job with this study's rows, 2³¹ − 1 and the ladder 1, 2, 4, 8, for a placement (`laptop`, `one-ccd`, `two-ccd`); `tables` renders `tables.md`; `--self-test` |
| `records.jsonl.gz` | the laptop run's 91 attempts, one line each: cell, call time, digest, the whole Zeebra reply or grobx's statistics and round report, the load, and whether a compiler ran beside it |
| `tables.md` | `scaling.py tables records.jsonl.gz` |

## Arms and rows

Three repetitions a cell, arm order rotated one place per repetition, at 1, 2, 4 and 8 workers.
The arms are #1970's.

| Arm | Command | Workers |
|---|---|---|
| `zeebra-exact` | `m34_matrix --engine adaptive`: the scored dispatcher | 1, 2, 4, 8 |
| `zeebra-sig` | `--engine sig --stages`: the signature route forced, with its clocks and counts | 1, 2, 4, 8 |
| `zeebra-team` | the `research-team-idle` build, `--engine sig --stages --team-idle`: thread-seconds by stage | 2, 4, 8 |
| `grobx-exact-tN` | `grobx-driver`, `exact_reduction`, digest only, N threads | 1, 2, 4, 8 |

| | Rows, all at 2³¹ − 1 |
|---|---|
| Ran | planted MQ-16 (`mq-dense-16-s16`, the issue's laptop row) and planted MQ-20 (`mq-dense-20-s20`): 90 cells, every one with a result |
| Not run | dense MQ-14 (`mq-full-14-s0`) and both rows on one CCD and on two: the bench host's |

## The compiler rule

The run used `run.py --no-compiler --passes 4`, added to #1970's runner for this study: an
attempt waits while a `rustc` of any session is running, and an attempt beside which one ran is
recorded flagged, dropped by the tables, and tried again.

- **A first start is not in the records.** It ran without the rule while another session's
  build held ten cores; grobx's one-worker attempt on planted MQ-20 took 114 s against 76 s. It
  was stopped after 49 attempts and the whole plan was run again from an empty journal.
- **One attempt is flagged** (planted MQ-20, the dispatcher, one worker, repetition 0), under the
  rule as first written: a compiler seen at any look. The first 17 records (planted MQ-16's
  first repetition, that attempt and one more of planted MQ-20) ran under it. The rule was then
  relaxed to "at 5% or more of the attempt's looks", and no later attempt saw a compiler at all:
  `compiler_share` is 0 on every record that has the field, so the relaxation changed no sample.
- Two attempts waited for a compiler before starting, 9 minutes together.

## Binaries of this run

| Binary | SHA-256 |
|---|---|
| `m34_matrix`, `research-sigf4` | `a676eca4508edd3697e5a59944acc6592a88a6cb73b3958056e066064d13699d` |
| `m34_matrix`, `research-team-idle` | `3a3da3db15a60a0b440aedbe02ad98b3ed3ef62c1c95563b9ca2004d4f3146a5` |
| `grobx-driver` 0.202.2, driver build `86c5b4c18715…` | `086d1124ec45869cb5acd873eb520546ff9b66b2ae0e4a3788f91ae88a266872` |
| `sig_f4_study` (generator) | `37d898cb3abdd69e250616b3325b9648fbe75c38eaf6eb801a39c7c11ce96bf7` |

## Reproducing the tables

```sh
python3 research/1973-elimination-scaling/scaling.py tables \
    research/1973-elimination-scaling/records.jsonl.gz | diff - research/1973-elimination-scaling/tables.md
```

`tools/ci-research.sh default` runs that and `scaling.py --self-test`.

## The laptop run

```sh
C=66f5eefdebfe3cbbf329aaeb03d1db6275f1caac
S=<scratch>; mkdir -p "$S/src" "$S/bin/sig" "$S/bin/team"
git archive -o "$S/src.tar" "$C"; tar -xf "$S/src.tar" -C "$S/src"
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
(cd "$S/src" && CARGO_TARGET_DIR=$S/target/sig cargo build --release --locked \
    --features research-sigf4 --example m34_matrix --example sig_f4_study --example m33_qualify)
(cd "$S/src" && CARGO_TARGET_DIR=$S/target/team cargo build --release --locked \
    --features research-team-idle --example m34_matrix)
(cd "$S/src/tools/external/grobx-driver" && CARGO_TARGET_DIR=$S/target/grobx cargo build --release --locked)
# copy the examples to $S/bin/sig, the team build's m34_matrix to $S/bin/team, the driver to $S/bin
python3 research/1973-elimination-scaling/scaling.py plan --placement laptop --mode dev --wall-s 900 \
    --bin "$S/bin/sig" --matrix "$S/bin/sig/m34_matrix" --team "$S/bin/team/m34_matrix" \
    --grobx "$S/bin/grobx-driver" --inputs "$S/inputs" --commit "$C" --agent <id> > "$S/laptop.json"
python3 research/1970-31bit-reattribution/manifest.py check "$S/laptop.json"
python3 research/1970-31bit-reattribution/run.py "$S/laptop.json" "$S/run" --no-compiler --passes 4
gzip -n -c "$S/run/attempts.jsonl" > research/1973-elimination-scaling/records.jsonl.gz
```

The three builds took 14, 13 and 1 minutes beside another session's; the run took about 35
minutes once no compiler was running. Nothing was killed at the wall or the resident limit.

## The bench-host read

Not run. The commands are in the note's *What remains*. `scaling.py plan --placement one-ccd`
and `--placement two-ccd --workers 2`, `4` and `8` were run on the laptop with the laptop's
binaries and each passed `manifest.py check` in publication mode: 2 instances, 90 attempts on
one CCD and 24 a count on two.
