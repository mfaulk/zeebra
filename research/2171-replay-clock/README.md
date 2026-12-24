# Replay clock, stream count and observer overhead (#2171)

Records for [the note](../../docs/research/2171-replay-clock.md), items 2
and 3 of #2171. Taken at `6dab83f8f9b3abc24aa40594a7542f16773c1011` on
2026-12-24 UTC: Apple M4 Pro, macOS 15.7.3 arm64, rustc 1.95.0, `--release`,
one worker, unpinned, with other builds running on the machine (load
average 9 to 18). These are development figures.

| File | What ran |
|---|---|
| `replay.txt.gz` | Seven rounds over the six [#1952 pins](../1952-signature-matrix/pins.txt). Each round captures the batch to a new file (`dump`), then starts a new process for `replay CASE FILE 5`. Default features. |
| `overhead.txt.gz` | `overhead CASE - ROUNDS` from a `--features research-sigf4` build: whole runs with no observer, an observer offering no sink, and a sink selecting no batch, in rotating order. `eco13-repeat` is a second session of the same command, taken straight after. |
| `summarize.py` | Prints the note's three tables from the two files, and fails if a count differs between rounds. |

```sh
cargo build --release --example signature_matrix
cargo build --release --features research-sigf4 --example signature_matrix   # for `overhead`
python3 -B research/2171-replay-clock/summarize.py
```

The commands and what each printed field means are in the
[guide](../../docs/guide/f4-matrix-files.md#signature-claim-matrices).
