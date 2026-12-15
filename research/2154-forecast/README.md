# Conversion forecast at D = 117,649 (#2154)

[Findings](../../docs/research/quotient-117649-forecast.md).

- `probe.rs` computes the Goldilocks Poseidon2 R_F = 2 graded basis (R_P = 2 or 3) and converts
  it twice, with the forward and the moment certificate, recording the basis heap, each
  conversion's heap peak above it and the conversion counters. `input.py` turns a generated
  catalog row into the probe's system.
- `point_operator_scaling_timing`, an ignored test in `src/grobner/fglm/multiplication.rs`, times
  the transpose, forward and eight-vector block products of a synthetic operator shaped like
  R_P = 3's (1,610 dense columns at D = 16,807) and the forecast R_P = 4 (10,047 at 117,649).
- `model.py` reads `runs.jsonl`, `timing.csv` and archived bench-host counters (named in the
  file) and prints the note's tables.

Reproduce from the repository root (about 25 minutes and 10 GiB on the bench host):

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-2154
bash research/2154-forecast/run.sh /buildcache/cargo-target/zeebra-2154/study-new
cp /buildcache/cargo-target/zeebra-2154/study-new/{runs.jsonl,timing.csv} research/2154-forecast/
python3 -B research/2154-forecast/model.py
```

The committed records were taken with `TEAMS=1,8,16,32` and `ZB_2154_REPS=3` beside other
sessions (load average 66–112 of 128 threads): development figures, not pinned.
