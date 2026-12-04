# #1608, M39 package U: the flat row buffer at 2³¹ − 1, first read

The note is [`docs/research/m39-u-flat-reuse.md`](../../docs/research/m39-u-flat-reuse.md); its
header names the commits, builds, mode and machine.

| File | What |
|---|---|
| `read.py` | `manifest` writes the `bench-job` manifest, `extract` the records from the job's journal, `tables` every table and rule. Its docstring holds the rules, fixed before the job was submitted |
| `manifest.json` | The manifest of job `319b56084eea`, as submitted |
| `records.jsonl.gz` | One line per attempt: arm, row, repetition, call time, digest, counters, buffer totals, peak RSS, clock, flags |
| `tables.md` | `read.py tables`, generated: unflagged attempts only, as the rules read them |
| `tables-all-attempts.md` | `read.py tables --flagged`: the void session with every attempt timed, for comparison only |

## Reproducing

The tables, from the committed records:

```sh
python3 research/1608-m39-u/read.py tables research/1608-m39-u/records.jsonl.gz
python3 research/1608-m39-u/read.py tables --flagged research/1608-m39-u/records.jsonl.gz
```

The session. Z0 is package A's binary (`/buildcache/cargo-target/zb-m39/z0/m34_matrix`, built from
`6cf14a21` with no features; its `BUILD.txt` has the recipe). The inputs are #1549's saved
requests at 2³¹ − 1, `m31/<row>/record.json`.

```sh
B=/buildcache/cargo-target/zb-m39/1608; C=9ff0f2882bcf42c4083c0b6a6af3bb5fd5b1cdca
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR=/buildcache/cargo-target/zeebra-1608/tmp
mkdir -p $B/src $B/bin $TMPDIR
git archive -o $B/src.tar $C && tar -xf $B/src.tar -C $B/src
(cd $B/src && CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1608/target \
  cargo build -j24 --release --locked --features research-adjacent --example m34_matrix)
cp /buildcache/cargo-target/zeebra-1608/target/release/examples/m34_matrix $B/bin/m34_matrix-adjacent
cp /buildcache/cargo-target/zb-m39/z0/m34_matrix $B/bin/m34_matrix-z0   # check it against SHA256SUMS
cp -r /buildcache/cargo-target/zeebra-1605/inputs/m31 $B/inputs/
python3 research/1608-m39-u/read.py manifest --inputs $B/inputs \
  --agent "$(scripts/agent/zb-claim.sh id)" \
  --z0 6cf14a21fa133651f8c22427ee98c29f25cac1fd=$B/bin/m34_matrix-z0 \
  --bin $C=$B/bin/m34_matrix-adjacent > manifest.json
tools/bench-job submit --unattended manifest.json     # the drain service runs it, reserved
python3 research/1608-m39-u/read.py extract /buildcache/bench-jobs/<job> \
  research/1608-m39-u/records.jsonl.gz
```

The harness flag's test: `cargo test --release --features research-adjacent --example m34_matrix
adjacent_flat`.
