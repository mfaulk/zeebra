# #1608, M39 package U: the flat row buffer at 2³¹ − 1

The note is [`docs/research/m39-u-flat-reuse.md`](../../docs/research/m39-u-flat-reuse.md); its
header names the commits, builds, mode and machine.

| File | What |
|---|---|
| `read.py` | `manifest` writes the `bench-job` manifest, `extract` the records from the job's journal, `tables` every table and rule. Its docstring holds the rules, fixed before the job was submitted |
| `manifest-reread.json` | The manifest of job `d9a4df80785a`, the re-read at `0f9c2e28`, as submitted |
| `records-reread.jsonl.gz` | The re-read, one line per attempt: arm, row, repetition, call time, digest, counters, buffer totals, peak RSS, clock, flags |
| `tables-reread.md` | `read.py tables` on the re-read: the session the verdicts stand on |
| `manifest.json`, `records.jsonl.gz` | The first session, job `319b56084eea` at `9ff0f288`: void |
| `tables.md` | `read.py tables` on the void session: unflagged attempts only |
| `tables-all-attempts.md` | `read.py tables --flagged`: the void session with every attempt timed, for comparison only |

## Reproducing

The tables, from the committed records:

```sh
python3 research/1608-m39-u/read.py tables research/1608-m39-u/records-reread.jsonl.gz
python3 research/1608-m39-u/read.py tables research/1608-m39-u/records.jsonl.gz
python3 research/1608-m39-u/read.py tables --flagged research/1608-m39-u/records.jsonl.gz
```

The sessions. The first is as below with `C=9ff0f288…` and the manifest's defaults. The re-read
is `C=0f9c2e2853304ff1098622363f57fed0389acfe7` and

```sh
python3 research/1608-m39-u/read.py manifest … --mode publication --mode-wait 600 \
  --job 1608-reread --z0-rows katsura-12 eco-12 mq-full-11-s0 \
  --aa-rows gen-chandrasekhar-h-11 mq-full-11-s0 > manifest-reread.json
```

Z0 is package A's binary (`/buildcache/cargo-target/zb-m39/z0/m34_matrix`, built from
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

Tests: `cargo test --release --features research-adjacent --lib --example m34_matrix --
adjacent table::tests id_terms`.

## Stage 2: the switch (`SigF4Options::row_reuse`), its off-arm read and the pinned read

`pinned.py` holds both reads' arms, rows and rules. The measured binaries are the switch commit
built twice from `git archive`, with no features (`-plain`, the off arm) and with
`--features research-sigf4` (`-sig`, the candidate arms); Z0 is package A's binary as above.

```sh
B=/buildcache/cargo-target/zb-m39/1608; C=<switch commit>
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR=/buildcache/cargo-target/zeebra-1608/tmp
git archive -o $B/src-$C.tar $C && mkdir -p $B/src-$C && tar -xf $B/src-$C.tar -C $B/src-$C
(cd $B/src-$C && CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1608/target-$C-plain \
  cargo build -j24 --release --locked --example m34_matrix)
(cd $B/src-$C && CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1608/target-$C-sig \
  cargo build -j24 --release --locked --features research-sigf4 --example m34_matrix)
Z0=6cf14a21fa133651f8c22427ee98c29f25cac1fd=$B/bin/m34_matrix-z0
python3 research/1608-m39-u/pinned.py manifest offarm --agent "$(scripts/agent/zb-claim.sh id)" \
  --inputs /buildcache/cargo-target/zeebra-1573/inputs --z0 $Z0 \
  --plain $C=$B/bin/m34_matrix-$C-plain --repetitions 11 > manifest-offarm.json
python3 research/1608-m39-u/pinned.py manifest pinned --agent "$(scripts/agent/zb-claim.sh id)" \
  --inputs /buildcache/cargo-target/zeebra-1605/inputs --z0 $Z0 \
  --sig $C=$B/bin/m34_matrix-$C-sig --repetitions 13 > manifest-pinned.json
tools/bench-job submit --unattended manifest-offarm.json    # likewise manifest-pinned.json
python3 research/1608-m39-u/pinned.py extract /buildcache/bench-jobs/<job> records-offarm.jsonl.gz
python3 research/1608-m39-u/pinned.py tables offarm records-offarm.jsonl.gz > tables-offarm.md
```

`rss.sh` is the memory count that preceded the bench time: each arm of the pinned read once a
row, pinned to one CPU outside the bench CCDs, reading `call_peak_rss_bytes`.

Tests: `cargo test --release --features research-sigf4 --lib --example m34_matrix -- row_reuse`.
