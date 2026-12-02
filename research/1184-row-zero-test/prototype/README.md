# #1184 item 2: the sketch zero test's prototype, development read

Records behind [`docs/research/m37-row-zero-test.md`](../../../docs/research/m37-row-zero-test.md).
The count that earned the prototype is one directory up.

| File | What |
|---|---|
| `read.py` | The read: one fresh pinned `m34_matrix` process an attempt, both arms a round, order alternating |
| `summarize.py` | The note's tables from the records |
| `pilot.jsonl` | One round on three rows, taken before the gate was written down. Not part of the read |
| `read1-w1.jsonl` | Read 1, one worker, 5 rounds, at `64255dc3`: the first build. Failed the gate |
| `read2-w1.jsonl` | Read 2, one worker, 5 rounds, at `76bfec67`: after the one corrective iteration |
| `read2-w16.jsonl` | Read 2's build at 16 workers, 3 rounds |
| `tables.md` | `summarize.py` over the three reads |

Every record names its commit, argv, CPU list and the 1-minute load before the attempt.

## Reproduce

```bash
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1184 RUSTC_WRAPPER=""
cargo build --release -j24 --features research-sigf4 --example m34_matrix
B=$CARGO_TARGET_DIR/release/examples/m34_matrix
I=/buildcache/cargo-target/zeebra-1424/inputs      # the M37 scoreboard's input tree
python3 research/1184-row-zero-test/prototype/read.py --bin $B --inputs $I \
    --cpus 40 --workers 1 --rounds 5 --out read-w1.jsonl
python3 research/1184-row-zero-test/prototype/read.py --bin $B --inputs $I \
    --cpus 32-47 --workers 16 --rounds 3 --out read-w16.jsonl
python3 research/1184-row-zero-test/prototype/summarize.py read-w1.jsonl read-w16.jsonl
```

The arms are `--engine sig` and `--engine sig-mc --seed <round + 1>`, both with
`--workers N --wall-s 3600 --stages`. Development mode: no reservation was held and other sessions
were building, so read the ratios and not the absolute times.
