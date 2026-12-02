# #1342: the library's peak with the basis returned as a column basis

Evidence for [`docs/research/m37-output-type.md`](../../docs/research/m37-output-type.md).

**Measured at:** `ced92a57` (tag `measured/1342-output-type`), `examples/m34_matrix.rs` built with
`--release`, plain for the `adaptive` arms and with `--features research-sigf4` for the `sig`
arms. Development mode: one process on CPU 50 of the bench host, no reservation, 2026-12-02.

## Files

| File | What it is |
|---|---|
| `read.py` | `run`: 108 attempts, 6 rows × 6 arms × 3 repetitions. `tables`: the note's tables |
| `records/read.jsonl.gz` | One line per attempt: row, field, arm, repetition, digest, `call_ns`, `call_peak_rss_bytes` |
| `tables.md` | `read.py tables` over the records |

The arms are `adaptive` and `sig`, each with and without `--column-basis`, and `sig --id-terms`
with and without it. The Z0 column in the tables is copied from
`docs/research/m37-z0-scores.md` §4.

## Reproduce

The inputs are #1424's (`research/m37-scoreboard/m37_scoreboard.py inputs`): one
`<field>/<row>/record.json` per row. Pick an unreserved CPU from `Cpus_allowed_list` first.

```bash
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1342 RUSTC_WRAPPER=""
mkdir -p $CARGO_TARGET_DIR/bin
cargo build --release -j24 --example m34_matrix
cp $CARGO_TARGET_DIR/release/examples/m34_matrix $CARGO_TARGET_DIR/bin/m34_matrix-plain
cargo build --release -j24 --features research-sigf4 --example m34_matrix
cp $CARGO_TARGET_DIR/release/examples/m34_matrix $CARGO_TARGET_DIR/bin/m34_matrix-research
python3 research/1342-output-type/read.py run --cpu 50 --out read.jsonl \
  --plain $CARGO_TARGET_DIR/bin/m34_matrix-plain \
  --research $CARGO_TARGET_DIR/bin/m34_matrix-research \
  --inputs /buildcache/cargo-target/zeebra-1424/inputs
gzip -9 -n -c read.jsonl > research/1342-output-type/records/read.jsonl.gz
python3 research/1342-output-type/read.py tables research/1342-output-type/records/read.jsonl.gz \
  > research/1342-output-type/tables.md
```

`tables` asserts that every attempt completed and that each row has one digest across its arms.
