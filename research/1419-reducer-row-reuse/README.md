# #1419 adjacent-batch reducer-row reuse census (conventional F4)

**Measured at:** `a7c50bba` (on `0760db62`; the same example is `0713b5a8` after a rebase onto `4b7e7fc8`), `examples/reducer_row_reuse_census.rs` (binary sha256 prefix
`438f75bd0dc8f7c8`), release with thin LTO and 16 codegen units, rustc 1.95.0, Apple M4 Pro laptop,
one worker, unpinned, one process at a time. Report:
[`docs/research/conventional-reducer-row-reuse.md`](../../docs/research/conventional-reducer-row-reuse.md).

The rows are the M36 panel's (`research/1333-m36-panel`). The catalog is rebuilt, not committed. The
one read here has sha256 `1159f438…be31861`, the `catalog_sha256` in
`research/1333-m36-panel/catalog-digests.json`.

```sh
cargo build --release --example reducer_row_reuse_census
for id in eco-12 gen-chandrasekhar-h-11 katsura-12 mq-full-11-s0; do
  for f in m31 goldilocks; do
    target/release/examples/reducer_row_reuse_census --catalog catalog.json \
      --id "$id@$f" --model --batches
  done
done > census.jsonl
```

`census.jsonl` holds eight runs in that order. Each run is its per-batch lines (`"batch": k`)
followed by one summary line, which carries `id`. Every count is deterministic and is identical at
2³¹ − 1 and Goldilocks. The `model_*_ns`, `symbolic_ns` and other `_ns` fields are unpinned
development times.
