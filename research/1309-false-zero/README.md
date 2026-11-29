# #1309: false-zero fault injection

Evidence for [`docs/research/false-zero-bound.md`](../../docs/research/false-zero-bound.md) §6.

- `runs.jsonl`: one record per injected run (`"system"`), then one summary per system
  (`"summary"`). Written by `examples/false_zero_study.rs` at `2f135014` (tag `measured/1309-false-zero`; it builds on
  `428112d8`), macOS arm64, release profile with `lto=thin`, `codegen-units=16`. Every figure is a
  count. The seeds are fixed, so a rerun reproduces the file byte for byte.
- `summarize.py`: the §6 table and the cross-checks, which assert the invariants the note states.

Reproduce:

```
CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
  cargo run --release --features research-sigf4 --example false_zero_study \
  > research/1309-false-zero/runs.jsonl
python3 -I research/1309-false-zero/summarize.py research/1309-false-zero/runs.jsonl
```

The sweep takes a few minutes on a laptop, and it needs no bench host.
