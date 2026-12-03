# #1075 hit-rate gate on the flat adjacent-round buffer

**Measured at:** `bfb5fbc3` (tag `measured/1075-flat-gated`), binary `--features research-adjacent`
(sha256 prefix `f331cded4c1637e5`), `examples/reuse_census.rs`, the release profile (thin LTO, 16
codegen units), 2026-12-03, on a 14-core macOS/arm64 laptop: one worker, unpinned, one process at a
time, at a load average of 4–10. Development figures only: peak RSS is not recorded (macOS).
Report: [`docs/research/adjacent-round-reuse-census.md`](../../docs/research/adjacent-round-reuse-census.md) §7.

Build (private target, `RUSTC_WRAPPER=""`):

```sh
cargo build --release --features research-adjacent --example reuse_census
```

| File | What it is | Reproduce |
|---|---|---|
| `rows.txt` | #1232's eleven rows, unchanged | |
| `run.sh` | each row in `--adjacent off`, `flat` and `flat-gated`, fresh processes, serial, arm order rotated per repetition | `run.sh <binary> rows.txt <out.jsonl> 9` |
| `runs.jsonl.gz` | the 297 records at `bfb5fbc3`; every buffered arm carries its per-batch counters, `kept` included, under `adjacent` | `gzip -9 <out.jsonl>` |
| `summarize.py` | the census table, the paired ratios and the decision; its docstring fixes the decision rules | `python3 summarize.py runs.jsonl.gz > tables.md` |
| `tables.md` | its output | |
| `runs-81ed1c8f-void.jsonl.gz`, `tables-81ed1c8f-void.md` | the first campaign, at `81ed1c8f`: **void**. There the buffered arms built every row through a per-row vector of products that the shipping path no longer builds (§7.2 of the note), so they measure that vector and not the buffer | as above |
