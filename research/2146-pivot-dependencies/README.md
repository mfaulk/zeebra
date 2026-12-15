# #2146: pivot dependencies of conventional F4's forward pass

Records for [`docs/research/2146-pivot-dependencies.md`](../../docs/research/2146-pivot-dependencies.md).

- **Instrument.** `examples/pivot_dependency_map.rs` (commits kept as tags `measured/2146-replay`
  and `measured/2146-shapes`). The `stock-*`, `work-*` and `gate-*` runs
  were built at `b5bcb28d` (`pdm-stock`, no features, SHA-256 `2a31174416f98a59…`; `pdm-work`,
  `--features research-work`, `d8aa38fbfbf0f2d0…`). `shapes-rp4` was built at `0710a923`
  (`6a2363789becbcb1…`), which adds `--shapes` and leaves the other modes unchanged.
- **Machine.** Threadripper PRO 5995WX bench host, rustc 1.99.1, `release` profile (thin LTO, 16
  codegen units), `CARGO_INCREMENTAL=0`. No CCD reservation. Each run was pinned to one logical
  CPU with `taskset` while other sessions built (load average 40 to 90), so every duration is a
  development figure. Counts are deterministic.
- **Inputs.** `python3 -B tools/permutation_corpus.py catalog poseidon2-rf2-rp{0,1,2,3,4}-s0@goldilocks`
  (catalog SHA-256 `a8e8962eb2df618f…`; each row's `digest` field is its normalized input digest,
  and R_P = 4's matches the M43 job's record).

| File | Command (after `--catalog catalog.json --id poseidon2-rf2-rpN-s0@goldilocks`) |
|---|---|
| `stock-rp{0,1,2}.jsonl.gz`, `work-rp{0,1,2}.jsonl.gz` | `taskset -c 70 … --batches --gate-run --repeats 3 --map …` |
| `stock-rp3.jsonl.gz` | `timeout 3000 taskset -c 71 … --batches --panels 0,256,64 --workers 32`; stopped by the timeout after batch 27 of an incomplete run, so it has no run line |
| `gate-rp2.jsonl.gz` | `taskset -c 64-69 … --gate-run --workers 32 --panels 0` |
| `shapes-rp4.jsonl.gz` | `timeout 1500 taskset -c 72 … --shapes --workers 32`; stopped after batch 24 |
| `map-rp{0,1,2}.jsonl.gz` | the `--map` output of the stock runs: one line per lower row |

One JSON object per line: per-batch lines carry `batch`, and the last line of a completed run is
the run total. Every per-batch line was printed only after the replays' rows, the sweep's reduced
rows and (in `work-*`) the library's discovery trace were asserted equal to the shipped kernel's.
