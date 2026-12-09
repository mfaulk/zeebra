# #1735: M41 package M, the heap by allocating thread

The finding is
[`docs/research/m41-m-per-worker-memory.md`](../../docs/research/m41-m-per-worker-memory.md).

**Measured at:** Zeebra `d6169e13` (tag `measured/1735-heap-count`), `examples/m34_matrix` built
from a `git archive` of that commit in an empty target directory with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --features research-heap-count,research-sigf4 --example m34_matrix`
(rustc 1.99.1; SHA-256 `f0bff7bf…`). Bench host: Threadripper PRO 5995WX, 64 cores in 8 CCDs,
502 GB, Linux 7.3.3, 2026-12-08. One run per cell, pinned with `taskset` to the first N cores,
outside `tools/bench-job` and with no reservation: the figures used are byte counts, and the
call seconds in the table are not timings to quote.

`d6169e13` is the last commit that carries the `research-heap-count` feature, the tagged mode of
`examples/support/tracking_allocator.rs`, the three `heap_*` reply fields of `m34_matrix` and the
nightly set. The pull request that lands this directory removes them.

| File | What |
|---|---|
| `count.py` | runs the counting binary over five rows at 1, 8, 32 and 64 workers under the discovery tier's explicit limits (29 min, 64 GiB live) |
| `runs.jsonl.gz` | the 20 runs: row, workers, exit status and the whole reply less the coordinates |
| `tables.py` | one table line per run |
| `tables.md` | `tables.py runs.jsonl.gz` |

The instrument put a header before every block recording whether the thread that made the call
allocated it, and kept three peaks over the call: every thread's live bytes
(`heap_peak_bytes`), the other threads' live bytes (`heap_peak_other_threads_bytes`), and the
other threads' live bytes at the moment of the first (`heap_other_threads_at_peak_bytes`). The
counts are requested sizes and leave the headers out.

Poseidon2 R_P = 3 runs under the dispatcher, which abandons the signature route on the live-byte
limit and finishes on F4. Its one-worker run stopped on the wall limit, so its peaks are those of
the part it finished.

## Reproduce

```bash
git checkout measured/1735-heap-count
D=/buildcache/cargo-target/zeebra-1735
RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 CARGO_TARGET_DIR=$D/count \
  cargo build --release --locked --features research-heap-count,research-sigf4 --example m34_matrix
python3 research/1735-per-worker-memory/count.py --binary $D/count/release/examples/m34_matrix \
  --inputs INPUTS --out $D/runs.jsonl
python3 research/1735-per-worker-memory/tables.py $D/runs.jsonl
```

`INPUTS` holds `<family>/<row>/record.json` as `research/1733-stage-table/manifest.py` writes
them.
