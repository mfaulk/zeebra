# One-batch lookahead in signature F4 (#1954)

**Measured at:** `c55b878f8ec6d44e48c3ba6dbc37d86e64963f5b`, 2026-12-13.
Apple M4 Pro, 48 GiB, macOS 15.7.3 arm64, rustc 1.95.0. Release with LTO
off and `research-sigf4`. Development counts only. The historical 32-worker
comparison uses [M41 package C](../1733-stage-table/README.md) at `8acc419b`.

[Finding and definitions](../../docs/research/signature-batch-overlap.md) ·
[Per-batch tables](tables.md)

Reproduce from the measured checkout with this directory present. Use a new
scratch directory outside the repository.

```sh
set -e
study="$PWD/research/1954-overlap"
scratch=$(mktemp -d)
python3 "$study/prepare.py" "$scratch/work"
(
    cd "$scratch/work"
    CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false CARGO_BUILD_JOBS=7 RUSTC_WRAPPER="" \
        cargo build --release --locked --features research-sigf4 --example overlap
    python3 "$study/collect.py" > ../runs
)
gzip -nc "$scratch/runs" > "$scratch/runs.jsonl.gz"
python3 "$study/summarize.py" "$scratch/runs.jsonl.gz" > "$scratch/tables.md"
```

Check the archive from this directory with `python3 summarize.py | diff - tables.md`.
The disposable driver reuses [#1961](../1961-launch/README.md)'s input and basis
hashes, budget and forced route. MQ uses `m33_qualify::full_mq` at 14 variables
with seed zero. Each run has its own process, a 9 GB live limit, a 420 s engine
budget and a 480 s watchdog. The parallel cascade is enabled at eight workers.

The overlay consumes the row trace in memory before elimination, retaining
only counters and digests. It does not modify the queue, basis, reducer cache
or rewriter statistics. A row's first handle identifies its leading column.
The two graph walks visit each reachable reducer once, even when several
parents request it. A failed signature edge leaves the row available to other
parents. No measured wall includes the probe in any performance comparison.
