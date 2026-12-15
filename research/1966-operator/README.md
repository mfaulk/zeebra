# Last multiplication operator census (#1966)

[Findings and build provenance](../../docs/research/last-operator-memory.md).
Run from the repository root at the measured revision with this directory
added. Supply an unused scratch path outside the repository.

```sh
bash research/1966-operator/run.sh /tmp/zeebra-1966 > /tmp/1966.jsonl
python3 -B research/1966-operator/summary.py /tmp/1966.jsonl
```

Omit the JSONL argument to check the retained records. The summary reads
the 16-worker Z0 counts from M43, verifies repeat agreement and compares
Katsura-12 and -13 with the local results. The two Katsura systems use
2⁶⁴ − 353 and Poseidon2 RP2 uses Goldilocks. The private build exposes
two methods without changing the implementation.

The first measurement window covers partial construction alone. The probe
checks the columns and times the serial products after that window. It
drops the partial algebra before measuring the complete conversion in
a fresh heap window with the graded basis still live. Both peaks use
the repository tracking allocator and exclude the starting live heap.
They measure requested heap bytes, independent of allocator overhead
and process RSS.

Each timing vector holds seven nanosecond samples after a warm-up.
Full products divide the median by stored coefficient cells, including
dense zeros. The dense-only forward product sets all other input weights
to zero, checks the selected count against the operator and divides by
D times the dense column count. Output allocation and scanning the zero
weights remain in the clock. The four-dimensional control only tests
readability because some calls fall below timer resolution.

## Bench stage: the matrix-free product

```sh
bash research/1966-operator/run-bench.sh /buildcache/cargo-target/zeebra-1966/s1 \
    k6-wide k6-gold k6-m31 k7-small off k12 k13 k14 rp3 >> /tmp/1966-bench.jsonl
python3 -B research/1966-operator/summary_bench.py /tmp/1966-bench.jsonl
```

`matrix_free.rs` asserts that the implicit operator's forward, transpose and blocked transpose
products equal the stored operator's on three vectors before timing either. Rows prefixed `k6`
and `k7` check equality over four fields and are not timed; `off` is the non-stable control. The
`peak` field is the tracking allocator's extra heap during a full `fglm_to_lex_with_control`
call with the graded basis live. `bench-runs.jsonl` holds the rows measured at `3a5609d8`, where
conversion still copied the basis; `borrow-runs.jsonl` the same probe after #2182's borrowing.
`run-bench.sh` pins nothing itself; the recorded rows ran under `taskset -c 32-47`.
