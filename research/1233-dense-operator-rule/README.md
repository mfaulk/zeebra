# #1233: M42 package W, both conversion routes forced on the conversion rows

The finding is
[`docs/research/m42-w-dense-operator-rule.md`](../../docs/research/m42-w-dense-operator-rule.md).

**Measured at:** Zeebra `18fffae5` (tag `measured/1233-dense-operator-rule`),
`examples/m34_matrix` built from that commit's tree in an empty target directory with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --features research-sigf4 --example m34_matrix`
(SHA-256 `75da69ba…`). Bench host: Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB,
Linux 7.3.3, 2026-12-10. **Development figures**: each process was confined with `taskset` to 8
or 16 cores from CPU 8, no CCD was reserved, and other agents were building and measuring on the
machine (load average 6–49 before a cell, recorded per cell). One attempt a cell. The pinned read
is not taken here. `lex_pipeline`, for the p = 65537 rows, was built the same way at `e6dd7de8`,
whose library code is `18fffae5`'s.

| File | What |
|---|---|
| `run.py` | runs cells `ROW:ARM:WORKERS` one at a time under the discovery tier's flags, wall and resident ceiling |
| `tables.py` | one line per cell; checks each returned point with `tools/permutation_models.py` |
| `records.jsonl.gz` | every cell: the argument list, exit status, guard status, wall, load before it, and the whole reply |
| `tables.md` | `tables.py records.jsonl.gz` |
| `small_prime.py` | `lex_pipeline --arm classical`, `wiedemann` and `adaptive` at p = 65537 on `katsura-11/12` and `pquad-10-1/11-1`, 16 workers: #1017's bench-host step 1 |
| `small-prime.jsonl.gz` | its twelve runs |

Arms: `default` is the library as shipped (`DenseOperatorRule::QuarterDense`, the sequence on one
thread); `classical` and `wiedemann` force the route with `--conversion`; `operations` is
`adaptive` under `--dense-operator-rule operations`. All but `default` pass the cell's worker
count to `--wiedemann-workers`, and an arm ending in `-serial` leaves that at 1.

The first batch's `default` cells carried `--wiedemann-workers`; they are labelled
`default+team`, and the rows whose route is Wiedemann were read again as `default`. On
Katsura-13 `default+team` is the default's computation, because the quarter rule declines before
the team is read, and the note reports those cells as the default.

A guard status of `null` is a cell that finished before the guard's first poll; 0 is a cell
watched to completion under the ceiling.

## Reproduce

```bash
D=/buildcache/cargo-target/zeebra-1233
python3 research/1233-dense-operator-rule/run.py --bin $D/release/examples \
  --matrix $D/release/examples/m34_matrix --inputs $D/inputs --out $D/reads.jsonl \
  conv-katsura-13@wide64:classical:16 conv-katsura-13@wide64:wiedemann:16
python3 research/1233-dense-operator-rule/tables.py $D/reads.jsonl
```

`--bin` holds the generator examples (`sig_f4_study`, `m33_qualify`).
