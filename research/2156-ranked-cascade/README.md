# #2156: the ranked cascade, on and off

Development-mode records for [`docs/research/2156-ranked-cascade.md`](../../docs/research/2156-ranked-cascade.md).
Threadripper PRO 5995WX, 2026-12-15, no CCD reservation, load average 45–107 from other
sessions. `m34_matrix` built at `0238cb0a` in an empty target directory with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build -j16 --release --locked --example m34_matrix`;
the `sig`-arm counters came from the same tree plus a restyle (`419e60eb`) built with
`--features research-sigf4`.

| File | What |
|---|---|
| `runs.jsonl.gz` | one `m34_matrix` output line per call, its file name (`<id>-w<W>-<on|off>-r<rep>`) added as `run` |
| `sig-stages.jsonl.gz` | the `--engine sig --stages` outputs of §4 |
| `summary.txt` | the driver's log: arm, repetition, exit status and process wall per call |
| `run.sh`, `all.sh` | the driver: arms interleaved, order alternated per repetition, `taskset -c ${MASK:-0-31}` |
| `table.py` | medians of `call_ns` per id, team and arm from `runs.jsonl.gz`, and digest agreement |
| `catalog.json.gz` | #2147's bilinear catalog (`sig_f4_study --generate --engine f4 --input-only`) |

The 8×8 calls ran with `--wall-s 7200 --memory-ceiling 64G --live-budget-mb 48000` at BabyBear and
`--wall-s 5400 --memory-ceiling 96G --live-budget-mb 80000` at Goldilocks, with arms overlapping
on disjoint 32-CPU masks (`0-31`, `32-63`); the note's §3 says which call ran beside which.

## Reproduce

```sh
git checkout measured/2156-ranked-cascade
cargo build --release --locked --example m34_matrix
# catalog as in research/2147-pivot-groups/README.md, then
MASK=0-31 research/2156-ranked-cascade/run.sh bilinear-4x12-s1@babybear 32 3
python3 research/2156-ranked-cascade/table.py
```

`run.sh` names its paths under `/buildcache/cargo-target/zeebra-2156`; edit its first lines to
run it elsewhere.
