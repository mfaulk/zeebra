# #1496: the lane-form sketch, its gate and the windowed test (laptop stage)

The data behind [`docs/research/m37-sketch-lane-kernel.md`](../../docs/research/m37-sketch-lane-kernel.md).

**Measured at:** `f4945b99` (tag `measured/1496-lane-sketch`), and `972233c3`, its ancestor, for the
`prototype` arm. `--release` (Thin LTO, 16 codegen units), rustc 1.95.0, Apple M4 Pro, one worker,
unpinned. The counts are deterministic for a seed. `call_ns` is a laptop figure and a prior only.

| File | What it is |
|---|---|
| `run.py` | One fresh `m34_matrix` process an attempt, for the arms it names |
| `gated.jsonl.gz` | 126 records: `exact`, `gated` (the default gate) and `prototype`, three times each over seven rows and two fields, at seeds 1 to 3 |
| `windows.jsonl.gz` | 112 records: `ungated` (window 1) and windows 2 to 128, no gate and no sampling, seed 1 |
| `summarize.py` | Checks every digest, zero-row count and batch count against the exact arm, and prints the tables |
| `tables.md` | `summarize.py`'s output |

## Reproduce

Build `m34_matrix` at the tag with `--release --features research-sigf4`, and again at `972233c3`.
Build the input tree from M37's panel, whose catalog digests are committed:

```sh
cargo build --release --features external-runners --example m33_qualify
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify <m33_qualify> --out catalog.json
python3 research/m37-scoreboard/m37_scoreboard.py inputs --panel research/1424-m37-panel/panel.json \
  --catalog catalog.json --out inputs
for seed in 1 2 3; do
  python3 run.py --bin <m34_matrix> --commit f4945b99 --inputs inputs --out gated.jsonl \
    --arms exact,gated --seeds $seed
  python3 run.py --bin <m34_matrix at 972233c3> --commit 972233c3 --inputs inputs \
    --out gated.jsonl --arms prototype --seeds $seed
done
python3 run.py --bin <m34_matrix> --commit f4945b99 --inputs inputs --out windows.jsonl \
  --arms ungated,window-2,window-4,window-8,window-16,window-32,window-64,window-128
gzip -n -9 gated.jsonl windows.jsonl
python3 summarize.py > tables.md
```
