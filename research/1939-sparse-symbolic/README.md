# #1939: the symbolic closure on support lists, on and off

The finding is [`docs/research/1939-sparse-symbolic.md`](../../docs/research/1939-sparse-symbolic.md).

**Measured at:** Zeebra `e4fa659b` (`m34_matrix` SHA-256 `2c4b540c6348de64…`), 2026-12-16, on the
bench host (Threadripper PRO 5995WX), taskset to CPUs 56–63, **without a reservation, beside other
sessions' builds**: development figures. `--release --locked`, thin LTO, 16 codegen units,
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`. One binary; the two arms are `--sparse-symbolic` and its
absence, both with `--sparse-pair-leads` (#2190), interleaved, the order alternating by repetition.
`first-1c44fcfa.jsonl.gz` is an earlier partial read at `1c44fcfa` (before the sparse closure took
batches from the parallel closure), kept because it shows the eight-worker arms without that.

Inputs, read only:

- AIR chain: `/buildcache/cargo-target/zeebra-1908/kept/poseidon2-air-chain-{1,2}@babybear.json`,
  under `--engine adaptive`, which routes both to conventional F4.
- Katsura-11, planted MQ-16 and Eco-12 over 2^31 − 1: `controls.json` as
  [`../1941-indexed-term-sort/records.py`](../1941-indexed-term-sort/records.py) builds it.
- Cyclic-7 over 2^31 − 1: `zb-cyclic-7@p31` from [`../m34-structural-corpus/catalog.json`](../m34-structural-corpus/catalog.json), copied as `cyclic.json`.
- The controls run under `--engine f4` (conventional F4), at one worker.

## Files

| File | What |
|---|---|
| `read.sh` | the read: per cell, a `--stages` run and an unstaged run of each arm |
| `read.jsonl.gz` | `e4fa659b`: both chain rows at 1 and 8 workers, five repetitions; the four controls at one worker, three |
| `first-1c44fcfa.jsonl.gz` | `1c44fcfa`: the first one or two repetitions of the chain rows, stopped when the eight-worker cells showed the team closure serving |
| `summarize.py`, `ratios.md` | medians per arm, the median of the per-repetition off ÷ on ratios with their range, and the digest and counter checks |

Each line is `{"row", "workers", "rep", "arm", "staged", "reply"}`, `reply` being the
`m34_matrix` JSON line.

```bash
M34=<m34_matrix> KEPT=<kept dir> S=<dir with controls.json and cyclic.json> OUT=read.jsonl \
  CPUS=56-63 bash read.sh
python3 summarize.py read.jsonl.gz > ratios.md
```
