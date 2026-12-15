# #1939: the pair update on sparse leads, on and off

The finding is [`docs/research/1939-sparse-pair-leads.md`](../../docs/research/1939-sparse-pair-leads.md).

**Measured at:** Zeebra `e34bea9d` (the change without its width gate; `m34_matrix` SHA-256
`3041711725b95b7e…`) and `bb97d745` (with the gate; `4bc595ab69d0c193…`), 2026-12-15, on the bench host
(Threadripper PRO 5995WX), taskset to CPUs 56–63, **without a reservation, beside other sessions'
builds** (load average 6–99): development figures. rustc 1.99.1, `--release --locked`, thin LTO,
16 codegen units, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`. One binary per commit; the two arms are
`--sparse-pair-leads` and its absence, interleaved, the order alternating by repetition.

Inputs, read only:

- AIR chain: `/buildcache/cargo-target/zeebra-1908/kept/poseidon2-air-chain-{1,2}@babybear.json`,
  under `--engine adaptive`, which routes both to conventional F4.
- Katsura-11 and planted MQ-16 over 2^31 − 1: [`../1935-f4-remainder-clocks/catalog-extra.json.gz`](../1935-f4-remainder-clocks/catalog-extra.json.gz).
- Cyclic-7 over 2^31 − 1: `zb-cyclic-7@p31` from [`../m34-structural-corpus/catalog.json`](../m34-structural-corpus/catalog.json).
- The controls run under `--engine f4`: `adaptive` sends Katsura-11 and MQ-16 to signature F4,
  which has no pair queue.

## Files

| File | What |
|---|---|
| `read.sh` | the read: per cell, a `--stages` run and an unstaged run of each arm |
| `air.jsonl.gz` | `e34bea9d`: both chain rows at 1 and 8 workers, five repetitions |
| `controls-ungated.jsonl.gz` | `e34bea9d`: the three controls at 1 and 8 workers, three repetitions, the sparse update on at 7–16 variables |
| `gated.jsonl.gz` | `bb97d745`: both chain rows (two repetitions) and the controls (one), at load average 60–99: counts and bases only |
| `summarize.py`, `ratios.md` | medians per arm and the median of the per-repetition off ÷ on ratios, with their range |

Each line is `{"row", "workers", "rep", "arm", "staged", "reply"}`, `reply` being the
`m34_matrix` JSON line.

```bash
M34=<m34_matrix> KEPT=<kept dir> S=<dir with controls.json and cyclic.json> OUT=read.jsonl \
  CPUS=56-63 bash read.sh
python3 summarize.py air.jsonl.gz
```
