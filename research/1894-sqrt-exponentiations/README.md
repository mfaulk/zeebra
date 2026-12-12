# #1894: Tonelli-Shanks with three exponentiations, against its base and ark-ff

The finding is
[`docs/research/1894-sqrt-exponentiations.md`](../../docs/research/1894-sqrt-exponentiations.md).

**Measured at:** Zeebra `ed8318e69cec4769360d5dd11bac3518a5a2b05c` (the change). The base binary
was built at `825111ec5a437a7c36a8b8026065e95f7b693d5e`, which has the same `src/fields/`,
`examples/`, `Cargo.toml` and `Cargo.lock` as the change's parent `348f3aad`. `ark-ff` 0.6.0. AMD
Threadripper PRO 5995WX, Linux 7.3.3, rustc 1.99.1, `--release`, `CARGO_INCREMENTAL=0`.
2026-12-12.
**Mode:** development. Pinned to CPU 60 with `taskset`, no CCD reservation and no bench lock, other
sessions building on other cores.

## Files

| File | What |
|---|---|
| `raw/sqrt-{base,new}-{1,2,3}.tsv` | `examples/field_vs_arkworks.rs`, no arguments, one process per file, base then new in each round |
| `summarize.py` | `python3 summarize.py raw`: per arm, the median over three processes of the harness's minimum time, and the median `zeebra / ark` |
