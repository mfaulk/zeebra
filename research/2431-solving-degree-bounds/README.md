# #2431: Di Muzio–Semaev's solving-degree and pair bounds against the engine counters

**Measured at:** `e39c94c8` (tag `measured/2431-solving-degree-bounds`; the instrument as run, its tree unchanged by the rebase onto `main` that renumbered it from `44de566e`; `solving_degree_bounds` release binary SHA-256
`e6446126b8539d1816c1f66fe9627073e6bd9b93d91fb0e989174153fcaf615d`), 2026-12-26, on a macOS
15.7.3 arm64 laptop (Apple M4 Pro, 14 cores, 48 GB) shared with other builds, rustc 1.95.0,
`--release --features research-sigf4` with `CARGO_PROFILE_RELEASE_LTO=thin
CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, one worker. **Counts are the result.** The `call_ns` and
`process_wall_s` fields are development figures kept to say what a row costs; no timing is quoted
from them.

The note is [`docs/research/2431-solving-degree-bounds.md`](../../docs/research/2431-solving-degree-bounds.md).

## What a row is

One call of `examples/solving_degree_bounds` on one (field, row, seed): the degree of regularity
of the leading forms read off the Hilbert function of a grevlex basis of the top forms (with
`x_i^q` adjoined when the field equations are on), then conventional F4
(`F4Options::conventional()`, every pair criterion, `profile_degrees`, a `BatchObserver` for the
column degrees of each matrix) and the signature engine (`SigF4Options::default()`,
`measure_stages`) on the row, each under a 600 s engine wall limit. `--field-equations auto`
adjoins `x_i^q − x_i` when `q ≤ 8`, so the GF(2) and GF(7) rows run in the paper's `R^h` and the
others in the polynomial ring.

The rows (`panel.py rows`): `mq-homogeneous-n` (#2479's `m = n` quadratic forms; `n = 6..9`
seeds 0 and 1 and `n = 10` seed 0 over GF(31), 2^31 − 1 and Goldilocks; `n = 6..9` over GF(7)),
`mq-dense-n` (#945's planted `m = 2n` family; `n = 8, 10` over GF(31), `n = 8, 10, 12` over
2^31 − 1, `n = 10, 12, 14` at half density over GF(2)), `katsura-6..12` over 2^31 − 1, the
Poseidon2 CICO rungs `poseidon2-rf2-rp{0,1,2}-s0@goldilocks` from `poseidon2.json`
(`tools/permutation_corpus.py catalog`, below the frontier), and one `mq-homogeneous-6` over
GF(31) with the field equations forced on. 49 records.

## What was run

```bash
CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
  cargo build --release --features research-sigf4 --example solving_degree_bounds
python3 tools/permutation_corpus.py catalog poseidon2-rf2-rp0-s0@goldilocks \
  poseidon2-rf2-rp1-s0@goldilocks poseidon2-rf2-rp2-s0@goldilocks > poseidon2.json
python3 panel.py run --example $CARGO_TARGET_DIR/release/examples/solving_degree_bounds \
  --catalog poseidon2.json --output panel.jsonl --wall-s 600
python3 bounds.py panel.jsonl --json > bounds.jsonl
python3 bounds.py panel.jsonl        # the tables in the note
```

## Files

| file | what | SHA-256 |
|---|---|---|
| `panel.jsonl` | one `solving-degree-bounds-v1` record a row, with `argv`, `exit` and the process wall | `e1125a8d1e6e7c2329f1812082f138315f583804d24a3a0b23c2051e3f5042c8` |
| `bounds.jsonl` | the same rows summarised, with the paper's `N`, `N_1`, `N_2`, field-pair and `ρ` figures from `(n, q, d_reg)` | `297d17177760579d88ecf02b051cfbe3c166e25ddaa4f8c1f81e67eb28539f6a` |
| `poseidon2.json` | the three `corpus-instance-v1` Poseidon2 records the panel read | `f3424a9d9e467fc5067ac298d66aebe7ecf60c9f10820e465712fe295d33b30b` |
| `panel.py`, `bounds.py` | the runner and the bound formulas (paper pages cited in the docstring) | — |

Two rows did not complete on both engines, and both records say so in their `status` fields: the
signature engine stopped on `poseidon2-rf2-rp2-s0@goldilocks` over its live-entry limit, and
conventional F4 stopped on the field-equations-forced `mq-homogeneous-6` over GF(31) at the
symbolic-preprocessing row limit. Neither was retried under larger limits.
