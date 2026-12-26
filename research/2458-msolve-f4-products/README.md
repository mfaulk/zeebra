# #2458: products by round, Zeebra's shipped route against msolve 0.12.0's conventional F4

The note is [`docs/research/m46-f-msolve-f4-products.md`](../../docs/research/m46-f-msolve-f4-products.md).
M46 package F: on two rows of M45's panel, where does msolve 0.12.0 `--signature-f4 0` do less
work than the route Zeebra ships?

- **Commit:** Zeebra `32b7c645` (tag `measured/2458-round-products`): `main` at `c5687429` plus
  the study's instrument, the feature `research-round-products`, which adds each signature
  round's `coefficient_products` and `products_on_zero_rows` to `SignatureBatch` and to
  `m34_matrix --stages`. The library is otherwise `main`'s. The instrument was retired in the
  pull request that landed this directory; `32b7c645` is the last commit that carries it.
- **Build:** `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release -j24 --features
  research-round-products,research-work --example m34_matrix --example comparand_arm`.
- **msolve:** 0.12.0 (`ee8e27aa`), the provisioned binary (SHA-256 `dd49faeb…242f`) for the
  clocks and for writing msolve's input. The counts come from a private counting copy of the
  provisioned source tree (`tools/external/provision.sh`'s, tarball SHA-256 `59d2b3d6…b7ba`,
  configured with `-march=native`, so msolve's AVX2 kernels): `tools/external/msolve-count.py
  <tree> <copy>`, then `shape_patch.py <copy>`.
- **Inputs:** the records M45's panel read, by the paths and hashes of
  `research/2279-panel/inputs.json`. msolve's input is the file the panel's `msolve-f4` arm
  (`comparand_arm`) writes.
- **Machine:** the bench host (Threadripper PRO 5995WX), 2026-12-26. **Counts** are at one
  worker and deterministic; they were taken beside other sessions' builds. **Clocks** in
  `dev-timings.jsonl` are development figures: 8 workers on unreserved CPUs 8-15, no
  reservation, 1-minute load 14-20.

## Files

| Path | What |
|---|---|
| `counts.py` | `run` writes a row's record, `timing` appends development clocks, `table` prints `tables.md` |
| `shape_patch.py` | makes the counting copy print each matrix's split into reducer rows and rows to reduce |
| `records/<id>.json` | Zeebra's rounds, the same with `--coprime-stop` on the planted rows, and msolve's rounds |
| `dev-timings.jsonl` | one line an attempt: planted MQ-20 at 8 workers, stop off, stop on, msolve's F4 |
| `forced-f4/<id>.json` | `m34_matrix --engine f4 --workers 1 --stages` on the two rows, one attempt each, for §5 of the note; its clocks are development figures |
| `tables.md` | every table, generated; the nightly `default` research set diffs it against the records (`tools/ci-research.sh`) |

## Reproduce

```bash
git switch --detach measured/2458-round-products     # the instrument
cargo build --release --features research-round-products,research-work \
    --example m34_matrix --example comparand_arm
python3 -I tools/external/msolve-count.py <configured msolve-0.12.0 tree> <copy>
python3 -I research/2458-msolve-f4-products/shape_patch.py <copy>
python3 research/2458-msolve-f4-products/counts.py run --harness <target>/release/examples/m34_matrix \
    --runner <target>/release/examples/comparand_arm --msolve <msolve 0.12.0> \
    --msolve-count <copy>/.libs/msolve --row mq-dense-20-s20@m31 --scratch <dir>
python3 research/2458-msolve-f4-products/counts.py timing --harness <target>/release/examples/m34_matrix \
    --msolve <msolve 0.12.0> --scratch <dir>
python3 research/2458-msolve-f4-products/counts.py table | diff - research/2458-msolve-f4-products/tables.md
```

The rows are `mq-dense-20-s20@m31`, `bilinear-4x12-s1@babybear`, `mq-dense-20-s20@gf31` and
`mq-dense-20-s1020@gf31`. `counts.py` is run from `main`: it needs only the built binaries.
