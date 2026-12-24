# #1964: block Wiedemann with a matrix generator, the laptop stage's records

**Measured at:** Zeebra `33ca34bba0c1616b3f1ffc728a4aef49221e4def` (tag
`measured/1964-block-wiedemann`), 2026-12-24, Apple M4 Pro (10 performance and 4 efficiency
cores, 48 GB), macOS 15.7.3 arm64, rustc 1.95.0, `--release` (thin LTO, 16 codegen units).
**Development figures, unpinned, laptop:** direct invocation on a shared machine while another
session was timing, at a one-minute load of 4.7–13.2 before a cell.

The finding is [`docs/research/1964-block-wiedemann.md`](../../docs/research/1964-block-wiedemann.md).

| File | What it is |
|---|---|
| `records.jsonl.gz` | One line an attempt of `examples/matrix_generator`: the instrument's own JSON line, with the commit, the repetition and the load before the cell added by `run.py`. |
| `run.py` | The grid and its runner: six rows, block widths 4, 8, 16 and 32, the quadratic and the divided arm at 1 and at 8 threads, and the crate's scalar Berlekamp–Massey on `2 D` terms. `--self-test`. |
| `count.py` | The count (step 1 of the issue), the figures quoted from pinned notes with their sources, the model of the predicted conversion, and the tables. `--self-test`. |
| `tables.md` | Written by `count.py tables records.jsonl.gz`. CI diffs it. |

## What ran

`matrix_generator` plants a `w x w` left generator in Popov form with row degrees
`ceil(D / w)` and `floor(D / w)` (determinant degree `D`), draws `2 ceil(D / w) + 4` terms of a
sequence that obeys it, and computes the minimal generator of the first `2 ceil(D / w)` terms. An
attempt passes only if the generator's determinant degree is `D` and its recurrences hold on the
four held-out terms. The sequence is random, not a Krylov sequence of a multiplication operator:
what is measured is the generator's cost at the right dimensions, not the block route.

The rows are dimensions and fields, not systems: D = 2,401 and 16,807 at Goldilocks (the
Poseidon2 rows), 4,096 and 8,192 at 2⁶⁴ − 353 (Katsura-13 and -14), 4,096 at GF(65537)
(`pquad-12-1`), and 46,656 at 2³¹ − 1 (`wd-6-6`, the control).

## Reproducing

```sh
export CARGO_TARGET_DIR=<a scratch directory outside the worktree> RUSTC_WRAPPER=""
cargo test --release --example matrix_generator
cargo build --release --example matrix_generator
python3 research/1964-block-wiedemann/run.py --bin $CARGO_TARGET_DIR/release/examples/matrix_generator \
    --commit "$(git rev-parse HEAD)" --out records.jsonl        # about 25 minutes
gzip -n records.jsonl
python3 research/1964-block-wiedemann/count.py --self-test
python3 research/1964-block-wiedemann/count.py tables records.jsonl.gz
```

A second run is a new record beside this one, not a replacement of it.

## Not here

- No bench-host figure was taken. Every figure of today's conversion in `count.py` is quoted from
  a pinned note, with the note and its commit beside it.
- No block sequence, no recovery of the lex basis and no certificate ran: steps 1, 2 and 4 of the
  issue only.
- The papers read for the theory section are not committed.
