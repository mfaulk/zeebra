# #1964 step 3: the block route against the scalar route on a synthetic D = 2,401 system

**Measured at:** Zeebra `721d978ad464319613d022dab02fb3951f8383c2`, 2026-12-30, Apple M4 Pro
(10 performance and 4 efficiency cores, 48 GB), macOS 15.7.3 arm64, rustc 1.95.0, `--release`
(thin LTO, 16 codegen units). **Development figures, unpinned, laptop:** direct invocation on a
shared machine at a one-minute load of 4.0–5.6.

The finding is [`docs/research/1964-block-wiedemann.md`](../../../docs/research/1964-block-wiedemann.md) §10.

| File | What it is |
|---|---|
| `default.jsonl.gz` | `fglm_block_wiedemann --degree 7 --workers 1,4,8 --widths 0,4,8 --repeats 3`: the default control (parked products, the scalar route's moment certificate). |
| `forward.jsonl.gz` | The same at widths 0 and 4 with `--forward-certificate 1`: the forward certificate on both routes. |

## What ran

`dense_random::<4, Goldilocks>(7, 1964)` (four dense equations of degree 7 in four variables, a
synthetic stand-in for a D = 2,401 conversion, in shape position) is put in grevlex by F4 once,
then converted with `ConversionStrategy::Wiedemann` and `measure_stages` at each block width
(0 is the scalar route) and each `wiedemann_workers` count, three times, in that order. The last
operator holds 554,631 cells. Every run's lex basis is asserted equal to the first.

```sh
export CARGO_TARGET_DIR=<a scratch directory outside the worktree> RUSTC_WRAPPER=""
cargo build --release --example fglm_block_wiedemann
B=$CARGO_TARGET_DIR/release/examples/fglm_block_wiedemann
$B --degree 7 --workers 1,4,8 --widths 0,4,8 --repeats 3 | gzip > default.jsonl.gz
$B --degree 7 --workers 1,4,8 --widths 0,4 --repeats 3 --forward-certificate 1 | gzip > forward.jsonl.gz
```

Each line carries the wall clock of the conversion call (`seconds`), the dependence stage, and its
scalar and block refinements, in seconds.
