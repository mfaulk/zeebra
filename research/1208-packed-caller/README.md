# #1208: the serial transform on the packed driver, end to end

Records for [`docs/research/1208-packed-caller.md`](../../docs/research/1208-packed-caller.md).
`routed` is Zeebra `8f08a70c` (tag `measured/1208-packed-caller`) and `base` its parent
`099afa5a`, each built as its own binary. Apple M4 Pro, macOS 15.6, rustc 1.95.0, `--release`
with thin LTO and 16 codegen units, one process at a time, no pinning: **development figures**.

| File | What |
|---|---|
| `multiply.{base,routed}.{1,2}.md` | `multiplication_dispatch koalabear max_log=20`; the `ntt us` column is the transform route |
| `graeffe.{base,routed}.{1,2}.txt` | `graeffe_root koalabear32 degrees=6561,59049,531441 budget=3`; its `roots` sweep is over KoalaBear in a `u64` and is a control |

Order of the runs: multiply base, routed, routed, base; Graeffe base, routed, routed, base.

## Replay

```bash
export CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
cargo build --release --locked --example multiplication_dispatch --example graeffe_root
$CARGO_TARGET_DIR/release/examples/multiplication_dispatch koalabear max_log=20
$CARGO_TARGET_DIR/release/examples/graeffe_root koalabear32 degrees=6561,59049,531441 budget=3
```

at each of the two commits.
