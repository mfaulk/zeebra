# #1208: the multiplication crossover where the transform is packed

Records for [`docs/research/1208-packed-crossover.md`](../../docs/research/1208-packed-crossover.md).
`lowered` is Zeebra `6b631d23` (tag `measured/1208-packed-crossover`) and `base` its parent
`d8cb1e5d`, each built as its own binary. Apple M4 Pro, macOS 15.6, rustc 1.95.0, `--release`
with thin LTO and 16 codegen units, one process at a time, no pinning: **development figures**.

| File | What |
|---|---|
| `frobenius.{base,lowered}.{1,2}.md` | `frobenius_power koalabear stage=frobenius min_log=6 max_log=14 reps=9` |
| `roots.{base,lowered}.{1,2}.md` | the same with `stage=roots` |

Column `b s` is the default (`Auto`) route, the one the note reads; `a s` is the classical route.
Order of the runs for each stage: base, lowered, lowered, base.

## Replay

```bash
export CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
cargo build --release --locked --example frobenius_power
$CARGO_TARGET_DIR/release/examples/frobenius_power koalabear stage=frobenius min_log=6 max_log=14 reps=9
$CARGO_TARGET_DIR/release/examples/frobenius_power koalabear stage=roots min_log=6 max_log=14 reps=9
```

at each of the two commits.
