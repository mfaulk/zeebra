# #1538: the coprime-leads stop, switch off against on

Evidence for [`docs/research/1538-coprime-stop.md`](../../docs/research/1538-coprime-stop.md).

**Measured at:** `8028075b`, `sig_f4_study` built with `--release --features research-sigf4`
(`CARGO_PROFILE_RELEASE_LTO=thin`, `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`; binary sha256 prefix
`4c00b206a63b7bcb`), rustc 1.95.0, one worker, `--id-terms`. macOS arm64 laptop, unpinned, with
other agents compiling: the clocks are development figures. The product counts are deterministic.

| File | What it is |
|---|---|
| `measure.py` | each row three times, switch off and on interleaved (the order alternates), one fresh process per run |
| `table.py` | the note's table from the records |
| `runs.jsonl.gz` | `measure.py`'s records, one per run |
| `square.jsonl.gz` | square dense 10×10 again, ten repetitions, to read the timing spread |

## Reproduce

```bash
export CARGO_TARGET_DIR=<private target dir> RUSTC_WRAPPER=""
cargo build --release --features research-sigf4 --example sig_f4_study
python3 research/1538-coprime-stop/measure.py $CARGO_TARGET_DIR/release/examples/sig_f4_study runs.jsonl 3
python3 research/1538-coprime-stop/table.py runs.jsonl
```
