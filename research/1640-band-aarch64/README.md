# #1640: the four-row band on aarch64

The note is [`docs/research/1640-band-aarch64.md`](../../docs/research/1640-band-aarch64.md).

**Measured at:** see the note's header.

| File | What |
|---|---|
| `read.py` | `run` solves each row once per arm inside a repetition, a fresh process a solve, arm order rotated, and appends a line per attempt; `tables` prints the paired ratios against a base arm with bootstrap intervals |
| `records.jsonl` | The read the note quotes: 5 rows, 4 arms, 9 repetitions, 180 attempts |

Arms in `records.jsonl`: `off` (the NEON binary, `--no-band`), `main-off` (`main`, `--no-band`),
`portable` (`main`, `--band`: the fallback step), `neon` (the NEON binary, `--band`).

## Reproducing

On an aarch64 machine. The catalog is M37's panel, rebuilt, not committed
([`research/1424-m37-panel`](../1424-m37-panel/README.md)).

```sh
export CARGO_TARGET_DIR=<private target> RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
cargo build --release --locked --example m34_matrix --example m33_qualify
T=$CARGO_TARGET_DIR/release/examples
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify $T/m33_qualify --out catalog.json
# NEON: m34_matrix at measured/1640-band-neon. MAIN: the same build of 55320494.
python3 research/1640-band-aarch64/read.py run --catalog catalog.json --out records.jsonl \
  --pairs 9 --arm off=NEON,--no-band --arm main-off=MAIN,--no-band \
  --arm portable=MAIN,--band --arm neon=NEON,--band
python3 research/1640-band-aarch64/read.py tables records.jsonl --base off
```

The read takes about five minutes. Do not build while it runs.
