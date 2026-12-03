# #1567: work counts of Zeebra and grobx 0.202.1 at 2³¹ − 1

The note is [`docs/research/m38-31bit-counts.md`](../../docs/research/m38-31bit-counts.md).

**Measured at:** see the note's header. Counts only: every record is a deterministic count, and
`counts.py` strips each time and memory figure the binaries print before it writes a record.

| File | What |
|---|---|
| `counts.py` | `run` makes the attempts, `table` writes `tables.md`, `scrub` strips times from a record file |
| `records.jsonl.gz` | one line per attempt: 11 rows × 4 arms, times and memory removed |
| `tables.md` | every table the note quotes, generated from the records |

## Arms

| Arm | Binary | Request |
|---|---|---|
| `zeebra-sig` | `m34_matrix` built with `--features research-sigf4-split,research-lane-census` | `--engine sig --workers 1 --stages --lane-census arms` |
| `zeebra-adaptive` | the same binary | `--engine adaptive --workers 1`: the scored dispatcher, checked to take the signature route with the same basis |
| `grobx-exact` | `tools/external/grobx-driver` at grobx 0.202.1 (`0ac297af`) | one thread, `exact_reduction: true`, digest only, report on |
| `grobx-default` | the same | one thread, digest only: grobx's default, with its random zero tests |

grobx's counts are its call report's lines (`run`, `round`, `inter`, `ran`), which the driver
returns in every reply.

## Reproducing

On macOS, build the driver from its own directory so that its `rust-toolchain.toml` (1.99.1) is
the one cargo picks up; from the repository root cargo takes the default toolchain, which grobx
0.202.1 refuses.

```sh
export CARGO_TARGET_DIR=<private target> RUSTC_WRAPPER=""
(cd tools/external/grobx-driver && cargo build --release --locked)
CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
  cargo build --release --features research-sigf4-split,research-lane-census \
  --example m34_matrix --example m33_qualify
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify $CARGO_TARGET_DIR/release/examples/m33_qualify --out catalog.json
python3 research/1567-m38-counts/counts.py run --catalog catalog.json \
  --matrix $CARGO_TARGET_DIR/release/examples/m34_matrix \
  --driver $CARGO_TARGET_DIR/release/grobx-driver --out records.jsonl
python3 research/1567-m38-counts/counts.py table records.jsonl > research/1567-m38-counts/tables.md
```

`catalog.py build` rewrites `research/1424-m37-panel/catalog-digests.json`; an unchanged `git diff`
there is the check that the catalog is M37's. `table` refuses the records unless every arm of a row
returns the same `reduced-basis-v1` digest, the dispatcher takes the signature route, and the
per-batch log sums to the engine's own totals (batches, products, rows reduced, zero rows,
elements) and the lane census to its products.
