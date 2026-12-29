# #2595: the transform tree over Goldilocks against the flat tree

**Measured at:** `38337e14` (new) against its base `8d93de81` (origin/main), both built with the
instrument from `d987d19a`. Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0,
2026-12-28, `--release` with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`,
one worker, unpinned and unreserved, load average 2–4.5 (`records/dispatch-load.txt`,
`records/ab-load.txt`). These are development figures. The tag
`measured/2595-goldilocks-transform-tree` (`38337e14`) keeps the measured commit reachable. The
write-up is [`docs/research/2595-goldilocks-transform-tree.md`](../../docs/research/2595-goldilocks-transform-tree.md).

| File | What |
|---|---|
| `records/{base,new}-{goldilocks,p64}-r<round>.txt` | `transform_tree_ab mode=dispatch`, 32 sizes from 20 to 65 536, 3 rounds × fastest of 3 per run, builds alternating (`drive.sh`) |
| `records/small/` | the same at 20–128 points, 5 rounds per run, 3 runs per build: the noise floor of two identical arms |
| `records/wide/` | `transform_tree_ab`'s research arm over BN254 (threshold 128) and KoalaBear (2048), 2 runs per build |
| `records/threshold-sweep.txt`, `records/floor-sweep.txt` | an exploratory build (not committed) that read the threshold and a floor on the shorter operand from the environment, with the library's division in place: the sweep that placed the 384-point floor |
| `records/ab.tsv` | `univariate_primitives` A/B, `8d93de81` against `38337e14`, 16 jobs, 5 rounds of 11 calls (`research/2583-subproduct-crossovers/ab.sh`) |
| `summarize.py`, `drive.sh` | the gate table of the note's §3, and the alternating driver |

## Reproduce

```sh
export CARGO_TARGET_DIR=<scratch> CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
git checkout 38337e14
cargo build --release --example transform_tree_ab --example univariate_primitives
cp "$CARGO_TARGET_DIR"/release/examples/transform_tree_ab <dir>/tt_new
git checkout 8d93de81 -- src/      # the base library under the same instrument
cargo build --release --example transform_tree_ab --example univariate_primitives
cp "$CARGO_TARGET_DIR"/release/examples/transform_tree_ab <dir>/tt_base
git checkout 38337e14 -- src/
mkdir -p <dir>/runs && research/2595-goldilocks-transform-tree/drive.sh <dir>
python3 research/2595-goldilocks-transform-tree/summarize.py <dir>/runs goldilocks
python3 research/2595-goldilocks-transform-tree/summarize.py <dir>/runs p64
```

For the end-to-end A/B, export the jobs with `univariate_primitives export dir=jobs field=<f>
primitive=<p> n=<n>` (the 16 in `records/ab.tsv`), check `run path=<job> out=<file>` is identical
between the builds, then run `ab.sh <base> <new> 5 11 ab.tsv jobs/*.job`.
