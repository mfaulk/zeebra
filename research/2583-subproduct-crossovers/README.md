# #2583: the subproduct-tree crossovers against #2561's flat tree

**Measured at:** `a0bcace7` (the sweeps) and `2855984f` against its base `e02d70a4` (origin/main,
the end-to-end A/B). Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0,
2026-12-28, `--release` with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`
on every binary, one worker. Unpinned and unreserved, load average 2–14 during the sweeps
(`records/sweep-load.txt`) and 6.7–7.4 during the A/B (`records/ab-load.txt`), so these are
development figures. The tag `measured/2583-subproduct-crossovers` (`2855984f`) keeps both commits
reachable after a squash merge. The write-up is
[`docs/research/2583-subproduct-crossovers.md`](../../docs/research/2583-subproduct-crossovers.md).

| File | What |
|---|---|
| `records/sweep-a0bcace7.tar.gz` | `examples/subproduct_crossover` output, `<field> every=20..300`, 5 rounds × 4 fields (`confirm/r<round>-<field>.txt`) |
| `records/sweep-summary.txt` | median, minimum and maximum speedup per field, sweep and `n` over the 5 rounds, from `summarize.py` |
| `records/ttab-{g,k}-r<round>.txt` | `examples/transform_tree_ab` over Goldilocks and KoalaBear, 3 rounds |
| `records/ab.tsv` | `univariate_primitives` A/B, `e02d70a4` against `2855984f`, 22 jobs, 5 rounds of 21 calls |
| `summarize.py`, `bands.py`, `ab.sh` | the summary, the per-band table of the note's §2, and the A/B driver (#2549's `ab.sh` with `reps` as a parameter) |

## Reproduce

```sh
export CARGO_TARGET_DIR=<scratch> CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
git checkout a0bcace7
cargo build --release --example subproduct_crossover --example transform_tree_ab
mkdir confirm
for r in 1 2 3 4 5; do for f in koalabear mersenne31 goldilocks p64; do
  "$CARGO_TARGET_DIR/release/examples/subproduct_crossover" $f every=20..300 > confirm/r$r-$f.txt
done; done
python3 research/2583-subproduct-crossovers/summarize.py 'confirm/r*.txt' > summary.txt
python3 research/2583-subproduct-crossovers/bands.py summary.txt
"$CARGO_TARGET_DIR/release/examples/transform_tree_ab" goldilocks \
  sizes=128,129,140,160,192,256,384,512,1024,2048,4096,16384,65536 thresholds=128,256,512 reps=11
"$CARGO_TARGET_DIR/release/examples/transform_tree_ab" koalabear \
  sizes=1024,1536,2047,2048,3072,4096,8192,16384,65536 thresholds=512,1024,2048 reps=7
```

For the A/B, build `examples/univariate_primitives` at `e02d70a4` and at `2855984f` in separate
target directories, export the jobs with `<base> export dir=jobs field=<f> primitive=<p> n=<n>`
(the 22 in `records/ab.tsv`), then `ab.sh <base> <new> 5 21 ab.tsv jobs/*.job`.
