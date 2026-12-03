# #1462: where a release build goes

The data behind [`docs/research/build-time.md`](../../docs/research/build-time.md).

**Measured at:** `0d33ead8` (the baseline) and `54885936` (tag `measured/1462-shapes`, the narrowed
harness), 2026-12-03, on the bench host. Every build is `cargo build -j24 --timings` into a private
target directory under `/buildcache`, with no compiler wrapper and mold as the linker. The machine
was shared throughout; each row of `results.tsv` carries the 1-minute load before and after it.

| File | What it is |
|---|---|
| `build-time.sh` | Times one build and appends a row to `results.tsv` |
| `matrix.sh` | The cold build and the rebuild after a one-line library edit, per profile and target |
| `edit.py` | The edit: one statement in the body of the generic `f4_reported` |
| `pivot.py`, `table.py` | `results.tsv` and the timing reports as the note's tables |
| `symbols.py` | Machine code of a binary by function with the generic arguments erased, by variable count and by module, from `nm -S` |
| `record_shapes.py` | The (characteristic, variable count) pairs of the records checked in under a directory |
| `ab.py` | The runtime check: two builds of one program, interleaved, pinned, ratio paired per round |
| `results.tsv` | Every timed build, in the order taken |
| `symbols-base.txt`, `symbols-shapes.txt` | `symbols.py` output for the harness before and after |
| `time-passes-*.txt` | `-Z time-passes` of the harness's own unit, the lines of a second or more |
| `busy-threads-base-incr0.txt` | Threads above half a CPU in that `rustc`, by thread name, every 10 s |
| `runtime-shapes-*.json` | Every run of the runtime check |

## Reproduce

```sh
R=/buildcache/cargo-target/zeebra-1462; mkdir -p $R/.cargo $R/src-base $R/src-shapes
printf '[target.x86_64-unknown-linux-gnu]\nrustflags = ["-C", "link-arg=-fuse-ld=mold"]\n' > $R/.cargo/config.toml
git archive 0d33ead8 | tar -x -C $R/src-base
git archive measured/1462-shapes | tar -x -C $R/src-shapes
export ZB_ROOT=$R

# One cold harness build.
COLD=1 SRC=$R/src-base research/1462-build-time/build-time.sh base-cold e-base --release --example m34_matrix
# The matrix. The tree is edited, so use a second extraction.
TAG=base SRC=$R/src-mx research/1462-build-time/matrix.sh
TAG=after SRC=$R/src-mx-after TARGETS=m34 research/1462-build-time/matrix.sh
python3 research/1462-build-time/pivot.py $R/results.tsv base

# Where the machine code is.
nm --size-sort -S --defined-only $R/e-base/release/examples/m34_matrix | awk '$3 ~ /[tT]/ {print $2, $4}' > syms.txt
python3 research/1462-build-time/symbols.py syms.txt 40

# Compiler passes of the example unit. RUSTC_BOOTSTRAP only unlocks the flag on the stable toolchain.
RUSTC_BOOTSTRAP=1 cargo rustc -j24 --release --example m34_matrix -- -Z time-passes
```

The runtime check needs a catalog. `rows` below are `sig_f4_study --engine f4 --field F --name N
--input-only` lines (`--generate` for the 2⁶⁴ − 353 rows), turned into records by
`tools/campaign_record.py --tool sig_f4_study`. The BN254 record is `katsura-9@m31` with its
coefficients lifted as symmetric residues.

```sh
python3 research/1462-build-time/ab.py --cpu 100 --rounds 9 --arm base=A --arm shapes=B --out runs.json \
  --cell "katsura-11@m31::m34_matrix::--catalog catalog.json --id katsura-11@m31 --engine f4 --workers 1"
```
