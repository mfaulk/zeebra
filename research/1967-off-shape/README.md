# Off-shape conversion by splitting isolated factors (#1967)

[Finding and limits](../../docs/research/off-shape-conversion.md).
Counts on Apple M4 Pro, macOS 15.7.3 arm64, 2026-12-13. Zeebra `34b33358`
plus the probe in `44dcc5cb`. Rust 1.95.0, release library with default
features, thin LTO. The standalone probe uses the public FGLM API and
the exact `basis_m33` function from the lex pipeline example.

From the repository root with a clean target directory, run the following.

```sh
set -e
study=research/1967-off-shape
tmp=$(mktemp -d)
CARGO_TARGET_DIR="$tmp/target" CARGO_INCREMENTAL=0 bash "$study/run.sh" > "$tmp/replay.jsonl"
python3 -B "$study/summarize.py" "$tmp/replay.jsonl"
gzip -dc "$study/runs.jsonl.gz" | diff - "$tmp/replay.jsonl"
```

Run `python3 -B research/1967-off-shape/summarize.py` alone to check the
committed record against #1039. The SHA identifies the file as stored,
so compression changes that hash. The probe itself checks small outputs
against classical conversion before emitting each result.

- `census` records count every full operator, including implicit unit
  columns, in variable order. The dimension limit is raised just for this
  construction. No full classical walk is requested on the large controls.
- `row` records contain the split conversion's own counters. Cells and
  entries here exclude implicit columns. Products count scalar sequence
  and closure work, excluding the certificate. No times are retained.

## Integrated conversion

The integrated check used the production code and private harness at
`829f86c8d1e87abef2efd3e3282ef403f5b2667b` (2026-12-14 UTC, Apple M4 Pro,
macOS arm64, rustc 1.95.0, release with LTO off and research-sigf4).
The original probe supplies the inputs and independent factor count.
The new probe calls the opt-in library entry point and must reproduce
the existing JSONL exactly. It also compares the complete bases, routes
and deterministic work counts with ordinary conversion on wd-4-8 and
cyclic-7. The private matrix example restricts dispatch to the two
[#1969 controls](../1969-parked/README.md). It performs a second conversion
and checks equality before emitting a guard line. Discard all clocks.

```sh
set -eu
scratch=$(mktemp -d)
study=research/1967-off-shape
python3 -B tools/permutation_corpus.py catalog --task T-PT1 \
    --revision 922369a9ccc5677a7a8d7a59372e177a273e2557 \
    poseidon2-rf2-rp2-s0@goldilocks poseidon2-rf2-rp3-s0@koalabear > "$scratch/catalog"
python3 -B "$study/integrated.py" "$scratch/work"
export CARGO_TARGET_DIR="$scratch/build" CARGO_INCREMENTAL=0 RUSTC_WRAPPER=""
export CARGO_PROFILE_RELEASE_LTO=false CARGO_BUILD_JOBS=6
(cd "$scratch/work" && cargo build --release --locked --features research-sigf4 \
    --example m34_matrix --example split_check)
bin=$CARGO_TARGET_DIR/release/examples
"$bin/split_check" > "$scratch/split.jsonl"
gzip -dc "$study/runs.jsonl.gz" | diff - "$scratch/split.jsonl"
python3 -B "$study/summarize.py" "$scratch/split.jsonl"
guard() {
    "$bin/m34_matrix" --catalog "$scratch/catalog" --id "$1" --conversion "$2" \
        --task lex --stages --engine adaptive --workers 8 --wiedemann-workers 16 \
        --wall-s 600 --matrix-side 100000000 --live-budget-mb 8192 \
        --conversion-mb 8192 --conversion-dimension 40000 > "$scratch/$1-$2.json"
}
guard poseidon2-rf2-rp2-s0@goldilocks adaptive
guard poseidon2-rf2-rp3-s0@koalabear adaptive
guard poseidon2-rf2-rp3-s0@koalabear wiedemann
```

Both adaptive checks reported Wiedemann with no fallback and no split.
Goldilocks RP2 (D = 2,401) returned basis SHA-256
`c0479e569253e875a32d7a9a058ac7d90c0fa9114728467ac89541e3801cc363`.
Both KoalaBear RP3 checks (D = 2,187) returned
`96c8a33627c741d4f16ceaae0909f99f2ea82b8325058e70d0cd67b54df490c5`.

## Singular differential

Use the private `split_check` binary from the integrated build above and
put `Singular` on PATH. Setting `ZEEBRA_SINGULAR_DIR` enables the
[oracle](singular.rs). Use a new directory to retain the generated
inputs. Without this setting the probe skips the external process.

```sh
mkdir "$scratch/oracle"
ZEEBRA_SINGULAR_DIR="$scratch/oracle" "$bin/split_check" \
    > "$scratch/checked.jsonl" 2> "$scratch/oracle.log"
gzip -dc "$study/runs.jsonl.gz" | diff - "$scratch/checked.jsonl"
test "$(grep -c ' verified ' "$scratch/oracle.log")" -eq 13
Singular -q "$scratch/oracle/wdnr-4-10.sing"
```

Each file contains the original grevlex basis and the integrated lex
answer over GF(65537). Singular computes a reduced basis directly from
the source with `std`, `option(redSB)` and `lp` in variable order x1
through x5. The check compares complete polynomials up to nonzero
scaling and row order. Reducing the candidate first could hide a
redundant row. Each reference row must match exactly once and the row
counts must agree. The probe requires a successful exit, empty stderr
and a single verification line with the expected quotient dimension
and row count. Singular can report script errors on stdout even when
it exits successfully.
