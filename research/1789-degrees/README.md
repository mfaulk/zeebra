# Small MinRank degree and matrix census (#1789, item 4)

[Findings](../../docs/research/minrank-degrees.md) · [Tables](tables.md) · [Records](runs.jsonl.gz)

**Measured at:** `62953e1decb60d4e9644270a9bcfbdf0db2f3c84` on 2026-12-13.
Apple M4 Pro, macOS 15.7.3 arm64, Python 3.14.2, rustc 1.95.0, debug
without debug symbols, default features plus research-sigf4. One worker
per Zeebra route. The independent references were msolve 0.11.0 and
Singular build 44105. These are counts only.

## Panel and checks

Use the five [small pencils](../1789-minrank/README.md) in all three
modellings at GF(31), GF(32003) and GF(2³¹ − 1). Repeat with seed 2.
The field is part of the generator name and changes the sample.
These synthetic examples have no claim to be scheme parameters or challenges.

The driver is compiled once per variable count. Each row records the binary
SHA-256, normalized input digest, reduced-basis-v1 digest and oracle reports.
Run conventional grevlex F4 and signature F4 on the same equations and check
the reduced polynomial sets for equality. Normalize the returned basis using
the shared Python digest and require agreement with fresh msolve (-g 2)
and Singular (std) runs. Seed 1 also checks both saved reference digests
and input identity against the original smoke. This study measures bases.
It does not repeat point extraction or mutate the original records.

## Reading the tables

- D uses the generic quotient dimension prediction from the original smoke.
  H counts standard monomials in each total degree starting at zero. Grow
  each layer from the last, discarding multiples of any leading monomial.
  Require the sum to equal Singular's vdim. The first empty degree is the
  length of the list. Compressed H fills each degree up to its ambient
  monomial count until D is exhausted.
- Semi is the first nonpositive coefficient of (1−t^e)^m / (1−t)^n for
  n variables and m inputs of nominal degree e. This is the homogeneous
  semiregular baseline in [Zeebra's Hilbert study](../../docs/research/hilbert-functions.md).
  The inputs here are affine. Basis is the largest degree in the reduced
  grevlex basis. Pair is the conventional engine's max_pair_degree.
- Each raw batch is [degree, rows, columns]. F4 records the largest
  column degree in each matrix seen by BatchObserver. Sig records
  SignatureBatch.degree and the row and column high-water marks of that
  selection round under measure_stages. Exclude rounds with zero area from
  both maxima. Select the first largest area per engine. This is a shape
  measure, with no adjustment for sparsity, coefficient width or storage.
  Final interreduction is outside this comparison.
- For each seed-2 row, copy the engine's maximum degree and peak shape
  from the corresponding seed-1 GF(31) modelling. Match both dimensions
  exactly. Area factor is the larger of predicted/observed and its inverse.

## Replay

With the references above on PATH, run from the repository root.

```sh
set -eu
s=research/1789-degrees
python3 -B "$s/test_degrees.py"
python3 -B "$s/summarize.py" | diff - "$s/tables.md"
work=$(mktemp -d)
export CARGO_TARGET_DIR="$work/target" CARGO_PROFILE_DEV_DEBUG=0
export CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=6 RUSTC_WRAPPER=""
cargo build --locked --lib --features research-sigf4
bash "$s/build.sh" "$work"
python3 -B "$s/collect.py" "$work" >"$work/runs.jsonl"
gzip -nc "$work/runs.jsonl" >"$work/runs.jsonl.gz"
python3 -B "$s/summarize.py" "$work/runs.jsonl.gz"
```

Fresh builds can change binary hashes. Compare the tables below the record hash.
