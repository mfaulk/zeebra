# Structured F4 census (#1986)

[Findings](../../docs/research/structured-multidegree-census.md) · [Tables](tables.md)

Use Python 3.11+ and the locked Rust dependencies. Set `AIR_DIR` to the
[regenerated Plonky3 fixtures](../../tests/fixtures/air/README.md) with
`poseidon2_chain.json` and `poseidon2_chain.trace.txt`. From the repository
root with a private `CARGO_TARGET_DIR` outside the checkout, run

```sh
set -e
D=research/1986-structured
cargo build --locked --example air_chain --example structured_census
python3 -B "$D/panel.py" "$CARGO_TARGET_DIR/debug/examples" "$AIR_DIR" > "$CARGO_TARGET_DIR/counts.jsonl"
cmp "$D/counts.jsonl" "$CARGO_TARGET_DIR/counts.jsonl"
python3 -B "$D/test_panel.py"
python3 -B "$D/report.py" > "$CARGO_TARGET_DIR/tables.md"
diff -u "$D/tables.md" "$CARGO_TARGET_DIR/tables.md"
```

The driver at `bc517405` regenerates all 45 [MinRank smoke inputs](../1789-minrank/smoke.jsonl)
and seven public [campaign rows](../1442-campaign/manifest.json). It checks normalized
input digests before solving, then checks each MinRank reduced basis against
the archived Singular digest. Rust pads smaller systems to 24 variables
with trailing zero exponents. AIR uses its native arity. The observer
checks row and nonzero conservation on every batch.

Each JSON line records the input ID and digest, family, consecutive block
widths, returned basis size and maximum degree, input multihomogeneity and
the batch list in execution order. Each batch stores

```text
[maximum column degree, rows, columns, sum of block columns, homogeneous rows,
 largest block rows, largest block columns, largest block multidegree bound]
```

Matrix d and block d give the maximum column degrees of the batches
containing the two area maxima, taking the first batch on ties. The prefix
uses every batch at or below the indicated degree regardless of execution
order. The columns factor divides the sum of regrouped column counts by
the sum of original ones. A diagonal batch has only multihomogeneous rows
and preserves column count. A dash marks an undefined value.

The second table groups [archived #1034 counts](../1034-bilinear-census/counts.tsv)
by kind, side and support. Each group has two fields and three seeds.
Only completed runs contribute to the degree range and median. The range
covers maximum observed degrees per run. The archive lacks individual
batch peaks, which the [separate degree replay](../1986-bilinear-degrees/README.md)
recovers for homogeneous sides six and seven.
