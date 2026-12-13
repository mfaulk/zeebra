# #1992 warm conversion census

[Study and decision](../../docs/research/warm-conversion.md). Measured at
`b9f033a6626a6685ec1345466984e3b7c8176008` with the private overlay here, Apple M4 Pro
(14 CPUs), macOS aarch64, rustc 1.95.0, release, locked dependencies, default features,
LTO disabled. Unpinned development runs. No engine changes in the checkout.

From the repository root run `python3 research/1992-warm-conversion/table.py` for the
archived results. To collect again at that revision with this folder present, use

```sh
study="$PWD/research/1992-warm-conversion"
work=$(mktemp -d)
python3 "$study/prepare.py" "$work/source"
(cd "$work/source" && CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false \
  CARGO_TARGET_DIR="$work/target" cargo build --release --locked --example m34_matrix)
bin="$work/target/release/examples/m34_matrix"
python3 "$study/collect.py" "$bin" 1 > "$work/serial.jsonl"
python3 "$study/collect.py" "$bin" 16 > "$work/records.jsonl"
python3 "$study/table.py" "$work"
```

The preparer copies the sources and narrows m34_matrix to two field/arity combinations.
It inserts snapshot.rs.in after the adaptive scalar decision and instruments the prefix
tests and final recurrence. Each attempt has its own process. The collector compares the
temporary binary snapshots byte for byte with seed zero and retains their SHA-256 digests.
The pattern is a column-major byte mask. Monomials are consecutive little-endian u32
exponents. The kinds vector has one byte per column and kinds_usd gives the counts of
standard, sparse and dense columns. The recurrence list holds degree, terms, prefix
checks and elapsed prefix ns per full reconstruction. Conversion wall excludes audit_ns.

The serial control sets only the Wiedemann worker request to one. Snapshots always cover
the last operator, even when the classical fallback then builds the other operators.
The FGLM summary counters cover every built operator. The checker expects the recorded
routes and uses the recorded machine's CPU count for the allocation model. Another CPU
count can change the decision.
