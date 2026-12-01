#!/usr/bin/env bash
# Rebuilds every file in this directory. Counts only: no clock is recorded, so no quiet machine or
# benchmark lock is needed. Run from the repository root with CARGO_TARGET_DIR set.
set -euo pipefail

here=research/1421-linear-generators
bin="${CARGO_TARGET_DIR:?set CARGO_TARGET_DIR}/release/examples"
scratch="$CARGO_TARGET_DIR/1421"
mkdir -p "$scratch"

cargo build --release --features research-sigf4 \
    --example m33_qualify --example m34_matrix --example linear_generator_count

# The M36 panel's catalog is rebuilt, not committed (research/1333-m36-panel/README.md).
python3 research/1333-m36-panel/catalog.py build --qualify "$bin/m33_qualify" --out "$scratch/m36.json"

sources=(
    --catalog "m36-panel=$scratch/m36.json"
    --builtin
    --wide-cases wide-corpus=research/wide-corpus/cases.json
    --catalog m34-public=research/m34-public-corpus/catalog.json
    --catalog m34-structural=research/m34-structural-corpus/catalog.json
)
"$bin/linear_generator_count" "${sources[@]}" >"$here/rows.jsonl"
"$bin/linear_generator_count" "${sources[@]}" --markdown >"$here/tables.md"

# Step 2: the catalog records in which a substitute is taken, as read and substituted.
: >"$here/engines.jsonl"
for catalog in m34-public-corpus m34-structural-corpus; do
    "$bin/linear_generator_count" --substitute "research/$catalog/catalog.json" "$scratch/$catalog.json"
    python3 "$here/engines.py" run --binary "$bin/m34_matrix" \
        --as-read "research/$catalog/catalog.json" --substituted "$scratch/$catalog.json" \
        --out "$scratch/$catalog.jsonl"
    cat "$scratch/$catalog.jsonl" >>"$here/engines.jsonl"
done
"$bin/linear_generator_count" --substitute "$scratch/m36.json" "$scratch/m36-substituted.json"
python3 "$here/engines.py" table "$here/engines.jsonl" >"$here/engines.md"
