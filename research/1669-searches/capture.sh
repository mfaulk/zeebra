#!/usr/bin/env bash
# Run from the repository root. Never overwrite the old panel or its hashes.
set -eu
scratch=$1
bin="$scratch/capture/target/release/examples"
mkdir "$scratch/panel"
cp research/1424-m37-panel/panel.json "$scratch/panel/"
python3 research/1333-m36-panel/catalog.py --panel-dir "$scratch/panel" build \
    --qualify "$bin/m33_qualify" --out "$scratch/catalog.json"
python3 research/1653-table-rounds/screen.py capture --matrix "$bin/m34_matrix" \
    --catalog "$scratch/catalog.json" --out "$scratch/traces" > "$scratch/traces.sha256"
