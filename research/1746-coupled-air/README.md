# R8 coupled Poseidon2 AIR records

Regenerate the fixture using the [pinned Plonky3 exporter](../../tests/fixtures/air/README.md).
Set `fixture_dir` to the directory containing `poseidon2_chain.json` and
`poseidon2_chain.trace.txt`.

```sh
cargo build --release --example air_chain --example m34_matrix
bin="${CARGO_TARGET_DIR:-target}/release/examples"
tools/campaign_manifest.py check --bin "$bin" --air "$fixture_dir"
tools/campaign_manifest.py catalog --bin "$bin" --air "$fixture_dir" \
  --row poseidon2-air-chain-1@babybear > air.json
python3 tools/corpus_lineage.py validate air.json
"$bin/m34_matrix" --catalog air.json --id poseidon2-air-chain-1@babybear \
  --task gb --engine f4 --workers 1 --wall-s 60 --stages
```

Generate one catalog row per attempt. Each exponent in the catalog has a slot for every
variable, so the larger heights take more space to decode than their sparse source files.
The AIR and trace are generated outside the repository. The pinned Plonky3 revision is
`0d803737b681774186cd283b1fd2d8e493655c82`.

The development smoke ran the height-one row with conventional F4 in a release build
trimmed to the three AIR shapes. `smoke.jsonl.gz` holds its runner reply. The exact
msolve 0.11.0 reference used `-g 2 -l 1 -t 4` on the matching sparse input from
`air_chain`. Its reduced basis digest and staircase size are in `msolve.json`.
