# halo2 fixtures

`export.rs` wrote these with halo2 (zcash) at `2e58ffaf159e4f3e8a5983991ba99c0acf9e85b0`, and
`MockProver` accepted each circuit and witness. Per circuit:

- `<name>.cs.json` is `CircuitFixtureRecorder::render_cs_json`.
- `<name>.layout.json` is `CircuitFixtureRecorder::render_layout_json`.
- `<name>.witness.txt` is `export.rs`'s own: `column row value` for each assigned advice cell and
  each public input.

`poseidon` is halo2_gadgets' `Pow5Chip` hashing two words with `P128Pow5T3`. The other circuits were
written for this repository. `is_zero_bug` is deliberately under-constrained.

To regenerate them, put `export.rs` in a package as `src/main.rs`, with these dependencies, and run
`cargo run --release -- <this directory>`:

```toml
[dependencies]
ff = "0.14"
halo2_gadgets = { path = "<halo2>/halo2_gadgets" }
halo2_proofs = { path = "<halo2>/halo2_proofs", features = ["unstable-circuit-fixtures"] }
num-bigint = "0.4"
pasta_curves = "0.6.4"
```
