# AIR fixtures

Each `<name>.json` is the serialized form of an AIR's base-field constraints in Plonky3 at
`0d803737`, written by `export.rs`. The AIRs were written for this repository. `is_zero_bug` is
deliberately under-constrained.

To regenerate them, put `export.rs` in a package as `src/main.rs`, with these dependencies, and run
`cargo run -- <this directory>`:

```toml
[dependencies]
p3-air = { path = "<Plonky3>/air" }
p3-baby-bear = { path = "<Plonky3>/baby-bear" }
p3-field = { path = "<Plonky3>/field" }
p3-mersenne-31 = { path = "<Plonky3>/mersenne-31" }
serde_json = "1"
```

`rounds_baby_bear` and `rounds_mersenne31` are one AIR over two fields. `BabyBear` writes its
constants in Montgomery form, and `Mersenne31` does not.
