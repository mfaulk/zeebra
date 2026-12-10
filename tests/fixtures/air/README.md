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
p3-poseidon2-air = { path = "<Plonky3>/poseidon2-air" }
p3-symmetric = { path = "<Plonky3>/symmetric" }
serde_json = "1"
```

`rounds_baby_bear` and `rounds_mersenne31` are one AIR over two fields. `BabyBear` writes its
constants in Montgomery form, and `Mersenne31` does not.

With `--poseidon2`, `export.rs` also writes Plonky3's own Poseidon2 AIR (width 16 over BabyBear, all
21 rounds) and the trace of one permutation. The file is 3.6 MB, so it is not kept here, and the test
that reads it is ignored by default:

```sh
ZEEBRA_POSEIDON2_AIR=<output directory> cargo test --test air -- --ignored
```

The same export also writes `poseidon2_chain.json` and `poseidon2_chain.trace.txt`. The latter
contains four consecutive permutations of the public input `0, 1, ..., 15`. Heights 1, 2 and 4
use prefixes of that trace. A transition equates each output coordinate to the corresponding
input coordinate on the next row. Only the first row reads the public values.

For the single permutation, the test fixes the 16 input words and derives all 282 remaining trace
cells from the lowered equations. For the chain, the optional tests check that a valid chain passes,
that a changed public value fails and
that individually valid rows fail when spliced together across a mismatched boundary. To
lower a bound rung into the same sparse input format used by msolve:

```sh
cargo run --release --example air_chain -- <output directory> 1 > chain.ms
```
