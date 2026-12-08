# Interreduction block census for #1692

**Measured at:** `b0ae251d` (tag `measured/1692-interreduction-memory`) on a Mac16,7,
macOS 15.7.3, rustc 1.95.0. Release build with thin LTO and the narrow matrix shapes.

[Findings and accounting](../../docs/research/1692-interreduction-memory.md).

Run the commands from the repository containing this README. Build the tagged source in a
temporary directory so the experiment can set block size and emit counts without changing
the installed library.

```sh
scratch=$(mktemp -d)
git archive measured/1692-interreduction-memory | tar -x -C "$scratch"
CARGO_TARGET_DIR="$scratch/target" RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 \
  cargo build --manifest-path "$scratch/Cargo.toml" --release --locked \
    --features research-sigf4,m34-narrow-shapes --example m34_matrix
python3 research/1692-interreduction-memory/read.py "$scratch/target/release/examples/m34_matrix"
```

The executable's SHA-256 was
`e7dd9e14f9beb1c95a79911880f6667eb909f0f50c105059a2cd82eabe4089c1`.
The reader uses macOS `/usr/bin/time -l` for process peak RSS and checks that each arm
returns the same basis digest as the default team arm.
