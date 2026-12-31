# #2723: the band kernel's inner loops against msolve's, by static analysis

Reported in [`docs/research/2723-band-static.md`](../../docs/research/2723-band-static.md).
Nothing here was timed: every cycle count is `llvm-mca`'s model of a loop.

## What was built, where, and how

On a macOS laptop (Apple M4 Pro), 2026-12-31, cross-compiling for `x86_64-unknown-linux-gnu`:

- **Z0**: `m34_matrix` from a `git archive` of tag `v0.12.0` (`8c8b6836`), `cargo +1.99.1 build
  --release --locked --example m34_matrix`, with the repository's `.cargo/config.toml`
  (`-C target-cpu=x86-64-v3`), thin LTO and 16 codegen units as the release profile ships,
  `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, empty target directory. The bench host's recipe
  (`research/2626-band-u32/build.sh`) differs only in host and `-j`. SHA-256 prefix
  `348b0b5675aa2f73`. This is a cross build, not the pinned binary: its code generation is the
  same compiler and flags, so the loops match in form, not necessarily byte for byte.
- **#2626's Shoup kernel**: the same recipe from tag `measured/2626-band-u32` (`91dd73d6`),
  SHA-256 prefix `ca76f19d6391ceec`.
- **msolve 0.12.0**: the release tarball (`v0.12.0`), `src/neogb/gb.c` compiled with conda-forge
  GCC 15.3.0 (`x86_64-conda-linux-gnu-gcc -std=gnu17 -O2 -march=znver3 -fopenmp -DHAVE_AVX2`),
  object SHA-256 prefix `9ff47d67ff7f9c12`. The provisioned binary uses `-O2 -march=native` on
  the bench host (`tools/external/provision.sh`), which on Zen 3 resolves to `znver3`.
- **Models for #2724**: `model/kernels.rs`, compiled with `rustc 1.99.1 -C opt-level=3
  -C target-cpu=znver3 --target x86_64-unknown-linux-gnu`.

`llvm-objdump` and `llvm-mca` are LLVM 21.1.8 (conda-forge `llvm-tools`).
`llvm-mca -mtriple=x86_64-unknown-linux-gnu -mcpu=znver3 -iterations=500 -bottleneck-analysis
-resource-pressure` on each loop.

## Files

| File | What |
|---|---|
| `loops/*.s` | each inner loop as `llvm-mca` read it, cut from the disassembly by `loops.py` and `mca.py` |
| `mca/*.mca` | `llvm-mca`'s full report for each loop |
| `summary.txt` | one line a loop: products, instructions, uops and cycles an iteration |
| `cases.txt` | loop name, disassembly file, loop start address, products an iteration |
| `loops.py` | lists the backward-branch vector loops of a disassembly |
| `mca.py` | cuts each case's loop and runs `llvm-mca` on it; paths resolve next to the script, so it ran from the session's scratch directory with the disassemblies beside it |
| `model/kernels.rs` | the three candidate kernels for #2724 |

The disassemblies and binaries are not kept (330 MB each); the loops under `loops/` are the part
the note reads.
