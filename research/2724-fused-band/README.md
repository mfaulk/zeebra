# #2724: the fused band step against the shipped one, development screen

Note: [`docs/research/2724-fused-band.md`](../../docs/research/2724-fused-band.md).

- **Commit** `6464f131`, built with `cargo build --release --features research-fused-band --example fused_band_screen` (thin LTO, 16 codegen units, rustc 1.95.0). The binary's SHA-256 is in `binary.sha256`.
- **Machine.** macOS laptop, Apple M4 Pro, 2026-12-31, unpinned, load about 4. The shipped arm runs the band's NEON kernel; the fused arm is portable Rust as the compiler vectorizes it.
- **Runs.** Three repetitions at `--span 4096` and `--span 256`, 15 rounds each.
  - `runs.jsonl` holds one `fused-band-screen-v1` line per run.
  - `tables.txt` is the stderr tables, in the same order.
- **What it is.** A development figure. The pinned read, and the AVX2 kernels it would compare, belong to the bench host.
