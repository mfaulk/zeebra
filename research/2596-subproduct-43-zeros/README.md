# #2596: 43 zeros over a 4-byte field, and a balanced subproduct tree

**Measured at:** `9d4cad33` (origin/main) for the shipped tree's sweeps and profile, `626d482d`
(origin/main, a macOS link change only) for the allocator probes, and `0179ea1c` for the shape A/B
and the kernel probe. Each build adds one of the instruments `0179ea1c` carries. Apple M4 Pro
(aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0, 2026-12-28, `--release` (Thin LTO, 16
codegen units), one worker, unpinned and unreserved, with another session building, so these are
development figures. The tag `measured/2596-subproduct-43-zeros` (`0179ea1c`) keeps the
instruments reachable after a squash merge. The write-up is
[`docs/research/2596-subproduct-43-zeros.md`](../../docs/research/2596-subproduct-43-zeros.md).

| File | What |
|---|---|
| `records/main_fz_r{1,2,3}.txt` | `subproduct_crossover koalabear,mersenne31 every=20..80 sweeps=from_zeros` at `9d4cad33`, the table rows |
| `records/profile-43-vs-42.txt` | xctrace Time Profiler of `zz_loop_2596` at 42 and 43 zeros: self time by function, and samples by offset inside the schoolbook kernel |
| `records/allocator-pad.txt` | `zz_loop_2596 0.1 41 42 43 44 45 47` at `626d482d`: KoalaBear time per call with 0–1200 bytes held across the loop |
| `records/allocations.txt` | `zz_allocs_2596` at `626d482d`: every allocation of one call at 40–48 zeros, and whether any straddles a 16 KB page |
| `records/page-boundary.txt` | `zz_align_2596` at `0179ea1c`: a copy of the schoolbook kernel with its output placed `k` elements before a 16 KB page boundary |
| `records/shape-ab-<field>-{every,grid}[-r2].txt` | `subproduct_crossover <field> sweeps=shape` at `0179ea1c`, carried / balanced for the root, interpolation and evaluation, with `every=20..300` and with `min_log=8 max_log=12 steps=4` |
| `records/load.txt` | load average around the second A/B round |

## Reproduce

```sh
export CARGO_TARGET_DIR=<scratch>
git checkout measured/2596-subproduct-43-zeros
cargo build --release --example subproduct_crossover --example zz_align_2596
for f in koalabear mersenne31 goldilocks bn254; do
  "$CARGO_TARGET_DIR/release/examples/subproduct_crossover" $f every=20..300 sweeps=shape
  "$CARGO_TARGET_DIR/release/examples/subproduct_crossover" $f min_log=8 max_log=12 steps=4 sweeps=shape
done
"$CARGO_TARGET_DIR/release/examples/zz_align_2596"
```

For the shipped tree, check out `9d4cad33` (or `626d482d`), copy `examples/zz_loop_2596.rs` and
`examples/zz_allocs_2596.rs` from the tag, and run
`subproduct_crossover koalabear,mersenne31 every=20..80 sweeps=from_zeros`,
`zz_loop_2596 0.1 41 42 43 44 45 47` and `zz_allocs_2596`. The profile is
`xctrace record --template 'Time Profiler' --launch -- zz_loop_2596 1.0 43` (and 42) on the
version of `zz_loop_2596` without the allocator pad.
