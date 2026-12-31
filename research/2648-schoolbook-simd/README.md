# #2648: an output-stationary schoolbook kernel with explicit SIMD

**Measured at:** `d33d4458` (the kernel) against `8fe3c4b8` (origin/main), and the dispatcher table
again at `95d19903` (the same kernel with its decline path inlined). Apple M4 Pro (aarch64, 14
cores, 48 GB), macOS 15.7.3, rustc 1.95.0, 2026-12-29, `--release` with
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` (what `Cargo.toml` sets),
one worker, unpinned and unreserved, load average 1.6-6.4 (`records/*/load.txt`). Development
figures. The write-up is
[`docs/research/2648-schoolbook-simd.md`](../../docs/research/2648-schoolbook-simd.md).

The instruments are #2614's (tag `measured/2614-schoolbook-layout`), copied into `examples/` for
the run and not committed there: `probes/zz_loop_2614.rs` is #2614's with BabyBear added to
`ONE=`, and `probes/zz_school_2614.rs` adds BabyBear, the isolated-kernel shapes of #2614's
`zz_kern_2614` (`KERN=1`, which times `karatsuba_unstable` with a base case of `usize::MAX`, so
every shape is one schoolbook call) and a finer grid (`GRID=1`). `probes/build.sh` builds a tree's
two probes into a named arm; the scripts are #2614's,
[`research/2614-schoolbook-layout/scripts/`](../2614-schoolbook-layout/scripts/).

| File | What |
|---|---|
| `records/final/tree.{txt,json}` | `abproc.py 3 0.3 tree.json kb,m31 40..48 0,160,640 main fin`: `product_of_factors` in-tree, one configuration per process, arms rotated, three processes each |
| `records/final/school.txt`, `school-rounds/` | `ab.py school 3`: 27 shapes through `karatsuba_unstable` at the shipped base case, per field, median of three interleaved processes |
| `records/final/kern.txt`, `kern-rounds/` | the same with `KERN=1`: 30 shapes, schoolbook only |
| `records/final/grid.txt`, `grid-rounds/` | the same with `GRID=1 KERN=1`: outer 2-24 against inner 16-512 |
| `records/final3/school.txt`, `school-rounds/` | `ab.py school 5` at `95d19903` |
| `records/screening/` | two-round, pad-0 screens of the variants in §3 of the note (`probes/hole.sh`), and isolated-kernel screens; arms named below |
| `kernels/packed_schoolbook_explored.rs.txt` | the module with the variants of §3: a scalar output-stationary kernel (with unrolled forms for outer 1-8) and the vector kernel in blocks of 8 as well as 16, behind a `route` function |

Screening arms (`records/screening/`), built from working states before `d33d4458`. Their vector
kernel is `d33d4458`'s; `packs` was an earlier draft (Mersenne-31 took outer >= 12 with inner >= 32,
or outer x inner >= 1024). Each is compared with `main` in the same file:

| Arm | Short products (inner < 16) | Longer products |
|---|---|---|
| `fold4` | vector kernel, blocks of 16, every shape (an earlier form with a padded copy for inner < 16; its one-round screen is quoted in the note and not kept) | vector kernel, every shape |
| `t1` / `all` | generic | vector kernel past `packs` / at every shape |
| `t2` | scalar output-stationary, a loop over chunks | vector past `packs` |
| `t3` | scalar, unrolled by four | vector past `packs` |
| `t4` | vector kernel, blocks of 8 | vector past `packs` |
| `t5` | scalar, with unrolled forms for outer 1-8 | vector past `packs` |
| `t6` | `t5`'s scalar for outer 1-3, generic above | vector past `packs` |
