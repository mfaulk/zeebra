# #2614: the schoolbook kernel's read-modify-write and the 43-zero hole

**Measured at:** `d9fdab76` (origin/main) with the instruments of `52c84853`, which the tag
`measured/2614-schoolbook-layout` keeps reachable after a squash merge. Each arm other than `main`
is that tree with one of the patches under `kernels/` applied to
`src/poly/univariate/karatsuba.rs`. Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc
1.95.0, 2026-12-29, `--release` (Thin LTO, 16 codegen units, as `Cargo.toml` sets it), one worker,
unpinned and unreserved. Another session was building for part of the day; the final runs were taken
at load average 2.3-5.1 (`records/final_load.txt`, first lines of `records/final_kern.txt`). These
are development figures. The write-up is
[`docs/research/2614-schoolbook-layout.md`](../../docs/research/2614-schoolbook-layout.md).

| Arm | Kernel |
|---|---|
| `main` | the shipped `schoolbook_into`: `out[i..] += x * inner` row by row, after `out.fill(0)` |
| `wf` (`kernels/wf.patch`) | the first row stores instead of adding, so `out` is not zeroed first; the other rows as `main` |
| `rb` (`kernels/rb.patch`) | register-blocked rows: four rows at a time, the middle in 8-lane chunks summed in a local array and stored once per block; `wf` below an inner length of 12 and above 8 bytes |
| `grid` (`kernels/grid.patch`) | `main`, with each row's vector part aligned to multiples of 8 elements from `out`'s start, so a row's loads match the previous row's stores exactly |
| `diag` (`kernels/diag.patch`) | diagnostic, no read-modify-write anywhere: output-stationary over 8-lane chunks with the inner operand zero-padded on the stack for inner lengths 12-64, a scalar per-coefficient sum below 12, and `main` above 64 |
| `os` (`kernels/os.patch`) | diagnostic: the scalar per-coefficient sum at every size |

| File | What |
|---|---|
| `records/final_tree.{txt,json}` | `scripts/abproc.py 3 0.3 … kb,m31 40..48 0,160,640` over `main wf rb grid diag`: `zz_loop_2614` with `ONE=field,n,pad,0.3`, one configuration per process, arms rotated each round. The JSON holds every process's figure |
| `records/tree-scalar-os-kb.json` | the same harness, KoalaBear, `main` against `os`, five processes per configuration |
| `records/tree-grid-kb.json` | the same harness, KoalaBear, `main` against `grid`, three processes |
| `records/final_school.txt`, `records/school-rounds/` | `scripts/ab.py school 3 …` over `main wf rb grid`: `zz_school_2614`, 27 shapes through `karatsuba_unstable` at the shipped base case, per width, median of three interleaved processes, and each process's output |
| `records/final_kern.txt` | `zz_kern_2614 0.01` on the tree with no kernel patch: copies of six kernels (`v0` = `main`, `wf`, `os`, `zf4`, `rb48`, `op8`) timed in one process on 30 shapes per width, ratio to `v0` |
| `records/final_offsets.txt` | `OFFSETS=1 zz_kern_2614`: `out.fill(0)` plus `v0`, and `wf`, with `out` at every element offset within a 64-byte line |
| `records/final_load.txt` | load average before and after the `final_tree` run |

## Reproduce

```sh
export CARGO_TARGET_DIR=<scratch>
git checkout measured/2614-schoolbook-layout
cargo build --release --example zz_loop_2614 --example zz_school_2614 --example zz_kern_2614
cp "$CARGO_TARGET_DIR/release/examples/zz_loop_2614" bin/loop_main    # and zz_school_2614
git apply research/2614-schoolbook-layout/kernels/rb.patch           # one arm at a time
cargo build --release --example zz_loop_2614 --example zz_school_2614
cp "$CARGO_TARGET_DIR/release/examples/zz_loop_2614" bin/loop_rb
git checkout src/poly/univariate/karatsuba.rs
python3 research/2614-schoolbook-layout/scripts/abproc.py 3 0.3 out.json kb,m31 \
  40,41,42,43,44,45,46,47,48 0,160,640 main:bin/loop_main rb:bin/loop_rb
```

The patches are taken against `d9fdab76`'s `karatsuba.rs`. The `wf`, `rb`, `grid` and `diag` patches
also carry a test module that checks the overwrite contract those kernels have. The shipped tests
check the accumulate contract instead.
