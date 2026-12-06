# #1190: the randomized output check as one matrix

**Measured at:** `87f3c12e` (tag `measured/1190-matrix-check`) against its parent `1e45bd1e`, on a
14-core macOS/arm64 laptop, unpinned, one worker. Both binaries were built with `--release` under
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`. These are development
clocks. Analysis: [`docs/research/f4-tracing.md`](../../docs/research/f4-tracing.md) §4.4.

| file | what |
|---|---|
| `base-1.md`, `base-2.md` | `f4_trace_study --apply --clock --seeds=15` at `1e45bd1e` (the hash-map check) |
| `branch-1.md`, `branch-2.md` | the same at `87f3c12e` (the matrix check) |
| `summarize.py` → `tables.md` | asserts every counted column equal across the four runs, then the clocks side by side |

Runs alternated base, branch, base, branch. The one-minute load average at each run's start was
17.0, 6.9, 3.5 and 3.3. The first reading followed the two builds. The clocks of the two base
runs agree to within 2%, and those of the two branch runs within 1%.

## Reproduce

```sh
export CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 RUSTC_WRAPPER=""
git worktree add --detach <base> 1e45bd1e
(cd <base> && CARGO_TARGET_DIR=<base-target> cargo build --release --example f4_trace_study)
CARGO_TARGET_DIR=<target> cargo build --release --example f4_trace_study
for k in 1 2; do
  <base-target>/release/examples/f4_trace_study --apply --clock --seeds=15 > base-$k.md
  <target>/release/examples/f4_trace_study --apply --clock --seeds=15 > branch-$k.md
done
python3 summarize.py > tables.md
```
