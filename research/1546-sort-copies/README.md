# #1546: one sort copy per element type

The data behind [`docs/research/sort-copies.md`](../../docs/research/sort-copies.md).

**Measured at:** `02487dce` (the baseline) and `d50497c1` (tag `measured/1546-sort-copies`),
2026-12-03, on an Apple M4 Pro laptop (macOS, rustc 1.99.1, `release`, `CARGO_INCREMENTAL=0`). The
machine was shared and nothing was pinned.

| File | What it is |
|---|---|
| `sort_sites.py` | The `core::slice::sort` functions of a binary by call site, with field and variable count erased; needs a `c++filt` that reads Rust's v0 mangling (macOS's does) |
| `sites-base.txt`, `sites-after.txt` | `sort_sites.py` on the harness at the two commits |
| `build_mac.sh` | One cold `--release --example m34_matrix` build, appended to `results.tsv` |
| `results.tsv` | Every timed build, in the order taken |
| `ab_mac.py` | #1462's `ab.py` for macOS: two binaries interleaved, ratio paired per round, no `taskset` |
| `ratios.py` | The change over the baseline per cell, from an `ab_mac.py` record, whatever the arm order |
| `runtime-1.json`, `runtime-2.json` | Every run of the two runtime sessions |
| `digests.txt` | `basis_sha256` of both builds on eight cells |

## Reproduce

```sh
S=<scratch>; git worktree add --detach $S/base 02487dce; git worktree add --detach $S/after measured/1546-sort-copies
research/1546-sort-copies/build_mac.sh base $S/base $S/t-base
research/1546-sort-copies/build_mac.sh after $S/after $S/t-after
python3 research/1546-sort-copies/sort_sites.py $S/t-base/release/examples/m34_matrix

C=$PWD/research/m34-public-corpus/catalog.json
python3 research/1546-sort-copies/ab_mac.py --rounds 15 \
  --arm base=$S/t-base/release/examples --arm after=$S/t-after/release/examples \
  --cell "f4-ch11-p31::m34_matrix::--catalog $C --id gen-chandrasekhar-h-11@p31 --engine f4" \
  --cell "adaptive-ch12-p64::m34_matrix::--catalog $C --id gen-chandrasekhar-h-12@p64 --engine adaptive" \
  --out runtime.json
python3 research/1546-sort-copies/ratios.py runtime.json
```

On the bench host, `research/1462-build-time/build-time.sh` and `ab.py` are the pinned versions of
the build and runtime reads, and `nm -S` gives symbol sizes directly.
