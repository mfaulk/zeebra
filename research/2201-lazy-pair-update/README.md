# #2201 local pair update measurements

**Measured at:** Zeebra `2e0c4a20` (before), `1844c5e9` (after), `9345424b` (base)
and `25ce24b9` (groups). Apple M4 Pro, macOS 15.7.3, rustc 1.95.0, 2026-12-16.
Development figures, unpinned. See the [analysis](../../docs/research/2201-lazy-pair-update.md).

Build each revision in its own checkout and target directory. In a temporary copy of
`examples/m34_matrix.rs` called `examples/guard2201.rs`, replace the body of the
`kernel_shapes!` callback with just these two entries, keeping the narrow build stamp.

```rust
"2147483647" => Zp2147483647: [5, 7],
"2013265921" => BabyBear: [314, 612]
```

Run `CARGO_PROFILE_RELEASE_LTO=false cargo build --release --locked --features research-sigf4,m34-narrow-shapes --example guard2201`.
Copy each executable to the same scratch directory under the name below.

| File | SHA-256 |
|---|---|
| bin-before | 3d264526d43582e92b61465a4c613fe06e2fccc09b734d160c9940d10508694a |
| bin-after | cd58dc80a1fdd6df7313110b393f4ecc35105e5ec00068a1bc99b457241e5061 |
| bin-base | dfe0656f14986cf968ba466e2290842879215857547b49509d2e971ca64149b1 |
| bin-groups | 3ceffc7a6f6a9e9cfde416beb495594ade53594f09d7fb6baec137b45f2fb202 |

In that directory, decompress `research/2018-pair-update-guards/catalog.json.gz`
from `e50125df` (PR #2169) to `cat.json`. Use the two [#1909 AIR catalogs](../1909-air-chain-attribution/README.md)
as `cat1.json` and `cat2.json` at heights 1 and 2. Run from this record directory.

```sh
python3 read.py "$scratch" > one.jsonl
python3 read.py "$scratch" eight > eight.jsonl
gzip -dc one.jsonl.gz | python3 read.py
gzip -dc eight.jsonl.gz | python3 read.py
```

Each compressed file contains all replies for its worker count. The summary checks basis
hashes and inserted and reduced pair counts, then prints row, arm, repetitions, full LCMs,
median pair update and median staged call (both in milliseconds). The harness digest field
changed meaning between the historical revisions and main. Compare `basis_sha256` across all four.
