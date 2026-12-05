# The Noon-9 placement study (#1630): records

The note is [`docs/research/1630-noon9-placement.md`](../../docs/research/1630-noon9-placement.md).
This directory holds what it was read from. Nothing here is a gate read.

| File | What |
|---|---|
| `variants.py` | Adds a chosen subset of the `#[inline]` marks to an extracted `git archive` tree, for the by-mark builds |
| `symbols.py` | Lists the variable counts at which `Engine::reject_by_syzygy` and `MonomialTable::intern_times` are out of line in a binary |
| `symbols.txt` | `symbols.py` over `main`, three by-mark variants, the two candidates, Z0 and `dc792392` |
| `callsites.txt` | `research/1626-main-vs-z0/chain.py callsites` over `main`, the all-marks variant and the two candidates |
| `instructions.txt` | `perf stat -e instructions:u` of one pinned run a binary, whole process: row, arm, count |
| `ab.py` | The indicative paired A/B: one pinned CPU, arms rotated, the solve's `call_ns` |
| `records.jsonl.gz` | One line an attempt of the six-row A/B in the note's §4 |
| `profdiff.py` | Two `perf report --sort symbol` listings side by side, largest difference first |

Arms in `records.jsonl.gz`: `z0` is `6cf14a21`, `main` is `873b783e`, `all-marks` is `4851f729`
with `dc792392`'s five marks, `no-mask` is `53ee1ad4` and `pinned` is `0a004375`.

## Reproducing

```sh
B=/buildcache/cargo-target/zeebra-1630            # never under $HOME or the worktree
git archive -o $B/src.tar <commit> && mkdir $B/src-<name> && tar -xf $B/src.tar -C $B/src-<name>
python3 research/1630-noon9-placement/variants.py $B/src-<name> P,Q,M,T,F   # a by-mark variant only
cd $B/src-<name>
RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR=$B/tmp CARGO_TARGET_DIR=$B/target-<name> \
    cargo build -j24 --release --locked --example m34_matrix

research/1630-noon9-placement/symbols.py BIN...
research/1626-main-vs-z0/chain.py callsites BIN...
research/1630-noon9-placement/ab.py noon-9@babybear 21 28 out.jsonl z0=BIN main=BIN pinned=BIN
```

`variants.py` marks: `P` the product, `Q` `checked_div`, `M` `signature::mask`, `T`
`Signature::times`, `F` the `impl_mul_variants!` forwarders; `attr@file@needle` puts `#[attr]`
before the first line of `file` containing `needle`. One target directory a variant, as
`research/1626-main-vs-z0/README.md` says.
