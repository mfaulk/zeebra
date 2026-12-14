# Compact pending pairs in conventional F4 (#1938)

Private release build of `4673cc51`, one solver worker, grevlex, default
degree-then-LCM schedule. No shipping change. The switch `ARM=slim`
substitutes a compact heap for N ≥ 300. The study refuses more than six
nonzero positions or an index or exponent above 65535. The stock arm and
smaller rings keep ScheduledPair. Both arms include the same wrapper.

Use the [#1939 instructions](../1939-width/README.md) for the compact
height1 and height2 catalogs and the controls file. The original run
compacted the two cached #1909 catalogs with that script's compact()
and reused the cached Cyclic-7 M31 catalog. All three normalized digests
are checked against #1939. In bash, with those files in a fresh scratch
directory and the repository root as the working directory:

```bash
set -eu
study=research/1938-pairs
python3 -c 'import json,sys; json.dump([r for r in json.load(sys.stdin) if r["id"]=="cyclic-7@m31"], sys.stdout)' < "$scratch/controls" > "$scratch/cyclic"
rustc --edition 2021 -O --test "$study/key.rs" -o "$scratch/test"
"$scratch/test"
unset CARGO_TARGET_DIR
export CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false RUSTC_WRAPPER="" CARGO_BUILD_JOBS=6
python3 -B "$study/prepare.py" "$scratch/work"
(cd "$scratch/work" && cargo build --release --locked --features research-sigf4 --example m34_matrix)
python3 -B "$study/collect.py" "$scratch" > "$scratch/results.jsonl"
python3 -B "$study/summarize.py" "$scratch/results.jsonl"
```

Repetition zero traces the two wide queues. At every selection the
history records ordered (degree, left, right) triples before filtering,
remaining heap length, capacity, entry size, cached lead capacity in
bytes and pushes, pops and slot changes since the previous selection.
The first interval includes seeding. A slot change counts one surviving
pair at a different array index after one push or pop. This scan is
quadratic in the worst case. It is disabled for repetitions 1–4, which
alternate arm order and report process peak RSS in bytes before rendering
the basis and solver wall in ns. Each attempt runs in a new process.

The issue's first adoption gate is median paired chain-1 peak RSS at most
half the control, with identical selection. Stop at a miss before
advancing to a production implementation or requesting large-host guards.

The [decision note](../../docs/research/compact-pending-pairs.md) describes
the private implementation at `942d7f6df6d67d0b35423cabd0f9c44ccea17ada`
on `4673cc51`, Apple M4 Pro, macOS 15.7.3 arm64, rustc 1.95.0,
2026-12-14 UTC. Release without LTO. For an offline replay run
`python3 -B research/1938-pairs/summarize.py`.

## Quick equality sweep

Run `python3 -B research/1938-pairs/equality.py "$scratch/quick"` with
a new directory name. This makes a second private build with the arity
threshold removed, so six-variable and smaller fixtures genuinely exercise
the compact heap. The existing quick test runs twice. The driver sets
`ZEEBRA_EQUALITY_JOBS=1` to prevent independent cases interleaving their
selection records. Each case keeps the test's own worker counts. Compare
the ordered selections, including batch boundaries. The private build
disables debug assertions because the stock heap invariant checker and
its mutation tests access the full entry layout directly.
