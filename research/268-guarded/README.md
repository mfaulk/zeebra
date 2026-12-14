# Guarded keys in conventional F4 (#268)

The private runner changes the serial symbolic queue's deduplication map.
The reference uses full keys, guard tries one u64 with a high guard bit
in each lane, and tiny forces one data bit to exercise the full-key
fallback. All three use the same binary and hash builder. No library
change. Decision before collection: advance only for at least 20% lower
peak RSS (median paired guard / stock at most 0.80 on each family)
and exact answers on every solve. No timing decision.

The three M31 inputs are from the [#1939 census](../1939-width/README.md).
To regenerate them use its controls command with a directory containing
`sig_f4_study`. Keep only the three records below, in order. The original
run reused the cached Cyclic-7 input and the two records from
`research/1935-f4-remainder-clocks/catalog-extra.json.gz`.
The checker verifies input and result digests against #1939.

From the repository root in bash, with `bin` pointing to that directory:

```bash
set -eu
study=research/268-guarded
scratch=$(mktemp -d)
python3 -B research/1939-width/catalog.py controls "$bin" |
  python3 -c 'import json,sys; rows=json.load(sys.stdin); json.dump([rows[i] for i in (0,1,3)],sys.stdout,separators=(",",":"))' > "$scratch/controls"
unset CARGO_TARGET_DIR
export CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false RUSTC_WRAPPER="" CARGO_BUILD_JOBS=6
python3 -B "$study/prepare.py" "$scratch/work"
(cd "$scratch/work" && cargo build --release --locked --features research-sigf4 --example m34_matrix)
deps=$scratch/work/target/release/deps
rustc --edition 2021 --test -O "$study/key.rs" -o "$scratch/test"
"$scratch/test"
rustc --edition 2021 --test -O -C overflow-checks=off -L "dependency=$deps" \
  --extern zeebra="$(ls "$deps"/libzeebra-*.rlib)" "$study/overflow.rs" -o "$scratch/overflow"
"$scratch/overflow"
python3 -B "$study/collect.py" "$scratch" > "$scratch/replay.jsonl"
python3 -B "$study/summarize.py" "$scratch/replay.jsonl"
```

The record has one line per fresh process. `peak` is process high-water
RSS in bytes at solver return, before serializing the answer.
`words` and `full` sum map cardinalities at drop across batches.
The collector sorts complete terms and polynomials and compares the
serialized exponent arrays and canonical field residues within each
triple. Every permutation of the arms occurs once per fixture.

[Results and scope](../../docs/research/monomial-representation.md).
Measured at `8e31c62979b6b5aac6de2b4872ae5f76ad61d4f2` on
`f618c876`, 2026-12-14 UTC. Apple M4 Pro, macOS 15.7.3 arm64, rustc
1.95.0, one worker, release without LTO. Darwin reports ru_maxrss in
bytes. To verify the archived record without a build, run
`python3 -B research/268-guarded/summarize.py`.
