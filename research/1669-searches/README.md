# Replaying reducer searches in the round table (#1669)

**Measured at:** `cba048d423fb322a234dbb75ef39e47148c18353` (last revision
before #1884 retired the screen), with this overlay and panel scripts from
`b6282952e4a4e9d65ebdfcbbd064ddf7733f8cff`, 2026-12-13. Apple M4 Pro,
48 GiB, macOS 15.7.3 arm64, rustc 1.95.0, release without LTO.
[Results](../../docs/research/1669-searches.md) · [Counts](counts.md)

## Reproduce

Run from the repository root with both commits available in Git.
Use a fresh scratch directory. The two private builds keep the recorder
out of the replay. Only the three M31 dimensions needed here are compiled
into the matrix driver. The original [screen](../1653-table-rounds/README.md)
and its trace hashes remain available for the earlier measurements.

```sh
set -eu
s="$PWD/research/1669-searches"
scratch=$(mktemp -d)
export CARGO_PROFILE_RELEASE_LTO=false CARGO_INCREMENTAL=0 RUSTC_WRAPPER=""
unset CARGO_TARGET_DIR ZEEBRA_TABLE_TRACE
python3 "$s/prepare.py" "$scratch/capture" capture
python3 "$s/prepare.py" "$scratch/replay" replay
(cd "$scratch/capture" && cargo build --release --locked -j7 \
    --features research-table-trace,m34-narrow-shapes --example m34_matrix --example m33_qualify)
(cd "$scratch/replay" && cargo build --release --locked -j6 \
    --features research-table-rounds --example search)
bash "$s/capture.sh" "$scratch"
diff "$s/traces.sha256" "$scratch/traces.sha256"
python3 "$s/collect.py" "$scratch" > "$scratch/runs.jsonl"
python3 "$s/check.py" "$scratch"
gzip -nc "$scratch/runs.jsonl" > "$scratch/runs.jsonl.gz"
python3 "$s/summarize.py" "$scratch/runs.jsonl.gz"
```

Verify the committed record with `python3 summarize.py | diff - counts.md`
in this directory. Binary hashes identify local builds. Worker code 0
denotes the one-thread shipped arm, 1 and 8 the rounds arms.
The hashes in `traces.sha256` cover the new files. The collector also
checks the size and SHA-256 of each embedded lookup stream against #1653
and the basis digest prefix printed by its capture tool.

## Local trace format

Use only locally generated files. All numbers are little endian.
`ZB1669T2` is followed by a u64 length, that many bytes of original
`ZB1653T1` data and the search records below. All remaining words are u32.
The original event stream supplies batch boundaries and search counts.

- Each symbolic batch starts with the basis length. Each basis element in
  insertion order contributes N lead exponents, N shifted signature
  exponents, signature index and ratio rank.
- Each search contributes the run-wide monomial id, prior best reducer,
  previously scanned basis length, path (0 cached, 1 scan, 2 trie) and
  chosen reducer. The absent reducer is u32::MAX.
- Final interreduction has only search records. The reader checks their
  ids and consumes the records outside the symbolic replay.

The single-worker capture preserves FIFO order. Each reader takes 32
queries at a time from its round. The search phase includes the caller
and finishes before that round builds rows. The original piece settings
remain 16,384 terms, split 4, cap 0. The records retain deterministic
counts and digests only. This is a count experiment with no timing gate.
