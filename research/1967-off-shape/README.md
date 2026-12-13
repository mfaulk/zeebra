# Off-shape conversion by splitting isolated factors (#1967)

[Finding and limits](../../docs/research/off-shape-conversion.md).
Counts on Apple M4 Pro, macOS 15.7.3 arm64, 2026-12-13. Zeebra `34b33358`
plus the probe in `44dcc5cb`. Rust 1.95.0, release library with default
features, thin LTO. The standalone probe uses the public FGLM API and
the exact `basis_m33` function from the lex pipeline example.

From the repository root with a clean target directory, run the following.

```sh
set -e
study=research/1967-off-shape
tmp=$(mktemp -d)
CARGO_TARGET_DIR="$tmp/target" CARGO_INCREMENTAL=0 bash "$study/run.sh" > "$tmp/replay.jsonl"
python3 -B "$study/summarize.py" "$tmp/replay.jsonl"
gzip -dc "$study/runs.jsonl.gz" | diff - "$tmp/replay.jsonl"
```

Run `python3 -B research/1967-off-shape/summarize.py` alone to check the
committed record against #1039. The SHA identifies the file as stored,
so compression changes that hash. The probe itself checks small outputs
against classical conversion before emitting each result.

- `census` records count every full operator, including implicit unit
  columns, in variable order. The dimension limit is raised just for this
  construction. No full classical walk is requested on the large controls.
- `row` records contain the split conversion's own counters. Cells and
  entries here exclude implicit columns. Products count scalar sequence
  and closure work, excluding the certificate. No times are retained.
