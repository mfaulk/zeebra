# #1788 small-field panel

[Declaration and limits](../../docs/research/small-field-panel.md) committed at
`b757149a` before any solver run for this study. Source tree for generation
and verification at that commit (code unchanged from `358cf429`). Apple M4 Pro,
macOS 15.7.3 arm64, 2026-12-13. Local debug build, rustc 1.95.0, no incremental
compilation or debug symbols. The external programs were grobx-driver (release,
grobx 0.202.1 at `0ac297af76c594162e0de80578be9a84e0d3d795`) and msolve 0.11.0.
Only input and answer digests are evidence here. No performance inference.

Use the [pinned driver](../../tools/external/grobx-driver/README.md) as GROBX,
and set GAMBA to [gamba](https://github.com/gblanco92/gamba) checked out at
`f18c2db3a288f20f63f752b44e0171cf1cb86163`. Keep upstream fixtures local.
From the repository root with msolve on PATH and the default target directory:

```sh
CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0 cargo build --features research-sigf4 --bin zeebra --example sig_f4_study
dir=research/1788-panel
python3 -B "$dir/replay.py" --bin target/debug/examples --cli target/debug/zeebra \
  --grobx "$GROBX" --gamba "$GAMBA/examples" --smoke > /tmp/1788-replay.jsonl
python3 -B "$dir/summarize.py" /tmp/1788-replay.jsonl
gzip -dc "$dir/runs.jsonl.gz" | diff - /tmp/1788-replay.jsonl
```

Without --smoke, replay prints the 38 input identities for comparison with
`inputs.json`. With --smoke it verifies that file first, including upstream
byte hashes, then runs only the 10 smoke systems. It reuses #1351's T1 CLI
arguments, input and answer handling, and adds the grobx raw exact arm.
Run `python3 -B research/1788-panel/summarize.py` for an offline check of
coverage, input binding and three-way equality in the committed record.
