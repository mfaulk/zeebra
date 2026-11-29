# #1228 checkpoint sizes (laptop, development figures)

**Measured at:** `4a1de08b`, 2026-11-29, macOS/arm64 M4 Pro laptop, one worker, unpinned, default
release profile (fat LTO). Binary sha256 prefix `d793690520460847`. Analysis:
[`docs/research/f4-checkpoint-resume.md`](../../docs/research/f4-checkpoint-resume.md) §3.

- `sizes.tsv` — `examples/f4_checkpoint_sizes.rs` for Katsura-12, Eco-13 and Cyclic-7: one row per
  stop at ¼, ½ and ¾ of the batch count, with checkpoint bytes, timings and whether the resumed
  run returned the uninterrupted basis.
- `peak-rss.txt` — the uninterrupted runs (`... full`) under `/usr/bin/time -l`.
- `uptime.txt` — load before and after the session.

Reproduce:

```bash
cargo build --release --example f4_checkpoint_sizes
B=target/release/examples/f4_checkpoint_sizes
for s in "katsura 12" "eco 13" "cyclic 7"; do $B $s; done > sizes.tsv
for s in "katsura 12" "eco 13" "cyclic 7"; do /usr/bin/time -l $B $s full; done
```
