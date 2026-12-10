# #1824: the adapter's share of the `zeebra` command line's time outside the engine

The note is [`docs/research/1824-cli-adapter-text.md`](../../docs/research/1824-cli-adapter-text.md).

**Measured at:** `a6543caf` (tag `measured/1824-cli-msolve-layout`, the `after` arm) against
`main` at `e32594ca` (the `before` arm). Each `zeebra` was built with
`cargo build --release --features external-runners --bin zeebra` under
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, rustc 1.95.0,
aarch64-apple-darwin. Binary SHA-256 prefixes: `before` `a957d2fb1cec31f6`, `after`
`6ea968d5c0f9bf2b`.

**Machine:** an Apple M4 Pro laptop (14 cores), unpinned and shared with other agents' builds:
load average 17 to 9 over `runs-t1`, 9 to 8 over `runs-t4`. Development figures.

The instrument is #1800's, unchanged:
[`research/1800-cli-outside-engine/`](../1800-cli-outside-engine/README.md) (`bench.sh`,
`summary.py`), on the same three inputs (`chandrasekhar-h-12.ms` `0f4a3e662471dd84`, `mq12.ms`
`341f9f44e8a6a3e1`, `k9.ms` `967cc6e3e4137b3d`). The reference answers were printed by the `before`
binary and have #1800's SHA-256 prefixes (`5f41e69cfba4064f`, `9778e0c937fb0519`,
`0ba99dd5cdb8a628`), so they are also `1cff7272`'s.

| File | What |
|---|---|
| `runs-t1.tsv.gz` | one worker, 5 repetitions, arms `before`, `after`, interleaved |
| `runs-t4.tsv.gz` | four workers, 5 repetitions, arms `before`, `after`, interleaved |
| `tables.md` | `summary.py`'s median and minimum per stage, every figure the note quotes |

`wall(time)` and `cpu(user+sys)` are `/usr/bin/time -l`'s, at 10 ms resolution, so their `k9`
rows are noise.

## Reproducing

```sh
B=research/1800-cli-outside-engine
# REF holds the before arm's answers: zeebra-before -f "$IN/<row>.ms" -o "$REF/out-main-<row>.txt"
bash $B/bench.sh "$IN" "$REF" runs-t1.tsv 5 before=zeebra-before after=zeebra-after
THREADS=4 bash $B/bench.sh "$IN" "$REF" runs-t4.tsv 5 before=zeebra-before after=zeebra-after
gzip runs-t1.tsv runs-t4.tsv
python3 $B/summary.py runs-t1.tsv.gz runs-t4.tsv.gz > tables.md
```

No run's answer differed from the reference (`bench.sh` writes a `DIFFERS` line when one does,
and `summary.py` refuses a file holding one).
