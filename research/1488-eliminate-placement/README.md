# Where the 64-bit pivot loop lands in a build (#1488)

The note is [`docs/research/eliminate-code-placement.md`](../../docs/research/eliminate-code-placement.md).

**Measured at:** Zeebra `cf893e9f`, `eeb26560`, `c0635946`, `66549b26`, `0d33ead8`, `02487dce` and
`4395c20d` (the fix, tag `measured/1488-kernel-alignment`); `m34_matrix` built `--release` (thin
LTO, 16 codegen units) from a `git archive` of each commit, rustc 1.99.1. Threadripper PRO 5995WX,
**development mode**: one process on CPU 8 inside a `bench-reserve` reservation of CCDs 1–2, other
sessions building and measuring on the rest of the machine, 2026-12-03. The figures the note
uses are user-mode cycles; the seconds in the logs moved with the package clock and are not
publication figures.

Rows are from the M37 panel's catalog ([`research/1424-m37-panel`](../1424-m37-panel/README.md)).

| File | What |
|---|---|
| `k12-quiet.jsonl.gz` | Katsura-12 at `w59`, 5 rounds: the three builds with the inlined loop and two with the kernels out of line |
| `k12-pins.jsonl.gz`, `long-pins.jsonl.gz` | `02487dce` and `66549b26` as built, and `02487dce` with the kernels at +0, +16, +32 and +48 (`pin.py`); Katsura-12 (7 rounds), dense MQ-12 and Eco-13 (3 rounds) |
| `accept-k12.jsonl.gz`, `accept-long.jsonl.gz` | Three trees with the fix (`4395c20d`, and its diff applied to `66549b26` and `0d33ead8`) against the same three without |
| `loop-*.txt` | The inlined loop in three builds: share of the function's samples, address, offset in its 64-byte line, instruction |
| `kernel-02487dce.txt` | `subtract_shared`'s loop at `02487dce`, the same columns |
| `build.sh` | Builds one commit from a `git archive`, optionally patched, into its own target directory |
| `ab.sh`, `read.sh` | The read: N arms interleaved under `perf stat`, the order rotating each round |
| `frontend.sh` | Front-end, branch and store-to-load counters per build (the note's §1 table) |
| `summarize.py` | Prints a log's table |
| `hot.py` | Cuts a `perf annotate --stdio` listing down to one address range |
| `pin.py` | Scratch patch for `engine.rs` at `02487dce`: the kernels at a chosen offset. Not in `src/` |

## Reproducing

```sh
B=research/1488-eliminate-placement
for c in cf893e9f eeb26560 c0635946 66549b26 0d33ead8 02487dce; do $B/build.sh $c 12; done
for k in 0 16 32 48; do PIN=$k PATCH=$PWD/$B/pin.py $B/build.sh 02487dce 12 pin$k; done
$B/build.sh 4395c20d 12 fix-head
git diff --output=fix.diff 4395c20d~1 4395c20d -- src/grobner/sigf4/engine.rs
PATCH=$PWD/fix.diff $B/build.sh 66549b26 12 fix-66549b26
PATCH=$PWD/fix.diff $B/build.sh 0d33ead8 12 fix-0d33ead8

tools/bench-reserve.sh reserve
tools/bench-reserve.sh run zb-1488 8 $B/read.sh k12-pins.jsonl 8 7 "katsura-12@w59" \
    02487dce 66549b26 pin0 pin16 pin32 pin48
tools/bench-reserve.sh run zb-1488 8 $B/frontend.sh 8 3 katsura-12@w59 cf893e9f eeb26560 c0635946
tools/bench-reserve.sh release
python3 $B/summarize.py k12-pins.jsonl 02487dce 66549b26 pin0 pin16 pin32 pin48
```

`build.sh` and `read.sh` keep sources, targets and logs under `/buildcache/cargo-target/zeebra-1488`
(`ROOT`), and the reads take the catalog from `CATALOG`.
