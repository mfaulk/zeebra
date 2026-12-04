# Monomial-table probes, re-taken for M38: records and scripts (#1410)

Raw material for [`docs/research/monomial-table-probes-m38.md`](../../docs/research/monomial-table-probes-m38.md),
which re-takes [#1454's study](../1410-monomial-table-probes/README.md) on `main` after id-backed
terms became the default (#1240).

**Measured at:** `7d430500` (`main` at `e1afad9d` plus `SigF4Options::table_prefetch`),
`examples/m34_matrix.rs` built with `--release --features research-sigf4` and
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, rustc 1.95.0. The study
binary is that commit plus `probes.patch`, built with `--features research-sigf4-probes`.
Development mode on an Apple M4 Pro laptop: unpinned, no reservation, shared with other agents'
builds; the load average is in every record.

| File | What it is |
|---|---|
| `probes.patch` | the study instrument, applied to `7d430500`: #1454's counters and table-only cache model, plus `source`, the source term's entry that `intern_times` reads under id-backed terms. `ZB_1410_ENTRY` sets the entry size the caches see. Not for merging |
| `probes.sh`, `probes/` | one solve a row at one worker; `pown-*` with the table's own 64-byte entries, `p32-*` with 32-byte entries modelled |
| `probes.py` | the study tables from `probes/` |
| `samples/`, `samples.py` | macOS `sample` top-of-stack lists, one worker, switch off, and the lookup's share of them |
| `ab.sh` | the interleaved A/B runner: one binary, `--table-prefetch` arms rotated each repetition, wall/user/system seconds from `/usr/bin/time -p` |
| `ab-w1.jsonl.gz`, `ab-w14.jsonl.gz` | one record per solve: the runner's JSON under `out`, plus arm, repetition, workers, load and process times |
| `summarize.py`, `tables.md` | the A/B tables; exits 1 on any digest or work-counter disagreement with `off` |

## Reproduce

```sh
export CARGO_TARGET_DIR=<target> RUSTC_WRAPPER=""
export CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
cargo build --release --features research-sigf4 --example m34_matrix --example m33_qualify
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify "$CARGO_TARGET_DIR/release/examples/m33_qualify" --out catalog.json
cp "$CARGO_TARGET_DIR/release/examples/m34_matrix" m34_switch
R=research/1410-m38-table-probes
ARMS=off,rolling:8,rolling:16,batched
ROWS="katsura-12@m31 mq-full-12-s0@m31 gen-chandrasekhar-h-12@m31"
$R/ab.sh ./m34_switch catalog.json ab-w1.jsonl 1 5 $ARMS $ROWS
$R/ab.sh ./m34_switch catalog.json ab-w14.jsonl 14 5 $ARMS $ROWS
python3 $R/summarize.py ab-w1.jsonl ab-w14.jsonl

# The study
git apply $R/probes.patch
cargo build --release --features research-sigf4-probes --example m34_matrix
$R/probes.sh "$CARGO_TARGET_DIR/release/examples/m34_matrix" catalog.json probes $ROWS
python3 $R/probes.py probes
git checkout -- . && git clean -f src/grobner/sigf4/table_probes.rs
```

To check the committed tables against the committed records:

```sh
cd research/1410-m38-table-probes
{ python3 summarize.py ab-w1.jsonl.gz ab-w14.jsonl.gz; echo; python3 probes.py probes; echo
  python3 samples.py samples/*.txt; } | diff - tables.md
```
