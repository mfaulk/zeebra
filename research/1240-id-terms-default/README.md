# #1240: id-backed signature-basis terms, the default decision

Evidence for [`docs/research/m37-id-terms-default.md`](../../docs/research/m37-id-terms-default.md).

**Measured at:** `561fc39b` (tag `measured/1240-id-terms-default`), `examples/m34_matrix.rs` built
with `--release`: plain for the timed attempts, `--features research-sigf4` for the counters.
Development mode on the bench host, no reservation, 2026-12-02.

## The gate, written before any read

`SigF4Options::id_terms` becomes the default if all of these hold:

1. **Time.** No row's median paired ratio, on ÷ off, is above 1.02 at 1 worker or at 16, read
   through the polynomial entry point and through `--column-basis`.
2. **Same work.** Every `reduced-basis-v1` digest is unchanged, and so is every work counter.
3. **Memory.** With `--column-basis` on both arms, the library's peak (`call_peak_rss_bytes`)
   falls by at least 20% on two of the three memory rows: Eco-13, Chandrasekhar-H 13, Katsura-12.

A pair above 1.02 is re-read once, with more rounds, before it counts as a miss: the read is
development mode on a shared host. A row that still misses gets one corrective change at most.

**Outcome:** met on every clause, with nothing re-read. The default is flipped in the same PR.

## Files

| File | What it is |
|---|---|
| `read.py` | `run`: the timed attempts. `counters`: the work counters. `tables`: the tables and the gate |
| `records/w1-m31.jsonl.gz`, `records/w1-w59.jsonl.gz` | One worker, 5 rounds, 10 rows a field, 4 arms: 200 attempts each |
| `records/w16.jsonl.gz` | 16 workers, 3 rounds, 4 rows at both fields, 4 arms: 96 attempts |
| `records/counters.jsonl.gz` | The forced signature engine with `--stages`, once per row and arm |
| `tables.md` | `read.py tables` over the records |

The arms are `--no-id-terms` and `--id-terms`, each with and without `--column-basis`, all on
`--engine adaptive`.

## Reproduce

The inputs are #1424's (`research/m37-scoreboard/m37_scoreboard.py inputs`). Check
`tools/bench-reserve.sh status` and `Cpus_allowed_list` first.

```bash
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1240 RUSTC_WRAPPER=""
mkdir -p $CARGO_TARGET_DIR/bin
cargo build --release -j24 --example m34_matrix
cp $CARGO_TARGET_DIR/release/examples/m34_matrix $CARGO_TARGET_DIR/bin/m34_matrix-plain
cargo build --release -j24 --features research-sigf4 --example m34_matrix
cp $CARGO_TARGET_DIR/release/examples/m34_matrix $CARGO_TARGET_DIR/bin/m34_matrix-research
R=research/1240-id-terms-default; B=$CARGO_TARGET_DIR/bin; I=/buildcache/cargo-target/zeebra-1424/inputs
python3 $R/read.py run --bin $B/m34_matrix-plain --inputs $I --cpus 40 --workers 1 --rounds 5 --fields m31 --out w1-m31.jsonl &
python3 $R/read.py run --bin $B/m34_matrix-plain --inputs $I --cpus 56 --workers 1 --rounds 5 --fields w59 --out w1-w59.jsonl &
python3 $R/read.py counters --bin $B/m34_matrix-research --inputs $I --cpus 24 --out counters.jsonl
wait
python3 $R/read.py run --bin $B/m34_matrix-plain --inputs $I --cpus 32-47 --workers 16 --rounds 3 \
  --rows eco-13 katsura-12 mq-full-12-s0 noon-9 --out w16.jsonl
for f in w1-m31 w1-w59 w16 counters; do gzip -9 -n -c $f.jsonl > $R/records/$f.jsonl.gz; done
python3 $R/read.py tables $R/records/w1-m31.jsonl.gz $R/records/w1-w59.jsonl.gz \
  $R/records/w16.jsonl.gz --counters $R/records/counters.jsonl.gz > $R/tables.md
```

## The pinned read (`pinned/`)

**Measured at:** `a4ddd683` (PR #1494's head; tag `measured/1240-id-terms-pinned`), `m34_matrix`
built from `git archive` with `--release`; `tools/bench-job` job `acf9a6a6c224` in publication
mode on CPUs 8–23 under the exclusive reservation, 2026-12-02, 5 repetitions.

| File | What |
|---|---|
| `manifest.py` | writes the job's manifest from a Z0 manifest |
| `manifest.json` | the manifest as submitted |
| `report.md` | `tools/bench-job report acf9a6a6c224 --baseline off --bound 1.02` |
