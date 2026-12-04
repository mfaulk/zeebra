# #1606: the band census

The note is [`docs/research/m39-band-census.md`](../../docs/research/m39-band-census.md).

**Measured at:** see the note's header. `records.jsonl.gz` and `tables.md` are counts: `census.py`
drops every time and memory figure a reply carries. `modes-*.jsonl` are diagnostic timings (note
§6).

| File | What |
|---|---|
| `census.py` | `run` makes the attempts, `table` checks them and writes `tables.md` with the go rule, `trace` writes the band traces #1607's kernel replays |
| `records.jsonl.gz` | One line per attempt: 5 rows × 4 arms (`plain`, `serial`, `block-first`, `team`) |
| `tables.md` | Every table the note quotes, generated from the records |
| `traces.sha256` | What `census.py trace` printed for the full traces: each one's sampling, size and SHA-256. They are not committed (4 to 7 MB each); the capture is deterministic, and two processes wrote identical files |
| `traces-small/` | The same rows at `--products 60000 --window 8`, 50 to 124 KB each, committed for #1607's tests, with what `trace` printed for them |
| `modes.py` | Item 4: `run` starts `sparse_arm_screen` in fresh pinned processes with the band at each placement, `table` prints each process's ratios beside where its cells landed |
| `modes-capture.jsonl`, `modes-samples.jsonl`, `modes-noaslr.jsonl` | Those processes' last stdout lines: capturing as M38's screen did, reading the committed samples of `research/1572-sparse-arm-screen/`, and capturing under `setarch -R` |

## The instrument

`sigf4::band_census` (feature `research-band-census`, which turns on `research-lane-census`):
per thread, off until `start`. `m34_matrix --engine sig --workers 1 --band-census
serial|block-first` reports it as `band_census`; `--band-trace FILE` writes the banded pass's
sparse-arm reads. Its tests: `cargo test --release --lib --features research-band-census
band_census`.

## Reproducing

```sh
export CARGO_TARGET_DIR=<private target> RUSTC_WRAPPER=""
F=research-band-census,research-sigf4-split,m34-narrow-shapes
cargo build --release -j24 --features $F \
  --example m34_matrix --example m33_qualify --example sparse_arm_screen
E=$CARGO_TARGET_DIR/release/examples
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify $E/m33_qualify --out catalog.json

# The counts (about 4 minutes), then the tables and the verdict.
python3 research/1606-band-census/census.py run --catalog catalog.json \
  --matrix $E/m34_matrix --out records.jsonl --cpus 40-41
python3 research/1606-band-census/census.py table records.jsonl > research/1606-band-census/tables.md

# The traces for #1607: about 4,000,000 products a row, then the small committed ones.
python3 research/1606-band-census/census.py trace --catalog catalog.json --matrix $E/m34_matrix \
  --records records.jsonl --out traces --cpus 40          # compare with traces.sha256
python3 research/1606-band-census/census.py trace --catalog catalog.json --matrix $E/m34_matrix \
  --records records.jsonl --out research/1606-band-census/traces-small --products 60000 --window 8

# The two modes of the band figure: ten processes capturing, ten from the committed samples,
# six capturing without address-space randomization.
S=research/1572-sparse-arm-screen
python3 research/1606-band-census/modes.py run --screen $E/sparse_arm_screen --out capture.jsonl --cpu 56
python3 research/1606-band-census/modes.py run --screen $E/sparse_arm_screen --out samples.jsonl --cpu 56 \
  --samples $S/eco-13.sample,$S/katsura-12.sample
python3 research/1606-band-census/modes.py run --screen $E/sparse_arm_screen --out noaslr.jsonl --cpu 56 \
  --processes 6 --wrap 'setarch -R'
python3 research/1606-band-census/modes.py table capture.jsonl
```

The census and trace attempts run under `taskset` on the CPUs named (`--cpus`), and every `modes.py`
process on `--cpu`; keep them off a bench reservation's CPUs.

`catalog.py build` rewrites `research/1424-m37-panel/catalog-digests.json`; an unchanged `git diff`
there is the check that the catalog is M37's. `m34-narrow-shapes` builds only the kernel rows'
shapes (#1574), which is every row read here. `table` refuses the records unless every arm of a
row returns the same `reduced-basis-v1` digest, each census sums to its attempt's products, the
serial census agrees with the lane census arm by arm, and the block-first attempt makes the
two-worker attempt's products.

## The trace format

`BandTrace::to_bytes` / `from_bytes` in `src/grobner/sigf4/band_census.rs`, little-endian:

```text
"ZB1606B1" p:u32  pivots:u32  { lead:u32  n:u32  n x varint column gap  n x u32 value }
                  bands:u32   { rows:u8   n:u32  n x (varint pivot, u8 lanes) }
```

- A pivot is a sparse reducer row of the 31-bit lane: its lead column, then its `n` columns right
  of the lead, ascending (each gap is the column less the one before, the lead before the first),
  then their raw values below `p`. A pivot read by several bands of one batch is stored once.
- A band is `rows` adjacent targets of one batch in signature order (4, or fewer at a batch's
  end) and its sampled sparse-arm reducer reads in ascending lead column, the order one sweep
  over the band's columns makes them in. The sampling keeps the first `--window` of every *k*
  reads, counted as a band first makes each, so a band's kept reads are runs of the reads its
  first row made, not the whole band. A band with no kept read is not written.
- A read's byte: bit `k` of the low four is set when the band's row `k` applied the pivot under
  the signature rule with a nonzero multiplier; the high four mark, of those lanes, the ones still
  in their prefix (no earlier target applied yet). In a block-first trace every lane is.
- Multipliers and target rows are not stored: a replay draws multipliers, as M38's screen did.
  Dense-arm reads are not stored either, so a replay's cells are warmer than the engine's.
- `BandTrace::width` is the cell count a replay needs; `products` is each read's length once per
  lane.
