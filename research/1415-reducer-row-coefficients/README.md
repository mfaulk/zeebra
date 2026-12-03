# Reducer rows that share their element's coefficients (#1415, steps 2 and 3)

Note: [`docs/research/m37-reducer-row-coefficients.md`](../../docs/research/m37-reducer-row-coefficients.md).

## Go rule, written before the re-count

Step 1's count (`../1415-row-coefficient-count/`) was taken at `wide64` with full stored terms and a
hash-map output. Since then id-backed terms are the default (#1240) and the basis can be returned
as rows over shared columns (#1342), so the count is repeated on current `main` before any code.

- **Rows:** Eco-13, Chandrasekhar-H 13 and Katsura-12 at `m31` and `w59`, one worker,
  `--engine adaptive --column-basis`.
- **Counted:** what holds the library's peak, and what each of the issue's three steps removes
  from it: (1) columns and values in separate arrays, (2) a reducer row as columns and a reference
  to its element's coefficients, (3) 2-byte columns in a batch of at most 2^16 columns.
- **Go to the prototype only if** the counted cut in the library's peak from steps 1–3 is at
  least 20% on two of the three rows at either field. The share is of the sampled library peak,
  as in step 1's note.
- **Otherwise stop:** the note records the reject and no engine code is written.

The re-count went: `recount-tables.md`, from `recount.py` over `records/recount-*.jsonl.gz`.

## Gate for the default, written before the development read

`SigF4Options::shared_coefficients` off against on from one `--release` binary,
`--engine adaptive --column-basis`, each arm's flag explicit, `taskset`:

- ten rows at `m31` and `w59` on one worker, 5 rounds, the arm order alternating by round;
- Eco-13, Katsura-12, MQ-full 12 and Noon-9 at both fields on 16 workers, 3 rounds.

The default flips only if all of these hold:

1. the library's peak (`call_peak_rss_bytes`, median) is down at least 20% on two of Eco-13,
   Chandrasekhar-H 13 and Katsura-12, at `m31` and at `w59`, on one worker;
2. no row's paired median of on ÷ off exceeds 1.02 at 1 or 16 workers;
3. one basis digest per row across arms and worker counts, and the forced engine's work counters
   equal between the arms on every row.

One corrective iteration at most.

**Control, added before the read.** A two-row pre-check showed the off arm is not the code it
replaces: the change moves both forms of the pivot loop out of line (see the note, §4). So a third
arm runs a binary built at the re-count commit (`main` plus a harness-only edit) with neither
flag, and condition 2 is read on all three pairs: on ÷ off, off ÷ main and on ÷ main.

## The read

Three reads; conditions 1 and 3 held in each.

| Read | Commit, binary sha256 | Condition 2 | Tables, records |
|---|---|---|---|
| first, one worker | `1617e425`, `8b32b3a8ce3ac04f…` | failed on six rows at `w59` | `read-first-tables.md`, `records/read-first-w1.jsonl.gz` |
| second | `e56872f3`, `b64a257e32ee8588…` | failed on four rows at `w59`, one worker | `read-second-tables.md`, `records/read-second-*.jsonl.gz` |
| third | `39ccf106`, `884e4a6bffc16b14…` | met | `read-tables.md`, `records/read-*.jsonl.gz` |

The corrective iteration is the prefetch in `subtract_shared`, before the second read. The change
before the third is `as_chunks` in the two pivot loops, which clippy requires: the second read's
code could not ship. That is one change more than the gate allowed for, and the note says so. The
default is on.

## Files

| File | What |
|---|---|
| `recount.py`, `recount-tables.md` | the re-count's tables, from `records/recount-rss.jsonl.gz` (sampled) and `records/recount-counts.jsonl.gz` (counted) |
| `read.py` | `run` (timed arms), `counters` (forced engine, `--stages`), `tables` (the note's tables and the gate) |
| `read-tables.md` | the third read: `records/read-w1.jsonl.gz` (300 attempts), `records/read-w16.jsonl.gz` (72), `records/read-counters.jsonl.gz` (40) |
| `read-first-tables.md`, `read-second-tables.md` | the two reads before it |
| `kernel_shapes.rs` | the pivot loop's forms on their own (the note, §3); build line in its header |

## Reproducing

```bash
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1415 RUSTC_WRAPPER=""
cargo build --release -j24 --example m34_matrix                     # off and on arms
cargo build --release -j24 --example m34_matrix --features research-sigf4 \
    --target-dir $CARGO_TARGET_DIR/sigf4                             # counters
# main arm: the same build in a checkout of 42eb0a30, into $CARGO_TARGET_DIR/control
R=research/1415-reducer-row-coefficients; I=/buildcache/cargo-target/zeebra-1424/inputs
python3 $R/read.py run --bin $CARGO_TARGET_DIR/release/examples/m34_matrix \
    --control $CARGO_TARGET_DIR/control/release/examples/m34_matrix \
    --inputs $I --cpus 20 --workers 1 --rounds 5 --out w1.jsonl
python3 $R/read.py run --bin $CARGO_TARGET_DIR/release/examples/m34_matrix \
    --control $CARGO_TARGET_DIR/control/release/examples/m34_matrix \
    --inputs $I --cpus 16-31 --workers 16 --rounds 3 \
    --rows eco-13 katsura-12 mq-full-12-s0 noon-9 --out w16.jsonl
python3 $R/read.py counters --bin $CARGO_TARGET_DIR/sigf4/release/examples/m34_matrix \
    --inputs $I --cpus 20 --out counters.jsonl
python3 $R/read.py tables w1.jsonl w16.jsonl --counters counters.jsonl
```

The inputs are #1424's (`research/m37-scoreboard/m37_scoreboard.py inputs`), one directory per field and row.
