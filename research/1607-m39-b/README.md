# #1607: the four-row band (M39 package B)

The note is [`docs/research/m39-b-band.md`](../../docs/research/m39-b-band.md).

**Measured at:** see the note's header.

| File | What |
|---|---|
| `manifest.py` | Writes the `bench-job` manifest of step 1's screen: one process reads #1606's four full traces |
| `verdict.py` | Reads a finished screen job (or saved reply lines) and prints each family's per-process ratios, the control, and `VERDICT: pass` or `fail` under the rule the issue states |
| `screen-a6ee.jsonl`, `screen-a6ee-flagged.jsonl` | Job `a6ee269a7426`'s reply lines: the 10 unflagged processes the note quotes, and the 5 the clock rule flagged |
| `screen-21b1.jsonl`, `screen-21b1-flagged.jsonl` | The first screen job, `21b1bf653bee`: 4 unflagged and 5 flagged |
| `read.py` | The off arm and step 3 as one job: `manifest`, `extract`, and `tables`, which prints every table of the note's §5 with the gate's clauses |
| `records.jsonl.gz` | Job `a8ff779ddc94`, one line per attempt: the read that decides |
| `tables.md` | What `read.py tables records.jsonl.gz` printed |
| `records-incremental.jsonl.gz`, `tables-incremental.md` | Job `f13fbf073ecf` and its tables (the note's §3 and §4), withdrawn: its `band`, `off` and `main` arms were built with `CARGO_INCREMENTAL=1`. `read.py` at `7765e4ae` printed the tables; today's reads a different set of arms |
| `offarm-void.jsonl.gz` | The first off-arm job, `01c1dcc285ee`, void by the clock rule; nothing is quoted from it |

## The instrument

`examples/band_screen/` replays a `ZB1606B1` band trace (`research/1606-band-census/census.py
trace`) through the shipped one-row loop, a control arm that is the shipped loop again, and the
four-lane kernels. Each variant's time is the minimum over rounds of a sample; a reply is one JSON
line (`band-screen-v1`) with, for each trace, each variant's nanoseconds per product, its ratio to
the shipped loop and to the control, and where the band's cells landed modulo 64. Its tests check
every kernel against the shipped loop, cell for cell: `cargo test --release --example band_screen`.

## Reproducing step 1

```sh
export CARGO_TARGET_DIR=<private target> RUSTC_WRAPPER=""
cargo build --release -j24 --example band_screen
B=$CARGO_TARGET_DIR/release/examples/band_screen

# The traces: research/1606-band-census/README.md, "Reproducing" (census.py trace --out DIR).
# A look outside the queue, pinned off the measurement CPUs:
taskset -c 56 $B --traces DIR/eco-13.bandtrace,DIR/katsura-12.bandtrace

# The deciding screen, a dev-mode job:
python3 research/1607-m39-b/manifest.py --binary $B --commit $(git rev-parse HEAD) \
  --agent "$(scripts/agent/zb-claim.sh id)" --traces DIR > manifest.json
tools/bench-job submit --unattended manifest.json
python3 research/1607-m39-b/verdict.py <job directory> --save screen.jsonl
```

## Reproducing the off arm and step 3

The band's binary is `m34_matrix` at `measured/1607-band-clean` and Z0's is `measured/1605-z0`.
Build each from a `git archive` of its commit in an empty target directory, with incremental
compilation off: the workstation's shells export `CARGO_INCREMENTAL=1`, and an incremental
`--release` build reads 5–18% slow on Noon and 64-bit rows (#1626). `FIELD=DIR` holds
`<row>/record.json` as #1573's manifest wrote it.

```sh
RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 --example m34_matrix
python3 research/1607-m39-b/read.py manifest \
  --inputs m31=DIR/m31 koalabear=DIR/koalabear w59=DIR/w59 babybear=DIR/babybear \
  --agent "$(scripts/agent/zb-claim.sh id)" --z0 6cf14a21=Z0_BIN --band 179e9996=BAND_BIN \
  > manifest.json
tools/bench-job submit --unattended manifest.json
python3 research/1607-m39-b/read.py extract <job directory> records.jsonl.gz
python3 research/1607-m39-b/read.py tables records.jsonl.gz
```

The job is 704 attempts and ran 53 minutes. Do not compile on the host while it runs: a build on
other cores moves the boost clock and the clock rule voids the session.
