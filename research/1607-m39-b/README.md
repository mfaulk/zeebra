# #1607: the four-row band (M39 package B)

The note is [`docs/research/m39-b-band.md`](../../docs/research/m39-b-band.md).

**Measured at:** see the note's header.

| File | What |
|---|---|
| `manifest.py` | Writes the `bench-job` manifest of step 1's screen: one process reads #1606's four full traces, nine times |
| `verdict.py` | Reads a finished job (or saved reply lines) and prints each family's per-process ratios, the control, and `VERDICT: pass` or `fail` under the rule the issue states |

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
