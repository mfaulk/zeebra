# The reducer search's lead index (#1434)

The note is [`docs/research/m37-reducer-index.md`](../../docs/research/m37-reducer-index.md).
This directory is the laptop stage; the bench-host stage is in [`bench-host/`](bench-host/README.md).

**Measured at:** Zeebra `0a2336e7` (base, `origin/main`) against `0084228d` (the index), both built
`--release` with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`; Apple M4
Pro laptop (macOS, arm64), one worker, **unpinned**, 2026-12-01. The clocks are laptop ratios only:
the issue's timed accept is a paired A/B on the bench host.

| File | What |
|---|---|
| `counts.jsonl.gz` | Per row and arm: the `reduced-basis` digest, every non-clock `SigF4Statistics` count, `reducer_lookups` and `reducer_scanned` from the `research-sigf4-usage` build |
| `ab.jsonl.gz` | Interleaved timed attempts, alternating which arm runs first: Noon-9 5 rounds, the other rows 3 |
| `session.sh` | The reads, as one script |
| `summarize.py` | Prints every figure the note states |

Rows: Noon-9, Noon-10, Katsura-12, Eco-12 and MQ-11 (`mq-random-11-s0`) at 2⁶⁴ − 353 through
`sig_f4_study --generate`, and Chandrasekhar-H 12 from M34's public catalog at 2⁶⁴ − 59.

## Reproducing

```sh
export RUSTC_WRAPPER="" CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
# At each of the two commits, into its own CARGO_TARGET_DIR:
cargo build --release --features research-sigf4-usage --example sig_f4_study   # UBASE / UINDEX
cargo build --release --features research-sigf4 --example sig_f4_study         # TBASE / TINDEX

UBASE=… UINDEX=… TBASE=… TINDEX=… research/1434-reducer-index/session.sh OUT
python3 research/1434-reducer-index/summarize.py
```

The committed archives were taken by the same commands run one step at a time and packed from
their outputs.
