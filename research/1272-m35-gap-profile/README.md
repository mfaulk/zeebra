# #1272: M35's remaining gap to grobx, attributed

Evidence for [`docs/research/m35-gap-profile.md`](../../docs/research/m35-gap-profile.md).

**Measured at:** `28b86c21` (tag `measured/1272-harness`), `sig_f4_study` with
`--features research-sigf4`; grobx 0.155.1 at `8005a2a1`. Counts are deterministic. Every clock and
resident-memory sample is development mode: one process on one unreserved CPU of the bench host.

## Files

| File | What it is |
|---|---|
| `profile.py` | Runs one pinned process per row for either solver, samples the solver's `VmRSS`, and renders the tables |
| `harness_rss.py` | Splits `m34_matrix`'s sampled peak at the end of the library call (the note's §4.1) |
| `manifest.py` | Writes the two development-mode `tools/bench-job` manifests for the stage read. Not run: see below |
| `tables.md` | `profile.py tables` over the records |
| `records/zeebra-counts.jsonl.gz` | 13 runs of the plain build: 9 rows, the `--id-terms` arms, and Chandrasekhar-H 14 under the default interreduction budget (`ch-14-default`) |
| `records/zeebra-split.jsonl.gz` | 7 runs with `research-sigf4-split`: products by what each row became |
| `records/grobx.jsonl.gz` | grobx's per-round report on the 9 rows |
| `records/monte-carlo-eco12.jsonl` | `monte_carlo_zeros --target eco12-wide64`, exact and screened |
| `records/harness-rss.jsonl` | `harness_rss.py` on #1163's binary (`3ac06442`) |

## Reproduce

Inputs are #1163's (`research/1163-m35-confirmation/confirm.py inputs`): a catalog and one
`grobx.json` per row. Pick an unreserved CPU from `Cpus_allowed_list` first.

```bash
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1272 RUSTC_WRAPPER=""
cargo build --release --features research-sigf4 --example sig_f4_study -j24
B=$CARGO_TARGET_DIR/release/examples/sig_f4_study
I=/buildcache/cargo-target/zeebra-1163/inputs
python3 research/1272-m35-gap-profile/profile.py zeebra --bin $B --catalog $I/catalog.json \
  --cpu 44 --out zeebra.jsonl 'eco-13|eco-13|wide64|' 'ch-13|gen-chandrasekhar-h-13|wide64|'
python3 research/1272-m35-gap-profile/profile.py grobx --driver <grobx-driver> --inputs $I \
  --cpu 45 --out grobx.jsonl 'eco-13|wide64/eco-13'
python3 research/1272-m35-gap-profile/profile.py tables zeebra.jsonl grobx.jsonl
```

Chandrasekhar-H 14 needs raised limits, about 9 GiB and 150 s:
`'ch-14|gen-chandrasekhar-h-14|p64|--live-gib 48 --matrix-side 20000000 --interreduction-live-gib 48'`.
Without the last flag it runs to the wall budget at 11 GiB.

## Not done here

The `tools/bench-job` stage read. Jobs `f24ed7171452` and `13e55d96df2a` were submitted in
development mode and cancelled unrun: the CCD lock was held by a 1,269-cell job for the whole
session. `manifest.py --job stages|n14` rebuilds both manifests.
