# #1189 item 1: the AO-field panel against grobx

The data behind [`docs/research/ao-field-panel.md`](../../docs/research/ao-field-panel.md).

**Measured at:** `27e4afd8` (the `m34_matrix` harness commit on `bench/1189-ao-field-panel`; `src/`
identical to `origin/main` at `15a70eb8`). grobx 0.155.1 at `8005a2a1` through the pinned
`tools/external/grobx-driver`, built on the development host (`grobx-driver` sha256
`c616976bda7b6c16…`). Development mode only, on a laptop: no figure here decides anything.

| File | What it is |
|---|---|
| `panel.json` | The declared panel: six fields (four AO fields plus BN254 and BLS12-381 as capability rows), five structured families, three tasks, the arms, the worker counts and what is excluded and why |
| `catalog.py` | Writes the panel as `corpus-instance-v1` records (42). Katsura, Eco, Cyclic and Noon come from `m33_qualify --input-only`; at the pairing fields their small-integer coefficients are lifted from the m31 and goldilocks records, which must agree. Chandrasekhar-H is reduced from its M34 input at every prime |
| `catalog-digests.json` | The catalog's SHA-256 and every record's `normalized_input_digest`. The 13 records this panel shares with #1162/#1200 (for example `katsura-12@babybear`) have the same digests there. The catalog itself is not committed |
| `probe.py` | Development-mode probe: per record `f4/gb`, `adaptive/gb` and `adaptive/point` at 1 and 14 workers, then `grobx/gb`, `grobx-certified/gb` and `grobx/lex` at one worker |
| `probe-dev.jsonl` | Every attempt (350), stopped, timed-out and refused attempts included |
| `summarize.py` | Band table and capability rows (default), `--price panel.json` (the manifest) |

## Reproduce

```sh
export RUSTC_WRAPPER="" CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
export CARGO_TARGET_DIR=<off $HOME, e.g. /buildcache/cargo-target/zeebra-1189> TMPDIR=$CARGO_TARGET_DIR/tmp
cargo build --release --features research-sigf4 --example m34_matrix --example m33_qualify
B=$CARGO_TARGET_DIR/release/examples
python3 research/1189-ao-field-panel/catalog.py build --qualify $B/m33_qualify --out $CARGO_TARGET_DIR/catalog.json
python3 research/1189-ao-field-panel/probe.py --matrix $B/m34_matrix --grobx <grobx-driver> \
  --catalog $CARGO_TARGET_DIR/catalog.json [--ids a@m31,b@babybear] [--workers 1,16] --out probe.jsonl
python3 research/1189-ao-field-panel/summarize.py research/1189-ao-field-panel/probe-dev.jsonl [--workers 14]
python3 research/1189-ao-field-panel/summarize.py research/1189-ao-field-panel/probe-dev.jsonl --price research/1189-ao-field-panel/panel.json
```

On the bench host, `tools/external/provision-grobx.sh` builds the driver. On the macOS/arm64
development host the same pinned source and lockfile were built by hand, because the script hard-codes
`-C target-cpu=x86-64-v3`:

```sh
cd tools/external/grobx-driver && CARGO_TARGET_DIR=<dir> RUSTC_WRAPPER='' RUSTFLAGS='-C target-cpu=native' \
  CARGO_PROFILE_RELEASE_LTO=fat CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 cargo build --release --locked
```

## Session

- Host: Apple M4 Pro, 14 cores (10 performance, 4 efficiency), macOS 15 (Darwin 24.6). No
  `taskset`, no CPU reservation, no load gate; attempts ran one at a time, unpinned, while other
  agents built in sibling worktrees (load average 3.4–6.6).
- Zeebra profile: release with thin LTO and 16 codegen units, not the repository's fat-LTO
  release profile. grobx driver: release, fat LTO, one codegen unit, `target-cpu=native`.
- Wall budget 120 s per attempt (the panel's envelope is 300 s); grobx's memory cap 16 GiB.
- Worker counts: 1 and 14. The panel declares 16; 14 is every core on this host. The pinned grobx
  driver refuses `workers != 1` outside its thread probe, so every grobx attempt is one worker.

## Not done here

- Item 2 (AO permutation generators): waits on the owner decision on #1189.
- The deciding read: the bench host, a CCD reservation, the declared 300 s wall and 16 workers,
  and the fat-LTO release profile.
- A grobx multi-worker arm: the pinned driver would need a revision that admits `workers > 1`.
- grobx one-point: the driver has no point objective; the panel's point task is Zeebra-only.
