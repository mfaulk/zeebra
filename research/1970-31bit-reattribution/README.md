# #1970: the 31-bit gap to grobx by stage and per product, laptop stage

The note is
[`docs/research/1970-31bit-reattribution.md`](../../docs/research/1970-31bit-reattribution.md).
This directory holds the harness for the issue's read and the laptop's development run of it.
The pinned read is the bench host's and has not run.

**Measured at:** Zeebra `83483a9f` (tag `measured/1970-31bit-reattribution`), 2026-12-24.
Every binary was built from one `git archive` of that commit, outside the checkout, with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked` (rustc 1.95.0; stamp
`profile=release; opt-level=3; lto=thin; codegen-units=16; incremental=false`). grobx 0.202.2
`4062aef6` runs through `tools/external/grobx-driver` at that commit, built with `--release`
under its pinned rustc 1.99.1. Apple M4 Pro (10 performance and 4 efficiency cores, 48 GB),
macOS 15.7.3 arm64. **Development figures:** direct invocation, unpinned, on a machine another
session was building on (one-minute load 4.4–26.6 over the run). An 8-worker attempt has 8 threads
on 10 performance cores beside that load.

| File | What |
|---|---|
| `manifest.py` | `plan` writes the inputs and one `bench-job` manifest (`--set bench` is the issue's read, `--set laptop` this run); `check` validates a manifest with `tools/bench-job`'s own `validate` |
| `run.py` | runs a manifest by direct invocation where `bench-job` cannot run: `bench-job`'s plan and arm rotation, no pinning. `--no-compiler` (added for #1973, not used in this run) waits while a `rustc` is running and flags an attempt one ran beside |
| `tables.py` | `extract` (bench-job journals to records), `tables` (records to `tables.md`) |
| `records.jsonl.gz` | the laptop run's 420 attempts, one line each: cell, call time, digest, the whole Zeebra reply or grobx's statistics and round report |
| `tables.md` | `tables.py tables records.jsonl.gz` |

## Arms

Three repetitions a cell, arm order rotated one place per repetition.

| Arm | Binary | Command | Workers |
|---|---|---|---|
| `zeebra-exact` | `m34_matrix --features research-sigf4` | `--engine adaptive`: the scored dispatcher | 1, 8 |
| `zeebra-sig` | the same binary | `--engine sig --stages`: the signature route forced; stage clocks, remainder split, product counts, `band_rows` | 1, 8 |
| `zeebra-team` | `m34_matrix --features research-team-idle` | `--engine sig --stages --team-idle`: per-stage thread-seconds | 8 |
| `grobx-exact-t1`, `-t8` | `grobx-driver` 0.202.2 | `exact_reduction`, digest-only, 1 or 8 threads | 1, 8 |

Every Zeebra arm states the discovery tier's explicit limits, as the campaign's forced arms do
(`tools/campaign_manifest.py flags`); the laptop run shortens the solver's wall to 900 s.

## Rows

| Set | Rows | Fields |
|---|---|---|
| `bench`, the issue's | Katsura-13, Eco-13, Chandrasekhar-H 13, dense MQ-12 and MQ-14 (`mq-full-N-s0`), planted MQ-20 (`mq-dense-20-s20`) | 2³¹ − 1, BabyBear, KoalaBear |
| `laptop`, run here | Katsura-12 and 13, Eco-12 and 13, Chandrasekhar-H 12 and 13, dense MQ-11 and MQ-12, planted MQ-16 and MQ-20 | 2³¹ − 1, BabyBear |

- **Not run here:** dense MQ-14 (one probe took 32.6 s and 8.2 GiB at 8 workers; it was not
  timed at one worker, and is 27 attempts a field); and every row at KoalaBear. Both are the
  bench host's.
- **Planted MQ-20 at BabyBear has no Zeebra side:** `m34_matrix` at this commit instantiates no
  20-variable BabyBear shape and refuses. The run's manifest was written before `plan` learned
  to leave such a cell out, so the records hold its 15 refused attempts and grobx's 6 samples.
- Katsura, Eco and dense MQ come from `m33_qualify --input-only`, as the M36 and M37 panels'
  rows do; planted MQ from `sig_f4_study --generate --input-only`; Chandrasekhar-H from
  `tools/m34_public_corpus.py`. A row the challenge campaign also holds is checked against the
  identity frozen in `research/1442-campaign/manifest.json`.
- The laptop reads five of the issue's six rows at two of its three fields. That is not the
  pinned read: the machine, the instruction set and the load differ.

## Binaries of this run

| Binary | SHA-256 |
|---|---|
| `m34_matrix`, `research-sigf4` | `d7284011171ed08155fd447450acf89e41024b6de017edce577cdd964f81fca0` |
| `m34_matrix`, `research-team-idle` | `261664a9fd2b9311ff0420143f65c27da5f4af5f78497b4850d3481d8721581e` |
| `grobx-driver` 0.202.2, driver build `86c5b4c18715…` | `a4fa1ebeeba171e1f1356ee3267ea3cae5b814779c8b9c2a3449c0c1d485d800` |
| `m33_qualify`, `sig_f4_study` (generators) | `6257018c629b…`, `346d9dda74c5…` |

## Reproducing the tables

```sh
python3 research/1970-31bit-reattribution/tables.py tables \
    research/1970-31bit-reattribution/records.jsonl.gz | diff - research/1970-31bit-reattribution/tables.md
```

`tools/ci-research.sh default` runs that and the three scripts' `--self-test`.

## The laptop run

```sh
C=83483a9fda0c99bbefb242e76cd68adfc1a9c774
S=<scratch>; mkdir -p "$S/src" "$S/bin/sig" "$S/bin/team"
git archive -o "$S/src.tar" "$C"; tar -xf "$S/src.tar" -C "$S/src"
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
(cd "$S/src" && CARGO_TARGET_DIR=$S/target/sig cargo build --release --locked \
    --features research-sigf4 --example m34_matrix --example sig_f4_study --example m33_qualify)
(cd "$S/src" && CARGO_TARGET_DIR=$S/target/team cargo build --release --locked \
    --features research-team-idle --example m34_matrix)
(cd "$S/src/tools/external/grobx-driver" && CARGO_TARGET_DIR=$S/target/grobx cargo build --release --locked)
# copy the examples to $S/bin/sig, the team build's m34_matrix to $S/bin/team, the driver to $S/bin
python3 research/1970-31bit-reattribution/manifest.py plan --set laptop --mode dev --wall-s 900 \
    --bin "$S/bin/sig" --matrix "$S/bin/sig/m34_matrix" --team "$S/bin/team/m34_matrix" \
    --grobx "$S/bin/grobx-driver" --inputs "$S/inputs" --commit "$C" --agent <id> > "$S/laptop.json"
python3 research/1970-31bit-reattribution/manifest.py check "$S/laptop.json"
python3 research/1970-31bit-reattribution/run.py "$S/laptop.json" "$S/run"
gzip -n -c "$S/run/attempts.jsonl" > research/1970-31bit-reattribution/records.jsonl.gz
```

A manifest's limits are enforced by `run.py` itself: it kills an attempt at the manifest's wall
or when the child's resident set, polled by pid five times a second, passes `--rss-gib`
(`tools/rss-guard.sh` needs `/proc`). Nothing was killed in this run.

The driver of this run was built from the worktree's `tools/external/grobx-driver`, whose files
are the archive's.

## The bench-host read

Not run. The commands are in the note's *What remains*.
