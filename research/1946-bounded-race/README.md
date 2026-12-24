# #1946: a bounded race of two routes under one budget, laptop stage

The note is [`docs/research/1946-bounded-race.md`](../../docs/research/1946-bounded-race.md).
This directory holds the harness-level race, its tests, and the laptop's development read at 8
workers. The scored read at 32 workers is the bench host's and has not run.

**Measured at:** Zeebra `a1476c3476f75a8e6a80996cda54722f8dde35b1` (tag
`measured/1946-bounded-race`), 2026-12-24. That commit's `src/` and `examples/` are `main`
`e924fecb`'s; it adds only this directory. `examples/m34_matrix` was built from that tree with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --features research-sigf4`
(rustc 1.95.0; the release profile of `Cargo.toml`, thin LTO and 16 codegen units), outside the
checkout. Apple M4 Pro (10 performance and 4 efficiency cores, 48 GB), macOS 15.7.3 arm64.
**Development figures, unpinned, laptop:** direct invocation on a machine another session was
timing and building on (one-minute load 4.5 to 12.4 at an attempt's start, median 8.3). A race
runs 4 + 4 workers and a solo arm 8 on 10 performance cores beside that load.

| File | What |
|---|---|
| `race.py` | the race (`race`), the commands, the rows and the held-out families; `stops`, `run`, `observe`, `half`, `records`, and `one` (a single race as one command with one reply line) |
| `race_test.py` | the race's logic over stand-in children: winner, kill at the probe, footprint, the split, reaping on every path |
| `tables.py` | `pack` (a run's journals to records), `tables` (records to `tables.md`), the scoring and the rule that chooses k |
| `records.jsonl.gz` | 673 records: 48 `stop` (34 run, 14 skipped as not a stop fixture), 561 `attempt`, 34 `observe`, 30 `half` |
| `tables.md` | `tables.py tables records.jsonl.gz` |

## What ran

| Pass | Records | What | Child wall (s) |
|---|--:|---|--:|
| `stops` | 34 | step 1: `sig`, `f4` and `adaptive` under `--wall-s` 5, 15, 60 at 8 workers and 5, 15 at 4, once with `--wall-grace-s 1`, and under SIGTERM and SIGKILL sent at 5 s | 569 |
| `run` | 561 | 17 rows × 3 repetitions × 11 arms: `f4`, `sig` and `adaptive` alone at 8, and the race at k = 1, 3, 10, 30 s under `continue` and `restart`; arms rotated one place per repetition | 1,995 |
| `observe` | 34 | each forced route alone at 4 workers with the stage heartbeat at 1 s, read at each k | 244 |
| `half` | 30 | the dispatcher alone at 4 workers and half the ceiling on the 10 rows it routes correctly | 58 |

- One wall of 60 s an attempt (a race's whole clock) and one ceiling of 16 GiB: `--memory-ceiling`
  8 GiB a route in the probe, 16 GiB alone or restarted, and the harness sums the live children's
  resident sets against 16 GiB. No attempt reached it (largest polled sum 6.0 GiB).
- No flag but `--task gb --engine --workers --wall-s --memory-ceiling`, so every limit an engine
  runs under is the one `ResourcePolicy` derives from the ceiling.
- `run` waits while a `rustc` of any session is running (209 s of waiting in all, 90 s at most).
  One was running at the start or the end of 4 of the 561 attempts; they are kept.
- `stops` ran from the working tree that became the measured commit. `half` was added after the
  race had been read and ran with the same binary from the tree of the commit after it.
- `waited_s` in the `attempt` records is the wait plus the attempt itself (fixed after the run);
  the wait is `waited_s − elapsed_s`.
- Nothing was cut for time: the declared plan ran whole in 48 minutes of child wall. What the
  plan leaves out of the issue's fixtures is in the note, *Rows*.

## Inputs

`race.py records` writes one `corpus-instance-v1` catalog a row and checks each:

| Rows | From | Check |
|---|---|---|
| five seeded bilinear rows at BabyBear | `research/2275-dispatch-rules/sparse_rows.rs` copied into `examples/` for the build, wrapped by that study's `rows.sparse_record` | `m34_matrix --route-only` reads the features #1858 recorded for the row; `bilinear-7x7-s3-m14-d150`, the square row of step 1, has none recorded |
| three Kipnis–Shamir rows | `tools/minrank_corpus.py catalog` at M43 R's revision `0fa5007c` | bytes hash to the SHA-256 M43 R's manifests recorded |
| `poseidon2-rf2-rp3-s0@koalabear`, `poseidon2-air-chain-1@babybear` | `tools/campaign_manifest.py` (`research/1934-wide-panel/panel.py generate`) | the identity frozen in `research/1442-campaign/manifest.json` |
| eight control rows at BabyBear | `m33_qualify --input-only`, `tools/m34_public_corpus.py` | regenerated; one basis digest a row from both engines |

The chain row needs Plonky3's export (`tests/fixtures/air/export.rs --poseidon2` at Plonky3
`0d803737`), which is not in the repository and cannot be regenerated here without a Plonky3
checkout. The run used the `poseidon2_chain.json` an earlier session on this machine had written
(SHA-256 `eaf18443b7fb…0ff75`), copied; the record built from it passes the campaign's identity
check.

| Binary | SHA-256 |
|---|---|
| `m34_matrix`, `research-sigf4` | `a1b7ccccbc9122ca90fea2f47cfa20cbfe54dc247dc544a209ac7f447674620d` |
| `m33_qualify`, `air_chain`, `sparse_rows` (generators) | `a18f52c42ac1…`, `d1633dddda05…`, `0ef4da7e3d06…` |

## Reproducing

```sh
python3 research/1946-bounded-race/race_test.py
python3 research/1946-bounded-race/tables.py --self-test
python3 research/1946-bounded-race/tables.py tables research/1946-bounded-race/records.jsonl.gz \
    | diff - research/1946-bounded-race/tables.md
```

`tools/ci-research.sh default` runs those three. The run itself, with `$S` a scratch directory
outside the checkout and `$AIR` the Plonky3 export:

```sh
C=a1476c3476f75a8e6a80996cda54722f8dde35b1
export CARGO_TARGET_DIR=$S/target RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
cp research/2275-dispatch-rules/sparse_rows.rs examples/sparse_rows.rs
cargo build --release --locked --features research-sigf4 --example m34_matrix \
    --example m33_qualify --example sig_f4_study --example air_chain --example sparse_rows
rm examples/sparse_rows.rs       # then copy the five examples to $S/bin
P=research/1946-bounded-race
python3 $P/race.py list
python3 $P/race.py records --bin $S/bin --exporter $S/bin/sparse_rows --commit $C --out $S/records --air $AIR
for pass in stops run observe half; do
    python3 $P/race.py $pass --matrix $S/bin/m34_matrix --records $S/records --out $S/run
done
python3 $P/tables.py pack $S/run --out $P/records.jsonl.gz
python3 $P/tables.py tables $P/records.jsonl.gz > $P/tables.md
```

Each pass appends to a journal in `$S/run` and skips what is already there, so a stopped pass
resumes. A child is tracked, signalled and reaped by its pid alone.
