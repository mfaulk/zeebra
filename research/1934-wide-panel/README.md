# #1934: a wide-system panel against grobx at equal counts, laptop stage

The note is [`docs/research/1934-wide-panel.md`](../../docs/research/1934-wide-panel.md). This
directory holds the panel's declaration, the script that writes its `tools/bench-job` manifests,
and the laptop's digest check. The read is the bench host's and has not run.

**Measured at:** Zeebra `0a7cc26e` (tag `measured/1934-wide-panel`), 2026-12-24. Every binary was
built from one `git archive` of that commit, outside the checkout, with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked` and no feature (rustc
1.95.0; thin LTO, 16 codegen units). grobx 0.202.2 `4062aef6` runs through
`tools/external/grobx-driver` at that commit, built with `--release` under its pinned rustc
1.99.1. Apple M4 Pro (10 performance and 4 efficiency cores, 48 GB), macOS 15.7.3 arm64.
**Development figures:** direct invocation, unpinned, one run a cell, on a machine another
session was timing on (one-minute load 3.5–6.4 over the run). The run checks digests; no time in
it is the read.

| File | What |
|---|---|
| `panel.py` | the declaration (`list`); `records` writes a row's catalog record; `plan JOB` writes one `bench-job` manifest; `check` validates a manifest with `tools/bench-job`'s own `validate` |
| `run.py` | runs a manifest by direct invocation where `bench-job` cannot run: `bench-job`'s plan and arm rotation, no pinning, the child's peak resident set from `wait4` |
| `tables.py` | `extract` (bench-job journals to records), `tables` (records to `tables.md`) |
| `records.jsonl.gz` | the laptop run's 172 attempts, one line each: cell, status, digest, call time, process wall, peak resident set, the whole Zeebra reply or grobx's statistics |
| `tables.md` | `tables.py tables records.jsonl.gz` |

## The panel

`python3 research/1934-wide-panel/panel.py list` prints it. Rows are read from the studies that
froze them, not retyped: M40's 24 guard rows from `research/2161-integration/job-95a5a066c982.json`,
M42's panel from `PANEL` in `research/1804-z0/manifest.py`, and each row's record hash from
`research/2274-f4-switches/plan.py` and `research/1911-integration/jobs/90152a532f94.json`.

| Job | Rows | Workers | Repetitions | Arms |
|---|---|---|--:|---|
| `chain` | `poseidon2-air-chain-{1,2}@babybear` | 1, 8, 16, 32 | 9 | `zeebra-default`, `zeebra-f4`, `grobx-plain-tN`, `grobx-default-tN` |
| `switches` | the same | 1, 8, 16, 32 | 7 | `zeebra-none`, `zeebra-only-K` and `zeebra-without-K` for each of the six switches, `zeebra-all` |
| `stages` | the same | 1, 8, 16, 32 | 3 | every Zeebra arm above with `--stages` |
| `guards` | M40's 24 guard rows | 1, 8 | 3 | `guard-none`, `guard-default`, `guard-all`; `--switch K` adds `guard-without-K` |
| `panel-w1` | M42's six panel rows | 1 | 1 | `panel-none`, `panel-default`, `panel-all` |
| `tall` | `poseidon2-air-chain-{3,4}@babybear`, discovery tier | 1, 8, 16, 32 | 3 | `zeebra-default`, `zeebra-f4`, `zeebra-none`, `zeebra-all`, both grobx arms |
| `held-out` | the slot `--held-out ID` fills | 1, 8, 16, 32 | 9 | the `chain` and `switches` arms |
| `laptop` | the chain rows and six of M40's rows | 1, 4 | 1 | the `chain` and `switches` arms; `guard-none`, `guard-default`, `guard-all` |

The switches, with the key the arm names use:

| Key | Option | Issue | Default | On | Off |
|---|---|---|---|---|---|
| `mask` | `F4Reduction::reducer_support_mask` | #1937 | on | the default | `--no-reducer-support-mask` |
| `leads` | `F4Pairs::sparse_leads` | #1939 | on | `--sparse-pair-leads` | `--no-sparse-pair-leads` |
| `ordered` | `F4Reduction::ordered_row_insert` | #2177 | on | `--ordered-row-insert` | `--no-ordered-row-insert` |
| `indexed` | `F4Reduction::indexed_term_sort` | #1941 | on | `--indexed-term-sort` | `--no-indexed-term-sort` |
| `symbolic` | `F4Reduction::sparse_symbolic` | #1939 | on | `--sparse-symbolic` | `--no-sparse-symbolic` |
| `support` | `F4Reduction::support_term_sort` | #2262 | off | `--support-term-sort` | the default |

The held-out row is not chosen here, and no engine has run a candidate. `panel.py list` shows the
candidates from the census table of #1977 (variables, generators and field only) and what
`held_out_problem` says of each; the note's §5 has the rule and the finding.

## Binaries of this run

| Binary | SHA-256 |
|---|---|
| `m34_matrix`, no feature | `d79a632545b9ad44ee3497fa58b699f069f770ee6f37c3143d45da03a7743204` |
| `grobx-driver` 0.202.2, driver build `86c5b4c18715…` | `086d1124ec45869cb5acd873eb520546ff9b66b2ae0e4a3788f91ae88a266872` |
| `m33_qualify`, `air_chain` (generators) | `45ac592a6cf6…`, `22167f7d2719…` |

## Reproducing the tables

```sh
python3 research/1934-wide-panel/tables.py tables research/1934-wide-panel/records.jsonl.gz \
    | diff - research/1934-wide-panel/tables.md
```

`tools/ci-research.sh default` runs that and the three scripts' `--self-test`.

## The laptop run

`$AIR` is the directory `tests/fixtures/air/export.rs --poseidon2` writes at Plonky3 `0d803737`
(`poseidon2_chain.json` and its trace); it is 3.6 MB and is not kept in the repository.

```sh
C=0a7cc26e26655ef426755ba57e1d301c6b4d5309
S=<scratch>; mkdir -p "$S/src" "$S/bin"
git archive -o "$S/src.tar" "$C"; tar -xf "$S/src.tar" -C "$S/src"
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
(cd "$S/src" && CARGO_TARGET_DIR=$S/target/zeebra cargo build --release --locked \
    --example m34_matrix --example m33_qualify --example air_chain)
(cd "$S/src/tools/external/grobx-driver" && CARGO_TARGET_DIR=$S/target/grobx cargo build --release --locked)
# copy the three examples and the driver to $S/bin
P=research/1934-wide-panel
python3 $P/panel.py records --bin "$S/bin" --air "$AIR" --commit "$C" --out "$S/records" \
    poseidon2-air-chain-1@babybear poseidon2-air-chain-2@babybear eco-12@babybear \
    mq-full-11-s0@babybear noon-9@babybear katsura-12@w59 gen-chandrasekhar-h-11@w59 noon-9@w59
common="--matrix $S/bin/m34_matrix --grobx $S/bin/grobx-driver --commit $C --agent <id> \
    --inputs $S/inputs --records $S/records --mode dev --cpus 0-7"
python3 $P/panel.py plan laptop $common > "$S/laptop.json"
python3 $P/panel.py plan stages $common --workers 1,4 --repetitions 1 --wall-s 1800 > "$S/stages.json"
python3 $P/panel.py check "$S/laptop.json"; python3 $P/panel.py check "$S/stages.json"
python3 $P/run.py "$S/laptop.json" "$S/run"; python3 $P/run.py "$S/stages.json" "$S/run-stages"
cat "$S/run/attempts.jsonl" "$S/run-stages/attempts.jsonl" | gzip -n > $P/records.jsonl.gz
```

- The solver's wall was 1,800 s an attempt and `run.py` would have killed a child past 24 GiB
  resident. Nothing was killed and every attempt completed.
- The two chain records pass `tools/campaign_manifest.py`'s identity check against the digests
  frozen in `research/1442-campaign/manifest.json`. The six guard rows are regenerated by
  `m33_qualify --input-only` and `tools/m34_public_corpus.py`, so their files are not the bytes
  the pinned store holds; that they are the same systems is shown by their bases, whose digests
  equal the ones the bench host recorded (`tables.md` §1).
- The peak resident set is the whole process's. On the chain rows that includes the harness
  parsing a 129 MB or 490 MB catalog record, and over the Zeebra attempts it ranged from 2,493 to
  3,780 MiB on chain 1 and from 9,809 to 15,332 MiB on chain 2 with one run a cell, so no peak
  ratio from this run is evidence.
- `panel.py check` validates everything `bench-job submit` does except `run.placement`: the
  `whole-ccd` check reads `/sys/devices/system/cpu`, which macOS does not have, and `check` says
  so in its output.

## The bench-host read

Not run. The commands are in the note's *What remains*.
