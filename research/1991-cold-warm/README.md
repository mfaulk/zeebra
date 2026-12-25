# #1991: cold against warm on the whole pipeline to a verified point, laptop stage

The note is [`docs/research/1991-cold-warm.md`](../../docs/research/1991-cold-warm.md). This
directory holds the runner, the tables script and the laptop's development read at N up to 100.
The pinned table is the bench host's and has not run.

**Measured at:** Zeebra `635a409595bfd636fff833125d6caa1ed447753e` (tag
`measured/1991-cold-warm`), 2026-12-24. That commit's `src/` is `main` `f2920cc9`'s; it adds
`examples/cold_warm_batch.rs` and this directory's scripts. The example was built from that tree
with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --example
cold_warm_batch` (rustc 1.95.0; the release profile of `Cargo.toml`, thin LTO and 16 codegen
units, default features), outside the checkout. Binary SHA-256
`366c0270f1e9c09415f2b4e1669d3ac753fbe26bb73753e7224be385da6c000f`. Apple M4 Pro (10 performance
and 4 efficiency cores, 48 GB), macOS 15.7.3 arm64. **Development figures, unpinned, laptop:**
direct invocation, one child at a time, on a machine other sessions were using (the one-minute
load at each child's start is in its record and summarised in `tables.md`). Eight workers are
eight threads on ten performance cores.

| File | What |
|---|---|
| `run.py` | `inputs` (the seeds of a shape, from #1990's `panel.py` and the corpus), `plan`, `run` (the children, one journal line each) |
| `tables.py` | `pack` (a journal to records), `tables` (records to `tables.md`), the agreement rule and the break-even |
| `records.jsonl.gz` | one header and one record a child |
| `tables.md` | `tables.py tables records.jsonl.gz` |

## What ran

`run.py run --plan laptop`: 888 children, and 8 more whose first run started or ended beside a
`rustc` of another session and which were run again (the first line is in the records, marked
`discarded`). 5,793 s of child wall (1.61 h), and 1,517 s waiting for builds to end.

| Shape | Workers | N (repetitions) | Controls | Child wall (s) |
|---|--:|---|---|--:|
| `kb-rp2`, `poseidon2-rf2-rp2-s0@koalabear` | 1 | 1, 10, 100 (3 each) | default engine at 10 and 100, exact certificate at 10, check share at 10 | 1,332 |
| | 8 | 1, 10, 100 (3 each) | the same | 600 |
| `gl-rp2`, `poseidon2-rf2-rp2-s0@goldilocks` | 1 | 1, 10 (3 each) | default engine and check share at 10 | 905 |
| | 8 | 1, 10 (3 each), 100 (1) | default engine at 10 and 100, check share at 10 | 1,254 |
| `kb-rp3`, `poseidon2-rf2-rp3-s0@koalabear` | 1 | 1, 10 (1 each) | default engine and check share at 10 | 1,073 |
| | 8 | 1, 10 (3 each) | default engine and check share at 10 | 629 |

- Instances are seeds 0 to 99 of each shape, written by `run.py inputs` and checked against
  `tools/permutation_corpus.py` one by one; `records.jsonl.gz` carries no input, and each child's
  record names its seeds.
- **The plan changed while it ran, each time before the cells concerned had started.** The
  exact-certificate control was dropped from `gl-rp2` and `kb-rp3` after ten instances under it
  took 307 s on `kb-rp2`; the default engine at N = 100 was added on `kb-rp2` and on `gl-rp2` at
  8 workers after its N = 10 read came in at 0.65 of conventional F4; and N = 100 on `gl-rp2` at
  one worker was cut to stay near two hours. The runner was stopped three times, for these and
  for the rule below; each stop killed the child then running, which writes no line and was run
  again from the start.
- **A child beside a build.** `run` waits for a `rustc` of any session to end before each child,
  and a child that still started or ended beside one is run once more, the later line kept. The
  rule was added after the first two such children had run, and one of them had already been
  seen as an outlier (a `gl-rp2` cold process at 2.17 s against 1.81 s). Eight cells were run
  again under it. It is not one-sided: three `gl-rp2` one-worker cold processes came out 0.1 to
  0.3 s slower the second time, under a higher load, and those are the lines kept.
- `run.py` and `tables.py` at the measured commit are the versions the first third of the run
  used; the plan, the build rule and `tables.py estimate` are the commit after it. The binary is
  the measured commit's throughout.
- One warm process was sampled with `sample` after the run, for the note's §3; that is not in
  the records.

## Reproducing

```sh
python3 research/1991-cold-warm/run.py --self-test
python3 research/1991-cold-warm/tables.py --self-test
python3 research/1991-cold-warm/tables.py tables research/1991-cold-warm/records.jsonl.gz \
    | diff - research/1991-cold-warm/tables.md
```

`tools/ci-research.sh default` runs those three and the example's tests
(`cargo test --example cold_warm_batch`). The run itself, with `$S` a scratch directory outside
the checkout:

```sh
C=635a409595bfd636fff833125d6caa1ed447753e
export CARGO_TARGET_DIR=$S/target RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
cargo build --release --locked --example cold_warm_batch
cp $S/target/release/examples/cold_warm_batch $S/
P=research/1991-cold-warm
python3 $P/run.py inputs --out $S/inputs --count 100
python3 $P/run.py plan --plan laptop
python3 $P/run.py run --bin $S/cold_warm_batch --inputs $S/inputs --journal $S/journal.jsonl \
    --plan laptop
python3 $P/tables.py pack $S/journal.jsonl --out $P/records.jsonl.gz --commit $C \
    --binary-sha256 "$(shasum -a 256 $S/cold_warm_batch | cut -d' ' -f1)" --machine "..."
python3 $P/tables.py tables $P/records.jsonl.gz > $P/tables.md
```

`run` appends to the journal and skips a cell already there, so a stopped run resumes. A child
is started, bounded (`--wall-s`, 1,800 s), killed and reaped by its pid alone.
