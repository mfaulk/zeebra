# #1496: the sketch zero test on `main`, one worker only (laptop stage)

The data behind [`docs/research/m38-sketch-one-worker.md`](../../docs/research/m38-sketch-one-worker.md).

**Measured at:** `00ab6e43`, the port of tag `measured/1496-lane-sketch` onto `main` at `e1afad9d`.
`m34_matrix` built with `--release --features research-sigf4,m34-narrow-shapes` (Thin LTO, 16
codegen units), rustc 1.95.0, Apple M4 Pro, one worker, unpinned. The counts are deterministic for
a seed. `call_ns` is a laptop figure and a prior only; no process peak is read on macOS.

| File | What it is |
|---|---|
| `run.py` | One fresh `m34_matrix` process an attempt, for the arms and rows it names |
| `tuned.jsonl.gz` | 40 records: `exact` once and `gated` (the default gate) at seeds 1 to 3, on the five rows of the prototype's read at `m31` and `w59` |
| `untuned.jsonl.gz` | 54 records: `exact`, `gated` and `ungated` (every batch sketched, none sampled) at seed 1, on the nine rows below at `m31` and `w59` |
| `summarize.py` | Checks every digest, batch count and zero-row count against the exact arm, and the tuned rows' rulings against the tag's records, and prints the tables |
| `tables.md` | `summarize.py`'s output |

## Reproduce

From the repository root, build the input tree and the panel catalog as in
[`research/1496-lane-sketch/README.md`](../1496-lane-sketch/README.md), then:

```sh
cargo build --release --features research-sigf4,m34-narrow-shapes --example m34_matrix
python3 research/1496-sketch-one-worker/run.py --bin <m34_matrix> --commit 00ab6e43 --inputs inputs --out tuned.jsonl \
  --arms exact,gated --seeds 1,2,3
python3 research/1496-sketch-one-worker/run.py --bin <m34_matrix> --commit 00ab6e43 --panel catalog.json --out untuned.jsonl \
  --arms exact,gated,ungated --seeds 1 --wall-s 900 \
  --rows gen-chandrasekhar-h-11,gen-chandrasekhar-h-13,mq-full-13-s0,gen-phosphorylation-3,sd-hairer-2,sd-verschelde-chemkin,sd-signaltheory-f744,sd-singular-schwarz-11,sd-robot-romin
gzip -n -9 tuned.jsonl untuned.jsonl   # then move both here
python3 research/1496-sketch-one-worker/summarize.py > research/1496-sketch-one-worker/tables.md
```

The `ungated` arm was added after the declaration below, to count what the gate gave up; the rows
were not changed.

## Rows the batch gate was not tuned on

Declared before any of them was run. The gate (`SketchZeros::min_reuse`, `sample`) was shaped on
Eco-12, Eco-13, Katsura-12, Chandrasekhar-H 12, dense MQ 11 and 12, and Noon-9 at 2^31 − 1 and
2^64 − 59 (`research/1496-lane-sketch/`). These rows were not looked at in shaping it:

| Row | Variables | Source | Why |
|---|---:|---|---|
| `gen-chandrasekhar-h-11` | 11 | public corpus | a tuned family, one size down |
| `gen-chandrasekhar-h-13` | 13 | public corpus | a tuned family, one size up |
| `mq-full-13-s0` | 13 | M37 panel, frontier | a tuned family, one size up |
| `gen-phosphorylation-3` | 12 | public corpus | a family not tuned on |
| `sd-hairer-2` | 13 | public corpus | a family not tuned on |
| `sd-verschelde-chemkin` | 13 | public corpus | a family not tuned on |
| `sd-signaltheory-f744` | 12 | public corpus | a family not tuned on |
| `sd-singular-schwarz-11` | 11 | public corpus | a family not tuned on |
| `sd-robot-romin` | 12 | public corpus | a family not tuned on |

Each at 2^31 − 1 (`@p31` in `research/m34-public-corpus/catalog.json`) and 2^64 − 59 (`@p64`), the
exact arm and the default gate at seed 1, one worker, a wall of 900 s. The variable counts are the
narrow harness's shapes (`m34-narrow-shapes`, #1574). A row whose exact arm does not finish inside
the wall is reported as not read, not dropped.
