# #1649: what `keep_cascade` keeps, and what it buys

The note is [`docs/research/1649-keep-cascade.md`](../../docs/research/1649-keep-cascade.md).

**Measured at:** see the note's header (`9582a583`, tag `measured/1649-keep-cascade-e`).

| File | What |
|---|---|
| `count.py` | `run` takes each row at 1 worker and, at 2, 4 and 8, with the switch off, on, and on with `--band-cascade`; `table` prints `tables.md` |
| `records.jsonl` | One line per count attempt: the reply's status, basis digest and counters, with every time and memory figure dropped |
| `tables.md` | What `count.py table records.jsonl` prints |
| `manifest.py` | Writes the adoption read's `tools/bench-job` manifest: Z0 and E's binary off, on, and on with the band, at 1 and 8 workers |
| `read.py` | `extract` reads bench-job directories into one records file; `tables` prints `bench-tables.md`, the off-arm rule and the gate |
| `bench-records.jsonl.gz` | The three bench jobs' attempts, `read.py extract` of `43b9c7a35859`, `f41e7b4ddf26` and `31f1f3d27daf` |
| `bench-tables.md` | What `read.py tables bench-records.jsonl.gz` prints |

## The counters

No research feature is needed for the counts themselves. `SigF4Statistics` carries them in every
build:

- `claim_promotion_fallbacks`: batches the parallel cascade abandoned at a promotion;
- `claim_promotion_kept`: batches it would have abandoned and kept (`SigF4Options::keep_cascade`);
- `claim_discarded_products`: the cascade's products on abandoned batches, and those of promoted
  rows reduced before a batch was given up. None is in `coefficient_products`.

`m34_matrix --engine sig --stages` prints them; the `sig` arm needs `--features research-sigf4`.

`table` asserts what the note leans on: with the switch on, alone or with the cascade's band, the
basis digest and every counter of the rows made equal the switch-off run's at the same worker
count; the digest and the outcome counters equal the one-worker run's; every batch the switch-off
run abandons is kept or abandoned; and the counts are the same at 2, 4 and 8 workers.

## Reproducing the counts

The catalog is M37's panel, rebuilt, not committed
([`research/1424-m37-panel`](../1424-m37-panel/README.md)). The counts are the same on any
machine.

```sh
export CARGO_TARGET_DIR=<private target> RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
T=$CARGO_TARGET_DIR/release/examples
cargo build --release --locked --example m33_qualify
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify $T/m33_qualify --out catalog.json
cargo build --release --locked --features research-sigf4 --example m34_matrix
python3 research/1649-keep-cascade/count.py run --matrix $T/m34_matrix \
  --catalog catalog.json --out research/1649-keep-cascade/records.jsonl
python3 research/1649-keep-cascade/count.py table research/1649-keep-cascade/records.jsonl \
  > research/1649-keep-cascade/tables.md
```

## Reproducing the bench reads

Both arms are `m34_matrix` built from a `git archive` of one commit in an empty target directory,
`--release --locked`, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`; Z0 is `ddee8418`. `<inputs>` is the
M40 input set with `<field>/<row>/record.json` per row. Submit with `tools/bench-job submit
--unattended` in publication mode, and extract to a path outside the job directories.

```sh
python3 research/1602-main-vs-z0/chain.py manifest --inputs <inputs> --agent <id> \
  --arm z0=<z0 commit>=<z0 binary> --arm e-off=<E commit>=<E binary> \
  --mode publication --job m40-e-off-arm > off-arm.json
python3 research/1649-keep-cascade/manifest.py adoption --inputs <inputs> --z0 <z0 binary> \
  --arm-commit <E commit> --arm <E binary> --agent <id> > adoption.json
python3 research/1649-keep-cascade/read.py extract <job dir>... \
  research/1649-keep-cascade/bench-records.jsonl.gz
python3 research/1649-keep-cascade/read.py tables research/1649-keep-cascade/bench-records.jsonl.gz \
  > research/1649-keep-cascade/bench-tables.md
```
