# #1800: the `zeebra` command line's time outside the engine

The note is [`docs/research/1800-cli-outside-engine.md`](../../docs/research/1800-cli-outside-engine.md).

**Measured at:** `93f441fe` (the `after` arm) against `main` at `1cff7272` (the `main` arm). The
`before` arm is `1cff7272` with only `93f441fe`'s clocks added (the command's `Clocks` and the
adapter's `parse` and `text` stages), built from a working tree, so that main's own stages can be
read; its process wall and CPU match the `main` arm's. Each `zeebra` was built with
`cargo build --release --features external-runners --bin zeebra` under
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, rustc 1.95.0,
aarch64-apple-darwin. Binary SHA-256 prefixes: `main` `f80c04459b4f0eee`, `before`
`eda45efbb97f7e6d`, `after` `c92fca6344a5a4f8`.

**Machine:** an Apple M4 Pro laptop (14 cores), unpinned and shared with other builds: load
average 8 to 24 over `runs-t1`, 8 to 16 over `runs-t4`. Development figures; the minimum of each
stage is the steadier read.

| File | What |
|---|---|
| `inputs.py` | writes Chandrasekhar-H N at GF(65521) in msolve's format, as #1351's panel does |
| `bench.sh` | the interleaved read: every repetition runs each row on each arm in turn, and compares each answer with `main`'s byte for byte |
| `runs-t1.tsv.gz` | one worker, 5 repetitions, arms `main`, `before`, `after` |
| `runs-t4.tsv.gz` | four workers, 3 repetitions, arms `before`, `after` |
| `summary.py` | median and minimum per stage; writes `tables.md` |
| `tables.md` | every figure the note quotes |

## Inputs

The rows are three of #1351's T1 rows at GF(65521), the field of M40's msolve read
(`docs/MILESTONE-SERIAL-STAGES.md` §13.6): Chandrasekhar-H 12, dense MQ-12 (`mq-full-12-s0`) and,
as the small row, `m33_qualify`'s `katsura-9` (9 variables).

```sh
python3 research/1800-cli-outside-engine/inputs.py "$IN" 12
Q=target/release/examples/m33_qualify   # cargo build --release --features external-runners --example m33_qualify
for row in mq-full-12-s0:mq12 katsura-9:k9; do
  $Q --field gf65521 --name "${row%%:*}" --input-only |
    python3 -c 'import json,sys; d=json.load(sys.stdin); print(",".join(d["variables"])); print(d["modulus"]); print(",\n".join(d["generators"]))' \
    > "$IN/${row#*:}.ms"
done
```

| Input | SHA-256 prefix | `main`'s answer, bytes | its SHA-256 prefix |
|---|---|--:|---|
| `chandrasekhar-h-12.ms` | `0f4a3e662471dd84` | 70,693,211 | `5f41e69cfba4064f` |
| `mq12.ms` | `341f9f44e8a6a3e1` | 121,305,471 | `9778e0c937fb0519` |
| `k9.ms` | `967cc6e3e4137b3d` | 473,776 | `0ba99dd5cdb8a628` |

## Reproducing

```sh
# REF holds main's answers: zeebra-main -t 1 -f "$IN/<row>.ms" -o "$REF/out-main-<row>.txt"
bash research/1800-cli-outside-engine/bench.sh "$IN" "$REF" runs-t1.tsv 5 \
  main=zeebra-main before=zeebra-before after=zeebra-after
THREADS=4 bash research/1800-cli-outside-engine/bench.sh "$IN" "$REF" runs-t4.tsv 3 \
  before=zeebra-before after=zeebra-after
gzip runs-t1.tsv runs-t4.tsv
python3 research/1800-cli-outside-engine/summary.py runs-t1.tsv.gz runs-t4.tsv.gz > tables.md
```

No run's answer differed from `main`'s (`bench.sh` writes a `DIFFERS` line when one does, and
`summary.py` refuses a file holding one).
