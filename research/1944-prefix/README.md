# Early-batch census (#1944)

**Measured at:** `10bda8aef05491d7b948bcafd2bea23848452c6f`, with the private instrumentation
in this directory. Apple M4 Pro, 48 GiB, macOS 15.7.3 arm64, rustc 1.95.0, release with LTO
disabled, default features plus `research-sigf4`. Unpinned development observations.

[Finding](../../docs/research/early-batch-signals.md) · [Tables](tables.md)

## Replay

Use this directory's scripts with the rest of the checkout at the measured commit. From
the repository root, create a scratch directory outside the checkout and an empty `data`
directory under it. Follow the [AIR fixture instructions](../../tests/fixtures/air/README.md)
with Plonky3 `0d803737b681774186cd283b1fd2d8e493655c82` and pass the exporter
`"$scratch/data" --poseidon2`. Keep the external GamBa equations outside this repository.

```sh
study="$PWD/research/1944-prefix"
curl -fsSL https://raw.githubusercontent.com/gblanco92/gamba/f18c2db3a288f20f63f752b44e0171cf1cb86163/examples/minrank_d_3_p_2_q_8_r_2-15.txt -o "$scratch/data/minrank"
python3 "$study/prepare.py" "$scratch/measured"
python3 "$study/driver.py" "$scratch/measured"
(
  cd "$scratch/measured" || exit 1
  CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false CARGO_BUILD_JOBS=8 \
    cargo build --release --features research-sigf4 --example prefix &&
  python3 "$study/run.py" > ../runs &&
  python3 "$study/driver.py" "$scratch/measured" --wide &&
  CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false CARGO_BUILD_JOBS=8 \
    cargo build --release --locked --features research-sigf4 --example prefix &&
  python3 "$study/run.py" --wide > ../wide
)
gzip -nc "$scratch/runs" > "$scratch/runs.jsonl.gz"
gzip -nc "$scratch/wide" > "$scratch/wide.jsonl.gz"
python3 "$study/summarize.py" "$scratch" > "$scratch/tables.md"
```

For just the committed data run `python3 test_summary.py` and
`python3 summarize.py | diff - tables.md` here. Input SHA-256 values follow.

| File | SHA-256 |
|---|---|
| poseidon2_chain.json | eaf18443b7fbbc1a1bfc3e2e5b68bb4ddc347cd1ec35742df9b458764590ff75 |
| poseidon2_chain.trace.txt | 7afdbb8d74680f63523e11676580ecff1366d681fc68df30d5f9bc96b68012e9 |
| poseidon | 3c4f128f058b223288e07a04a39d11530d71cdfb6770fe9fcdbbde8822c68644 |
| minrank | f11f9261cb03e4ff8e3e6c8c8381679478aff1ec436047b0da428263feffe646 |

## Reading the record

Each line records one forced solve. A completed status is a SHA-256 digest over sorted
polynomials, each hashed over sorted exponent/coefficient tuples. The clock and process
peak stop before hashing. A stop retains its engine reason. Cuts store elapsed nanoseconds
and peak RSS in bytes, including earlier cuts. Darwin reports bytes through `getrusage`.
Process peaks include fixture construction. Timers start inside each solver for cuts and
just outside for the full call. The wrappers and printing affect the smallest observations.

The private driver uses #1858's builders and forced arms, #1947's signature batch records,
the AIR example's lowering, and the M33 full MQ generator. Only the disposable copy adds
a direct dependency on the locked libc for Darwin. The Python summary rejects mismatching
completed digests, missing runs, or inconsistent clocks and peaks.

## Columns and scoring

- Each k is a completed matrix batch. Signature rounds that reject everything advance
  cumulative rejection counts without consuming a matrix slot. Signature inputs count as
  targets. The pending queue can include inputs. F4 counts selected pairs and live pairs.
- `live` is the engine's batch estimate in bytes (F4 peak nonzeros times entry width,
  signature batch claim peak). `growth` is its first difference, starting from zero.
  `entries` is initial F4 nonzeros or signature matrix entries. These counters have
  different accounting conventions across engines.
- `zero` divides zero rows by all rows. `reuse` divides reused reducer rows by reducer
  rows on F4. The signature row cache is off. `leads` counts F4 candidates and the
  signature increment in undominated leads. The remaining matrix counts are per batch.
- Rejections are cumulative shares of generated pairs (F4 update LCM count, signature
  pairs created). F4 counts product and chain at selection and Gebauer–Möller at update,
  including coprime pairs discarded there. Signature counts product, Koszul, zero-row
  syzygy, rewrite and duplicate. Missing criteria and zero denominators stay missing.
- At each k and for each reading, fit both directions at every adjacent midpoint and
  also try constants. Minimize training errors, breaking ties by ascending midpoint and
  then F4 on the high side. All runs of a family move together, including both MQ
  inputs and both degree-spread systems. The secondary test trains on one family at
  a time and scores every other family, counting a test row once per training family.
  A score covers only known winners with that reading. Omitted rows cannot establish
  acceptance. The probe budget is strict and applies per input, including setup.
