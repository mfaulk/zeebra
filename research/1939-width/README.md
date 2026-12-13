# Conventional F4 exponent census (#1939)

[Results and coverage](../../docs/research/f4-exponent-width.md). Counts on
Zeebra `d44a8541` with the private instrumentation at `9f1016eb`, 2026-12-13.
Apple M4 Pro, macOS 15.7.3, rustc 1.95.0. Release, LTO off, one solver worker.
No timings. Each catalog row runs in a fresh process in each build.

The [Plonky3 export](../../tests/fixtures/air/README.md) at `0d803737` supplies
`$AIR/poseidon2_chain.json` (SHA-256 `eaf18443b7fbbc1a1bfc3e2e5b68bb4ddc347cd1ec35742df9b458764590ff75`)
and its trace. Heights one and two used the existing #1909 catalogs. Heights
three and four use the current air_chain generator. The private catalog
stores only nonzero index/exponent pairs after the campaign tools compute
the normalized input digest. The private reader expands them before building
polynomials. The M31 controls use sig_f4_study's input-only generator.

From the repository root, with AIR set as above and space for two release builds:

```bash
set -eu
study=research/1939-width
scratch=$(mktemp -d)
export CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false RUSTC_WRAPPER=""
python3 -B "$study/prepare.py" "$scratch/work"
python3 -B "$study/prepare.py" "$scratch/baseline" --control
for arm in work baseline; do
  (cd "$scratch/$arm" && cargo build --locked --release --features research-sigf4 --example m34_matrix)
done
(cd "$scratch/baseline" && cargo build --locked --release --features research-sigf4 --example sig_f4_study --example air_chain)
bin="$scratch/baseline/target/release/examples"
python3 -B "$study/catalog.py" controls "$bin" > "$scratch/controls"
for h in 1 2 3 4; do
  python3 -B "$study/catalog.py" "$h" "$bin/air_chain" "$AIR" > "$scratch/height$h"
done
python3 -B "$study/collect.py" "$scratch" > "$scratch/replay.jsonl"
python3 -B "$study/summarize.py" "$scratch/replay.jsonl"
gzip -dc "$study/runs.jsonl.gz" | diff - "$scratch/replay.jsonl"
```

For an offline check run `python3 -B research/1939-width/summarize.py`.
Each width triple gives independent maxima of exponent, support count and
total degree. The probe includes the same input and result scans as the
control. Only the probe instruments monomial construction in the engine.
The script checks each input and basis digest against the control and
checks the four overlapping rows against #1935's staged records.
