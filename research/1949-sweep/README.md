# Small-prime interreduction admission (#1949)

**Measured at:** `adcfba200a011516fef2a1196e454a336aeee577`, 2026-12-13,
Apple M4 Pro, 48 GiB, arm64 macOS 15.7.3, rustc 1.95.0. Release with LTO off,
default features and research-sigf4. One unpinned worker, development figures.
[Findings](../../docs/research/small-prime-sweep-gate.md) and [tables](tables.md).

The ten-row census reuses the one-worker counters at `af0b488b` in
[`counts-{repro,panel,gap}.jsonl.gz`](../1843-small-prime-lane-rule/README.md).
The replay requires agreement across arms. The three new rows must reproduce
the same matrix dimensions, nonzeros, product counts and reduced-basis hashes.

At the measured checkout with this directory added, run the following from the
repository root. The two GPL-3.0 gamba fixtures stay outside the repository.
Their SHA-256 pins are those of #1843. The Noon-7 generator follows
`benchmark_systems::noon` and gives #1843's normalized input digest
`b11ba888b28feb64b2de5efe9d57e690978efd9f2fd46cab774377a5bf557215`.

```sh
set -e
study="$PWD/research/1949-sweep"
scratch=$(mktemp -d)
python3 "$study/prepare.py" "$scratch/work"
cd "$scratch"
mkdir gamba
for q in 7 8
do
    f=minrank_d_3_p_2_q_${q}_r_2-15.txt
    curl -fsSL "https://raw.githubusercontent.com/gblanco92/gamba/f18c2db3a288f20f63f752b44e0171cf1cb86163/examples/$f" -o "gamba/$f"
done
(cd work && CARGO_PROFILE_RELEASE_LTO=false CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=5 RUSTC_WRAPPER="" \
    cargo build --locked --release --features research-sigf4 --example m34_matrix)
python3 "$study/collect.py" > runs.jsonl
gzip -nc runs.jsonl > runs.jsonl.gz
python3 "$study/summarize.py" runs.jsonl.gz
```

The private copy restricts m34_matrix to GF(32003) at six and seven variables.
Each process runs the forced signature route with stages, a 600 s wall and an
18 GB ceiling. The probe records the sweep branch. With COUNT set, it also
counts allocation, zeroed allocation and reallocation requests around the
solver, including instrumentation. Bytes are cumulative requested sizes.
Workspace payload counts the field accumulator and any touched words at each
elimination workspace construction. The charge uses the budget's cell width
and includes touched words even for scans. Neither measure estimates peak RSS.

Noon arms rotate by one each repetition. There are five counted and fifteen
uncounted repetitions per arm. The tables take medians separately and use
only the latter for clocks. MinRank has one default and one gated call at each
size. Calls and final stage times are stored as nanoseconds. All invocations
retain the probe code. These clocks cannot decide a default.
