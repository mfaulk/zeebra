# Poseidon2 symbolic preprocessing (#1769)

**Measured at:** `14e690d80c53288e58021b403bec2caedeef2f44` with the disposable
overlay here. Apple M4 Pro, 48 GiB, macOS 15.7.3 arm64, rustc 1.95.0, Python 3.14.2.
Release, LTO off, default features plus `research-sigf4`. Three fresh unpinned
development processes, eight workers. The historical rows come from
[package C](../1733-stage-table/README.md) at `8acc419b`.

Finding (`docs/research/poseidon2-symbolic.md`, moved out in #2534) · [Tables](tables.md)

From the repository root, with these scripts and the measured checkout, run

```sh
scratch=$(mktemp -d)
study="$PWD/research/1769-symbolic"
python3 "$study/prepare.py" "$scratch/work"
(
  cd "$scratch/work" || exit 1
  CARGO_INCREMENTAL=0 RUSTC_WRAPPER="" CARGO_PROFILE_RELEASE_LTO=false CARGO_BUILD_JOBS=7 \
    cargo build --release --features research-sigf4 --example prefix &&
  python3 "$study/collect.py" > ../runs
)
gzip -nc "$scratch/runs" > "$scratch/runs.jsonl.gz"
python3 "$study/summarize.py" "$scratch/runs.jsonl.gz" > "$scratch/tables.md"
```

Check the committed records from this directory with
`python3 summarize.py | diff - tables.md`. The runner reuses the
[#1943](../1943-forecast/README.md) fixture generator and forced arm. Only rp3
runs, so the other fixtures need no downloads. The input hash covers the generated
coefficient and exponent text. The engine wall limit is 120 seconds, the subprocess
timeout 180 seconds and the live budget 6 GB. The column cap is checked after
symbolic preprocessing. The last sample includes the rejected matrix.

All phase counters ending in `_ns` are elapsed nanoseconds. The enclosing clock
starts on entry to symbolic preprocessing and stops before counting handles and
printing. Build includes sizing and both row paths. Team measures the subset
from copying pieces through returning their handles. Search includes reducer
selection and preparing the next round. Order includes gathering, sorting,
renumbering and recording columns. Setup and thread teardown remain in the total.
