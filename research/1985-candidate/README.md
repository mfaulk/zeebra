# Early point candidates (#1985)

[Decision and method](../../docs/research/early-point-candidates.md) · [Counts](tables.md)

**Measured at:** `9ee8230595341a9b50107c77f0ba3bfcc94200e7` plus the local instrumentation
here, Apple M4 Pro, 48 GiB, macOS 15.7.3 arm64, rustc 1.95.0, release without LTO,
default features plus `research-sigf4`, eight workers, parallel cascade, unpinned.
Each process runs one grevlex solve with a 180 s budget and 3 GB batch limit.

`prepare.py` copies the source into a new directory and adds `trace.rs.in` after each
signature batch. It assembles the example from `driver.rs.in`, the coprime regression
generator and the #1858 msolve reader. The GamBa inputs stay outside the checkout.
`collect.py` runs each fixture with the coprime stop disabled and enabled.
`runs.jsonl.gz` contains both completed traces, including cumulative support masks
(bit i denotes variable i), verification (-1 absent, 0 failed, 1 passed) and a digest
of the sorted basis. Round counts include calls that add no matrix. The separate
batch counter counts matrices. Product columns exclude the separately counted coprime
check. The last column gives credit for skipping even that check at the cut.

Rebuild the table from the committed evidence with
`python3 research/1985-candidate/summarize.py`. For a new measurement from the repository root
with these scripts present, use a fresh scratch directory. For exact reproduction,
copy this study directory into a checkout of the measured commit first. That revision
had the small-prime lane disabled by default. Later revisions may select a different
arithmetic kernel.

```bash
set -eu
d=research/1985-candidate
scratch=$(mktemp -d)
mkdir "$scratch/data"
rev=f18c2db3a288f20f63f752b44e0171cf1cb86163
for q in 7 8; do
  curl -fsSL "https://raw.githubusercontent.com/gblanco92/gamba/$rev/examples/minrank_d_3_p_2_q_${q}_r_2-15.txt" -o "$scratch/data/q$q"
done
(cd "$scratch/data" && shasum -a 256 -c - <<'EOF'
1e55fd15f4828367ec0a3006958f01c369a27326a1ed481b14549e957dc40d2e  q7
f11f9261cb03e4ff8e3e6c8c8381679478aff1ec436047b0da428263feffe646  q8
EOF
)
python3 "$d/prepare.py" "$scratch/work"
(cd "$scratch/work" && CARGO_TARGET_DIR="$scratch/work/target" CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false cargo build --locked --release --features research-sigf4 --example census)
python3 "$d/collect.py" "$scratch/work" >"$scratch/runs.jsonl"
gzip -n "$scratch/runs.jsonl"
python3 "$d/summarize.py" "$scratch/runs.jsonl.gz"
```
