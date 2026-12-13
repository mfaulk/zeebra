# Symbolic work in small fields (#1950)

**Measured at:** `c768ae3c3d29993335ad82ed07154be6238ca046`, 2026-12-13,
Apple M4 Pro, 48 GiB, macOS 15.7.3 arm64, rustc 1.95.0, release without
LTO, one worker. The grobx span counter uses 0.202.1 at `0ac297af` and
its driver toolchain 1.99.1. Paired stage times come from
[#1787](../1787-small-field-gap/README.md) at `610eb940` and that same
grobx revision. Development runs, unpinned.
[Finding](../../docs/research/1950-symbolic.md) · [Tables](tables.md)

## Reproduction

Use the measured checkout with this directory present and a fresh scratch
directory on macOS. The two builds keep the count hooks out of timings.
Fetch the pinned adapter dependencies first. Keep the GamBa input, patched
grobx checkout and request outside the repository.

```sh
set -eu
s="$PWD/research/1950-symbolic"
scratch=$(mktemp -d)
curl -fsSL https://raw.githubusercontent.com/gblanco92/gamba/f18c2db3a288f20f63f752b44e0171cf1cb86163/examples/minrank_d_3_p_2_q_7_r_2-15.txt -o "$scratch/minrank"
(cd tools/external/grobx-driver && cargo fetch --locked)
RUSTC_WRAPPER="" python3 "$s/kept.py" "${CARGO_HOME:-$HOME/.cargo}"/git/checkouts/grobx-*/0ac297a "$scratch" > "$scratch/spans"
python3 "$s/prepare.py" "$scratch/work"
python3 "$s/prepare.py" "$scratch/clean" --timing
for mode in work clean; do
    (cd "$scratch/$mode" && CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false \
        CARGO_BUILD_JOBS=7 RUSTC_WRAPPER="" cargo build --release --locked \
        --features research-sigf4 --example count)
done
python3 "$s/collect.py" "$scratch/work" > "$scratch/counts"
python3 "$s/collect.py" "$scratch/clean" --timing > "$scratch/times"
cat "$scratch/spans" "$scratch/counts" "$scratch/times" | gzip -nc > "$scratch/runs.jsonl.gz"
python3 "$s/summarize.py" "$scratch/runs.jsonl.gz"
```

Check the committed record with `python3 summarize.py | diff - tables.md`.
The binary hashes identify individual local builds. Each solve is a fresh
process with grevlex, a 9 GB live limit and a 420 s deadline for Zeebra.
Timing pairs run in opposite orders with the default and the existing
64 MiB row buffer. Call wall excludes canonical basis hashing. The raw
times are nanoseconds. Peak resident bytes from macOS time -l cover the
whole process. Buffer bytes are the engine's high water mark.

## Counters

The single worker allows thread-local counters to bracket only symbolic
preprocessing. The first table per input counts targets and reducers,
all matrix entries and reducer terms, then reducer rows repeated from
the immediately preceding nonempty batch (`hits`) and their terms
(`repeated`). The key is the exact element id and multiplier. Each
reducer lead appears once. `fresh` counts newly interned run-wide ids,
`calls` hash lookups, `slots` inspected buckets including the terminating
one, `requests` reducer requests (one per column), and `searches` requests
that get past the cached basis-length test. Hash probes exclude rehash
placement. An already known lead can be copied without a lookup.

In the grobx table, given rows are targets. The span probe sums the
lengths of rows taken from the previous matrix in the one-worker path,
checking the number against the reported kept count. MQ has zero kept
rows in the report. No instrumented process contributes a timing.
Fresh entries in the comparison table mean matrix entries outside kept
rows, including repeated monomials. They differ from new run-wide ids.
