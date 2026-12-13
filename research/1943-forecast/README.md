# Replaying budget forecasts (#1943)

**Measured at:** `98e4bd3fed819034e1fe049d50b2e043683d3a07` with the disposable
instrumentation below. Apple M4 Pro, 48 GiB, macOS 15.7.3 arm64, rustc 1.95.0.
Release, LTO off, default features plus `research-sigf4`, eight workers. Development
data, unpinned, one fresh process per arm.

[Finding](../../docs/research/early-budget-forecast.md) · [Replay tables](tables.md)

## Reproduce

Use these scripts with the rest of the checkout at the measured commit. In a scratch
directory outside the checkout create `data`. Follow the [AIR instructions](../../tests/fixtures/air/README.md)
at Plonky3 `0d803737b681774186cd283b1fd2d8e493655c82`, passing the exporter
`"$scratch/data" --poseidon2`. From the repository root with `scratch` an absolute path:

```sh
study="$PWD/research/1943-forecast"
curl -fsSL https://raw.githubusercontent.com/gblanco92/gamba/f18c2db3a288f20f63f752b44e0171cf1cb86163/examples/minrank_d_3_p_2_q_8_r_2-15.txt -o "$scratch/data/minrank"
python3 "$study/prepare.py" "$scratch/work"
python3 "$study/driver.py" "$scratch/work"
(
  cd "$scratch/work" || exit 1
  CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false CARGO_BUILD_JOBS=8 \
    cargo build --release --features research-sigf4 --example prefix &&
  python3 "$study/collect.py" > ../runs
)
gzip -nc "$scratch/runs" > "$scratch/runs.jsonl.gz"
python3 "$study/summarize.py" "$scratch/runs.jsonl.gz" > "$scratch/tables.md"
```

To check the committed evidence from this directory, run `python3 test_rule.py` and
`python3 summarize.py | diff - tables.md`. Keep the GPL GamBa input outside the tree.
The source AIR, trace and MinRank file hashes match [#1944](../1944-prefix/README.md).
SHA-256 of the additional generated text files:

| File | SHA-256 |
|---|---|
| rp2 | f3cb0bf62a2d2c0c005d5d45a36d7a48627001c1267ffa55d5abc697e4cf5a55 |
| rp3 | 9b8c281716e01099289c128364fb94b1d36fc15f2167d618dad6b3d9d4bb7eb9 |
| ellipsoid | 727bcb2420d18943d88a2f6897b788dd1733f9411cdbf2663762f516b853d4d8 |

## What is recorded

`prepare.py` extends the #1944 hooks to all completed matrices and includes dense
buffers and workspace in F4's live estimate. Signature uses #1947's per-round claim
peak. Empty signature selections and failed matrices never supply a forecast. The
`entries` counts are signature matrix entries or F4 initial nonzeros. The logged RSS
is the lifetime peak through that cut, including input generation. RSS is independent
of the engine's live estimate. The timer includes logging at prior cuts.

`driver.py` reuses #1944's forced calls, constructors and sorted reduced basis digest.
The alternate runs independently even if the first arm succeeds. The full wall
excludes fixture construction and output hashing. `status` preserves the error or
the completed digest. The table generator compares hashes on paired completions.
The forecast only sees completed cuts and the declared limits. Final status, elapsed
time and the next arm enter scoring only.

No pair completed both arms in this run. The control digest test compares Noon and
MinRank to their completed signature calls in #1944.
