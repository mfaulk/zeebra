# #2511: which equal-lcm pair Gebauer–Möller keeps, against msolve's columns on homogeneous MQ

**Measured at:** `3d37cafa` for the counts (`homogeneous_mq_counts` release binary SHA-256
`30ae34302e58d63fb692cd945e9991cc6f707e2c2f0cc667dc5347a68c9a1bcc`, `--features research-sigf4`
with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`); `f70eb8ef` against
base `c36ccce7` for the timings (`zeebra` CLI, `--release --features external-runners`, SHA-256
`3addf8bd…d567e2` and `1fc4ab07…aa76963`). 2026-12-28, on a macOS 15 arm64 laptop (Apple M4 Pro,
14 cores, 48 GB) shared with another agent's builds, rustc 1.95.0. **Timings are development
figures**; the counts are the result.

The note is [`docs/research/2511-equal-lcm-partner.md`](../../docs/research/2511-equal-lcm-partner.md).

## What was run

```bash
# counts: every cell of #2425's records at gf31 (n = 8..12) and m31 (n = 8..12), seeds 0-19
cargo build --release --features research-sigf4 --example homogeneous_mq_counts
B=$CARGO_TARGET_DIR/release/examples/homogeneous_mq_counts
for p in default FewestTerms LargestLeadingMonomial MostTerms; do
  python3 columns.py $B $p 8,9,10,11 20 gf31; done
python3 columns.py $B default 12 20 gf31
python3 columns.py $B default 8,9,10,11,12 20 m31

# timings: the zeebra CLI at the base and at the change, interleaved
python3 inputs.py inputs/      # Katsura-9..11, Cyclic-7, 8; the MQ inputs came from
                               # homogeneous_mq_counts --engine input (m31, seed 0) and
                               # f4_profile mq-instance (mq-random-10)
ZEEBRA_BASE=... ZEEBRA_NEW=... python3 ab.py 7 1 f4 inputs/{hmq-10-s0,hmq-11-s0,hmq-12-s0,katsura-9,katsura-10,cyclic-7,cyclic-8}.ms
ZEEBRA_BASE=... ZEEBRA_NEW=... python3 ab.py 3 1 f4 inputs/katsura-11.ms
ZEEBRA_BASE=... ZEEBRA_NEW=... python3 ab.py 5 8 f4 inputs/{hmq-12-s0,katsura-10,cyclic-8}.ms
ZEEBRA_BASE=... ZEEBRA_NEW=... python3 ab.py 5 1 f4 inputs/mq-random-10.ms
ZEEBRA_BASE=... ZEEBRA_NEW=... python3 ab.py 5 1 adaptive inputs/{mq-random-10,hmq-11-s0,hmq-12-s0,katsura-10,cyclic-8}.ms
```

## Files

| file | what |
|---|---|
| `columns.txt` | `columns.py`'s tables at `3d37cafa`: per `(n, d)`, mean rows, the change's columns, #2425's recorded Zeebra columns, msolve `--signature-f4 0`'s, and the ratio; `bad=0` says no cell's pairs, zero reductions or basis moved |
| `timings.txt` | `ab.py`'s tables: median wall of each binary, the ratio, whether the printed bases are byte-identical, and each arm's spread |
| `prototype.diff` | the throwaway patch (against `c36ccce7`) behind the note's §2: six reducer rules in the serial closure behind `ZB_2511`, and criterion M's oldest partner behind `ZB_2511_M`; not committed code |
| `columns.py`, `ab.py`, `inputs.py` | the scripts |
