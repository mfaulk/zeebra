# #2742: cvc5's finite-field solver against Zeebra on constraint-system questions, on the laptop

The finding is
[`docs/research/2742-cvc5-finite-fields.md`](../../docs/research/2742-cvc5-finite-fields.md).

**Measured at:** Zeebra `0b0f3ac0607e3710c43ec628fea722b4040527fe` (tag `measured/2742-cvc5-finite-fields`), with
`constraint_rows.rs` copied into `examples/`; no library file differs from `main` at `3900824f`.
Apple M4 Pro laptop (macOS 15, arm64), release build with `CARGO_PROFILE_RELEASE_LTO=thin
CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, binary SHA-256
`6d1fa831b0f70887a6be387f7e19efcfb1b141460678a050b6a1b4756c47eb73`, 2026-12-31. Unpinned: every
time is a development figure. The verdicts of cells that answered, and the fixtures, do not depend
on the machine.

**cvc5:** 1.5.0 (`2a078f0`), the upstream `cvc5-macOS-arm64-static-gpl.zip`, archive SHA-256
`7375b34b04bd179be5754b86afae2f0b25d6b3c9642b94ba0a2d760d9138c0f6`, binary SHA-256
`0815d1a12260fef82aafb2a650d3565741c4a756aec3d4e3268df6c4ce6dbc3e`. GPL-3.0, since it links CoCoA;
run as a subprocess only.

| File | What |
|---|---|
| `constraint_rows.rs` | the 56 fixtures, the SMT-LIB exporter, Zeebra's arm, the witness check on the original rows, and a self-test |
| `run.py` | the driver: `agree` (every cell once, in parallel), `time` (the cells that answered, one at a time), `table` |
| `agree.jsonl.gz` | 684 cells, 30 s limit, 8 at a time. Its seconds are contended and are not published |
| `time.jsonl.gz` | 540 cells, three repetitions, sequential |
| `tables.md` | `run.py table` of the two |

## Reproduction

```sh
gh release download cvc5-1.5.0 -R cvc5/cvc5 -p cvc5-macOS-arm64-static-gpl.zip
cp research/2742-cvc5-finite-fields/constraint_rows.rs examples/
CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
  CARGO_TARGET_DIR=$SCRATCH/t cargo build --release --example constraint_rows
Z=$SCRATCH/t/release/examples/constraint_rows
$Z selftest
python3 research/2742-cvc5-finite-fields/run.py agree --zeebra $Z --cvc5 $CVC5 --wall 30 --jobs 8 > agree.jsonl
python3 research/2742-cvc5-finite-fields/run.py time --zeebra $Z --cvc5 $CVC5 --agree agree.jsonl > time.jsonl
python3 research/2742-cvc5-finite-fields/run.py table agree.jsonl time.jsonl
```

`run.py` reads peak memory from macOS's `/usr/bin/time -l`.
