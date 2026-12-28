# #2545: the 64-bit serial transform on the blocked driver

Records for [`docs/research/2545-blocked-64-bit.md`](../../docs/research/2545-blocked-64-bit.md).
`after` is Zeebra `fe4d996e` (tag `measured/2545-blocked-64-bit`) and `before` its parent
`927e1716` (`main` at `b2e14af1` plus the `ntt_layout` fields); each built as its own binary.
Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0, `--release` (thin LTO, 16
codegen units), unpinned and unreserved, no concurrent build of this session, other agents'
processes running (`load.txt`, `load-layout.txt`): **development figures**. FLINT 3.6.0
(Homebrew), driver `~/.local/opt/zeebra-ext/bin/flint-primitives-driver`.

| File | What |
|---|---|
| `layout-{1,2,3}.tsv` | `ntt_layout goldilocks aux34 aux40 koalabear64 min=5 max=20 rounds=5` at `927e1716`: the blocked driver with the scalar row on one worker ÷ the reference kernel, interleaved in one process |
| `ntt-{before,after}-{1,2,3}.md` | `tools/external/univariate-primitives-compare.sh`, `FIELDS=goldilocks PRIMITIVES=ntt SIZES="128 … 1048576" ROUNDS=3`: `evaluate` on one worker; run in the order before-1, after-1, before-2, … |
| `mulfft-{before,after}-{1,2}.md` | the same harness, `FIELDS="goldilocks p64m59" PRIMITIVES=mulfft SIZES="1024 4096 16384 65536 262144" ROUNDS=3 NTL_DRIVER=none` |
| `harness.jsonl.gz` | every number each harness arm printed (`RECORDS`), all of the runs above concatenated |
| `dispatch-{before,after}.md` | `multiplication_dispatch goldilocks max_log=12`, one run each |
| `summarize.py` | the note's tables from the harness `.md` files |

## Replay

```bash
cargo build --release --locked --example univariate_primitives --example ntt_layout
$CARGO_TARGET_DIR/release/examples/ntt_layout goldilocks aux34 aux40 koalabear64 min=5 max=20 rounds=5
FLINT_DRIVER=<flint-primitives-driver> NTL_DRIVER=none FIELDS=goldilocks PRIMITIVES=ntt ROUNDS=3 \
  SIZES="128 256 512 1024 2048 4096 8192 16384 32768 65536 131072 262144 524288 1048576" \
  tools/external/univariate-primitives-compare.sh $CARGO_TARGET_DIR/release/examples/univariate_primitives <work-dir>
python3 research/2545-blocked-64-bit/summarize.py research/2545-blocked-64-bit
```

at each of the two commits.
