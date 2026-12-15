# #2149 and #2150: blocked Schur complement, selective interreduction and cross-batch reuse

Records for [`docs/research/2149-elimination-reuse.md`](../../docs/research/2149-elimination-reuse.md).

**Instrument.** `examples/elimination_reuse_replay.rs` (no feature), built
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release -j16 --example elimination_reuse_replay`
in a private target directory, rustc 1.99.1. Four commits of the same instrument; each adds
options or clocks and changes no count:

| Commit | Binary SHA-256 prefix | Records |
|---|---|---|
| `3ced7e72` | `c66d77e96487d385` | `bl5x5`, `bl7x7`, `bl4x12` and their `plain-` calls |
| `72e56236` | `7899ce4717045df7` | `p2-*`, `mq10`–`mq18`, `sigmq*` and their `plain-` calls |
| `509b0956` | `3d35d4a27e31850d` | `cross-field/`: both engines on dense MQ-14 and MQ-16 at one field |
| `e76a5d0d` | `1e96581ad224affe` | `full9`–`full12`, `sigfull9`–`sigfull12` and their `plain-` calls |

**Host.** Threadripper PRO 5995WX bench host, 2026-12-15, **unpinned, no CCD reservation, up to
thirteen runs at once beside other sessions' builds** (load 25–60). Every count is exact and
deterministic; every clock is a development figure.

| File | What it is |
|---|---|
| `<row>.jsonl.gz` | one JSON line per batch (`--batches`), then the run's totals |
| `plain-<row>.json` | the same engine and options with no observer (`--plain`): the call's clocks |
| `cross-field/*.json` | `--plain` calls of conventional F4 at 2^31 − 1 and the signature engine at Goldilocks, three each, interleaved |
| `provenance.txt` | per run: binary, elapsed, peak RSS (`/usr/bin/time -v`) |
| `tables.md` | `python3 -B summarize.py > tables.md` |

Rows: Poseidon2 R_F = 2, R_P = 0–3 at Goldilocks (`tools/permutation_corpus.py catalog
poseidon2-rf2-rp{0,1,2,3}-s0@goldilocks`; R_P = 3 bounded at `--max-batches 24`); planted dense
MQ-N with 2N equations at Goldilocks under conventional F4 (`--mq N`) and at 2^31 − 1 under the
signature engine (`--mq-sig N`); the frontier family `mq-full-N` (N equations in N variables,
full support, seed `0x73800000 + N`) at Goldilocks under conventional F4 (`--mq-full N`) and at
2^31 − 1 under the signature engine (`--mq-full N --sig`); affine bilinear X×Y, seed 1, at BabyBear (`--bilinear XxY`).
The bilinear 7×7 and 4×12 census runs stopped at their 55-minute timeout after 8 of 14 and 7 of 15
claim kernels, and `full12` after 10 of 12 batches; their batches are summed and marked partial.

```sh
bin=$CARGO_TARGET_DIR/release/examples/elimination_reuse_replay
$bin --catalog catalog.json --id poseidon2-rf2-rp2-s0@goldilocks --batches > p2-rp2.jsonl
$bin --catalog catalog.json --id poseidon2-rf2-rp3-s0@goldilocks --max-batches 24 --batches > p2-rp3-b24.jsonl
$bin --mq 16 --batches > mq16.jsonl;  $bin --mq 16 --plain > plain-mq16.json
$bin --mq-sig 16 --batches > sigmq16.jsonl
$bin --mq-full 12 --batches > full12.jsonl;  $bin --mq-full 12 --sig --batches > sigfull12.jsonl
$bin --bilinear 4x12 --batches > bl4x12.jsonl;  $bin --bilinear 4x12 --plain > plain-bl4x12.json
$bin --mq 16 --field m31 --plain;  $bin --mq-sig 16 --field goldilocks --plain
```
