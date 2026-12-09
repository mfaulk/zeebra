# #1736 laptop census for dense MQ at one worker

See the [findings](../../docs/research/1736-dense-mq-census.md), [generated tables](tables.md), and [raw runs](census.jsonl.gz).

Seed zero, square dense MQ with 12 and 13 variables, over Mersenne31 and BabyBear. Both engines take the same generated equations and return a reduced grevlex basis. The runner checks the input contract and requires the same canonical reduced-basis digest from both engines.

Zeebra uses the forced exact signature route with one worker, a 24 GiB memory ceiling, and the existing split and stage census features. The grobx driver uses its 0.202.1 pin (`0ac297af`), raw mode with exact reduction enabled, one worker, and the same memory ceiling. Both arms have a ten-minute internal wall budget. The source revision, platform, and binary SHA-256s are in the first record. The narrow Zeebra harness and the macOS arm64 runs are for work attribution. The instrumented Zeebra stage census replays bookkeeping, so its elapsed times are unsuitable for the adoption gate.

The Zeebra batch census counts target and reducer rows separately. In grobx's report, `given` is a subset of `rows`. The reports use each engine's own degree labels and sum all rounds at a degree, including work before any grobx handover. Zero rows are counted according to each engine's report semantics. grobx reports charged subtracted entries, which can include implicit leading entries. Its exact field-product counter recipe is pinned to 0.73.3. Dividing or subtracting 0.202.1's charges and Zeebra's coefficient products cannot establish a fraction of the wall-time gap.

## Bench-host stage

Zeebra `254a8dc5`, built from a `git archive` of that commit in empty target directories with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked` (rustc 1.99.1), on the Threadripper PRO 5995WX bench host (64 cores, 502 GB, Linux 7.3.3), 2026-12-09.

| File | What |
|---|---|
| `census-bench-host.jsonl.gz`, `tables-bench-host.md` | the census at MQ-14, seed 0, both fields: `run.py --lane-check --variables 14 --wall-s 1740 --rss-gib 64 --revision 254a8dc5…`, each field pinned to one core, not reserved. Census features as below, without `m34-narrow-shapes` |
| `adoption_manifest.py` | writes the `bench-job` manifests of the paired read: `m34_matrix --engine sig` (built with `--features research-sigf4`, SHA-256 `755b118f…`) without and with `--interreduction-lane`, arm order rotated, seed-1 rows |
| `adoption.py` | `extract` (one line per attempt, with the whole reply) and `table` (paired ratios with a bootstrap 95% interval) |
| `adoption.jsonl.gz`, `adoption.md` | the 54 attempts and their table |

| Job | Session | Mode | Cells | Attempts |
|---|---|---|---|--:|
| `a1bb5b61daba` | CPUs 8–15, reserved | publication | one worker: MQ-14 s1 BabyBear, MQ-13 s1 at 2³¹ − 1 and BabyBear, nine repetitions asked | 42 of 54 (aggregate wall cap, seven repetitions) |
| `8ac90c5b9739` | CPUs 8–15, reserved | publication | eight workers: MQ-14 s1 over both fields, three repetitions | 12 of 12 |

No attempt was flagged. The `guard` job of `adoption_manifest.py` (64 workers, whole box) was not run.

## Reproduction

From the repository root, with Rust 1.99.1 and scratch space outside the checkout:

```sh
CARGO_TARGET_DIR=/tmp/zeebra-1736-target RUSTC_WRAPPER= \
  cargo +1.99.1 build --locked --release --example m34_matrix --example m33_qualify \
  --features m34-narrow-shapes,research-stage-census,research-sigf4-split,research-work
CARGO_TARGET_DIR=/tmp/zeebra-1736-grobx RUSTC_WRAPPER= \
  cargo +1.99.1 build --locked --release --manifest-path tools/external/grobx-driver/Cargo.toml
python3 research/1736-mq-census/run.py --lane-check \
  /tmp/zeebra-1736-target/release/examples/m33_qualify \
  /tmp/zeebra-1736-target/release/examples/m34_matrix \
  /tmp/zeebra-1736-grobx/release/grobx-driver /tmp/zeebra-1736-census
python3 research/1736-mq-census/summarize.py /tmp/zeebra-1736-census/census.json
```

The optional lane check uses the existing #1571 switch on the Zeebra arm and checks the basis digest and work counters again. Omit `m34-narrow-shapes` for larger rungs and pass `--variables` for each rung to read. Set `--wall-s` and `--rss-gib` to the selected tier. For the workstation read, follow the M41 plan's admission limits, reservation, and pairing protocol.
