# #1030 §10: the small-prime lane against M4GB, and Zeebra's work by round

**Measured at:** `832e3f43` (tag `measured/1030-lane-attribution`), macOS arm64 (14 cores), unpinned,
one worker, 2026-12-05. Both binaries were built with `--release` under
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`. These are development
figures. The bench-host deciding run is in `../bench-host/`.
Analysis: [`docs/research/m4gb-m5gb-reference.md`](../../../docs/research/m4gb-m5gb-reference.md) §10.

| file | what |
|---|---|
| `lane.jsonl.gz` | 72 runs: the 8 held-out planted cells at n = 16 (m = 29, GF(31) and GF(65521), density 1000/500, seeds 1/2), 3 arms (`zeebra-adaptive`, `zeebra-adaptive-lane`, `m4gb`), 3 repetitions, arms rotated |
| `study-gf31-14x25.json.gz`, `study-gf31-16x29.json.gz` | `sig_f4_study --digest-only --engine sigf4 --id-terms --early-stop 2000000000` on `mq-dense-{14,16}-s1 --generate --m {25,29}` at GF(31), built with `research-sigf4-usage,research-sigf4-split`: products, targets and elements by round, and when the leads are complete |
| `summarize.py` → `tables.md` | the two tables of §10 |

The study rows come from `sig_f4_study`'s own dense generator, not from `dense_mq_shaped`. They are
counted at the same shapes because the work depends on the shape alone (§9; #1198 §1).

## Reproduce

```sh
export CARGO_TARGET_DIR=<private> RUSTC_WRAPPER=""
export CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
tools/external/provision-m4gb.sh "16" "31 65521"
cargo build --release --features external-runners --example m4gb_comparison
tools/external/m4gb-cohort.py --binary $CARGO_TARGET_DIR/release/examples/m4gb_comparison \
  --output lane.jsonl --deciding-run --sizes 31:16 --sizes 65521:16 --ratios 1.8 \
  --densities 1000,500 --seeds 1,2 --reps 3 --wall 180 \
  --engines zeebra-adaptive,zeebra-adaptive-lane,m4gb
cargo build --release --features research-sigf4-usage,research-sigf4-split --example sig_f4_study
S=$CARGO_TARGET_DIR/release/examples/sig_f4_study
$S --field gf31 --name mq-dense-16-s1 --generate --m 29 --digest-only --engine sigf4 \
  --id-terms --early-stop 2000000000 > study-gf31-16x29.json
$S --field gf31 --name mq-dense-14-s1 --generate --m 25 --digest-only --engine sigf4 \
  --id-terms --early-stop 2000000000 > study-gf31-14x25.json
gzip lane.jsonl study-*.json
python3 summarize.py > tables.md
```

`--deciding-run` only lifts the cohort script's guard on the held-out cells. That decision was
posted and made on 2026-11-25 (§8), so the guard has nothing left to protect.
