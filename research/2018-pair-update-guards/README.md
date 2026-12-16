# #2018: pinned bench-host guards for #1936's pair update

The finding is [`docs/research/2018-pair-update-guards.md`](../../docs/research/2018-pair-update-guards.md).

**Measured at:** Zeebra `1844c5e96b209694a89edc63941b2727fd537d73` (#1936, tag `measured/2018-after`)
against `2e0c4a201a2e4b7ebcbf6a791355c0f05d3ee9b6` (#1935's build, tag `measured/2018-before`).
Each `m34_matrix` was built from a `git archive` of its commit into an empty target directory with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j16 --example m34_matrix`,
no feature, thin LTO, 16 codegen units, rustc 1.99.1.

| Binary | SHA-256 |
|---|---|
| `m34_matrix`, after (`1844c5e9`) | `3a54e31490da662d365b059ad101f47c3aee02762b354c9533cbfd0e2b8c0442` |
| `m34_matrix`, before (`2e0c4a20`) | `ad6799d9e2a89b75d2a672fcb3798dcc964147170f81a8b68f32364182e8705c` |

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB). Four
`tools/bench-job` jobs ran in publication mode on CPUs 8–39 (CCDs 1–4, reserved exclusively),
2026-12-16, with an attempt on the first *w* cores and their SMT siblings idle: `named` `59f4a9dd4a55`,
`mq20` `a887e2d19f09`, `m40` `ae83b4ae1361`, `air` `61fe6b56a1aa`. 1,170 attempts, 3.59 h of
child wall.

| File | What |
|---|---|
| `plan.py` | the four jobs as declared (`plan.py --list`) and the manifest of one |
| `records.py`, `catalog.json.gz` | the generated Katsura-7/11 and Cyclic-5/7 records at 2³¹ − 1, and the records it wrote |
| `jobs/` | each manifest as submitted, named by job id |
| `tables.py` | `extract` (one line an attempt, the session's clock-rule flags applied) and `tables` |
| `records.jsonl.gz`, `tables.md` | the read |

## Reproduce

```sh
W=/buildcache/cargo-target/zeebra-2018 R=research/2018-pair-update-guards
# build both arms as above into $W/target-1936 and $W/target-1935; then the records:
cargo build --release --locked --features research-sigf4 --example sig_f4_study   # in the 1844c5e9 tree
python3 $R/records.py . <sig_f4_study> 1844c5e96b209694a89edc63941b2727fd537d73 $W/catalog
for j in named mq20 m40 air; do
  python3 $R/plan.py $j --agent "$(scripts/agent/zb-claim.sh id)" --after $W/target-1936/release/examples/m34_matrix \
      --before $W/target-1935/release/examples/m34_matrix --catalog $W/catalog > $W/jobs/$j.json
  tools/bench-job submit $W/jobs/$j.json
done
python3 $R/tables.py extract /buildcache/bench-jobs/{59f4a9dd4a55,a887e2d19f09,ae83b4ae1361,61fe6b56a1aa} --out $R/records.jsonl.gz
python3 $R/tables.py tables $R/records.jsonl.gz > $R/tables.md
```

The M40 and AIR rows read records that earlier jobs pinned by path and SHA-256 (`plan.py`).
