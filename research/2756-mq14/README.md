# #2756 dense MQ-14 at BabyBear against grobx, 1 and 8 workers

Records for [`docs/research/m49-d-mq14.md`](../../docs/research/m49-d-mq14.md) (M49 package D).

**Zeebra.** `70e1ff9838802d863913c84243a2d366a7273314` (`v0.13.0`), built from a `git archive` of
that commit in an empty target directory under `tools/bench-job build-lock`:
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 --features research-sigf4 --example m34_matrix`
(thin LTO, 16 codegen units, rustc 1.99.1). `m34_matrix` SHA-256
`ebd3fb4734332af1ef3388c26976abbaa6c07dc79edfe5a4cf6818626f99f5f3`. `research-sigf4` only makes
the forced `sig` arm available; the default route is the library's.

**grobx.** No new grobx attempt was run. `grobx.jsonl.gz` is cut from M48 I's kept publication
attempts of the scored driver, grobx 0.202.2 (`4062aef6`, driver SHA-256 `eba286ec…`), on the
same record: `/buildcache/bench-jobs/work-2631/kept/w1/grobx/babybear/mq-full-14-s0-1-0/` (job
`a64caba14dea`) and `…/w8/grobx/babybear/mq-full-14-s0-8-{0,1,2}/` (job `0d2733243ea5`). Each
line keeps the driver's reply without its input echo; the `report` field holds every round line.

**Input.** `mq-full-14-s0@babybear`, the pinned record
`d6d71666…/babybear__mq-full-14-s0.record.json` (`research/2279-panel/inputs.json`).

**Machine.** Bench host, Threadripper PRO 5995WX, dev mode, CPUs 8–23 (`whole-ccd` placement:
one core at one worker, CCD 1 at eight), 2027-01-01. Every timing here is a development figure.

| File | What |
|---|---|
| `manifest.py` | writes both jobs' manifests (`--job route`, `--job band`) |
| `jobs/route.json`, job `f011e11e6811` | the default route plain and with `--stages`, and the forced `sig` engine with `--stages`, at 1 and 8 workers, one read a cell; the box was loaded (1-worker attempts at 3.99 GHz) |
| `jobs/band.json`, job `b914492bec03` | `sig --stages` as shipped and with `--band-min-sparse 0`, at 1 and 8 workers, one read a cell, shipped arm first; 1-worker attempts at 4.54 GHz |
| `collect.py` | `grobx` cuts the kept logs, `zeebra` cuts a job's journal (one line an attempt, with the whole reply) |
| `zeebra.jsonl.gz`, `band.jsonl.gz`, `grobx.jsonl.gz` | the records |
| `summarize.py` → `tables.md` | work counts, the per-degree table, the stage split, per-product rates and the band read |

A third job, `dea396fb9b53` (the band pair repeated twice), was cancelled while queued behind
package A's publication jobs and ran no attempt. The attempts used 0.44 P620 hours
(`tools/bench-job hours D=2756`).

## Reproduction

```sh
python3 research/2756-mq14/manifest.py <m34_matrix> --commit 70e1ff98… --agent "$(scripts/agent/zb-claim.sh id)" > route.json
python3 research/2756-mq14/manifest.py <m34_matrix> --commit 70e1ff98… --agent … --job band > band.json
tools/bench-job submit --unattended route.json     # and band.json; the drain runs them
python3 research/2756-mq14/collect.py zeebra /buildcache/bench-jobs/<route job>
python3 research/2756-mq14/collect.py zeebra /buildcache/bench-jobs/<band job> --out research/2756-mq14/band.jsonl.gz
python3 research/2756-mq14/collect.py grobx <the four kept comparand.log files>
python3 research/2756-mq14/summarize.py
```
