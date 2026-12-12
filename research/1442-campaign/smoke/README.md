# #1442: the dev-mode smoke job on the bench host

The last open item of #1442: the manifest's eleven original smoke rows (one per family issue,
#1443 to #1452) through `tools/bench-job` end to end, under a live CCD reservation. It is an
end-to-end check of submit, run, report and the campaign classes. It is not a timing record.

**Run at:** Zeebra `6f22e1e76cce3726cb87d61c2221fd2126ea1025` (`main`), 2026-12-12, bench host
(Threadripper PRO 5995WX), `--release` (thin LTO, 16 codegen units), `CARGO_INCREMENTAL=0`, features
`research-sigf4,external-runners`. Job `5cfeae42e6fe`, dev mode, tier `default`, CPUs 16-23 (CCD 2,
`whole-ccd` placement), 1 and 8 workers, one repetition. A serial #1364 read held CCD 1 beside it.

## Result

- **70 of 70 attempts completed**, at both worker counts: 3 graded arms on the ten `T-GB` rows and
  5 arms on `conv-katsura-7@wide64` (`T-GB-conv`, the two forced conversions added).
- **One basis digest per row** across every arm and count: all eleven read `consistent`.
- **Campaign classes (#1441):** `completion` 69, `infrastructure-failure` 1. The one is
  `zeebra-gb-graded-conventional` on `eco-8@wide64` at 8 workers, a completed attempt the
  contamination rule flagged (`sibling cpu 81 busy 11.3%`). The classifier (#1507) reads a
  contaminated completion as `infrastructure-failure`; #1441 does not say whether it should, and
  #1442 leaves that to the owner.
- `catalog` regenerated every row to its frozen identity, and the MinRank fixture matched the
  manifest's SHA-256, before the job was accepted.

Not exercised here: a timeout, an RSS or cgroup stop, and a typed refusal reached through
`bench-job`. No smoke row can reach one at the `default` tier; `tools/test/` covers them.
The 20 smoke rows M41 added later (#1731, #1746) were not run.

## Files

| File | What |
|---|---|
| `job-manifest.json.gz` | the submitted manifest, as `campaign_manifest.py arms` wrote it |
| `report.json.gz` | `bench-job report 5cfeae42e6fe --json` |

## Reproduce

On the bench host, with the pinned gamba fixture `minrank_d_2_p_2_q_3_r_2-15.txt` in `$GAMBA`:

```sh
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1442
cargo build --release --locked --features research-sigf4,external-runners \
  --example m34_matrix --example sig_f4_study --example m33_qualify
E=$CARGO_TARGET_DIR/release/examples
tools/campaign_manifest.py arms --row mq-full-8-s0@m31 --row katsura-7@wide64 --row eco-8@wide64 \
  --row chandrasekhar-h-6@wide64 --row noon-5@wide64 --row cyclic-6@gf32003 --row reimer-5@gf32003 \
  --row bilinear-3x3-s1@m31 --row mq-dense-8-s8@gf31 --row gamba-minrank_d_2_p_2_q_3_r_2-15 \
  --row conv-katsura-7@wide64 --matrix $E/m34_matrix --commit "$(git rev-parse HEAD)" \
  --inputs $CARGO_TARGET_DIR/inputs --agent "$(scripts/agent/zb-claim.sh id)" --issue 1442 \
  --budget-s 3600 --tier default --workers 1,8 --cpus 16-23 --bin $E --gamba $GAMBA > manifest.json
tools/bench-job submit manifest.json      # prints the job id; needs a live reservation of CCD 2
tools/bench-job run <job-id>
tools/bench-job report <job-id>
```
