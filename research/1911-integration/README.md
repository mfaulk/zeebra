# #1911: M43 package I, the integration read on the final tree

The finding is [`docs/research/m43-i-integration.md`](../../docs/research/m43-i-integration.md),
whose §1 declares the jobs, the arms, the rules and the budget before any attempt; the milestone
report is [`docs/MILESTONE-PARALLEL-FRONTIER.md`](../../docs/MILESTONE-PARALLEL-FRONTIER.md) §13.

**Measured at:** Zeebra `6c1e9ad320050b28d8c00c7682b6c6ad2376efe7` (tag `measured/1911-final`):
`examples/m34_matrix` built from a `git archive` of that commit in an empty target directory with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24`. Beside it, Z0
`9b61b17146f98443ad2b1c0fb4346b9183c4b0ba` (tag `measured/1908-z0`), package A's frozen binaries,
not rebuilt. grobx 0.202.1 `0ac297af` is M40 package A's driver build and msolve 0.11.0 the
provisioned binary, M42's pins, both run through Z0's `comparand_arm`.

| Binary | SHA-256 |
|---|---|
| `m34_matrix`, final tree (`zeebra-f`) | `55c3a0abfc212280148080a27b7a8f188bfe5c7e9fd6a187f2ad653d85fbcabe` |
| `m34_matrix`, Z0 (`zeebra-z0`) | `61f7bcd6325621e30eeca157622b8a718949c6ef24d688bff03cd03929e4da36` |
| `comparand_arm`, Z0 | `58ac8f0976b1b8ec7c5bc42dc420cf37e3310835d919640ea24bde37ff29790a` |
| grobx driver, msolve | `9d23bd7193018b872bf928b75820413a5d93491a8d0f168f1a88e5135a5dc89f`, `557470de2e13aaa214fd6380600b3fedadc05c2ed203f6afa29a8b172abb6c8d` |

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
every job through `tools/bench-job` on CCDs 1–4 (CPUs 8–39, `tools/bench-reserve.sh reserve
1,2,3,4`), an attempt on the first *w* of them with the SMT siblings idle. Each job's mode is in
`tables.md` §0.

| File | What |
|---|---|
| `plan.py` | the jobs as declared (`plan.py --list`) and the `bench-job` manifest of one job |
| `tables.py` | `extract` (one line an attempt) and `tables` |
| `jobs/` | each job's manifest as submitted |
| `records.jsonl.gz`, `tables.md` | the read |

## Ledger

Child wall of every attempt, charged whether it completes or not. Budget: 6 hours (plan §8).

| # | Job | Id | Mode | Attempts (flagged) | Child wall (h) | Total (h) |
|--:|---|---|---|--:|--:|--:|
| 1 | `level` | `89ea8e592851` | publication | 54 (0) | 0.17 | 0.17 |
| 2 | `stages` | `a027fd7a1b91` | publication | 12 (0) | 0.04 | 0.21 |
| 3 | `grobx-mode` (amendment A1) | `26fdca12b8a0` | dev | 6 (0) | 0.02 | 0.23 |
| 4 | `l-memory` | `2979722ad821` | publication | 18 (0) | 0.17 | 0.41 |
| 5 | `level-heldout` | `6d77c1630052` | publication | 27 (0) | 0.09 | 0.50 |
| 6 | `panel-mq` | `8804429aa40c` | publication | 108 (0) | 1.10 | 1.60 |
| 7 | `panel-structured` | `765c3832c06e` | publication | 48 (0) | 0.57 | 2.17 |
| 8 | `guard-e31` | `883e0d8c37cb` | publication | 156 (0) | 0.46 | 2.62 |
| 9 | `guard-e64` | `0b3be4d89b90` | publication | 132 (0) | 0.26 | 2.89 |
| 10 | `w1` | `90152a532f94` | publication | 10 (0) | 0.41 | 3.29 |
| 11 | `poseidon` | `e90b399e9146` | publication | 8 (0) | 0.59 | 3.89 |
| 12 | `long-comparands` | `82de7ac8350c` | publication | 4 (0) | 0.24 | 4.12 |
| 13 | `poseidon-more` | `9a291eca1745` | publication | 6 (0) | 0.35 | 4.48 |
| 14 | `conversion` (declared job 13, run because hours remained) | `8fd1a7da4c80` | publication | 2 (0) | 0.20 | 4.67 |

## Reproduce

```sh
W=/buildcache/cargo-target/zeebra-1911-i     # the final tree's build directory
python3 research/1911-integration/plan.py level --agent "$(scripts/agent/zb-claim.sh id)" \
    --final $W --commit 6c1e9ad320050b28d8c00c7682b6c6ad2376efe7 > job.json
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job submit job.json && tools/bench-job run <job id>
tools/bench-reserve.sh release
python3 research/1911-integration/tables.py extract /buildcache/bench-jobs/<job>... --out records.jsonl.gz
python3 research/1911-integration/tables.py tables records.jsonl.gz > tables.md
```

`level-heldout` also takes `--heldout`, the `instances` list of
`research/1908-z0/manifest.py probe --row mq-dense-20-s1020@gf31`.
