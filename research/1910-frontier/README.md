# #1910: M43 package F, the frontier campaign

The finding is [`docs/research/m43-f-frontier.md`](../../docs/research/m43-f-frontier.md), whose
§1 declares the rungs, the arms, the budget and the stop rules before any attempt.

**Measured at:** Zeebra `b49e7e85375617c9de6159e689ab5a7091d96d53` (tag `measured/1910-f`):
`examples/m34_matrix` and `examples/comparand_arm` built from a `git archive` of that commit in
an empty target directory with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release
--locked -j24`. The generators (`sig_f4_study`, `m33_qualify`, `air_chain`) are the same archive
built with `--features research-sigf4` in a second empty directory. grobx 0.202.1 `0ac297af` is
M40 package A's driver build (SHA-256 `9d23bd71…`) and msolve 0.11.0 the provisioned binary
(`557470de…`), M42's pins.

| Binary | SHA-256 |
|---|---|
| `m34_matrix` (every Zeebra attempt) | `0d91743f3b623283ee6ae277b8fbbe59f0476f6e5ee1d503a1f64c9eb2f6526a` |
| `comparand_arm` | `e294def927c0f15ed069b6beae64aeb343242c25303827a5915ff19b1546a39a` |
| `sig_f4_study`, `m33_qualify`, `air_chain` (`research-sigf4`; generators, timed nowhere) | `890da5a9…`, `2c3dfe55…`, `dd2f8b7f…` |
| grobx driver, msolve | `9d23bd7193018b872bf928b75820413a5d93491a8d0f168f1a88e5135a5dc89f`, `557470de2e13aaa214fd6380600b3fedadc05c2ed203f6afa29a8b172abb6c8d` |

Built with rustc as `rustc --version` gave on the bench host on 2026-12-13, `--release --locked
-j24`, `CARGO_INCREMENTAL=0`, no wrapper.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
every job through `tools/bench-job` on CCDs 1–4 (CPUs 8–39, `tools/bench-reserve.sh reserve
1,2,3,4`), an attempt on the first *w* of them with the SMT siblings idle. Each job's mode is in
the job table.

| File | What |
|---|---|
| `plan.py` | the rungs as declared (`plan.py rungs`) and the `bench-job` manifest of one job |
| `jobs/` | each job's manifest as submitted |
| `records.jsonl.gz` | one line an attempt |

## Ledger

Child wall of every attempt, charged whether it completes or not. Budget: Zeebra 14 h,
comparands 10 h.

| Job | Id | Side | Rows | Mode | Attempts (flagged) | Child wall (h) | Zeebra total | Comparands total |
|---|---|---|---|---|--:|--:|--:|--:|
| z1 | `ce7e3fae89e3` | zeebra | poseidon2-rf2-rp4-s0, poseidon2-air-chain-3 | publication | 2 (0) | 3.88 | 3.88 | 0.00 |
| c1 | `9ed056b65e50` | comparands | poseidon2-rf2-rp4-s0, poseidon2-air-chain-3 | publication | 4 (0) | 3.89 | 3.88 | 3.89 |
| z2 | `4cdb22928a50` | zeebra | poseidon2-air-chain-4 | publication | 1 (0) | 0.02 | 3.91 | 3.89 |
| c2 | `87daf8cafa81` | comparands | poseidon2-air-chain-4 | publication | 1 (0) | 0.04 | 3.91 | 3.94 |
| z3 | `03cb38e4ec1d` | zeebra | mq-dense-22-s22, mq-dense-24-s24, gamba-minrank_d_2_p_2_q_11_r_2-15 | publication | 3 (0) | 0.10 | 4.01 | 3.94 |
| c3 | `14249e034531` | comparands | mq-dense-22-s22, mq-dense-24-s24, gamba-minrank_d_2_p_2_q_11_r_2-15 | publication | 6 (0) | 0.55 | 4.01 | 4.49 |
| z4 | `e6af6e268f73` | zeebra | bilinear-9x9-s1 | publication | 1 (1) | 3.87 | 7.88 | 4.49 |
| c4-msolve | `f566f7279ce1` | comparands | bilinear-9x9-s1 | publication | 1 (0) | 3.87 | 7.88 | 8.36 |
| c4-grobx | `3a1d1dab3e32` | comparands | bilinear-9x9-s1 | publication | 1 (0) | 1.57 | 7.88 | 9.93 |
| z5 | `1a2e8a2d75b0` | zeebra | bilinear-8x8-s1 | publication | 1 (0) | 1.39 | 9.27 | 9.93 |
| z6 | `022eaf819dce` | zeebra | mq-full-16-s0 | publication | 1 (0) | 0.44 | 9.71 | 9.93 |
| z7 | `7c22a159e1ef` | zeebra | mq-full-16-s0 | publication | 1 (0) | 0.80 | 10.51 | 9.93 |
| z8 | `33283314d84b` | zeebra | feistel-mimc-r10 | publication | 1 (0) | 0.02 | 10.53 | 9.93 |

Left: Zeebra 3.47 h (12510 s), comparands 0.07 h (252 s).

## Reproduce

```sh
W=/buildcache/cargo-target/zeebra-1910-f   # the archive's two target directories, fixtures, scratch
python3 research/1910-frontier/plan.py zeebra z1 --row poseidon2-rf2-rp4-s0@goldilocks \
    --row poseidon2-air-chain-3@babybear --remaining-s 50400 \
    --commit b49e7e85375617c9de6159e689ab5a7091d96d53 \
    --zeebra $W/target/release/examples/m34_matrix --runner $W/target/release/examples/comparand_arm \
    --grobx <the pinned grobx-driver> --msolve "$(command -v msolve)" \
    --bin $W/target-sigf4/release/examples --gamba $W/gamba --air <the pinned Plonky3 export> \
    --work $W/work --agent "$(scripts/agent/zb-claim.sh id)" > job.json
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job submit job.json && TMPDIR=$W/tmp tools/bench-job run <job id>
tools/bench-reserve.sh release
```

`comparands` in place of `zeebra` writes the comparands' attempts at the same rows.
`--remaining-s` is what the side's budget has left; it becomes the job's aggregate cap.
