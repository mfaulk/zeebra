# #1807: M42 integration, the final tree beside Z0 and P against the frozen baseline

The report is §13 of
[`docs/MILESTONE-SOLVING-AT-SCALE.md`](../../docs/MILESTONE-SOLVING-AT-SCALE.md).

**Measured at:** the final tree F, Zeebra `73c403991f0236dce83ba1c741afbb4ecf33fd8b` (tag
`measured/1807-f`; `m34_matrix` SHA-256
`c3d3977ba586d6f25d6b5447902ed726b797b9b16e13739e75a11a3e5b85a9d2`), beside Z0,
`610eb940653049ab18733665eb39364f039de07e` (tag `measured/1804-z0`; rebuilt here, SHA-256
`772262edc4f7b34ea3d071099a344d16378b149c408819ace5dd848db518c923`, the hash package A
recorded). Each is `examples/m34_matrix` from a `git archive` of its commit in an empty target
directory with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --example
m34_matrix` (rustc 1.99.1). The `T-PT1` arms run `tools/external/point_pipeline.py` from Z0's
archive; the file is unchanged at F. The frozen pipeline is package A's: grobx 0.202.1
`0ac297af` (driver SHA-256 `9d23bd71…`), `order=lex mode=raw exact_reduction=true workers=8`,
roots by FLINT 3.6.0 through `flint-primitives-driver` (`2cea60e3…`).

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
2026-12-11 00:07–03:57 UTC, every job through `tools/bench-job` on CCDs 1–4 (CPUs 8–39,
`tools/bench-reserve.sh reserve 1,2,3,4`), an attempt on the first *w* of them with the SMT
siblings idle, arm order rotated each repetition. **Dev mode** for every job above 8 workers:
publication mode's start rule reads the machine-wide one-minute load, which a 16- or 32-worker
attempt of the job itself holds above 4, so the first job (`c620ca9cd45a`) waited on its own
attempts and was cancelled after three. No other session was building or measuring; `quiet` in
the records marks the attempts that also met publication mode's two extra rules, and all of the
dev-mode attempts did. The guard job ran in **publication mode**. No attempt was flagged.

| File | What |
|---|---|
| `manifest.py` | `pair` rewrites one of package A's job directories into a two-arm job, `zeebra-z0` and `zeebra-final`; `point` writes a `T-PT1` job with the final tree, Z0 and the frozen grobx pipeline |
| `smoke.sh`, `smoke.jsonl.gz` | existence on the two held-out Poseidon2 seeds, unpinned, before any timed read |
| `tables.py` | `extract` (one line an attempt, `../1804-z0/tables.py`'s shape) and `tables` |
| `records.jsonl.gz`, `tables.md` | the read |
| `jobs/` | each job's manifest as submitted |

## Jobs

| Job | Label | Rows | Workers | Repetitions | Mode | Outcome |
|---|---|--:|---|--:|---|---|
| `c620ca9cd45a` | point-confirm | 5 | 1, 8, 16, 32 | 9 | publication | cancelled after 3 attempts (above); not in the records |
| `974b377b5f32` | point-confirm | 5 | 1, 8, 16, 32 | 9 | dev | 234 of 234 |
| `cd842fd0a968` | point-develop | 7 | 1, 8, 16, 32 | 3 | dev | 153 of 153 |
| `31a27610adfc` | point-long | 1 | 16, 32 | 1 | dev | 2 of 2 |
| `d0fe2dfa7e57` | panel | 6 | 8, 16, 32 | 3 | dev | 86 of 108: stopped by the journal's budget rule (#1856 item 1), so 11 cells have two pairs |
| `916783c6e9ed` | conv | 1 | 8, 16, 32 | 1 | dev | 6 of 6 |
| `0fdad13a64c9` | conv-sparse | 1 | 1, 8, 16, 32 | 3 | dev | 24 of 24 |
| `1746871dc388` | guard-e31 | 13 | 1, 8 | 3 | publication | 156 of 156 |

**Not read**, cut for the bench-hour cap: M40's eleven guard rows at 2⁶⁴ − 59, the Poseidon2
panel row, the one-worker panel cells, the 22 panel cells the budget rule cut, Katsura-14, and
a 32-member team for the scalar sequence.

## Reproduce

```sh
B=<build root>   # holds z0/ and f/: src (the archive), frozen/m34_matrix
python3 research/1807-integration/manifest.py point confirm --z0 $B/z0/frozen/m34_matrix \
    --final $B/f/frozen/m34_matrix --final-commit 73c403991f0236dce83ba1c741afbb4ecf33fd8b \
    --src $B/z0/src --bin <Z0's sig_f4_study, built with research-sigf4> --work <scratch> \
    --grobx "$(command -v grobx-driver)" --msolve "$(command -v msolve)" \
    --roots "$(command -v flint-primitives-driver)" \
    --agent "$(scripts/agent/zb-claim.sh id)" --budget-s 7800 --mode dev > job.json
python3 research/1807-integration/manifest.py pair /buildcache/bench-jobs/19d1c3b42b95 \
    --label panel --z0 ... --final ... --final-commit ... --agent ... --budget-s 5400 --mode dev
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job submit job.json && tools/bench-job run <job id>
tools/bench-reserve.sh release
python3 research/1807-integration/tables.py extract /buildcache/bench-jobs/<job>... --out records.jsonl.gz
python3 research/1807-integration/tables.py tables records.jsonl.gz --m41 research/1732-z0/records.jsonl.gz
```

The source jobs of `pair` are package A's: `19d1c3b42b95` (panel), `a0773ea59f70` and
`4d0720a95eb6` (conversion), `cd95e25ebd8d` (guards at BabyBear). `--budget-s` must exceed the
wall the job may spend by one attempt's cap plus its kill grace (1,860 s in the discovery tier).
