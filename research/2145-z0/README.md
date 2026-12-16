# #2145: M44 package A, the frozen Z0 and its missing references

The finding is [`docs/research/m44-z0.md`](../../docs/research/m44-z0.md); its §1 declares Z0, the
pins, the held-out seed, the ineligible cells and the jobs before any attempt.

**Measured at:** Zeebra `9b61b171` (M43's Z0, tag `measured/1908-z0`), the binaries M43 package A
built in `/buildcache/cargo-target/zeebra-1908/` (hashes in `z0.json`, re-verified, nothing
rebuilt), and `zeebra-z0h`: the same archive with `h3.patch` (BabyBear's runner shape list gains
910 variables, AIR chain height 3), built with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build
--release --locked -j24 --example m34_matrix` into `/buildcache/cargo-target/zeebra-2145/target-h3`
(`build-z0h.sh` there). grobx 0.202.1 `0ac297af` through #2168's driver (`2258840b…`).

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
`tools/bench-job` in publication mode on CPUs 8–39 under `tools/bench-reserve.sh reserve 1,2,3,4`,
an attempt on the first *w* cores with the SMT siblings idle.

| File | What |
|---|---|
| `freeze.py`, `z0.json` | verifies every Z0 binary, comparand and input record by hash and writes the freeze |
| `h3.patch` | the one-line runner change of `zeebra-z0h` |
| `plan.py` | the two jobs (`air`, `point`) as declared |
| `jobs/` | each job's manifest as submitted: `air-c5e70279d407.json` (99 attempts), `point-88b2816413ca.json` (12 attempts); the journals stay under `/buildcache/bench-jobs/` |
| `tables.py`, `records.jsonl.gz`, `tables.md` | the read; `extract` is M43 A's (`../1908-z0/tables.py`) |

## Reproduce

```sh
python3 research/2145-z0/freeze.py > research/2145-z0/z0.json
python3 research/2145-z0/plan.py air --agent "$(scripts/agent/zb-claim.sh id)" > air.json
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job submit air.json && tools/bench-job run <job id>
tools/bench-reserve.sh release
python3 research/2145-z0/tables.py extract /buildcache/bench-jobs/<job>... --out research/2145-z0/records.jsonl.gz
python3 research/2145-z0/tables.py tables research/2145-z0/records.jsonl.gz > research/2145-z0/tables.md
```
