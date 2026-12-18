# #2250: eight-row band claims against four, and the sparse step's bounds check

Stages the read [`docs/research/2250-band-rows.md`](../../docs/research/2250-band-rows.md) reports.

**Arms.** `zeebra-w4` and `zeebra-w8` are one `m34_matrix` built by `build.sh` from the PR branch
(`build.json`: commit, binary, SHA-256), release profile, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`,
an empty target directory. They run #2137's 8x8 `zeebra-on` command line (job `0484d60c164e`,
`--ranked-cascade`) with `--band-width 4` or `--band-width 8`, at 32 workers on CPUs 8–39.

**Rows.** #2137's bilinear 8x8 records at BabyBear and Goldilocks, copied to
`/buildcache/cargo-target/zeebra-2250/inputs/` with the same SHA-256. Goldilocks has no 31-bit lane
and never bands, so its pair is a null control: it should read 1.00.

**Estimate.** #2137's on arm took 822 s at BabyBear and 2,677 s at Goldilocks. Two arms, one
repetition: about 7,000 s of solver wall, 7,600 s with mode waits. Cap 5,400 s per attempt;
aggregate 13,000 s (estimate plus one cap). One pair per row is descriptive, not a speed claim.

| File | What |
|---|---|
| `build.sh`, `build.json` | the build and its hash |
| `plan.py` | the job as declared (`plan.py --agent ID > jobs/8x8.json`) |
| `jobs/` | the manifest as submitted |
| `screen.sh`, `screen.txt` | the development screen of the sparse step under `perf stat` (CPUs 40–47; its test was retired, last carried at `dc7ea60f`) |

## Run

Job `db9b80aaab50` ran attended on 2026-12-18, 08:41–10:41 UTC, 4 of 4 attempts clean. Rerun:

```sh
tools/bench-job quiet-needed            # exit 1 = no job to wait for
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job run <job id>            # about 2 h
tools/bench-reserve.sh release
```
