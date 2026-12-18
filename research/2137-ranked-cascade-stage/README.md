# #2137: P620 validation of the ranked cascade against Z0

Stages the publication-mode read that M44 package C owes (`docs/research/2156-ranked-cascade.md`
§5, plan `MILESTONE-FOUR-HOUR-BARRIER.md` §3 C). The 4x12 job ran on 2026-12-17, 00:54–01:44 UTC, with 60 of
60 attempts clean. It is reported in [`docs/research/2137-ranked-cascade-p620.md`](../../docs/research/2137-ranked-cascade-p620.md).
The 8x8 job ran on 2026-12-17, 18:34–23:58 UTC, with 6 of 6 attempts clean (`records-8x8.jsonl.gz`, `tables-8x8.md`).
The 9x9 re-attempt, job `1e9ebd9a3940` (`plan.py 9x9`, ranked cascade on only), ran on 2026-12-18, 00:38–04:37 UTC, and
stopped at the 4 h cap. `batches.py` writes its per-batch table beside M43 F's attempt (`batches-9x9.md`, `batches-9x9.json`).

**Targets** (plan §3 C, scored against Z0): bilinear 4x12 T32/T8 at most 0.60, and at least 25% less
wall than Z0 on Goldilocks 8x8 at 32 workers. 9x9 is attempted only after both pass.

**Arms.** `zeebra-z0` is M44 package A's frozen binary (`9b61b171`, `m34_matrix`
`61f7bcd6325621e30eeca157622b8a718949c6ef24d688bff03cd03929e4da36`, `docs/research/m44-z0.md` §1.2,
never rebuilt). `zeebra-off` and `zeebra-on` are one `m34_matrix` built from `main` at `7e10f19d`
(contains #2189, `d56f9c23`) by `build.sh`, run with `--no-ranked-cascade` and `--ranked-cascade`:
SHA-256 `1ce0fd33b4f6307bee7b19b6f2f1ec6dfeba4a5f15d4d3eb567977eaedf62e15` (`build.json`). Release
profile, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, an empty target directory. Off and Z0 are both
read because `main` is not Z0 (`m44-z0.md` §1.1 says why Z0 is not main), so on ÷ off
isolates the switch and on ÷ Z0 is the plan's figure.

| Job | Id | Rows | Workers | Reps | Cells | Estimate | Cap per attempt |
|---|---|---|---|--:|--:|--:|--:|
| 4x12 (required) | `da08934d1936` | 4x12 at BabyBear and Goldilocks | 8, 32 | 5 | 60 | 1.5 h | 900 s |
| 8x8 (optional, after 4x12) | `0484d60c164e` | 8x8 at BabyBear and Goldilocks | 32 | 1 | 6 | 6.2 h | 10,800 s |

The estimates use M43's and #2156's walls (Z0 4x12 BabyBear 36 s at 8 workers and 29 s at 32;
8x8 Goldilocks about 5,000 s off and 3,100 s on; BabyBear about 3,000 to 3,800 s off and 900 s on).
Together 7.7 h, under 10. The aggregate wall in each manifest is the estimate plus one attempt's cap,
which the journal charges ahead (33,000 s for 8x8, 6,300 s for 4x12). 8x8 at 8 workers is not
staged (an estimated 1.5 times the 32-worker wall, past the budget), and 8x8 has one repetition, so its
figures are descriptive (plan §4: a speed claim needs nine clean pairs on a held-out row). Spare
hours go first to a second Goldilocks 8x8 pair (`zeebra-z0`, `zeebra-on`, about 2.3 h).

Rows: `inputs.py` writes the four records (`inputs.json`) from #2156's catalog and refuses a row that
differs from M43's record of it (4x12 and 8x8 at BabyBear, 8x8 at Goldilocks) apart from the generator
stamp. 4x12 at Goldilocks has no M43 record. The 8x8 arms keep `--stages --heartbeat`, so an attempt
stopped at its cap keeps the split.

| File | What |
|---|---|
| `build.sh`, `build.json` | the `main` build and its hash |
| `inputs.py`, `inputs.json` | the four rows, their paths and hashes |
| `plan.py` | the two jobs as declared |
| `jobs/` | each manifest as submitted |
| `tables.py` | `extract` (M43 A's) and the tables below |
| `records.jsonl.gz`, `tables.md` | job `da08934d1936` extracted, and its tables |
| `records-8x8.jsonl.gz`, `tables-8x8.md` | job `0484d60c164e` extracted, and its tables |
| `batches.py`, `batches-9x9.md`, `batches-9x9.json` | the 9x9 attempts' per-batch tables (`batches.py /buildcache/bench-jobs/1e9ebd9a3940 /buildcache/bench-jobs/e6af6e268f73 --json batches-9x9.json`) |
| `profile-deg10.sh`, `profile-summary.sh`, `profile-deg10.txt` | the degree-10 `perf` profile of 9x9 (run with `tools/bench-reserve.sh run profile-2137 8-39 …`), and its summary; the raw `perf.data` stays under `/buildcache/cargo-target/zeebra-2137/profile-deg10/` |

## Run

Attended, as `m44-z0.md` §1.5 requires; both jobs are submitted, none started.

```sh
tools/bench-job quiet-needed            # exit 1 = no job to wait for
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job run da08934d1936        # 4x12 first, about 1.5 h
tools/bench-job run 0484d60c164e        # only if 4x12 is clean; about 6 h
tools/bench-reserve.sh release
```

## Read

```sh
tools/bench-job report da08934d1936 --baseline zeebra-z0
tools/bench-job report 0484d60c164e --baseline zeebra-z0
python3 research/2137-ranked-cascade-stage/tables.py extract \
    /buildcache/bench-jobs/da08934d1936 /buildcache/bench-jobs/0484d60c164e --out records.jsonl.gz
python3 research/2137-ranked-cascade-stage/tables.py tables records.jsonl.gz > tables.md
```

`tables.md` holds contamination and clocks (§0), wall per row, worker count and arm with paired
ratios (§1), T32/T8 on 4x12 against 0.60 (§2), the 8x8 cut against Z0 against 25% (§3), and the
`basis_sha256` of every completed attempt per row: one digest from all three arms is agreement, any
other is a defect to report before any time (§4). To feed `bench-job report` the same check, write the
Z0 digests as `{"<instance>": "<basis_sha256>"}` and pass it with `--references`.
