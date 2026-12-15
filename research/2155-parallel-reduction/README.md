# #2155: worker teams fitted to the workspace cap, and the Faugère–Lachartre team on Poseidon2

Records for [`docs/research/2155-parallel-reduction.md`](../../docs/research/2155-parallel-reduction.md).

- **Builds.** `release` profile, rustc 1.99.1, `CARGO_INCREMENTAL=0`, `RUSTC_WRAPPER=""`, no
  features. At `93ff6585`: `pivot_dependency_map` (SHA-256 `8cdbfc25bdce89f0…`), `batch_order_study`
  (`1c06044804efae51…`) and `m34_matrix` (`dd28a237821a6dc6…`). At `70f621d9`, which adds
  `--arm-labels` and leaves the arms unchanged: `pivot_dependency_map` (`f666744eb06a8359…`). At
  `1b53464e`, which lifts the live-byte budget: `pivot_dependency_map` (`be43d81b5d8c7fb7…`).
- **Machine.** Threadripper PRO 5995WX bench host. No CCD reservation; each run pinned with
  `taskset` to 16 physical cores (`48-63` or `32-47`), or 32 for R_P = 4, while other sessions built and measured. Load
  average 43 to 94 across the runs, so every duration is a development figure.
- **Inputs.** `python3 -B tools/permutation_corpus.py catalog poseidon2-rf2-rp2-s0@goldilocks
  poseidon2-rf2-rp3-s0@goldilocks poseidon2-rf2-rp4-s0@goldilocks > p2.json` (SHA-256
  `6717b37d8c1e622a…`). The controls are the generated corpus rungs `batch_order_study` builds.

| File | Command |
|---|---|
| `rp2-arms.jsonl.gz` | `taskset -c 48-63 pivot_dependency_map --catalog p2.json --id poseidon2-rf2-rp2-s0@goldilocks --arms --arm-workers 1,8,16 --min-columns 9000 --repeats 3` |
| `rp3-arms.jsonl.gz` | `timeout 3500 taskset -c 48-63 … --id poseidon2-rf2-rp3-s0@goldilocks --arms --arm-workers 1,8,16 --min-columns 45000 --max-batches 27 --repeats 1`; bounded, so the run line has `completed: false` |
| `rp3-rep.jsonl.gz` | `taskset -c 32-47` the `70f621d9` build, `… --arm-workers 8,16 --arm-labels forward,fl-fit --min-columns 45000 --max-batches 27 --repeats 3` |
| `rp4-fit.jsonl.gz` | `timeout 3500 taskset -c 16-31,48-63` the `1b53464e` build, `… --id poseidon2-rf2-rp4-s0@goldilocks --arms --arm-workers 32 --arm-labels forward-fit,fl-fit --min-columns 216000 --max-batches 27 --repeats 1`; stopped by `--max-batches` (`StoppedByObserver`) after replaying batch 26 |
| `whole-rp2.jsonl.gz` | `ROUNDS=5 CPUS=32-47 bash whole.sh`: `m34_matrix --engine adaptive --stages` at 8 and 16 workers shipped, `--fit-parallel-workers` and `--fit-parallel-workers --faugere-lachartre`, at 1 worker the first and last; one record per call |
| `controls.jsonl.gz` | `ROUNDS=5 PROBLEMS="cyclic-7:32003 cyclic-7:2147483647 mq-random-10:32003 katsura-10:32003 mq-planted-wide-14:0" ARMS="forward/serial forward/auto:16 forward+fit/auto:16 fl/auto:16 fl+fit/auto:16 forward/auto:8 forward+fit/auto:8 fl+fit/auto:8" CPUS=32-47 bash controls.sh` |

`whole.sh` and `controls.sh` expect the binaries under `bin/` and the catalog beside them. An arm-run
line is printed only after every arm's candidates were asserted equal to the first arm's; it carries
their SHA-256 (`candidate_sha256`), each arm's median `elimination_ms` and `wall_ms`, its parallel
counters (`fitted`, `fallback`, `max_workers`, worker busy and critical time) and the last repeat's
stage split. The last line of an arm run is its totals. A whole-call or control record wraps the
binary's own JSON line with its round, arm and exit status.

A first bounded R_P = 4 arm run at `70f621d9` stopped on the default live-byte budget after 25
batches (402 s, no batch replayed); `1b53464e` lifts that budget in the instrument.
