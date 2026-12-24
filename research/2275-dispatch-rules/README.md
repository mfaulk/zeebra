# #2275: M45 S, the pinned adoption read of the dispatch rules

The note is [`docs/research/m45-s-dispatch.md`](../../docs/research/m45-s-dispatch.md). This
directory declares the read before any attempt: the rows, the arms, the repetitions, the budget.

- **S tree:** `dc6cdf88` (tag `measured/m45-s-tree`), `m34_matrix` SHA-256 `e252f5ef…2b2c`, built
  by `research/2161-integration/build.sh`'s recipe (`git archive`, `RUSTC_WRAPPER=""
  CARGO_INCREMENTAL=0 cargo build --release --locked -j24 --example m34_matrix`), no
  `research-sigf4`. Every `off`, `f4`, `r1`, `r2` and `both` arm is this one binary.
- **Z0:** `7c194615` (tag `measured/2161-final`), `m34_matrix` `15273c65…aa5a`. Neither binary is
  built here: both are objects of the pinned store (`tools/pinned_store.py`).
- **Rules:** R1 `--bilinear-conventional` (`SignatureTuning::bilinear_conventional`, #1850) and R2
  `--sparse-bilinear-conventional` (`sparse_bilinear_conventional`, #1858), both off by default.
- **Machine and mode:** the bench host (Threadripper PRO 5995WX), CCDs 1–4 reserved (CPUs 8–39),
  `tools/bench-job` publication mode, an attempt on the first *w* CPUs with SMT siblings idle.
- **Budget:** 4.3 child-wall hours, retries included. `plan.py --list` prints each job's estimate
  and the aggregate wall it stops at.

| File | What |
|---|---|
| `plan.py` | every job: rows, arms, repetitions, caps, estimates (its docstring is the declaration) |
| `rows.py`, `inputs.json` | the 37 rule rows, identity-checked and put in the pinned store |
| `sparse_rows.rs`, `build.sh` | the exporter of #1858's seeded sparse bilinear rows, built on the S tree's library |
| `routes.py`, `routes.tsv` | `--route-only` on every row under each switch at 1, 8 and 32 workers |
| `jobs/` | the manifests as submitted |
| `records.jsonl.gz` | one record an attempt, all eight jobs (`tables.py extract`) |
| `tables.py`, `tables.md` | the ledger, the guard tables, each rule beside every forced route, the verdicts |

## Jobs (2026-12-24, 3.71 h of child wall of the 4.3 h budget)

| Job | Id | Outcome |
|---|---|---|
| `guards` | `1b4d78f903ea` | done, 432 attempts |
| `r1` | `94a947edacad` | cancelled at attempt 83 of 393: its `r2` arm ran on a row R2 does not fire on and stopped at the wall, which the job's estimate did not hold |
| `r1-rest` | `8dfdec8c9004` | done, 381 attempts: `r1` declared again without `r2` on the two rows R2 leaves; pools with `r1`'s 82 completed attempts |
| `r1-small` | `ca7201738645` | done, 135 attempts |
| `r1-slow` | `f61dc1c154a5` | done, 36 attempts, 7 stopped at 120 s |
| `r2` | `440abc3c590b` | done, 270 attempts, 15 stopped at 120 s |
| `r2-heldout` | `cacefb73bc76` | done, 48 attempts, 5 stopped at 120 s |
| `guard-reread` | `0bda976b9fe4` | stopped at its aggregate wall after 29 of 36 attempts |

## Inputs

- **Guard rows:** M40's 24, the files M44 I's guard job read, from the pinned store by hash.
- **Kipnis–Shamir (13):** written again by `tools/minrank_corpus.py catalog` at M43 R's revision
  `0fa5007c`; each file's bytes hash to the SHA-256 M43 R's manifests recorded
  (`research/1878-r-adoption/jobs/`). Six are shapes #1850's rule was fitted on, seven held out.
- **`gen-phosphorylation-7@p31`:** M43 R's own copy, by its recorded hash.
- **Seeded sparse bilinear (23):** `benchmark_systems::bilinear` at BabyBear, affine and planted,
  as `research/1858-sparse-bilinear/rows.rs` calls it. #1858's instrument timed them in process
  and wrote no catalog, so `sparse_rows` prints the generator text and `rows.py` wraps it as a
  `corpus-instance-v1` record. The identity check is `m34_matrix --route-only` reading the
  variables, generators, terms, monomials and both variable sums #1858's records hold for the row.
  14 are the fitted rows the refit fires on; nine are its held-out set.

## Route census (`routes.tsv`, a development run, nothing solved)

- **Neither rule fires on a guard row.** All 24 read `Signature` under `off`, `r1`, `r2` and
  `both` at 1, 8 and 32 workers.
- `off` reads `Signature` on every rule row at every count, so it starts on the signature route.
  Timed, it fell back to conventional F4 on nine rows where that route passed a budget
  (`tables.md`).
- R1 moves the 13 Kipnis–Shamir rows at every count and nothing else: not the phosphorylation
  row, not a seeded row.
- R2 moves 11 of the 13 Kipnis–Shamir rows, the 14 fitted seeded rows and one held-out row
  (`bilinear-6x8-s6-m21-d150`).

## Reproduce

```sh
D=research/2275-dispatch-rules
X=$($D/build.sh measured/m45-s-tree)
python3 $D/rows.py --exporter "$X" --work /buildcache/cargo-target/zeebra-2275/work/inputs > $D/inputs.json
python3 $D/routes.py > $D/routes.tsv
python3 $D/plan.py --list
python3 $D/plan.py guards --agent "$(scripts/agent/zb-claim.sh id)" > $D/jobs/guards.json
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job submit $D/jobs/guards.json && tools/bench-job run <job id>
tools/bench-reserve.sh release
python3 $D/tables.py extract /buildcache/bench-jobs/<job id>... --out $D/records.jsonl.gz
python3 $D/tables.py tables $D/records.jsonl.gz > $D/tables.md
```
