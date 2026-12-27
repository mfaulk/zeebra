# #2459: M46 R, rules for the opt-in switches

The note is [`docs/research/m46-r-rules.md`](../../docs/research/m46-r-rules.md). The plan is
`docs/MILESTONE-WORKING-CORES.md` §3 R and §4. This directory holds the development evidence
behind each rule and the pinned combined read.

- **Rule tree:** the branch commit `1d0366b1` (tag `measured/2459-rules-dev`), `main` at
  `10140682` plus the four rule options and `--m46-rules`. Development binaries were built with
  `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release -j24 --example m34_matrix` in
  `/buildcache/cargo-target/zeebra-2459`.
- **Other binaries:** M45's final tree `1d0cf1e0` (`m34_matrix` SHA-256 `3ae82ea4…2101`, from the
  pinned store) for the #2326 and #2325 investigations and the sparse bilinear worker curve; a
  `research-sigf4,research-work` build of `10140682` for the sweep's matrix shapes and the
  fewest-terms product counts.
- **Machine:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB). Every timing
  taken here is a **development figure**: interleaved pairs under `taskset`, other sessions
  building beside it, no publication job live. Counts, routes and digests are exact. The note's
  ratios for the unconditioned switches are quoted from M45's records, not re-measured.

## Development evidence

| File | What |
|---|---|
| `routes.py`, `routes.tsv` | `--route-only` with no flag and under `--m46-rules` on every row of M45's reads and the panel, at 1, 8 and 32 workers: where the coprime and promotion rules fire and where the bilinear rule moves a route. `routes.py --check routes.tsv` exits 1 if a rule fires on a guard. |
| `interreduction-fill.tsv` | The interreduction matrix of 35 rows (`--engine sig --stages`, one worker): columns, rows, nonzeros, products, fill, and whether the lane rule takes a lane. |
| `dev-ab.sh`, `ab.py`, `dev-ab.txt` | The development A/B batch on the rule binary, 51 paired cells: each rule on the rows it fires on and on its blocking row, `--m46-rules` on seven guards. **Twelve cells ran** before a publication job went live (note §4); one more is marked contaminated. `dev-ab.sh BINARY > dev-ab.txt` waits for a quiet host and asserts one digest a pair. |
| `sparse-bilinear-workers.tsv` | `sparse_bilinear_conventional` against the signature route on one sparse row at 1 to 8 workers: where the floor of 8 comes from. |
| `promote-first-counts.tsv` | `promote_first` on and off on Poseidon2 R_P = 2 and R_P = 3 at Goldilocks (#2325): counters and stage clocks. |
| `fewest-fl/` | `dense_quadratic_fewest_fl` on 30 `mq-random` seeds (#997): the rule's admission and the product count with and without it (`seeds.py`, `seeds.jsonl`). |
| `peak-2326/` | #2326. `katsura-11-arms.jsonl.gz`: 900 runs of Katsura-11, three arms. `katsura-11-lanes-peaks.txt.gz`: 2,238 more of the lanes arm under an allocation shim and an `smaps` sampler. `smaps-excursion.txt`, `smaps-normal.txt`: one excursion's mappings beside a normal run's. `base-aslr.jsonl.gz`: 28,800 runs of Katsura-7 with the load base; `base-noaslr.jsonl.gz`: 7,200 under `setarch -R`. `arms.py`, `base.py`, `smaps.sh` ran them. |

## The pinned read

`plan.py --list` prints the jobs; `jobs/` has the manifest of each as submitted. One binary, two
main arms: `off` (no flag) and `rules` (`--m46-rules`); a per-rule arm where two rules meet on a
row; Z0 beside them on the guards. Publication mode, attended `tools/bench-job run`, CCDs 1–4
reserved (CPUs 8–39), arms rotated, rows and limits M45's. Run on 2026-12-27.

- **The read's binary:** `main` at `4110063b4b67` (after #2518 and #2515), built by `build.sh` in
  an empty directory; `build.json` has its SHA-256, `2ae1ea3d…4f74`, in the pinned store.
- **Z0:** `v0.11.0` at `4d6333aef628`, SHA-256 `13aef68b…441b`, pinned by #2456.
- **Other trees** on the guard re-read, all from the pinned store: `228a1463a001`
  (`bf25c4a6…a6d6`), `0c7f205a158c` (`fe472a7f…c6dc`), `17ea5556d969` (`4f813a5b…56e3`).

| Job | Id | Groups | Workers | Pairs | Child wall (s) |
|---|---|---|---|--:|--:|
| `guards` | `1d28975eef20` | M40's 24 guards, `z0`/`off`/`rules`; the two dense MQ guards at BabyBear, `off`/`lane` | 1, 8, 32 | 3 | 3,941 |
| `claims9` | `3132d172ee4e` | `pl` two planted rows; `mr` MinRank q = 7, 8; `mq20` the panel's three dense MQ-20 rows; `ks` seven held-out Kipnis–Shamir rows; `mqr` `mq-random-10` | 8, 32 (`ks` 8) | 9 | 2,806 |
| `depkb` | `e4fe475d9d0e` | #2374: the two KoalaBear point rows, `off`/`rule`/`team16` | 8, 32 | 9 | 70 |
| `dep` | `a7bc43a19c7f` | #2374: five forced walks, Katsura-13's forced walk and default route | 16 (walk also 32) | 3 | 1,629 |
| `sparse` | `97fcb713c37f` | six seeded sparse bilinear rows, `off`/`rules`/`bilinear`/`coprime` | 8, 32 | 3 | 149 |
| `conventional` | `ceae37fac1b5` | `rp3` Poseidon2 R_P = 3 (`promote` is the unconditioned `--promote-first`); `air`; `serial` nine forced serial rows (`forward`); `named`; `ctl` six point controls | 8; 8, 32; 1; 1, 8; 8, 32 | 3 | 4,397 |
| `h412` | `b70362c4bc2f` | bilinear 4×12 at BabyBear | 8, 32 | 3 | 169 |
| `reread` | `0a030ae24aaa` | three guard rows, `z0`, three older trees, `off`, `rules` | 8, 32 | 8 (stopped at 295 of 324 attempts on its aggregate-wall limit) | 701 |
| `again`, `claimsagain`, `sparseagain`, `convagain` | `6fe35e460955`, `2d3da79783cb`, `eb8bd4285f37`, `2384f83306d5` | cells of flagged attempts and of cells over 1.02 on three pairs, once more | as first read | 3, 4, 6, 6 | 196, 388, 298, 247 |
| `dephold`, `depclaim` | `f67a1bf17e5a`, `cf0c40006e09` | #2374's held row; six more pairs of Katsura-13's forced walk | 8; 16 | 3, 6 | 222, 1,056 |

2,769 attempts, 16,268 s (4.52 h) of child wall against a ceiling of 25,200 s. The last seven
jobs were declared after an earlier one was read, each in a commit before its first attempt.

| File | What |
|---|---|
| `records.jsonl.gz` | one line an attempt, from the jobs' journals (`tables.py extract`) |
| `tables.md` | ledger, every paired ratio with its interval and peak, digests, completion, the attempts not timed (`tables.py tables`) |
| `ratios.jsonl` | the ratios of `tables.md`, one JSON line each |
| `excluded.json` | six attempts left out by hand, each with its reason: #2326's executable-mapping peak |
| `routes-final.tsv` | the route census repeated on the read's binary: `routes.tsv` line for line, then #2374's rows |
| `dependence-census.tsv` | #2374's census on the read's binary: the dependence rule's own reply at 1, 8 and 32 workers |

To reproduce: `tools/bench-reserve.sh reserve 1,2,3,4`, `tools/bench-job submit jobs/<job>.json`,
`tools/bench-job run <id>`, `tools/bench-reserve.sh release`; then
`tables.py extract /buildcache/bench-jobs/<id>... --out records.jsonl.gz` and
`tables.py tables records.jsonl.gz --cells ratios.jsonl > tables.md`. On another tree,
`build.sh <commit> <dir under /buildcache/cargo-target/zeebra-2459*> > build.json`, put the binary
in the pinned store, and regenerate each manifest with `plan.py <job> --agent <id>`.
