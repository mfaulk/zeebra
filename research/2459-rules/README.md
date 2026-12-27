# #2459: M46 R, rules for the opt-in switches

The note is [`docs/research/m46-r-rules.md`](../../docs/research/m46-r-rules.md). The plan is
`docs/MILESTONE-WORKING-CORES.md` §3 R and §4. This directory holds the development evidence
behind each rule and the **staged, unsubmitted** combined read.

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

## The staged read

`plan.py --list` prints the jobs. One binary, two main arms: `off` (no flag) and `rules`
(`--m46-rules`); a per-rule arm where the census says a rule fires on a guard or two rules meet.
Publication mode, CCDs 1–4 (CPUs 8–39), arms rotated, rows and limits M45's.

| Job | Groups | Workers | Pairs | Estimate (s) |
|---|---|---|--:|--:|
| `guards` | M40's 24 guards, `off`/`rules`; the two dense MQ guards at BabyBear, `off`/`lane` | 1, 8, 32 | 3 | 3,900 |
| `claims9` | `over` planted MQ and MinRank (`off`, `rules`, `coprime`, `lane`); `mq20` the panel's dense MQ-20 rows, held out (`off`, `rules`, `coprime`); `ks` Kipnis–Shamir; `mqr` `mq-random-10` (`+promote`); `named` forced conventional guards; `ctl` point controls | 8, 32 (`named` 1, 8) | 9 | 4,800 |
| `sparse` | ten seeded sparse bilinear rows (`off`, `rules`, `bilinear`, `coprime`) | 8, 32 | 3 | 2,500 |
| `conventional` | Poseidon2 R_P = 3, #2325's row (`off`, `rules`, and `promote`, the unconditioned `--promote-first`); the AIR chain; the F4 read's nine serial rows under the forced engine (`off`, `rules`, `forward`) | 8; 8, 32; 1 | 3 | 4,400 |
| `h412` | bilinear 4×12 at BabyBear, M45's held-out row, a control | 8, 32 | 3 | 400 |
| `dep` | #2374's dependence team rule (`off`, `team` = `--sized-dependence-team`) on the point controls, D = 2,401 and Katsura-13 lex. **No manifest yet:** the flag exists from `014f6211` (#2471), after `build.json`'s commit, and `plan.py dep` refuses an older binary | 8, 16, 32 | 9 | 600 |

16,600 s (4.6 h) of the 9 h budget, `dep` included. #2374's last comment lists forced-walk reads
its own script takes (`research/2374-dependence-team-rule/read.py`); they are not in this plan. Estimates are the committed M45 records'
solver clocks for the no-flag arm, charged to every arm, times 1.3. If the budget tightens, cut
in this order: `h412`; `rp3-promote` (it reads #2325, not a rule); `claims9`'s `named` and `ctl` groups to
three pairs; `guards` at one worker.

- **The read's binary:** `main` at `228a1463a001` (#2476 merged), built by `build.sh` in an empty
  directory and put in the pinned store; `build.json` has its SHA-256, `bf25c4a6…a6d6`. The
  census repeated on it gives the same 684 lines as `routes.tsv`. The manifests in `jobs/` name it.
  If the read is to carry another change (package C's), rebuild and regenerate: the first block.

To run it (the orchestrator's step; **nothing here was submitted**). As staged:

```bash
tools/bench-reserve.sh reserve 1,2,3,4
for job in guards claims9 sparse conventional h412; do tools/bench-job submit "research/2459-rules/jobs/$job.json"; done
# each submit prints a job id; then, attended, in this order:
tools/bench-job run <id>
tools/bench-reserve.sh release
```

On another tree:

```bash
research/2459-rules/build.sh <commit> /buildcache/cargo-target/zeebra-2459-read > research/2459-rules/build.json
python3 tools/pinned_store.py put --name m34_matrix /buildcache/cargo-target/zeebra-2459-read/m34_matrix
python3 research/2459-rules/routes.py "$(python3 tools/pinned_store.py get <sha256>)" > /tmp/routes.tsv
python3 research/2459-rules/routes.py --check /tmp/routes.tsv
for job in guards claims9 sparse conventional h412 dep; do
  python3 research/2459-rules/plan.py "$job" --agent "$(scripts/agent/zb-claim.sh id)" > "research/2459-rules/jobs/$job.json"
done
```
