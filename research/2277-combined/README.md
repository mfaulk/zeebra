# #2277: M45 S, the combined read of the adopted switch set

The note is [`docs/research/m45-s-combined.md`](../../docs/research/m45-s-combined.md). The rule is
`docs/MILESTONE-DEFAULTS-AND-LEADS.md` §3 S and §4. The four S reads decided each switch alone
on the S tree; this reads the tree that carries their verdicts together, with no flag.

- **Candidate tree:** `79ddca4a` (tag `measured/m45-c-tree`): `main` with #2333 (seven switches
  removed), #2334 (F1 `support_term_sort` and R1 `bilinear_conventional` on), #2335 (the opt-in
  `ranked_on_bilinear`), #2330 and #2331 (P1, P3, P4, P5 on, P2 removed), #2336 and #2340.
  `build-candidate.json` holds its `m34_matrix` SHA-256.
- **Final tree:** `1d0cf1e0` (tag `measured/m45-final-tree`): `main` after #2376 (P5 back to
  opt-in) and #2378 (`ranked_on_bilinear` on), the two changes this read made, and fourteen
  other merges. `build-final.json` holds its `m34_matrix` SHA-256, `3ae82ea4…2101`.
- **Z0:** `7c194615` (tag `measured/2161-final`), `m34_matrix` SHA-256 `15273c65…aa5a`.
- **Build:** `build.sh`, the recipe of `research/2161-integration/build.sh`: an archive of the
  commit, an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`,
  `cargo build --release --locked -j24`. Built under the exclusive bench lock and put in the pinned
  store (`tools/pinned_store.py get <sha256>`). Z0's binary is the store's and was not rebuilt.
- **Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), CCDs
  1–4 reserved (CPUs 8–39), `tools/bench-job` publication mode, attended, arms rotated one place a
  repetition. An attempt runs on the first *w* of those CPUs with the SMT siblings idle.

## Declared before any attempt

**Arms.** `z0`; `cand`, the candidate with no flag; `ranked`, the candidate under
`--ranked-on-bilinear` (#2254's shape-conditional rule); `final`, the final tree with no flag, read
only if the rule is adopted. An arm's name in a manifest is `<group>-<arm>`.

**Rows, command lines and limits are the S reads' own,** imported by `plan.py` from
`research/2273-…`, `2274-…`, `2275-…` and `2276-…` (`plan.py`, `inputs.json`). Nothing is generated.

| Job | Group: rows | Workers | Arms | Pairs | Estimate (s) |
|---|---|---|---|--:|--:|
| `guards` | M40's 24 guard rows | 1, 8, 32 | `z0`, `cand` | 3 | 3,200 |
| `small9` | `ctl`: #2276's six point controls | 8, 32 | `z0`, `cand` | 9 | 800 |
| | `named`: #2018's four conventional guards, `--engine f4` | 1, 8 | `z0`, `cand` | 9 | |
| | `d2401`: the D = 2,401 point (P3, P4) | 16, 32 | `z0`, `cand` | 9 | |
| | `phos`: `gen-phosphorylation-7@p31` | 1, 8, 32 | `z0`, `cand`, `ranked` | 9 | |
| `h412` | `wide`: bilinear 4×12 s8014 at BabyBear, the held-out row | 8, 32 | `z0`, `cand`, `ranked` | 9 | 1,400 |
| `claims` | `air`: AIR chain heights 1–4, basis (F1) | 8, 32 | `z0`, `cand` | 3 | 2,400 |
| | `airpt`: AIR chain heights 1 and 2, point (P1) | 8, 32 | `z0`, `cand` | 3 | |
| | `ks`: the nine Kipnis–Shamir rows Z0 finishes inside 20 s (R1) | 1, 8, 32 | `z0`, `cand` | 3 | |
| | `ksslow`: the other four | 1, 8, 32 | `cand` | 3 | |
| | `wide`: bilinear 4×12 s1 at Goldilocks | 8, 32 | `cand`, `ranked` | 3 | |
| `long` | `d16807`: the D = 16,807 point on s8014 (P3, P4) | 32 | `z0`, `cand` | 3 | 4,900 |
| | `k13`, `k13walk`: Katsura-13 lex, default route and forced walk (P5) | 16, 32 | `z0`, `cand` | 3 | |
| | `rp3`: Poseidon2 R_P = 3 basis, where conventional F4 ships | 8 | `z0`, `cand` | 3 | |
| `sparse` | ten of #1858's 23 seeded sparse bilinear rows | 1, 8 (one row at 8 only) | `cand`, `ranked` | 3 | 1,500 |
| `b8x8` | bilinear 8×8 s1 at BabyBear | 32 | `ranked`, `cand` | 1 | 3,900 |
| `confirm` | the 24 guard rows, only if the rule is adopted | 8 | `z0`, `final` | 3 | 700 |
| `confirm-4x12` | the held-out row, only if the rule is adopted | 8, 32 | `z0`, `final` | 9 | 900 |

- The S reads ran the 24 guard rows at 1 and 8 workers. 32 is added here because the candidate
  is the tree every 32-worker cell of package L starts from.
- `small9` holds the cells that are short or that the S tree read near the gate with every switch
  off: 1.019–1.024 on the KoalaBear Poseidon2 R_P = 2 point rows at 32 workers
  (`m45-s-point.md` §3.2).
- The `z0` arm on a Kipnis–Shamir row takes the signature route, which is what R1 replaces. On
  the four `ksslow` rows it did not finish in 120 s in #2275's read and is not run again; the
  candidate's digest there is held against #2275's records.
- Goldilocks 4×12 and the sparse rows have no `z0` arm: `off ÷ z0` was read on Goldilocks 4×12 in #2273
  (0.998–0.999 at Goldilocks) and the ranked rule's ratio is `ranked ÷ cand` on one binary.
- The census (`routes.py`, `routes.tsv`) is `--route-only` on the pinned candidate binary and is
  run before any job: the rule must fire on none of the 24 guard rows and move no route or team.

**Gates** (plan §4), applied by `tables.py`:

- A cell is *over* when its median paired `call_ns` ratio against `z0` is above 1.02. It **fails**
  when the whole 95% bootstrap interval is above 1.02. A cell over the bound on three pairs is
  re-read to nine before it is called.
- Median paired peak-RSS ratio at most 1.10 and no pair above 1.25.
- One basis digest a row across every arm and clean attempt; one verified point a point row.
- **A failing guard is bisected**: the escape flag of each new default first
  (`--no-support-term-sort`, `--no-bilinear-conventional`, `--point-route complete`,
  `--no-moment-certificate`, `--no-parked-products`, `--dependence-workers 1`), then commits. The
  switch that owns the loss is fixed or goes back to opt-in in its own pull request.
- **The ranked rule becomes a default** only if no row it fires on reads `ranked ÷ cand` above 1.02
  with the interval above 1.02, peaks hold, digests are equal, the guards hold, and the held-out
  4×12 row gains (at most 1/1.05 = 0.952) on nine pairs at both worker counts. Otherwise the
  candidate tree is the final tree and the note names the blocking row.
- **The tier clause** is read on the final tree's no-flag arm: T32 ÷ T8 on the held-out 4×12 row,
  paired by repetition, nine pairs, against 0.60.

**Budget.** 21,600 s (6.0 h) of child wall for everything: the read, re-reads, bisection and the
confirmation. `run.sh` sums the journals before each job and starts none whose estimate would pass
it. Order of cuts if it runs short: the sparse rows, then the `cand` arm of `b8x8` (the pair
becomes the on arm against #2273's `ranked` attempt and M44's Z0 attempt), then three-pair claimed
rows. Never the guards or the nine-pair 4×12 cells.

## Changed after staging

- **`guards-reread`, added while `guards` ran.** Another session's `scripts/preflight` ran rustdoc,
  both clippy passes and the start of a test build on the unreserved CPUs from about 07:03Z to
  07:12Z on 2026-12-25, while `guards` held the bench lock (its comment on #2278). The harness saw
  the compilers once: it flagged attempt 37 and held attempt 38 for 246 s until they were gone.
  rustdoc and clippy before that were not counted as compilers, so every attempt that started
  before 07:12:36Z, 38 in all, is left out by hand (`excluded.json`): repetition 0 of BabyBear
  Eco-12, -13, -14 and Chandrasekhar-H 11, 12, 13, and H-14 at one worker. `guards-reread` reads
  one more repetition of those seven rows at 1, 8 and 32 workers, both arms, so each cell has
  three pairs again (four where repetition 0 was clean). Declared before any of its attempts and
  before `guards` was scored.
- **`guards-near`, added after `guards` was scored.** With repetition 0 left out,
  `gen-chandrasekhar-h-12@babybear` at one worker has two pairs, 0.977 and 1.106 (median 1.041),
  the only cell of 72 over 1.02; the next is 1.009. By the rule above it is re-read: seven more
  repetitions of that cell, which pool with `guards` and `guards-reread` to ten pairs.
- **`bisect-kb`, added after `small9` was scored.** The two KoalaBear Poseidon2 R_P = 2 point
  controls fail: `cand ÷ z0` 1.067 and 1.070 at 8 workers, 1.091 and 1.092 at 32, nine pairs, the
  interval above 1.02. The probe is not the cost (12 µs, `Inapplicable`); the complete route under
  it takes 584 ms against Z0's 535 ms. By the bisection rule: one arm an escape flag on those two
  rows, nine pairs, each on `--point-route complete` so the reply carries `grevlex_ns` and
  `fglm_ns` beside Z0's.
- **`long` without its forced-walk arms.** `bisect-kb` put the loss on P5, the dependence team of
  16: `--dependence-workers 1` alone returns both rows to 0.991–0.998 of Z0, and the conversion
  goes from 240 ms to 288–305 ms with the team. P5 goes back to opt-in in its own pull request, so
  `k13walk`, which reads that default where it gains, was dropped: `long` as first staged
  (`d61e76ba685a`) was cancelled with no attempt and staged again without those two arms.
- **`long` and the confirmation read the final tree.** With P5 reverted the candidate is not the
  final tree, so the rows not yet run are read on the binary that ships: `long` (staged a third
  time, `z0` and `final`) and three confirmation jobs. `confirm` is the guards at 8 workers, three
  pairs; `confirm-point`, new, is the six point controls and the D = 2,401 point on nine pairs,
  because that is where the candidate failed and where the revert could cost a gain;
  `confirm-4x12` is the held-out row at 8 and 32 workers on nine pairs, and gives the tier's
  T32 ÷ T8. The second staging of `long` (`735f902aed78`) was cancelled with no attempt.
- **`confirm-wide`, added when the final tree was frozen.** `main` took fourteen other merges between
  the candidate and the final tree, ten of them new modules under `src/` (fields, linear algebra,
  polynomials, ideal operations, Hilbert invariants, the msolve adapter). None touches a file the guards run, but the binary is
  a different link, so the guards are read on it at 1 and 32 workers as well as the declared 8.
  It runs last and is the first job dropped if the budget is short.
- **One more repetition of `confirm-4x12`.** A bench-clock flag cost the final arm one attempt at
  32 workers, leaving eight pairs where the tier clause asks for nine. The job was staged again
  with `--repetitions 1`; its attempts pool with the first nine.
- **`confirm-near`, added after `confirm` was scored.** On the final tree `eco-14@babybear` at 8
  workers read 1.026 [1.015, 1.026] of Z0 on three pairs: over 1.02, the interval reaching it. By
  the rule it is re-read to nine pairs, with `eco-12` (1.015) and `katsura-12` (1.013), and with
  the candidate as a third arm so the table says whether the final tree differs from it.
- **`confirm-short`, added after `confirm-wide` was scored.** Bench-clock flags left five of the
  final tree's guard cells at 32 workers with one or two pairs (none over 1.02). Three more
  repetitions of those five cells, pooled with the first.

## Files

| File | What |
|---|---|
| `build.sh`, `build-candidate.json`, `build-final.json` | the build recipe and what it produced |
| `plan.py` | every job as declared |
| `routes.py`, `routes.tsv` | the route census on the candidate binary |
| `routes-final.tsv` | the same census on the final binary (`routes.py --final`), checked against the first with `--check-final` |
| `jobs/` | the manifests as staged, named with their job id at submit |
| `run.sh` | the attended chain with the budget check |
| `tables.py` | `extract`, `ledger`, `tables` |
| `excluded.json` | attempts left out by hand, with the reason |
| `records.jsonl.gz`, `tables.md` | the read: one line an attempt, and the tables generated from it |

## Reproduce

```sh
tools/bench-job quiet-needed                   # exit 1 = no job to wait for
tools/bench-reserve.sh reserve 1,2,3,4
ZEEBRA_BENCH_RESERVE_EXCLUSIVE=1 tools/bench-reserve.sh run combined-2277 8-39 \
    research/2277-combined/build.sh 79ddca4a /buildcache/cargo-target/zeebra-2277c
tools/pinned_store.py put /buildcache/cargo-target/zeebra-2277c/m34_matrix --note '…'
python3 research/2277-combined/routes.py > research/2277-combined/routes.tsv
python3 research/2277-combined/routes.py --check research/2277-combined/routes.tsv
python3 research/2277-combined/plan.py guards --agent "$(scripts/agent/zb-claim.sh id)" > guards.json
tools/bench-job submit guards.json             # prints the job id; likewise the others
research/2277-combined/run.sh guards=<id> small9=<id> h412=<id> claims=<id> long=<id> sparse=<id> b8x8=<id>
tools/bench-reserve.sh release
python3 research/2277-combined/tables.py extract /buildcache/bench-jobs/<id>... \
    --out research/2277-combined/records.jsonl.gz
python3 research/2277-combined/tables.py tables research/2277-combined/records.jsonl.gz \
    > research/2277-combined/tables.md
```

## Ledger

| Job | Id | Mode | Attempts | Complete and unflagged | Child wall (s) | Hours |
|---|---|---|--:|--:|--:|--:|
| `guards` | `cbe0317103c4` | publication | 432 | 392 | 2763 | 0.77 |
| `guards-reread` | `67540eba27da` | publication | 42 | 42 | 418 | 0.12 |
| `guards-near` | `1276a9fd8d58` | publication | 14 | 14 | 49 | 0.01 |
| `small9` | `38bee9b1c40b` | publication | 477 | 465 | 559 | 0.16 |
| `bisect-kb` | `ce3cbbb59f22` | publication | 288 | 288 | 191 | 0.05 |
| `h412` | `c26f21fea876` | publication | 54 | 54 | 1237 | 0.34 |
| `claims` | `1cc484d24d55` | publication | 282 | 271 | 2196 | 0.61 |
| `sparse` | `dfad8cbbd8ed` | publication | 114 | 114 | 1280 | 0.36 |
| `b8x8` | `83ac97ab52f2` | publication | 2 | 2 | 2831 | 0.79 |
| `confirm-4x12` | `1f44195a2a49` | publication | 36 | 35 | 757 | 0.21 |
| `confirm-4x12` | `e1c4139a4a7d` | publication | 4 | 4 | 84 | 0.02 |
| `confirm-point` | `4366484a2260` | publication | 252 | 249 | 404 | 0.11 |
| `confirm` | `4fce5415b438` | publication | 144 | 144 | 597 | 0.17 |
| `confirm-near` | `92ceb14ede6a` | publication | 54 | 54 | 211 | 0.06 |
| `long` | `14022a97920a` | publication | 24 | 24 | 3650 | 1.01 |
| `confirm-wide` | `d9caf47455b7` | publication | 288 | 281 | 2161 | 0.60 |
| `confirm-short` | `3bc38eb24567` | publication | 30 | 30 | 18 | 0.01 |
| **total** | | | 2537 | 2463 | 19404 | 5.39 |

The cap was 21,600 s. Four staged jobs were cancelled with no attempt and are not in the table: `long` twice (`d61e76ba685a`, `735f902aed78`) and `confirm-wide` once (`5c89caccc7fd`); their manifests are kept as `jobs/*-cancelled-*.json`. Results: [`docs/research/m45-s-combined.md`](../../docs/research/m45-s-combined.md).
