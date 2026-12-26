# #2281: M45 I, the integration read on the release candidate

The note is [`docs/research/m45-i-integration.md`](../../docs/research/m45-i-integration.md); the
milestone report is `docs/MILESTONE-DEFAULTS-AND-LEADS.md` §6. The final tree `1d0cf1e0` was read
against Z0 by #2277. `main` took thirty more merges before package L's last read landed, so the
tree that 0.11.0 is cut from is read once more against Z0 here.

- **Release candidate (`rc`):** `5eb4e3a7ad936836b23279597b7f92217eef75f5`, `main` at #2405's
  merge (tag `measured/2281-rc`). `build-rc.json` holds its `m34_matrix` SHA-256.
- **Final tree (`final`):** `1d0cf1e0` (tag `measured/m45-final-tree`), `m34_matrix` SHA-256
  `3ae82ea4…2101`, from the pinned store, not rebuilt.
- **Z0 (`z0`):** `7c194615` (tag `measured/2161-final`), `m34_matrix` SHA-256 `15273c65…aa5a`,
  from the pinned store, not rebuilt.
- **Build:** `build.sh`, the recipe of `research/2161-integration/build.sh`: an archive of the
  commit, an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`,
  `cargo build --release --locked -j24`, under the exclusive bench lock; the binary is put in the
  pinned store (`tools/pinned_store.py get <sha256>`).
- **Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), CCDs
  1–4 reserved (CPUs 8–39), `tools/bench-job` publication mode, attended, arms rotated one place a
  repetition, no retries. An attempt runs on the first *w* of those CPUs with the SMT siblings idle.

## Declared before any attempt

No arm passes a flag. Rows, command lines and limits are #2277's (`research/2277-combined/plan.py`,
which imports them from the four S reads); `plan.py` here names the jobs and nothing else.

| Job | Rows | Workers | Arms | Pairs | Estimate (s) |
|---|---|---|---|--:|--:|
| `guards` | M40's 24 guard rows | 8, 32 | `z0`, `rc` | 3 | 1,500 |
| `h412` | bilinear 4×12 s8014 at BabyBear, the held-out row | 8, 32 | `z0`, `final`, `rc` | 3 | 450 |
| `airpt` | Poseidon2 AIR chain heights 1 and 2, the point by the default entry | 8, 32 | `z0`, `final`, `rc` | 3 | 300 |
| `guards-near` | every guard cell `guards` reads above 1.015 of Z0 | as read | `z0`, `rc` | 6 | 600 |

**Gates** (plan §4), applied by `tables.py`, which is #2277's with this read's arms:

- A guard cell is *over* when its median paired `call_ns` ratio against `z0` is above 1.02 and
  **fails** when the whole 95% bootstrap interval is above 1.02. A cell above 1.015 on three pairs
  is re-read to nine (`guards-near`, rows from `tables.py near`) before it is called.
- Median paired peak-RSS ratio at most 1.10 and no pair above 1.25.
- One basis digest a row across every arm and clean attempt; one verified point a point row.
- **A failing guard is bisected** between `1d0cf1e0` and `5eb4e3a7`, and the merge that owns the
  loss is fixed or reverted before 0.11.0 is cut.
- `h412` and `airpt` are three pairs and descriptive: they say whether the release candidate
  differs from the final tree on the scaling clause's row (T32 ÷ T8, 0.675 on nine pairs in #2277)
  and on package P's rows. The nine-pair figures stay #2277's and #2279's.

**Budget.** 21,600 s (6.0 h) of child wall for this read and #2439's second panel session together.

## What ran

Four publication jobs on 2026-12-26, 366 attempts, 360 complete and unflagged, 1,704 s (0.47 h) of
child wall; `tables.md` §0 lists them and `jobs/<label>-<job id>.json` is each manifest as
submitted. The build held the exclusive lock for 841 s (0.23 h). CCDs 1–4 were reserved by this
session from 09:42Z to 10:53Z and released.

| Job | Id | Attempts | Flagged | Child wall (s) |
|---|---|--:|--:|--:|
| `guards` | `485c26f4994e` | 288 | 5 | 1,124 |
| `h412` | `6712400e7acc` | 18 | 0 | 343 |
| `airpt` | `8344fad42b09` | 36 | 0 | 223 |
| `guards-short` | `901b72eaddfc` | 24 | 1 | 15 |

## Changed after staging

- **`guards-near` did not run.** No guard cell reads above 1.015 (`tables.py near` exits 1); the
  worst is 1.010.
- **`guards-short`, added after `guards` was scored.** Bench-clock flags (3.3–4.2% off the session
  median) cost five attempts at 32 workers and left four cells with two pairs: `eco-12`,
  `gen-chandrasekhar-h-11` and `katsura-12` at BabyBear and `katsura-12` at w59, none over 1.015.
  Three more repetitions of those four cells, pooled with the first, as #2277's `confirm-short`
  did. Staged and pushed (`plan.py`, `--rows`) before its attempts.

## Files

`plan.py`, `build.sh`, `build-rc.json`, `jobs/`, `records.jsonl.gz` (one line an attempt, cut from
the jobs' journals by `tables.py extract`), `tables.md` (`tables.py tables`). `tables.py` imports
#2277's and adds the `near` rule.
