# #2159, #2138: M44 package F, the frontier campaign's comparand cells

The note is [`docs/research/m44-f-frontier.md`](../../docs/research/m44-f-frontier.md) This directory holds
the queue as code (`plan.py`) and the records.

**Runner:** Z0's `comparand_arm` (`9b61b171`, SHA-256 `58ac8f09…`, built by M43 A,
`m44-z0.md` §1.2), the runner M44 A read the AIR chain through. No build. A comparand's clock is
read from each attempt's kept directory (#2027), since this runner predates #2164.

**Comparands:** grobx 0.202.1 `0ac297af` through the M40 driver `9d23bd71…` (every row but the AIR
chain) and #2168's driver `2258840b…` (AIR heights 3 and 4); msolve 0.11.0 `557470de…`,
`-g 2 -l 2` (#1593's decision).

**Inputs:** M43 F's records, read from its jobs' input copies and re-checked against
`research/1442-campaign/manifest.json` by `plan.py`.

**Machine and mode:** the bench host, `tools/bench-job` publication jobs on CPUs 8–39 (CCDs 1–4),
selected tier (4 h, 256 GiB), submitted attended.

| Job | Label | Cells | Aggregate cap |
|---|---|---|--:|
| `ca82d380e338` | f1 | grobx 9×9 BabyBear at 32 | 4.02 h |
| `04f474ad5a78` | f2 | msolve refusal and grobx at 32, Poseidon2 R_P = 4 Goldilocks | 4.18 h |
| `723e15cc1b54` (replaces cancelled `e40b83147f9e`) | c1 | grobx AIR heights 3, 4 at 16; Feistel-MiMC r10 lex at 8; MQ-16 and bilinear 8×8 Goldilocks at 16 | 8.53 h |
| `5bb942ea26ca` | c1-h3 | grobx AIR height 3 at 16 (re-run of c1's failed first attempt) | – |
| `a16c94bf827f` | z | Zeebra at 32 on `2d4da7d0` (`m34_matrix` `1feea6cc…`): 9×9 BabyBear with `--ranked-cascade --band-width 8`, then R_P = 4 Goldilocks on the default route, `--stages --heartbeat` | 8.03 h |

`f1`, `f2` and `z` ran on 2026-12-18/19. The sweep deleted the `2258840b…` AIR driver before c1 ran.
It was rebuilt byte for byte at `/buildcache/cargo-target/zeebra-2151-driver/comparands/grobx-driver`,
which carries a `.sweep-keep` marker.

`plan.py cells` prints every declared cell, including `c2` (MQ-16 at 2³¹ − 1) and `f3` (msolve 9×9),
which are not staged.

`dev-check/` holds the development check of note §3: `run.sh` (4×12) and `run9.sh` (9×9) replies on CPUs 40–63, no reservation.

## Records

- `records.jsonl.gz`: one line per attempt of the jobs above, written by M43 A's extractor
  (`python3 research/1908-z0/tables.py extract /buildcache/bench-jobs/<job> --out <file>`) per job and
  concatenated in the order f1, f2, z, c1, c1-h3.
- `report-<job>.md`: `tools/bench-job report <job>` for each job.

c1 stopped at its aggregate cap before bilinear 8×8 Goldilocks. The note's §5 covers the buildcache
wipe of 2026-12-21/22 and the restore.
