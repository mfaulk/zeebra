# #1732: M41 package A, the Z0 read at workstation scale

The finding is [`docs/research/m41-a-z0.md`](../../docs/research/m41-a-z0.md).

**Measured at:** Zeebra `8acc419b` (tag `measured/1732-z0`), `examples/m34_matrix` built from a
`git archive` of that commit in an empty target directory with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --example m34_matrix`
(rustc 1.99.1; SHA-256 `b7ec817c…`). grobx 0.202.1 `0ac297af` is M40 package A's driver build
(SHA-256 `9d23bd71…`); msolve 0.11.0 is the provisioned binary (SHA-256 `557470de…`). Bench host:
Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB, 2026-12-08. Every job ran through
`tools/bench-job`.

| File | What |
|---|---|
| `manifest.py` | writes one discovery stage: campaign rows as instances, `m34_matrix` at 1 and 8 workers under the discovery tier (30 min, 64 GiB), with only package L's ceiling stated (`--admission policy`) or with the tier's explicit limits (`--admission tier`) |
| `ladder.py` | reads `bench-job report --json` files, orders each family's rungs, applies the 4× promotion rule and prints the next stage; `--records` writes `discovery.jsonl` |
| `discovery.jsonl.gz` | one line per campaign row: its state, and its attempts at 1 and 8 workers |
| `ladders.txt` | the same, as `ladder.py` prints it; `WS` marks a workstation row |
| `confirm.py` | writes a confirmation job: Zeebra, grobx `exact_reduction` and msolve `-g 2 -l 2` on a panel |
| `guards.py` | rewrites M40 package I's `confirm` and `guard` manifests with the Zeebra arm at this Z0 |
| `tables.py` | `extract` (one line per attempt) and `tables` |
| `records.jsonl.gz`, `tables.md` | the confirmation read |
| `guard-records.jsonl.gz`, `guard-tables.md` | the guard re-read |

## Discovery jobs (dev mode, single attempts, CPUs 8–15 and 16–23)

| Job | Stage | Admission | Attempts |
|---|---|---|--:|
| `59b488d47aac` | smoke and control rows, 1 and 8 workers | policy | 123 |
| `bbe11251128a`, `215d9d0be183`, `bffbcca98122` | first promoted rungs | policy | 37 |
| `9235f7d528e7`, `1c69a24e84fd` | rungs that stopped or timed out under policy, 8 workers | tier | 10 |
| `6b25783cea8f`, `afd189f4bee9`, `a644bce75d80`, `7d0fa1e82d4c` | later rungs | policy | 32 |

`report-controls.json` in `ladder.py`'s argument list is the report of `59b488d47aac`. Stage
`7d0fa1e82d4c` ran Feistel-MiMC rounds 7, 8 and 9 together, against the one-rung rule, because
round 6 took 0.1 s.

## Confirmation jobs (publication mode)

| Job | Rows | Workers | Repetitions asked | Attempts | Session |
|---|---|---|--:|--:|---|
| `b4cb9d752e0e` | short panel (3) | 1, 8, 16 | 3 | 72 of 72 | CPUs 8–23 |
| `a5ca4b74dbe9` | long panel (3) | 8, 16 | 3 | 31 of 54, stopped on its 2-hour cap | CPUs 8–23 |
| `bc0e0e681058` | MinRank top-up | 8, 16 | 2 | 9 of 12, stopped on its cap | CPUs 8–23 |
| `6fa9e1b7af79` | long panel | 1 | 1 | 9 of 9 (one msolve timeout) | CPUs 8–23 |
| `66356ebdf533` | short and long panels | 32, 64 | 3 | 50 of 102, stopped as `mode-refused` | whole box |
| `450746361a4b` | Poseidon2 R_P = 3 at Goldilocks | 32, 64 | 1 | 4 of 4 | whole box |
| `947d56fd303a` | guard: M40's 13 BabyBear rows | 1, 8 | 3 | 156 of 156 | CPUs 8–23 |
| `99e3599fd817` | guard: M40's 11 rows at 2⁶⁴ − 59 | 1, 8 | 3 | 132 of 132 | CPUs 8–23 |

The whole-box window was 2026-12-08 17:19Z–20:40Z, announced on #1738 and cleared at 20:24Z.

## Panel

Short (one-worker time under 250 s at discovery): `mq-full-13-s0@goldilocks`,
`bilinear-4x12-s1@babybear`, `mq-dense-20-s20@m31`. Long: `mq-full-14-s0@babybear`,
`mq-dense-20-s20@gf31`, `gamba-minrank_d_3_p_2_q_8_r_2-15` (GF(32003)). From 32 workers only:
`poseidon2-rf2-rp3-s0@goldilocks`.

**Left out.** 22 of the 29 workstation rows were not confirmed: the development-field twins of
the panel's rows, every bilinear 7×7 row, bilinear 4×12 at the 64-bit fields, MQ-14 at the 64-bit
fields, MQ-15 at all four fields, planted MQ-18 at the 64-bit fields, planted MQ-22 at GF(31),
and the circuit row `poseidon2-air-chain-1@babybear`. Their discovery reads are in `ladders.txt`.

## What the records cannot support

- **No 64-worker cell is clean.** Every 64-worker attempt was flagged by the sibling rule (#1762).
  `tables.md` §7 prints their medians apart, and they enter no ratio or score.
- **Single reads.** At one worker the long panel has one repetition; at 32 and 64 workers the long
  panel and the Poseidon2 row have one. `tables.md` marks them `¹`.
- **msolve at one worker on MQ-14 at BabyBear** did not finish in 30 minutes.
- **Discovery figures are single dev-mode attempts** and are not competitive results.

## Hours

Bench-session time, by wall clock: discovery 7.9 h, the comparand probe 0.3 h, the lane
confirmation and guard jobs 6.8 h (publication waits included), the whole-box window 3.1 h.
18.1 h against package A's 14 and the plan's 2-hour reserve. Whole-box: 3.1 h of 6.
