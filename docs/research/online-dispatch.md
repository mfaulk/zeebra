# Evaluating online Gröbner dispatch by held-out family (#1945)

**Verdict:** reference. The historical panel peaks at 1.076 while a held-out Kipnis–Shamir cell exceeds 368 times the faster forced route. No online policy has been evaluated.
**Measured at:** replay of `8d7c24db`, `91b9929f`, `9f8ad204`, `48e433b8`, `22865608`,
`72ddad04`, `28f72318`, `1a72874b` and `c3ba4448`. Release builds, some with research-sigf4.
[Builds, machines, records and exclusions](../../research/1945-online/README.md).
**Status:** protocol and laptop replay. No solver run, threshold change or adoption.
**Owner action:** should M34's sealed validation and untouched cohorts ever be spent on
online selection? Leave both sealed pending a decision. This protocol uses neither cohort
and does not revisit [M34's static gate](m34-selection-findings.md).

## 1. Freeze the comparison

Compare exact reduced grevlex bases on the same ordered input, field and build. Freeze the
input and binary hashes, feature definitions, policy revision, split, repetitions, affinity,
wall B and whole-process memory limit before any timing. Interleave forced conventional F4,
forced signature, the shipping dispatcher and the candidate at **1, 8, 16 and 32 workers**.
At every repetition derive a fifth arm, the faster completed forced route. Keep an equality
corpus result per build and arm. Any disagreement there or on a completed row disqualifies
the comparison. Missing records, unverified output and refusals block a score.

Start one elapsed clock before feature extraction and stop after the final check and cleanup.
Charge probes, abandoned work, transfers, retries, restart, fallback and joining losers.
Overlapping attempts pay elapsed wall once. Enforce the sum of concurrent workers and the
whole process tree's memory against the same ceilings, including probes and losing branches.
Keep stage times, CPU seconds, aggregate peak memory and stop reason for audit. A race cannot
give each branch the full team. A watchdog stop is one charged outcome for the entire policy.

### Family declaration

Use the following IDs from [the scorer](../../tools/online_dispatch.py). Assign them from
the generator and modelling before measuring. Hold out the entire named group at once.

- `dense-mq` for full random MQ and `planted-mq` for planted dense controls.
- `katsura`, `eco`, `cyclic`, `noon`, `chandrasekhar-h` and `feistel-mimc`, each across fields.
- `bilinear-dense` and `bilinear-sparse` by declared support generator.
- `minrank-ks`, `minrank-sm`, `minrank-minors` and `minrank-gamba` for the separate imported
  Gamba presentation. Purge other presentations of a held-out pencil from training.
- `poseidon2-goldilocks`, `poseidon2-koalabear` and `poseidon2-m31` by field. Coupled AIR
  chains of both heights form `air-chain`.

For each fold remove the family and its lineage overlaps **before** fitting features, thresholds
or fallback choices. Tune inside the remaining families, freeze, then run once on the held-out
family. Archive the fit manifest and purge list. A training-family declaration alone cannot
prove that a fit was blind. Report a family separately without scoring if all its forced calls
finish below 0.3 s. A stopped forced call prevents this exclusion. Never omit individual fast
wins or losses from a retained family.

## 2. Score

For each attempted arm use its charged seconds on completion and kB on a timeout or memory
stop. Report the arithmetic mean over all scheduled attempts for PAR-2 and PAR-10. A stop
costs the full penalty even if it happens early. For regret divide PAR-2 cost by the paired
oracle time. If both forced routes stop, count the oracle stop in both PAR columns and leave
that repetition's regret undefined for everyone. Print NA if no denominator exists. Keep
every stop visible even when a median hides it.

Take the median regret per input and worker count, then the equal-cell geometric mean, maximum
and counts strictly above 1.10, 2 and 10 per held-out family. A cell is one row at one count.
Compare the panel gate and the off-panel tail separately. A smaller mean cannot erase a new
10× loss or a stop. Keep M42's original panel rule as a separate control. Require a fresh
pinned run and review of every regression before any adoption decision on #1943 or #1946.

### Running a new comparison

Run `python3 tools/online_dispatch.py plan.json forced.jsonl.gz policies.jsonl`.
The plan maps immutable input IDs to held-out families and fixes the common limits. For example

```json
{"rows":{"a":"eco","b":"noon"},"repetitions":3,"budget_s":300,"memory_bytes":8589934592}
```

Supply one JSON object per row, worker count, zero-based repetition and arm (`f4`, `sig`,
`dispatcher`, `policy`). Example policy record with an illustrative digest

```json
{"row":"a","workers":8,"rep":0,"arm":"policy","training_families":["noon"],"budget_s":300,"memory_bytes":8589934592,"peak_workers":8,"peak_bytes":500000,"elapsed_s":4.25,"guarantee":"exact","equality_passed":true,"status":"complete","basis_sha256":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}
```

Only the policy needs `training_families`. Use the outer clock for `elapsed_s`. A `timeout`
or `memory-stop` needs no digest. Exit 0 means a valid table, including penalized stops.
Exit 1 flags an invalid comparison, and 2 means unreadable or malformed input.

## 3. Replay of public records

Run `python3 research/1945-online/replay.py`. These are **historical diagnostics**. The
dispatcher is the adaptive arm actually run at each revision. The held-out grids held out
shapes or seeds within a family. Treat the entire grid as a test of the frozen static rule,
with no fitting here. These observations cannot establish a blind leave-one-family-out win.

| Read | Cells | Band rows | GM | Worst | >1.10/2/10 | Stops | Unpaired | Worst row |
|---|---:|---:|---:|---:|---|---:|---:|---|
| M42 panel | 27 | 7 | 0.999 | 1.076 | 0/0/0 | 0 | 0 | `goldilocks/mq-full-13-s0` at 32 |
| 1850 ks | 24 | 2 | 11.927 | 368.711 | 23/21/12 | 0 | 0 | `ks-m8-n8-k5-r4-s1@gf31` at 1 |
| 1850 sm | 8 | 0 | – | – | – | 0 | 0 | below 0.3 s |
| 1850 dense | 8 | 1 | 1.014 | 1.061 | 0/0/0 | 0 | 0 | `bilinear-3x3-s1@babybear` at 8 |
| 1850 sparse | 4 | 1 | 3.635 | 18.992 | 2/2/1 | 0 | 0 | `bilinear-6x6-s2-m18-d100@babybear` at 8 |
| 1858 sparse | 62 | 4 | 2.457 | 221.822 | 40/23/4 | 10 | 1 | `bilinear-7x7-s3-m28-d150@babybear` at 1 |
| 1878 held out | 8 | 2 | 1.682 | 3.803 | 4/4/0 | 0 | 0 | `poseidon2-rf2-rp4-s0@koalabear` at 8 |
| 1878 later | 8 | 1 | 1.403 | 2.075 | 5/1/0 | 0 | 0 | `poseidon2-rf2-rp0-s0@koalabear` at 1 |
| AIR vs F4 only | 4 | 2 | 1.013 | 1.030 | 0/0/0 | 0 | 0 | `poseidon2-air-chain-1@babybear` at 1 |
| frontier ks | 20 | 0 | 12.971 | 353.543 | 17/16/12 | 0 | 0 | `ks-m8-n8-k5-r4-s1@gf31` at 1 |
| frontier sparse | 27 | 3 | 4.426 | 351.604 | 18/16/6 | 3 | 1 | `bilinear-7x7-s3-m21-d150@babybear` at 8 |

Band rows count distinct inputs with at least one paired best forced call in [1, 300] seconds.
They can overlap between studies. The counts after Worst are cells over each threshold.
Stops count recorded stopped arms. Unpaired counts observed repetition groups without the
required observations. Missing work is never assigned a measured time.

- [M42 R §2](m42-r-adoption.md) used the paired signature read on six rows and F4 on
  Poseidon2, with separate bounds for the losing routes. The seven rows give 27 cells
  because Poseidon2 was absent at one worker. The 24 M40 guards at one and eight workers
  give **48 cells without forced pairs**. Z0 is a regression control, never an oracle.
- The #1850 and #1858 rows use the measured adaptive wall and paired forced walls, so they
  need not equal a ratio of independently computed medians. KS means Kipnis–Shamir and SM
  support minors. The ten #1858 stops include four time budgets and six live-memory limits.
  A completed forced sibling supplies the oracle. The archived partial passes and differing
  caps preclude a common four-arm PAR table. The two frontier rows in the table are later
  grids, including controls, with the bilinear switches still off.
- #1878 at KoalaBear loses at eight workers before the sparse cubic rule. After #1906
  the later read's largest regret is at one worker. For AIR before #1906, repetition zero
  of both heights at one and eight workers had a common 60 s wall. Signature and dispatcher
  stopped in all four cells. F4 completed all four. The dispatcher's **PAR-2 is 120 s,
  PAR-10 is 600 s**, geometric mean regret 20.032 and worst 59.410. All four exceed 2×
  and two exceed 10×. Later AIR calls finish near F4. The separate #1855 chain 1 stop
  and F4 completion at 16 workers have different walls and supply no paired score.

**Decision.** The panel control passes and the historical off-panel failures reproduce.
No family has the complete new four-arm grid. Start by collecting the missing forced arms
on the guards, both AIR heights and all four counts on the held-out KS, sparse bilinear
and KoalaBear rows. Add larger support-minors instances reaching the band, plus Cyclic,
Feistel-MiMC and MinRank minors, before claiming coverage of the declared families.
