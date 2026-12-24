# #2276: M45 S, the conversion and point-task switches (P1–P5), with #1981 and #1895

The finding is [`docs/research/m45-s-point.md`](../../docs/research/m45-s-point.md). The
declaration was staged before any attempt: `plan.py`, the manifests it wrote (`jobs/*.json`) and
`inputs.json`. The read added `records.jsonl.gz` (897 attempts, one line each, extracted from the
five jobs' journals by `tables.py extract`), `tables.md` (`tables.py tables`) and `tables.py`
itself; `tables.py check` asserts the outcome rule over the records.

**Measured at:** S tree `dc6cdf88` beside Z0 `7c194615`, read 2026-12-24; 2.737 h of child wall,
895 attempts clean and two flagged (left out of the pairs). The arms are pinned binaries, none
built here:

| Arm binary | Commit | SHA-256 |
|---|---|---|
| S tree `m34_matrix` | `dc6cdf88` (tag `measured/m45-s-tree`) | `e252f5efbadf732d6206c0e29b7c3227f347fec58f2b16eadb46883db9fe2b2c` |
| Z0 `m34_matrix` | `7c194615` (tag `measured/2161-final`) | `15273c653ba9271fd4b7ece9b631dfbfdee45973d9f70e471308a4885489aa5a` |
| grobx 0.202.1 driver (#2168's, the AIR pin) | `0ac297af` | `2258840b3910cc08f684cd8623183edee5c96f29ad29a76fc3d8b05f2e456caa` |

Both `m34_matrix` builds are `git archive` of the commit into an empty target directory,
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 --example m34_matrix`
(`research/2161-integration/build.sh`). All three are in the pinned store
(`tools/pinned_store.py get <sha256>`), and so is every input. `off` and each switch arm run the S
tree's binary, so on ÷ off is one binary; on ÷ `z0` is across two.

Machine and mode: the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs), `tools/bench-job`
publication mode on reserved CCDs 1–4 (CPUs 8–39, `placement: whole-ccd`), arms rotated one place a
repetition, no retries, a ten-minute wait budget.

## Inputs

`plan.py inputs` wrote `inputs.json`. A row a publication job of M44 read is that job's bytes; the
others are regenerated at `dc6cdf88` from `research/1442-campaign/manifest.json`
(`sig_f4_study --generate` from Z0's build for the MQ rows). Each is checked against the manifest's
frozen identity, or, for M40's guard row, against the record hash in `research/2145-z0/z0.json`.

| Row | What it is | Bytes from |
|---|---|---|
| `pt-poseidon2-rf2-rp3-s8014@goldilocks` | D = 16,807, the held-out seed | M44 I's job `24eec3326b00` |
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | D = 2,401; also the Goldilocks control | regenerated |
| `conv-katsura-13@wide64` | D = 4,096 | M44 G's job `4d1502c809bf` |
| `poseidon2-air-chain-1@babybear`, `-2` | 314 and 612 variables, one point | M44 A's job `c5e70279d407` |
| `pt-poseidon2-rf2-rp2-s1@koalabear`, `-s0` | the KoalaBear control and its no-point seed | regenerated |
| `mq-dense-18-s18@gf31`, `mq-dense-14-s14@m31` | planted MQ, 2n equations | regenerated |
| `mq-full-11-s0@babybear` | dense square MQ, D = 2,048 (an M40 guard row) | M44 I's job `95a5a066c982` |

The AIR rows also carry grobx's lex request at 8 and 32 threads (`research/1804-z0/manifest.py`,
`grobx_request`: raw mode, exact reduction, digest only).

## Jobs

`plan.py --list` prints this. The estimate is child wall; a job's aggregate budget is its estimate
plus one attempt's cap, which the journal charges ahead.

| Job | Id | Rows, workers | Arms | Reps | Estimate |
|---|---|---|---|--:|--:|
| `air` | `585dfc905a3f` | AIR heights 1 and 2; 8 and 32 | `z0`, `complete`, `orchestrated`, `orchestrated-unprojected`, `projected`, `grobx-lex-w8`/`-w32` | 9 | 1,500 s |
| `controls` | `ed8c29982a9d` | the six control rows; 8 and 32 | `z0`, `complete`, `orchestrated`, `orchestrated-unprojected`, `projected` | 9 | 1,100 s |
| `d16807` | `e043d40a527f` | D = 16,807; 16 and 32 | `off`, `p3p4` at both; `z0`, `p3`, `p3p4-ww32` at 32 | 3 | 6,700 s |
| `d2401` | `1faacfb62313` | D = 2,401; 16 and 32 | `z0`, `off`, `p3`, `p4`, `p3p4` | 9 | 450 s |
| `k13` | `d401827fe7a8` | Katsura-13, lex task; 16 and 32 | `z0`, `off`, `p5`, `walk-off`, `walk-p5` | 3 | 1,600 s |

Total 11,350 s, 3.15 h of the 3.8 h #2276 has (`m45-a-baseline.md` §5), retries included.

- **P1** is `--point-route orchestrated` and **P2** `--point-route projected`;
  `orchestrated-unprojected` is P1 with its projection off, so P2 inside P1 is
  `orchestrated ÷ orchestrated-unprojected`. `complete` is the default entry and the `off` arm of
  both. The route arms carry no `--stages`.
- **The AIR job runs every arm under `--wall-s 120`**, the cap #1895 asked for where the complete
  route timed out, so each probe of the orchestrator has 2.4 s there. The controls run the
  discovery tier's command line (`--wall-s 1740`): a probe may then take 34.8 s, which is the
  regret the read is for.
- **P3** is `--moment-certificate`, **P4** `--parked-products 25000` (the candidate of
  `parked-wiedemann.md`). At D = 16,807 P4 is read with P3 only, at 16 and 32 workers (the accepted
  reduction), so P4 alone there is `p3p4 ÷ p3` at 32. `p3p4-ww32` adds `--wiedemann-workers 32`:
  #1969's own bar is 32 members at most 0.75 of 16, and the default team stops at 16. It is the
  first arm to cut.
- **P5** is `--dependence-workers 16` against `--dependence-workers 1`. Katsura-13's default
  conversion is Wiedemann's, which never reads the switch, so `p5 ÷ off` there reads the guard and
  the peak. `walk-*` force the walk under the border ceiling (`--conversion classical
  --border-ceiling 64G`, M43 V's arms), where the stage runs.
- **No guard block.** M40's guard rows are basis tasks and read no conversion option
  (`m45-a-baseline.md` §5, a stated departure from the rule's letter).
- **Cut order if the budget runs short:** `p3p4-ww32`, then Katsura repetitions, then D = 16,807
  repetitions.

## How it is read

- Clocks are the child's: `call_ns` for Zeebra, and for grobx `solve_ns` (its basis and
  conversion) beside the driver's process wall. Ratios are medians of per-repetition ratios inside
  one job (`tools/bench_stats.py`); contaminated attempts are not timed.
- **Default** needs: no control slower than 1.02× on ÷ off and on ÷ `z0`; paired peak RSS median at
  most 1.10 and every attempt at most 1.25; the same verified point or basis digest in every arm of
  a row; and a gain on the rows the switch claims. **Kept opt-in** names the blocking row and the
  issue that would unblock it. **Removed** is no row inside the gates gaining 1.05×.
- **Verified points only.** Every `found` of an orchestrated or projected route must carry
  `point_verified: true`; the complete route's point must equal it. An orchestrated route may
  return `found` or `unknown`; `none` may come only from a complete route (`point_returned_by:
  complete`). A violation is a bug: the read stops and it is filed.
- **P's target** (plan §3 P): the point on AIR heights 1 and 2 no slower than grobx's lex pipeline,
  nine pairs, with no control slower than 1.02×.

## Reproduce

```sh
python3 research/2276-point-switches/plan.py inputs \
    --bin /buildcache/cargo-target/zeebra-2161/final/bin --work /buildcache/cargo-target/zeebra-2276
python3 research/2276-point-switches/plan.py air --agent ID > research/2276-point-switches/jobs/air.json
tools/bench-job submit research/2276-point-switches/jobs/air.json   # then, under `bench-reserve.sh reserve 1,2,3,4`: bench-job run <id>
```

Then, over the finished jobs:

```sh
D=research/2276-point-switches
python3 $D/tables.py extract 585dfc905a3f ed8c29982a9d e043d40a527f 1faacfb62313 d401827fe7a8 --out $D/records.jsonl.gz
python3 $D/tables.py check $D/records.jsonl.gz      # rc 1 on an outcome-rule violation
python3 $D/tables.py tables $D/records.jsonl.gz > $D/tables.md
```
