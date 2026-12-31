# #2625: M48 A, the standing panel re-read on 0.12.0

The note is [`docs/research/m48-a-panel.md`](../../docs/research/m48-a-panel.md). The plan is `docs/MILESTONE-PRODUCT-RATE.md` §3 A.

- **Zeebra:** Z0, `8c8b6836a0e582c626f75b365193806cadbd0fe6` (tag `v0.12.0`), `m34_matrix`
  SHA-256 `a4b53f905b4ed8bc9d53fcca1ea6c62343de1758d41ba101945d6bb67dcae387`. It was built by
  `research/2624-baseline/build.sh` and is in the pinned store. No flag is set.
- **Comparands:** M45's pins are unchanged. grobx 0.202.2 `4062aef6` (driver `eba286ec…456d`) and
  msolve 0.12.0 `ee8e27aa` (`dd49faeb…242f`) are still the latest stable releases as of
  2026-12-29. `comparand_arm` is at `559a2b7f`.
- **Rows, command lines, limits:** these are M45's, from `research/2279-panel/plan.py`, which this
  plan imports. It generates nothing.

## Declared before any attempt

`plan.py --list` prints every job. The first session is M45's basis jobs. Every job with a
32-worker cell also gets a `*-s2` job, which reads that cell alone and must run on a different
local day (protocol §7.5 rule 4). This covers the AIR rows (`air-s2`, `air-tall-s2`), which M46
read in one session only. M45's two `air-point` jobs are not re-read: they were that milestone's
package P clause, and they are not the standing panel against grobx, msolve and msolve
`--signature-f4 0`.

The declared estimates total 23,732 s (6.59 h), against the 6.5 h left of A's 8 h after the
baseline cells and the guards. The estimates are M43's child wall. Z0's arm is faster than M43's,
so the true cost should come in under the estimate. Any overrun is drawn from M48's reserve and
recorded here.

No job was submitted before #2590's guard protocol merged (plan §3 A).

## What ran

Fifteen publication jobs through the drain, on CPUs 8–39. There were 477 attempts: 451 samples,
26 msolve refusals of the Goldilocks rows, none flagged. Child wall was 3.73 h, against 6.59 h
declared, so nothing was drawn from the reserve. `tables.md` §0 has the ledger.

| Session | Local day | Jobs | Attempts | Hours |
|---|---|---|--:|--:|
| 1 | 2026-12-29/30 (32-worker jobs 03:30–08:05 on the 30th) | `w32-held` `3980e456f150`, `w32` `83d4e6612df1`, `w32-long` `b2b9ce63af88`, `air` `d8df0a272bf9`, `air-tall` `02fb91cc3ff8`, `w8-held` `62a1ef925f09`, `w8` `94a0fd683573`, `w8-long` `ba723ad573f0`, `w1-held` `a4ee234baf45`, `w1` `dae2a41b371c` | 340 | 2.86 |
| 2 | 2026-12-31, 03:27–04:42 | `w32-held-s2` `ea1f7b22e603`, `w32-s2` `57c91e2a8839`, `w32-long-s2` `76a9f7dcafc0`, `air-s2` `9c94fb1c9da4`, `air-tall-s2` `b6aa31ae71c4` | 137 | 0.87 |

The session-2 manifests were committed before local midnight and submitted at 00:00. Package I's
jobs were in the queue too, and the drain started those first. Nothing was re-read and no
manifest changed after staging. `jobs/` holds every manifest as submitted, named
`<job>-<job id>.json`.

## Files and run

| File | What |
|---|---|
| `plan.py` | the declaration; `--list`, or a job name to print its manifest |
| `jobs/` | the fifteen manifests as submitted |
| `records-s1.jsonl.gz`, `records-s2.jsonl.gz` | every attempt, one record each, by session |
| `tables.py`, `tables.md` | the note's tables, beside M45's from `research/2279-panel/records.jsonl.gz` |

```sh
P=research/2625-panel
python3 $P/plan.py <job> --agent "$(scripts/agent/zb-claim.sh id)" > $P/jobs/<job>.json
tools/bench-job submit --unattended $P/jobs/<job>.json
python3 research/2279-panel/tables.py extract <job ids of a session> --out $P/records-s<N>.jsonl.gz
python3 $P/tables.py check $P/records-s<N>.jsonl.gz
python3 $P/tables.py tables > $P/tables.md
```
