# M36 package A: the Z0 session (#1321)

The five-score read at Z0 on the development rows. The note is
[`docs/research/m36-z0-scores.md`](../../docs/research/m36-z0-scores.md).

**Measured at:** Zeebra `4ab1027c` (tag `measured/1321-z0`), grobx `8005a2a1`, bench host,
`tools/bench-job` in publication mode, 2026-11-30.

| File | What |
|---|---|
| `session.sh` | The session's steps; each is a manifest, a `bench-job` run and an extraction |
| `jobs.txt` | Step, job id, mode and start time |
| `probe.jsonl.gz` | Exact arm, one worker, once: row classes and certified deadlines |
| `plain.jsonl.gz` | Monte Carlo F4 with stage clocks against grobx plain-only, 3 repetitions |
| `r-5.jsonl.gz` | The six timed arms, 5 repetitions, 33 rows |
| `long.jsonl.gz` | The six timed arms on the three long rows, 1 repetition (budget) |
| `certified.jsonl.gz` | `grobx-certified` to twice Zeebra's median, or 300 s where Zeebra stopped |
| `score.md` | `scoreboard.py score` over `r-5`, `long` and `certified` |
| `arms.md`, `table.py` | The arms side by side per row |
| `plain.md`, `plain.py` | The plain-only ratios and Zeebra's stage shares |

Regenerate the tables from the records:

```sh
python3 research/m36-scoreboard/scoreboard.py score --panel research/1333-m36-panel/panel.json \
  --split development research/1321-m36-a/{r-5,long,certified}.jsonl.gz > research/1321-m36-a/score.md
python3 research/1321-m36-a/table.py research/1321-m36-a/{r-5,long}.jsonl.gz > research/1321-m36-a/arms.md
python3 research/1321-m36-a/plain.py research/1321-m36-a/plain.jsonl.gz > research/1321-m36-a/plain.md
```

The session ran from `session.sh probe plain r-5 certified`; the long rows were one
`manifest --job extend --reps 1` over the three rows the probe's exact arm did not finish.
