# M37 package A: the Z0 read (#1424)

Evidence for [`docs/research/m37-z0-scores.md`](../../docs/research/m37-z0-scores.md).

**Measured at:** Zeebra `3778ffd4` (tag `measured/1424-z0`) and grobx `8005a2a1`, both built with
`--release`; `tools/bench-job` in publication mode on CPUs 8–23, 2026-12-01. `grobx-call-peak.jsonl`
is a separate read with the #1476 driver at `6ac498a6`.

| File | What |
|---|---|
| `probe.jsonl.gz` | job `9fcdd455bb84`: one exact attempt per development row, for repetition counts and the certified deadline |
| `r-5.jsonl.gz` | job `7943c96c3486`: 34 rows, 5 repetitions; `zeebra-exact` at 1 and 16 workers, `grobx`, `grobx-gated` |
| `r-3.jsonl.gz` | job `08fddb23ac65`: the two rows over 60 s, 3 repetitions |
| `certified.jsonl.gz` | job `a307d52866f3`: `grobx-certified` to twice Zeebra's probe time |
| `comparands.jsonl.gz` | job `53765b982034`: msolve, cancelled at 64 of 468 attempts |
| `grobx-call-peak.jsonl` | grobx's peak at the call's return on the eight memory rows, three runs each (`grobx_mem.sh`) |
| `score.md` | `m37_scoreboard.py score` over `r-5`, `r-3` and `certified` |
| `memory-journal.md` | `m37_scoreboard.py memory` over the journals: grobx by its whole process, as read before #1476 |
| `tables.md` | `tables.py`: memory against grobx at return, and the msolve cells |

## Reproducing

The manifests come from `research/m37-scoreboard/m37_scoreboard.py manifest --split development
--profile release`, as that directory's README describes. The tables:

```sh
S=research/m37-scoreboard/m37_scoreboard.py; P=research/1424-m37-panel/panel.json; D=research/1424-m37-z0
python3 $S score  --panel $P --split development $D/r-5.jsonl.gz $D/r-3.jsonl.gz $D/certified.jsonl.gz
python3 $S memory --panel $P --split development $D/r-5.jsonl.gz $D/r-3.jsonl.gz
python3 $D/tables.py
```

## How the records were extracted

These journals hold full grobx replies, and `m37_scoreboard.py extract` parses each basis in
Python, which did not finish in 2 h 17 min on job `7943c96c3486`. `fast_extract.py` runs the same
`extract` with the two corpus functions replaced by a command-line build of the grobx driver's
`basis_digests` (`mk_digest_tool.py` writes the cargo project from the driver's source). It asserts
the tool's digest equals the Python digest on a small basis before reading a journal. Jobs
submitted after #1476 carry the digest in the reply and need neither script.
