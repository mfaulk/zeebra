# M36 package I: the untouched rows at ZF and the comparand columns (#1328)

The report is §13 of
[`docs/MILESTONE-PROBABILISTIC-SOLVING.md`](../../docs/MILESTONE-PROBABILISTIC-SOLVING.md#13-integration-report-1328).

**Measured at:** Zeebra `c1dc7157` (tag `measured/1328-zf`), grobx `8005a2a1`, bench host,
`tools/bench-job` in publication mode, 2026-11-30 to 2026-12-01. The msolve table's Zeebra and
grobx columns are package A's, at `4ab1027c`.

| File | What |
|---|---|
| `jobs.txt` | Step, job id, mode and start time |
| `probe.jsonl.gz` | Exact arm, one worker, once, on the 16 untouched rows |
| `r-5.jsonl.gz` | The six timed arms, 5 repetitions, 12 rows |
| `long.jsonl.gz` | The six timed arms once on Eco-14 and Chandrasekhar-H 14 at two primes |
| `certified.jsonl.gz` | `grobx-certified` to twice Zeebra's median |
| `score.md` | `scoreboard.py score` over `r-5`, `long` and `certified` |
| `arms.md` | The arms side by side per row (`research/1321-m36-a/table.py`) |
| `comparands.jsonl.gz`, `comparands.md` | Groebner.jl default and `certify=true`, 1 and 16 threads, untouched rows, once |
| `comparands-msolve.jsonl.gz`, `comparands-msolve.md` | msolve `-l 2`, `-l 42`, `-l 44`, 1 and 16 threads, 31-bit development rows |
| `comparands.py` | Renders the comparand tables, one per guarantee class |
| `ranges.py` | Prints every range the report states |

The msolve job (`8d5bc95b0bf8`) stopped after 70 of 234 attempts, when publication mode refused
on machine load. Its cells have one repetition and Noon-9 is missing.

The session ran from `research/1321-m36-a/session.sh` with `SPLIT=untouched ISSUE=1328`:
`probe r-5 certified`, then `long score`, then `comparands` with `COMPARAND_REPS=1`, then
`comparands` with `COMPARANDS=development MSOLVE_ONLY=1`.

```sh
python3 research/1328-m36-i/ranges.py
python3 research/1328-m36-i/comparands.py research/1328-m36-i/comparands.jsonl.gz \
  --reference research/1328-m36-i/{r-5,long}.jsonl.gz
python3 research/1328-m36-i/comparands.py research/1328-m36-i/comparands-msolve.jsonl.gz \
  --reference research/1321-m36-a/{r-5,long}.jsonl.gz
```
