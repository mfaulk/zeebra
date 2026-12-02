# M37 scoreboard: manifests, the score reader and the memory table (#1424)

Package A (#1424) reads M37's scores with this tooling. The plan is
[`MILESTONE-PRIME-FIELD-THROUGHPUT.md`](../../docs/MILESTONE-PRIME-FIELD-THROUGHPUT.md). Nothing has
been measured with it yet; `test_m37_scoreboard.py` exercises it on synthetic records.

[`m37_scoreboard.py`](m37_scoreboard.py) imports
[`research/m36-scoreboard/scoreboard.py`](../m36-scoreboard/README.md). The inputs, manifests,
extraction, pairing, bootstrap and the *met* rule are M36's code, not a copy of it.

## Session

```bash
S=research/m37-scoreboard/m37_scoreboard.py
P=research/1424-m37-panel/panel.json
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel \
    build --qualify <m33_qualify> --out $CATALOG
git diff --exit-code research/1424-m37-panel/catalog-digests.json     # the catalog is the declared one

ARMS="--zeebra <m34_matrix> --zeebra-commit <sha> --grobx <driver> --grobx-gated <gated driver> \
      --gated-patch <sha256> --agent $(./scripts/agent/zb-claim.sh id)"
python3 $S inputs   --panel $P --catalog $CATALOG --out $IN                   # no certified requests yet
python3 $S manifest --panel $P --inputs $IN --job probe --split development $ARMS > probe.json
tools/bench-job submit probe.json && tools/bench-job run <id>
python3 $S extract  --job-dir $JOBS/<id> --inputs $IN --out probe.jsonl.gz
python3 $S inputs   --panel $P --catalog $CATALOG --out $IN --times probe.jsonl.gz   # certified deadlines
python3 $S manifest --panel $P --inputs $IN --job r-5 --split development --times probe.jsonl.gz $ARMS > r5.json
python3 $S manifest --panel $P --inputs $IN --job r-3 --split development --times probe.jsonl.gz $ARMS > r3.json
python3 $S manifest --panel $P --inputs $IN --job certified --split development $ARMS > certified.json
python3 $S manifest --panel $P --inputs $IN --job comparands --split development $ARMS \
    [--groebner-jl $IN/groebner-jl.sh] > comparands.json
# submit, run and extract each, then:
python3 $S score  --panel $P --split development r5.jsonl.gz r3.jsonl.gz certified.jsonl.gz
python3 $S memory --panel $P --split development r5.jsonl.gz r3.jsonl.gz
python3 $S manifest --panel $P --inputs $IN --job extend --rows ID,... --reps 4 $ARMS > extend.json
```

Repeat with `--split untouched` for the confirming read. `inputs` writes every row of the panel, so
one input directory serves both splits; its certified deadlines need a probe of the split being read.

`--profile` (default `release`, #1460) is the cargo profile `--zeebra` and both grobx drivers were
built with. Each Rust arm declares it, and `tools/bench-job` refuses a publication job whose binary
says otherwise. `--mode` defaults to `publication` and `--issue` to 1424.

## Arms and jobs

| Arm | Workers | What |
|---|---|---|
| `zeebra-exact` | 1, 16 | the dispatcher, `m34_matrix --engine adaptive` |
| `grobx` | 1 | grobx's default route: probabilistic, no bound stated |
| `grobx-gated` | 1 | grobx with its random tests gated off: the *modified* build of #1332 |
| `grobx-certified` | 1 | grobx's certified mode, to a deadline of twice Zeebra's median |
| `msolve-exact`, `msolve-prob-42`, `msolve-prob-44` | 1, 16 | as M36, on 31-bit rows |
| `groebner-jl`, `groebner-jl-certified` | 1, 16 | as M36, on every row, with `--groebner-jl` |

There is no probabilistic Zeebra arm. The jobs are M36's: `probe` (Zeebra exact at one worker,
once), `r-5` and `r-3` (the first three arms, by M36's 60 s rule), `certified`, `extend` and
`comparands`. A job runs reported rows as well as scored ones.

## Scores

Each score is read over the **scored** rows of one field width, under M36's rule unchanged: every
regime completes on both sides, each regime's geometric mean is at most 1.00 with an upper 95% bound
at most 1.05, and no row's median exceeds 1.10.

| Score | Ratio | Rows | |
|---|---|---|---|
| E31 | `zeebra-exact@1` ÷ `grobx-gated@1` | `m31`, `babybear` | scored |
| E64 | `zeebra-exact@1` ÷ `grobx-gated@1` | `w59`, `wide64` | scored |
| D31, D64 | `zeebra-exact@1` ÷ `grobx@1` | by width | reported, stretch |
| Q4b31, Q4b64 | `zeebra-exact@16` ÷ `grobx-gated@1` | by width | reported |
| C31, C64 | `zeebra-exact@1` ÷ `grobx-certified@1` | by width | reported |

The plan names one Q4b and M36 read one certified ratio (its Q2a); here each is printed per width,
as E and D are, so no regime mean pools 31-bit and 64-bit rows. A score whose two arms do not both
have attempts on its rows reads *not read*. `score --split` restricts every table to one split.

`score` prints three more things:

- **Reported, not scored: KoalaBear.** Each KoalaBear row's ratio against `grobx-gated@1` and
  `grobx@1` at one worker, and against `grobx-gated@1` at 16. No score or regime mean reads them.
- **Z0 target times** (#1424 item 5). Per row, Zeebra's one-worker median and the Zeebra time at
  which the ratio against `grobx-gated@1` would be 1.00, which is that arm's median on the row.
  *Factor* is the first over the second. It is a ratio of medians, so it can differ in the third
  digit from the score table's median of paired ratios.
- Rows whose interval straddles 1.10, as M36.

## Memory

`memory` reads plan §1's M from the same journals as the scores, on Eco-13, Chandrasekhar-H 12–13
and Katsura-12 at every scored field of the split.

| Column | Source |
|---|---|
| Zeebra library | `call_peak_rss_bytes` in `m34_matrix`'s reply, from `zeebra-exact@1` |
| Zeebra process | `solver_peak_rss_bytes`, GNU time's figure in the journal, for the same attempts |
| grobx | the driver's `call_peak_rss_bytes` for `grobx@1` (#1476), and the row names it; for a journal from before #1476, `solver_peak_rss_bytes`, or the driver's `kernel_peak_rss_bytes` if the journal has none |
| M | Zeebra library ÷ grobx |

`call_peak_rss_bytes` is the process high-water mark read when the library call returns, before the
digest renders the basis (#1294). It therefore holds the library's peak, the parsed input and the
process image, and not the rendered basis that the reply's own `peak_rss_bytes` (read at exit)
adds. grobx's figure is the same reading in its driver: the high-water mark when grobx returned,
which holds the basis text grobx's API returns and not the driver's digest of it. grobx's whole
process is not like for like: measured at #1476 on Katsura-12 and Chandrasekhar-H 13 at 2⁶⁴ − 59 and
Eco-13 at 2³¹ − 1, it is 2.6× the call figure once the driver digests the basis, and was 1.5× when
the driver printed it. A journal from before #1476 has only the process figure, so its M is low by
about that 1.5. An
extracted record's `peak_rss_bytes` is the journal's `observed_peak_rss_bytes`, the wrapper tree's
upper bound, and is never read.

Each figure is a median over the row's complete one-worker attempts. An attempt flagged as
contaminated for timing is still a memory sample. The table marks each row against 1.5, which is
provisional (plan §6): A fixes the gate in its note from this read.

## Tests

```bash
python3 research/m37-scoreboard/test_m37_scoreboard.py
python3 research/1424-m37-panel/test_panel.py
```

Both run in CI's `default` research set (`tools/ci-research.sh`).
