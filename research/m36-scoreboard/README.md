# M36 scoreboard: the seven-arm manifests and the five-score reader (#1331)

Package A (#1321) uses this tooling to read M36's scores. The plan is
[`MILESTONE-PROBABILISTIC-SOLVING.md`](../../docs/MILESTONE-PROBABILISTIC-SOLVING.md). Nothing has
been measured with it yet; `test_scoreboard.py` exercises it on synthetic records.

## Session

```bash
S=research/m36-scoreboard/scoreboard.py
python3 $S inputs   --panel PANEL --catalog CATALOG --out $IN                     # no certified requests yet
python3 $S manifest --panel PANEL --inputs $IN --job probe ... > probe.json         # Zeebra exact, 1 worker, once
tools/bench-job submit probe.json && tools/bench-job run <id>
python3 $S extract  --job-dir $JOBS/<id> --inputs $IN --out probe.jsonl.gz
python3 $S inputs   --panel PANEL --catalog CATALOG --out $IN --times probe.jsonl.gz # certified deadlines
python3 $S manifest ... --job r-5 --times probe.jsonl.gz > r5.json                   # rows under 60 s
python3 $S manifest ... --job r-3 --times probe.jsonl.gz > r3.json                   # rows over 60 s
python3 $S manifest ... --job certified > certified.json
# submit, run and extract each, then:
python3 $S score --panel PANEL r5.jsonl.gz r3.jsonl.gz certified.jsonl.gz
python3 $S manifest ... --job extend --rows ID,... --reps 4 > extend.json            # only rows the reader lists
```

The manifest options name each arm's binary and flags: `--zeebra`, `--zeebra-commit`, `--exact`
(default `--engine adaptive`), `--probabilistic`, `--grobx`, `--grobx-gated` and `--gated-patch`.
`--agent` is the claim id. `--profile` (default `release`, #1459) is the cargo profile `--zeebra`
and both grobx drivers were built with; M36 itself was read under `release-fat`. The manifest
declares it, and `tools/bench-job` refuses a publication job whose binary says otherwise (#1173).

## How the plan's rules are read

| Plan | Here |
|---|---|
| §8 rule 4, seven arms | `zeebra-exact` and `zeebra-prob`, each at 1 and 16 workers, plus `grobx`, `grobx-gated` and `grobx-certified`, all three at 1 worker. The certified arm runs in its own job. |
| §8 rule 5, repetitions | `r-5` holds rows whose slowest median in `--times` is at most 60 s, and `r-3` the rest. `extend` adds repetitions to named rows. The reader lists the rows whose interval contains 1.10. |
| §8 rule 3, certified deadline | `inputs --times` writes `grobx-certified.json` with `wall_ns` set to twice Zeebra's exact one-worker median, capped at 300 s, and `digest_only`. It is read once. A certified attempt stopped at that deadline is *truncated*: the row reads `R < 0.5` and enters the regime mean at 0.5, which errs against Zeebra. A stop well before the deadline (memory, say) is incomplete. |
| §1 scores | Q1 is `zeebra-prob@1` ÷ `grobx@1`. Q2a and Q2b are `zeebra-exact@1` ÷ `grobx-certified@1` and ÷ `grobx-gated@1`. Q3 is `zeebra-prob@16` ÷ `grobx@1`. Q4a and Q4b are `zeebra-exact@16` against the two exact arms. P is `zeebra-point@1` ÷ `grobx-point@1`; no manifest builds those arms yet (package H), so P reads *not read* until it has records. |
| §6 met | Every panel row completes on both arms. Each regime's geometric mean is at most 1.00 with an upper 95% bound at most 1.05. No row's median exceeds 1.10. *Strict dominance* is every row's upper bound below 1.00. **Each regime must pass on its own**; a mean pooled across regimes is not read. |
| §6 regime mean | As #1163: the geometric mean within each lineage, then across lineages. The percentile bootstrap resamples each row's repetitions. |
| §6 Q3 second condition | Two lineages, every row complete, with a geometric mean of `zeebra-prob@16` ÷ `zeebra-exact@16` at most 0.87. If it fails, Q3 is read on `zeebra-exact@16` ÷ `grobx@1` and reported as *met by the exact engine* or missed. |
| §6 bounds | A probabilistic attempt's reply must carry `failure_bound`, the whole-call bound of the #1326 contract. It must be at most 2⁻³² at 64-bit primes and 2⁻³⁰ at 31-bit primes. An unstated bound or one over the target misses the score. |
| §6 digests | Every complete attempt on a row, across arms, carries the same `reduced-basis-v1` digest. A disagreement misses every score on that row. The scored grobx arms print their basis, as in M35, so `extract` can digest it. |
| Pairing | Attempts pair on `(job, rep)`, the rotation's interleaving. A row whose arms do not hold the same three or more repetitions is resampled independently, the certified arm included. |
| Gated arm | `grobx-gated` is the build from [`m36-gates/provision.py`](../../tools/external/grobx-driver/research/m36-gates/README.md) (#1332). In the manifest it is `configuration: modified`, with `--gated-patch`, that build's identity digest, as `patch_sha256` and in its build provenance. |
| Observed modes | `extract` marks a grobx reply `unobserved`, which is not a sample, when its run does not report what its arm claims (`m36-gates/observe.py`). For the gated arm that is a random mode in a `run` line, a random draw, the stock build, or a patch digest other than the manifest's. For a stock arm it is the modified build. |

The panel is [`research/1333-m36-panel/panel.json`](../1333-m36-panel/README.md) (#1333): `--panel`
for every subcommand. Its `rows` carry `id`, `regime`, `lineage`, `bits` and `split`, and its
catalog (`catalog.py build`) is `inputs --catalog`. `score --split` reads one split.

## Splits and the plain-only job (#1321)

`manifest --split development|untouched` restricts any job to one split of the panel. `manifest
--job plain` pairs `zeebra-prob` at one worker, with `--stages`, against `grobx-plain`: unmodified
grobx with `signatures: false`, its plain F4 route (#1332). It is package B's go rule and package
A's stage attribution; no score reads it. `extract` keeps the probabilistic arm's `stages` and
marks a `grobx-plain` reply whose runs are not plain-only as `unobserved`.

## Comparand columns (#1335)

`manifest --job comparands [--msolve BIN] [--groebner-jl LAUNCHER] [--reps N]` writes msolve's three arms, at 1 and 16
threads, on the panel's 31-bit rows (msolve reads primes below 2^31): `msolve-exact` (`-l 2`, its
default), `msolve-prob-42` and `msolve-prob-44` (its probabilistic linearizations). `inputs` writes
their `in.ms`. They are unscored: no score reads them.

- `inputs --groebner-jl-launcher JULIA DEPOT` writes `groebner-jl.sh`, and `manifest --job
  comparands --groebner-jl LAUNCHER` adds `groebner-jl` (its default, randomized reducer) and
  `groebner-jl-certified` (`certify=true`) on every row. The launcher exists because
  `tools/bench-job` copies an arm's binary and a copied `julia` cannot find its libraries. The
  driver, `tools/external/groebner-jl-m36.jl`, warms up on a two-generator system in the same
  ring and times the call inside the process.
- msolve prints no clock of its own. Its rows are timed by the process, startup and printing
  included, and their records carry `clock: process`.
- Every extracted record carries `guarantee`: `exact`, `probabilistic, bound stated` (Zeebra's
  probabilistic arm only) or `probabilistic, no bound stated` (grobx's default, msolve's two
  probabilistic arms, Groebner.jl's default). A published table keeps the classes in separate columns.
- `extract` digests msolve's basis text with the corpus digest, so its rows join the digest check.

## Reused by M37 (#1424)

[`research/m37-scoreboard`](../m37-scoreboard/README.md) imports this module. Two things here exist
for it: `cells` and `manifest` take the timed arms as `timed` (default `TIMED`, the four above), and
`extract` keeps three memory figures on each record: `solver_peak_rss_bytes` from the journal,
`call_peak_rss_bytes` from a Zeebra reply and `kernel_peak_rss_bytes` from a grobx reply.

## Not done here

- **The probabilistic arm beyond conventional F4.** `--probabilistic "--engine mc"` is
  `f4_monte_carlo` (#1326, #1322), which prints `failure_bound` as a decimal string that `extract`
  converts. The handover (#1324) was rejected and is `--engine handover` for research only; the
  signature mode (#1323) is not an arm yet.
- **`bench-job run` on the laptop.** It needs Linux (`taskset`, cpusets). The development-mode
  check of one real row ran each manifest cell's argv directly. It is recorded in the PR that added
  this directory.
