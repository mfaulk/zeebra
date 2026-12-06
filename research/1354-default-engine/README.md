# M40 package D: the deciding read for one default engine (#1354)

**Status:** run on 2026-12-06 at `394835f7` (jobs `7073cf2220da` and `402a083b8832`); the verdict,
**adopt**, is in [`m40-d-default-engine.md`](../../docs/research/m40-d-default-engine.md), and the
submitted manifests and both reports are in this directory.
**Sized at:** `d9aa9233` with the panel harness's rows widened to 13 variables (this directory's
commit), on 2026-12-06: one unpinned run per cell, outside `bench-job`, `--release`. The sizing
chose rows and repetitions; it is not a timing of either engine and nothing below is a ratio.

The rules the read is of are in
[`default-engine-inventory.md`](../../docs/research/default-engine-inventory.md) §3b, and the
digest half of the gate is [`adaptive-equality-corpus.md`](../../docs/research/adaptive-equality-corpus.md).

| File | What |
|---|---|
| `manifest.py` | writes a job's `bench-job` manifest: `kernel`, `panel` (the gate) and `routes` (not the gate) |
| `gate.py` | D's time, RSS and digest clauses as one table, from the two gate jobs' `bench-job report --json` |
| `kernel-manifest.json`, `panel-manifest.json` | the manifests as submitted |
| `kernel-report.json.gz`, `panel-report.json.gz` | `bench-job report --json --baseline conventional --bound 1.02` of each job |

## The jobs

Two arms from one binary in every job, so no ratio crosses two builds: `default` is what
`F4Options::default()` runs and `conventional` is `F4Options::conventional()`. Publication mode,
CPUs 8–23, 1 and 8 workers, a 300 s cooperative wall and a 16 GiB RSS ceiling. Time is the
process wall and peak RSS is GNU time's, both taken by `bench-job`.

| Job | Rows | Harness | Repetitions | Attempts |
|---|---|---|--:|--:|
| `kernel` | Eco-12, Katsura-12, Chandrasekhar-H 12, dense MQ-11 and Noon-9 at 2³¹ − 1, from #1549's saved requests | `m34_matrix --engine adaptive` against `--engine f4` | 9 | 180 |
| `panel` | 21 rows: GF(65521) and GF(32003) (Katsura-11, Eco-12, Noon-8, Cyclic-7 or Reimer-6); Cyclic-7 and Cyclic-8 at 2³¹ − 1; five inputs under six variables; graded-lex (Katsura-11, Noon-8), lex (Katsura-6, Cyclic-6) and two-block (Katsura-8, Eco-11) | `default_engine_panel --engine default` against `--engine conventional` | 9 | 756 |
| `routes` | Cyclic-7, Cyclic-8 and `mq-random-10` at 2³¹ − 1, at 1, 8 and 16 workers | `m34_matrix --engine sig` against `--engine f4`, built with `research-sigf4` | 3 | 54 |

- **Nine repetitions**, because `bench_stats.regression_verdict` reports `stopped` below n = 9.
- **Expected duration: 1.5 bench hours** for `kernel` (0.63 h) and `panel` (0.87 h), from the
  sizing plus 2.2 s of runner overhead per attempt (#1651's Z0 job: 705 attempts, 5,650 solver
  seconds in a 7,156 s span). That leaves about an hour of D's 2.5 for the one predeclared
  extension (12 more repetitions) on the rows that ask for it.
- **The kernel rows are one rung below plan §5's.** At nine repetitions conventional F4's
  one-worker calls alone exceed D's budget there: Katsura-13 ran past the 300 s wall, dense MQ-12
  took 243 s, Eco-13 100 s. Reading the 13 rungs would need eight-worker cells only, or an owner
  decision on hours.
- **Rows that were cut:** Katsura-10 under the block order (65 s and 2.4 GiB on both arms, which
  run the same code), Eco-7 under lex (stops on a size limit on both arms, so it has no ratio),
  Katsura-12 at the two small primes (71 s conventional at one worker), and the size-9 rows of
  the first draft (30 ms: startup, not elimination).
- **Rows under 300 ms** (Cyclic-7 at 8 workers, the five inputs under six variables, both lex
  rows, Katsura-8 under block) run the same code on both arms after the dispatch reads the input,
  so their ratio is the dispatch's cost plus process noise. A 1.02 bound on a 10 ms process is
  0.2 ms; an `inconclusive` there is noise, not a regression, and is reported as such.
- **`kernel` and `panel` are the gate.** On a row the dispatch keeps on conventional F4 both arms
  run the same code, and the ratio reads the dispatch's cost: Cyclic, every row under six
  variables and every lex, block and graded-lex row.
- **`routes` is for the rules, not the gate.** It times the forced signature engine on rows
  `DegreeSpread` (#1249) and `WorkerCrossover` keep from it. A row where the signature engine is
  faster at every count read is a saving the default does not take, and the case for changing
  the rule.
- **Noon-9 has no conventional completion** at the default limits (`TooManyColumns`), so it has
  no ratio and `gate.py` lists it, as the corpus note's §6 item 5 asks.
- **No GF(2) row.** `ShippingReason::Packed` keeps GF(2) on conventional F4, so both arms would
  run the same code; `sig_f4_study --generate` has no GF(2) generator to make a `routes` row
  from. The forced signature engine's digest on Eco-8 at GF(2) is asserted nightly.

## Running it

```sh
C=<the commit to read: the default-flip PR's head, rebased onto Z0>
B=/buildcache/cargo-target/zeebra-1354; S=$B/src-${C:0:8}; mkdir -p "$S" "$B/tmp" "$B/inputs"
git archive -o "$S.tar" "$C"; tar -xf "$S.tar" -C "$S"
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR="$B/tmp"
(cd "$S" && CARGO_TARGET_DIR=$B/target-read cargo build -j24 --release --locked \
   --example m34_matrix --example default_engine_panel)
M=research/1354-default-engine/manifest.py; A=$(scripts/agent/zb-claim.sh id)
E=$B/target-read/release/examples
python3 $M kernel --from /buildcache/cargo-target/zeebra-1549/inputs --inputs $B/inputs \
    --m34 $E/m34_matrix --commit $C --agent $A > $B/kernel.json
python3 $M panel --panel $E/default_engine_panel --commit $C --agent $A > $B/panel.json
tools/bench-job submit --unattended $B/kernel.json; tools/bench-job submit --unattended $B/panel.json
# once both are done
for j in <kernel job> <panel job>; do
  tools/bench-job report $j --json --baseline conventional --bound 1.02 > $B/$j.json
done
python3 research/1354-default-engine/gate.py $B/<kernel job>.json $B/<panel job>.json
```

`gate.py` exits 1 if a row's median time ratio is above 1.02 or an instance has two digests, and
lists (without failing) a row whose peak RSS ratio is above 1.10 or that conventional F4 does not
complete. A failing time row is either routed to conventional F4 by a rule that names no
benchmark, or D is not adopted.

`routes` needs a second build and a catalog:

```sh
(cd "$S" && CARGO_TARGET_DIR=$B/target-routes cargo build -j24 --release --locked \
   --features research-sigf4 --example m34_matrix --example sig_f4_study)
R=$B/target-routes/release/examples
for row in cyclic-7 cyclic-8 mq-random-10-s10; do
  $R/sig_f4_study --generate --engine f4 --field m31 --name $row --input-only
done | tools/campaign_record.py --tool sig_f4_study > $B/routes-catalog.json
python3 $M routes --catalog $B/routes-catalog.json --inputs $B/inputs \
    --m34 $R/m34_matrix --commit $C --agent $A > $B/routes.json
tools/bench-job submit --unattended $B/routes.json
```
