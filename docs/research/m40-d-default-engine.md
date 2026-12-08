# M40 D: one default engine, the deciding read (#1354)

**Verdict:** adopted. Signature F4 became the default graded engine.

**Status:** done, 2026-12-06. **Adopt** under plan §6 (`docs/MILESTONE-SERIAL-STAGES.md`): no panel
row is slower than 1.02× of the conventional default at 1 or 8 workers except Cyclic-5 at 8
workers (1.036 on a 7.7 ms process), which the `Small` rule routes to conventional F4; five
cells of 8–9 MiB processes are listed for RSS; every instance has one digest; Noon-9 stops on a
size limit under conventional F4 and completes under the default. bench-job's own sequential
verdict settles 8 of 50 rows (`no-regression`, none `regression`); the other 42 are named in §3.
The read measured the routing decision at `394835f7`, before S, P, E and N turned their switches
on (`signature_parallel_symbolic`, `signature_band_cascade`, `signature_keep_cascade`, the
interreduction team); it stands for the route, and integration (#1657) times the combined default.
**Measured at:** Zeebra `394835f7` (tag `measured/1354-default-engine`), the default-flip PR's
head rebased onto Z0 (#1678). Two binaries built from one `git archive` of that commit with
`--release`, in an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`
(`profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false;
incremental=false; rustflags=-C target-cpu=x86-64-v3`): `m34_matrix`
`66709f48ecc1704814b57ddaa2461a7329600b08a0d8d719563bf2abca86dd03` and `default_engine_panel`
`e7930d6ee1771170e15ab3dbc809bd76af97303493cd7ee913fcf98b257c5536`. Both arms of each job are the
same binary: `default` is `F4Options::default()` (`m34_matrix --engine adaptive`) and
`conventional` is `F4Options::conventional()` (`--engine f4`). bench-job publication mode, CPUs
8–23, interleave `rotate`, 9 repetitions, jobs `7073cf2220da` (kernel, 180 attempts) and
`402a083b8832` (panel, 756 attempts), 2026-12-06 05:48–07:38Z.

## 1. What was read

The gate is plan §6's, D's clause as written: digests equal; no row slower than 1.02× of the
conventional default at 1 or 8 workers, or routed to conventional F4 by a rule that names no
benchmark; peak RSS within 1.10× or listed with its reason; a limit stop under one engine is a
limit stop or a completion under the other. Time is the process wall and RSS GNU time's peak,
both taken by bench-job; a row's time ratio is the median of paired per-repetition ratios with a
95% bootstrap interval (`tools/bench-job report --baseline conventional --bound 1.02`), and
`research/1354-default-engine/gate.py` applies the clauses.

**Deviation from plan §5, accepted by the coordinator before the read.** The kernel rows are one
rung down: Eco-12, Katsura-12, Chandrasekhar-H 12, dense MQ-11 and Noon-9 at 2³¹ − 1. At nine
repetitions conventional F4's one-worker cells on the §5 rows alone exceed D's 2.5 hours:
Katsura-13 ran past the 300 s wall and dense MQ-12 took 243 s in the unpinned sizing pass
(`research/1354-default-engine/README.md`). The rest of §5's panel is kept: GF(65521) and
GF(32003), Cyclic-7 and Cyclic-8, five inputs under six variables, graded-lex, lex and a
two-block order.

The digest clause over #1656's corpus is the nightly equality tier, which passed at this commit
(local run, 2026-12-06) and at the routing PR's head (#1679, CI run 47573175883).

## 2. The gate, row by row

| row | workers | default ms | conventional ms | time ratio (95%) | RSS MiB | RSS ratio | digests | verdict |
|---|--:|--:|--:|---|---|--:|--:|---|
| m31/eco-12 | 1 | 847.9 | 9531.6 | 0.088 (0.088-0.089) | 73 / 190 | 0.387 | 1 | pass |
| m31/eco-12 | 8 | 997.0 | 2438.0 | 0.409 (0.408-0.417) | 81 / 200 | 0.407 | 1 | pass |
| m31/gen-chandrasekhar-h-12 | 1 | 3855.7 | 35371.4 | 0.109 (0.108-0.110) | 420 / 811 | 0.519 | 1 | pass |
| m31/gen-chandrasekhar-h-12 | 8 | 3516.3 | 12057.6 | 0.291 (0.285-0.292) | 456 / 855 | 0.533 | 1 | pass |
| m31/katsura-12 | 1 | 1752.1 | 61705.0 | 0.028 (0.028-0.028) | 219 / 439 | 0.500 | 1 | pass |
| m31/katsura-12 | 8 | 1444.5 | 11564.4 | 0.125 (0.124-0.127) | 218 / 522 | 0.418 | 1 | pass |
| m31/mq-full-11-s0 | 1 | 1534.6 | 28866.4 | 0.053 (0.052-0.054) | 193 / 362 | 0.532 | 1 | pass |
| m31/mq-full-11-s0 | 8 | 1121.0 | 5298.4 | 0.212 (0.211-0.215) | 189 / 393 | 0.481 | 1 | pass |
| m31/noon-9 | 1 | 1886.6 | - | - | 284 / - | - | 1 | listed: default 9 completed-unverified; conventional 9 memory-refusal |
| m31/noon-9 | 8 | 1893.9 | - | - | 298 / - | - | 1 | listed: default 9 completed-unverified; conventional 9 memory-refusal |
| gf32003/eco-12/grevlex | 1 | 1336.7 | 10999.0 | 0.122 (0.121-0.123) | 59 / 179 | 0.330 | 1 | pass |
| gf32003/eco-12/grevlex | 8 | 1122.5 | 2714.1 | 0.414 (0.413-0.415) | 61 / 189 | 0.323 | 1 | pass |
| gf32003/katsura-11/grevlex | 1 | 535.4 | 7979.4 | 0.067 (0.066-0.068) | 53 / 115 | 0.465 | 1 | pass |
| gf32003/katsura-11/grevlex | 8 | 338.9 | 1615.8 | 0.211 (0.208-0.215) | 53 / 124 | 0.423 | 1 | pass |
| gf32003/katsura-4/grevlex | 1 | 6.6 | 6.5 | 0.986 (0.906-1.083) | 7 / 7 | 1.002 | 1 | pass |
| gf32003/katsura-4/grevlex | 8 | 7.0 | 7.0 | 1.002 (0.964-1.030) | 7 / 8 | 0.952 | 1 | pass |
| gf32003/noon-8/grevlex | 1 | 325.7 | 1287.7 | 0.252 (0.249-0.254) | 48 / 110 | 0.432 | 1 | pass |
| gf32003/noon-8/grevlex | 8 | 337.3 | 957.4 | 0.354 (0.345-0.356) | 47 / 107 | 0.437 | 1 | pass |
| gf32003/reimer-6/grevlex | 1 | 140.0 | 140.2 | 0.999 (0.987-1.003) | 18 / 18 | 1.027 | 1 | pass |
| gf32003/reimer-6/grevlex | 8 | 69.0 | 68.8 | 1.002 (0.994-1.009) | 16 / 16 | 1.021 | 1 | pass |
| gf65521/cyclic-7/grevlex | 1 | 259.6 | 259.1 | 1.005 (0.993-1.016) | 20 / 19 | 1.026 | 1 | pass |
| gf65521/cyclic-7/grevlex | 8 | 125.1 | 125.1 | 0.998 (0.994-1.007) | 20 / 18 | 1.064 | 1 | pass |
| gf65521/eco-12/grevlex | 1 | 802.7 | 10993.9 | 0.073 (0.073-0.074) | 63 / 179 | 0.354 | 1 | pass |
| gf65521/eco-12/grevlex | 8 | 915.1 | 2735.3 | 0.334 (0.333-0.335) | 64 / 189 | 0.340 | 1 | pass |
| gf65521/katsura-11/grevlex | 1 | 381.3 | 8009.7 | 0.048 (0.047-0.048) | 54 / 114 | 0.468 | 1 | pass |
| gf65521/katsura-11/grevlex | 8 | 326.1 | 1619.8 | 0.202 (0.200-0.203) | 53 / 125 | 0.427 | 1 | pass |
| gf65521/noon-8/grevlex | 1 | 326.5 | 1288.9 | 0.253 (0.250-0.259) | 48 / 110 | 0.433 | 1 | pass |
| gf65521/noon-8/grevlex | 8 | 332.8 | 942.4 | 0.354 (0.350-0.358) | 46 / 109 | 0.421 | 1 | pass |
| m31/cyclic-5/grevlex | 1 | 7.1 | 7.1 | 1.007 (0.982-1.045) | 8 / 8 | 1.041 | 1 | pass |
| m31/cyclic-5/grevlex | 8 | 7.8 | 7.7 | 1.036 (0.993-1.046) | 9 / 8 | 1.052 | 1 | FAIL: time |
| m31/cyclic-6/lex | 1 | 29.7 | 29.6 | 1.003 (0.993-1.006) | 9 / 8 | 1.144 | 1 | listed: RSS |
| m31/cyclic-6/lex | 8 | 25.0 | 24.7 | 1.013 (0.986-1.027) | 9 / 9 | 1.103 | 1 | listed: RSS |
| m31/cyclic-7/grevlex | 1 | 235.6 | 237.1 | 1.005 (0.986-1.017) | 23 / 22 | 1.017 | 1 | pass |
| m31/cyclic-7/grevlex | 8 | 121.3 | 122.0 | 0.996 (0.992-0.999) | 21 / 20 | 1.091 | 1 | pass |
| m31/cyclic-8/grevlex | 1 | 4825.4 | 4819.1 | 1.002 (0.998-1.005) | 146 / 146 | 1.001 | 1 | pass |
| m31/cyclic-8/grevlex | 8 | 1534.3 | 1529.4 | 1.003 (0.999-1.006) | 174 / 173 | 1.005 | 1 | pass |
| m31/eco-11/block | 1 | 11078.7 | 10994.5 | 1.004 (1.000-1.008) | 124 / 124 | 1.000 | 1 | pass |
| m31/eco-11/block | 8 | 9907.9 | 9911.0 | 1.000 (0.982-1.009) | 125 / 125 | 0.999 | 1 | pass |
| m31/eco-5/grevlex | 1 | 6.5 | 6.6 | 0.999 (0.954-1.037) | 8 / 7 | 1.095 | 1 | pass |
| m31/eco-5/grevlex | 8 | 7.2 | 7.2 | 0.992 (0.963-1.048) | 8 / 8 | 1.076 | 1 | pass |
| m31/katsura-11/grlex | 1 | 16935.5 | 16930.5 | 0.998 (0.996-1.005) | 268 / 268 | 1.002 | 1 | pass |
| m31/katsura-11/grlex | 8 | 3198.8 | 3196.5 | 1.003 (0.992-1.006) | 279 / 279 | 1.000 | 1 | pass |
| m31/katsura-5/grevlex | 1 | 6.6 | 6.8 | 0.981 (0.951-1.022) | 8 / 7 | 1.100 | 1 | listed: RSS |
| m31/katsura-5/grevlex | 8 | 7.3 | 7.1 | 0.996 (0.973-1.055) | 8 / 8 | 1.082 | 1 | pass |
| m31/katsura-6/lex | 1 | 10.7 | 10.9 | 0.997 (0.979-1.015) | 9 / 8 | 1.116 | 1 | listed: RSS |
| m31/katsura-6/lex | 8 | 10.9 | 10.8 | 1.017 (0.986-1.028) | 9 / 9 | 0.987 | 1 | pass |
| m31/katsura-8/block | 1 | 195.0 | 195.0 | 0.997 (0.986-1.011) | 20 / 19 | 1.051 | 1 | pass |
| m31/katsura-8/block | 8 | 150.4 | 150.1 | 1.003 (0.997-1.015) | 20 / 20 | 1.002 | 1 | pass |
| m31/noon-5/grevlex | 1 | 10.8 | 10.7 | 1.005 (0.983-1.028) | 8 / 8 | 0.986 | 1 | pass |
| m31/noon-5/grevlex | 8 | 11.8 | 11.8 | 1.002 (0.988-1.015) | 9 / 8 | 1.126 | 1 | listed: RSS |
| m31/noon-8/grlex | 1 | 1244.9 | 1244.5 | 0.996 (0.986-1.003) | 110 / 110 | 1.002 | 1 | pass |
| m31/noon-8/grlex | 8 | 894.9 | 881.7 | 1.008 (0.994-1.017) | 119 / 117 | 1.010 | 1 | pass |

`listed` in the verdict column is the RSS or limit clause; `FAIL: time` is `gate.py`'s median test
before the routing exception, which §2.1 applies.

### 2.1 Rows above 1.02

| Row | Ratio (95%) | Route | Disposition |
|---|---|---|---|
| Cyclic-5, 2³¹ − 1, 8 workers | 1.036 (0.993–1.046), 7.8 against 7.7 ms | `Small` | Routed to conventional F4 by a rule that reads the variable count and names no benchmark. Both arms run conventional F4; the difference is the dispatch's scan of five generators and process noise on a 7.7 ms process. Its 1-worker cell reads 1.007 |

No other median is above 1.02. The highest is Katsura-6 under lex at 8 workers, 1.017, where the
default does not dispatch at all.

### 2.2 RSS above 1.10, listed

| Row | Ratio | MiB (default / conventional) | Reason |
|---|--:|---|---|
| Cyclic-6, lex, 1 worker | 1.144 | 9 / 8 | Lex is never dispatched: both arms run the same calls. One MiB on an 8 MiB process |
| Cyclic-6, lex, 8 workers | 1.103 | 9 / 9 | As above |
| Katsura-6, lex, 1 worker | 1.116 | 9 / 8 | As above |
| Katsura-5, 1 worker | 1.100 | 8 / 7 | `Small`: both arms run conventional F4 after a scan of the input |
| Noon-5, 8 workers | 1.126 | 9 / 8 | As above |

Every row that does real elimination is at or below 1.10: the signature-route rows read
0.32–0.53× (the default holds less), and every row routed to conventional F4 above 100 ms reads
0.999–1.091.

### 2.3 Limits

Noon-9 at 2³¹ − 1: conventional F4 stops on `TooManyColumns` (200,000 columns) in all 18
attempts, and the default completes in all 18 with one digest, because the signature engine's
matrix limits are the caller's ten times over (`default-engine-inventory.md` §3b). A stop under
one engine is a completion under the other, as the clause allows. No other cell stopped.

## 3. bench-job's verdict, and the rows it does not settle

`bench_stats.regression_verdict` at bound 1.02 reads 0 `regression`, 8 `no-regression`, 24
`stopped` and 18 `inconclusive`. None of these is a pass the gate did not give, and none is a
fail; they are named here and not tuned around.

- **Contamination.** 22 of 180 kernel attempts (12%) and 68 of 756 panel attempts (9%) were
  flagged contaminated by bench-job's interference monitor and left out of the timing. Neither
  session is void (the limit is 20%). The digest and limit clauses count every attempt.
- **`stopped`, n < 9 after the exclusion (24 rows):** the four kernel rows at 1 worker (ratios
  0.028–0.109); GF(32003) Eco-12 at 1, Katsura-11 at 1 and 8, Noon-8 at 1 and 8, Reimer-6 at 1
  and 8; GF(65521) Cyclic-7 at 1, Eco-12 at 1, Katsura-11 at 1 and 8, Noon-8 at 1 and 8; and at
  2³¹ − 1 Cyclic-7 and Cyclic-8 at 1, Eco-11 (block) at 1 and 8, Katsura-11 (graded-lex) at 1,
  Katsura-8 (block) at 1 and Noon-8 (graded-lex) at 1. The highest upper bound among them is
  1.017 (Cyclic-7 at 2³¹ − 1, 1 worker).
- **`inconclusive`, imprecise (18 rows):** the precision rule asks for a half-width within 1% of
  the median at a 1.02 bound. Too fast to settle: Katsura-4 (GF(32003)), Katsura-5, Cyclic-5,
  Eco-5 and Noon-5 at both counts, Katsura-6 (lex) at both counts and Cyclic-6 (lex) at 8 — 13
  rows of 6–30 ms, half-widths 1.3–9%. The remaining five are wider than 1% of a median far from
  the bound: the four kernel rows at 8 workers (0.125–0.409, half-widths 0.9–1.2% of the median) and Noon-8
  (graded-lex) at 8 workers (1.008, 0.994–1.017).

**The corrective iteration was not spent.** bench-job's predeclared extension (12 more
repetitions) cannot bring a 7 ms row's half-width from several percent to 1%. A top-up of the stopped rows to
nine clean repetitions needs about 58 bench minutes at the sized costs, more than the 40 left,
and would only relabel rows whose intervals already sit below 1.02.

## 4. Budget

About 110 of D's 150 bench minutes: the kernel job ran about 36 minutes (30.1 solver minutes)
and the panel job about 74 (24.6 solver minutes; the rest is per-attempt overhead on sub-second
cells and two drain holds of five to eight minutes). One read, no corrective iteration, no
re-run.

## 5. Files

`research/1354-default-engine/`: `kernel-manifest.json` and `panel-manifest.json` as submitted,
`kernel-report.json.gz` and `panel-report.json.gz` (`bench-job report --json --baseline
conventional --bound 1.02`), `manifest.py`, `gate.py`, and the README with the commands.
