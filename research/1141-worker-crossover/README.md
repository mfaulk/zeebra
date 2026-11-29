# #1141: held-out check of a term-count `WorkerCrossover` rule (not confirmed; shipped by owner decision)

**Measured at:** `e98322f4` (`main` `a63c5568` plus this directory's harness), AMD Threadripper PRO
5995WX, rustc 1.99.1, `sig_f4_study` built `--release --features research-sigf4`. CCDs 1–2 reserved
with `tools/bench-reserve.sh`; each child pinned to CPUs 8..8+w−1 (`provenance.txt`). The rule, the
set, the floor and the pass criterion were posted on #1141 before any timed run (issue comment
7169381783). The staleness check under *Shipped* was measured at `65e0d01b` (tag
`measured/1141-shipped`; `main` `44e869d7` plus the shipped rule), same host and toolchain, as
dev-mode `tools/bench-job` job `d1fdea5d2f95` (`provenance-recheck.txt`).

## Shipped (2026-11-29), without having passed

**Owner decision, 2026-11-29:** ship the rule exactly as preregistered, as a strict improvement over
the incumbent band, and record that it missed its bar. It did miss it: 53 of 60 held-out cells
against the declared 90% (54). Nothing was re-tuned on the held-out rows, neither the 114-term
threshold nor the `workers >= 16` clause; they have been read, so a refit on them would be fitted
to its own test set. The rule is `SIGNATURE_CROSSOVER_TERMS` and `SIGNATURE_CROSSOVER_WIDE_WORKERS`
in `src/grobner/sigf4/dispatch.rs`.

**Staleness check before shipping (`65e0d01b`). A regression check, not a held-out read.** The
held-out figures are from `e98322f4` and the signature engine has changed since (M35; #1276's
live-budget accounting), so the same 20 rows and 4 controls were re-timed on the shipped tree. Each
cell is the median process wall of up to 5 fresh processes per engine, multicore, w workers pinned
to CPUs 8..8+w−1 with CCDs 1–2 reserved. 103 of the 720 attempts were flagged by `bench-job`'s
contamination rules and dropped; counting them changes no agreement count for either rule. Table:
[`tables-recheck.md`](tables-recheck.md).

| Rule | Cells that agree at `e98322f4` (held-out read) | at `65e0d01b` (regression check) |
|---|---:|---:|
| candidate (shipped) | 53 of 60 | 43 of 60 |
| incumbent (#1115) | 35 of 60 | 19 of 60 |
| no band (always the signature engine) | 30 of 60 | 43 of 60 |

- **The candidate still beats the incumbent, now on every cell where they differ.** The two rules
  differ on 24 cells (the six seeds with 114 terms or more, at 4 and 8 w). The candidate's pick, the
  signature engine, is the faster engine on all 24 (sigf4 ÷ f4 0.27–0.81); at `e98322f4` it was on
  22. By worker count the candidate agrees on 16 / 18 / 9 of 20 cells at 4 / 8 / 16 w, the
  incumbent on 4 / 6 / 9. The candidate's worst pick costs 1.77× (seed 24 / GF(32003), 16 w, sent
  to F4); the incumbent's worst costs 3.75× (the same row at 4 w).
- **What changed is the signature engine, not F4.** On the scored cells conventional F4's medians
  are 0.996–1.073× `e98322f4`'s above 100 ms (median +0.7%; up to 1.16× on seed 19's 45 ms rows).
  The signature engine's are 0.30–0.88× its own: 12–70% faster on every scored cell (seed 22: 2,224 →
  739 ms at 4 w, GF(32003)). Both rules lose agreement where they both pick F4.
- **So both rules are further from the faster engine than they were.** The `workers >= 16` clause
  is now wrong on 11 of 20 cells (seeds 14, 15, 19, 24 and 25 on both fields, seed 17 on
  GF(32003)), by up to 1.77×; at `e98322f4` it was wrong on 4 (seeds 14 and 24). Below the term
  threshold, seed 19 (103 terms) now favours the signature engine at every worker count
  (0.68–0.78) and seed 20 (97 terms) at 4 w (0.70 / 0.84). Seed 18 at 8 w, a miss at `e98322f4`,
  now agrees (0.72 / 0.81).
- **Removing the band now agrees on as many cells as the candidate (43), and is still not safe.**
  It would send seed 22 (94 terms) to an engine 4.5–6.7× slower and seed 16 (90 terms) to one
  1.8–2.9× slower. The candidate's worst is 1.77×.
- **MQ10, the band's fitting row (control), favours the signature engine at every worker count:**
  0.50 / 0.68 / 0.81 over GF(32003) and 0.56 / 0.75 / 0.89 over GF(2³¹−1) at 4 / 8 / 16 w. The
  shipped rule still sends it to F4 from 4 w (95 terms).
- The entry point took the route the shipped rule predicts on all 24 rows at 1, 4, 8 and 16 w, every
  row's features equal the probe's, and every basis agrees across engines and worker counts.
- **Not re-measured after `65e0d01b`:** `main` took #1293 (the signature engine's final
  interreduction) between this check and the merge base `245e5025`. It was not timed here, so
  the figures above describe `65e0d01b`, not the merged tree.

**Known residual, documented and not fixed** (follow-up #1318): the `workers >= 16` clause, the
threshold's noise near 114 terms (seed 18 at 8 w at `e98322f4`; seeds 19 and 20 below it at
`65e0d01b`), and `SIGNATURE_CROSSOVER_WORKERS = 4`, which MQ10 no longer supports. Any refit needs
a new held-out set and the current engine.

Reproduce the staleness check (inside an existing reservation of CCDs 1–2):

```bash
C=65e0d01bbf2e8cba00df40647c6b900c152b231b
S=<private dir>/src; mkdir -p "$S"; git archive "$C" | tar -x -C "$S"
(cd "$S" && CARGO_TARGET_DIR=<private dir>/target RUSTC_WRAPPER="" \
  cargo build --release --features research-sigf4 --example sig_f4_study -j24)
B=<private dir>/target/release/examples/sig_f4_study
cd research/1141-worker-crossover
python3 run.py --sig "$B" --output <private dir>/manifest.json --manifest "$C" --reps 5 --rows <rows>
../../tools/bench-job submit <private dir>/manifest.json     # prints the job id
../../tools/bench-job run <job-id>
python3 run.py --sig "$B" --output recheck.jsonl --extract /buildcache/bench-jobs/<job-id>
python3 summarize.py probe.jsonl.gz recheck.jsonl 65e0d01b
```

## The held-out check (`e98322f4`)

**Rule tested.** Inside the band (10 variables, degree 2, infinity witness), the shipping F4 when
`workers >= 16`, or `workers >= 4` and `terms < 114`; otherwise the signature engine. Fitted on
ladder MQ seeds 10–13, where only `terms` separates the seeds F4 wins at 4 w (95, 107) from the
ones it loses (120, 121). Monomials and the quadratic-generator count do not: seed 12 has MQ10's
605 and 9.

**Verdict: not confirmed.** Of 60 scored cells (20 held-out rows, ladder MQ seeds 14–25 except the
floor-dropped 21 and 23, over GF(32003) and GF(2³¹−1), at 4/8/16 w) the candidate agrees on 53
(88%, criterion ≥ 90%), against the incumbent's 35. Four cells exceed the 1.25× bound:

- seed 18 (115 terms, one above the threshold) at 8 w: the signature engine is 1.30× / 1.51× slower;
- seed 24 at 16 w: the shipping F4 is 1.40× / 1.30× slower (sigf4 ÷ f4 0.713 / 0.767), and seed 14
  at 16 w also prefers the signature engine (0.83 / 0.93), so the `workers >= 16` clause is wrong too.

What the data does show (descriptive, not a fitted claim):

- The band still matters. Low-term rows lose badly on the signature engine: seed 22 (94 terms)
  13–23×, seed 16 (90 terms) 2.5–4.4×, seed 20 (97 terms) 1.3–2.3× from 8 w. Removing the band would
  agree on 30 of 60 cells.
- High-term rows (≥ 117 terms) favour the signature engine or tie with F4 (≤ 0.96) at 4 and 8 w on every cell, by up to
  3.0× (seed 24 / GF(32003), 4 w), where the incumbent sends them to F4.
- MQ10 itself (control, 95 terms) now favours the signature engine at 4 w (0.66 / 0.75) and is at
  parity at 8 w (0.90 / 1.01); M32's parity at 4 w, the basis of `SIGNATURE_CROSSOVER_WORKERS = 4`,
  no longer reproduces at this commit. katsura-10 (control) stays at 0.24–0.41.

| File | What |
| --- | --- |
| `features.py` | Pre-solve features from `sig_f4_study --input-only` (the `DispatchFeatures` fields, plus counts) |
| `run.py` | Controller: `--probe` (features and one `f4` / `sigf4` solve at 16 w per row, fixing the 20 ms floor and 30 s ceiling), then `f4` and `sigf4` at 4/8/16 w, 9 fresh processes each, arms rotated per repetition |
| `probe.jsonl.gz`, `held.jsonl.gz` | Every child, with `cpu-context` before and after and the 1-minute load at its start |
| `summarize.py` → `tables.md` | Per-cell medians, sigf4 ÷ f4 with a 95% bootstrap CI, both rules' picks and the pre-declared verdict |
| `provenance.txt` | Commit, binary SHA-256, placement, session start and end |
| `run.py --manifest`, `--extract` | The staleness check: the timed plan as a `tools/bench-job` manifest, and a finished job's attempts as `held` records with each row's features |
| `recheck.jsonl.gz` → `tables-recheck.md` | The staleness check at `65e0d01b`: every attempt with its contamination verdict, and the same table without a verdict |
| `provenance-recheck.txt` | The staleness check's commit, binary and journal SHA-256s, job, placement, load and contamination |

Reproduce:

```bash
export CARGO_TARGET_DIR=<private dir> RUSTC_WRAPPER=""
cargo build --release --features research-sigf4 --example sig_f4_study
tools/bench-reserve.sh reserve
cd research/1141-worker-crossover
../../tools/bench-reserve.sh run 1141 8-23 python3 run.py \
    --sig "$CARGO_TARGET_DIR/release/examples/sig_f4_study" --output probe.jsonl --probe
../../tools/bench-reserve.sh run 1141 8-23 python3 run.py \
    --sig "$CARGO_TARGET_DIR/release/examples/sig_f4_study" --output held.jsonl --reps 9 --rows <rows>
../../tools/bench-reserve.sh release
python3 summarize.py probe.jsonl held.jsonl e98322f4
```

`<rows>` is every `run.py` row except the four the probe drops (seeds 21 and 23, both fields: no
witness, about 5 ms on either engine).
