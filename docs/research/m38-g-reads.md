# M38 package G: grobx at 4 and 8 threads, its bounded checker, and a GF(65521) column (#1566)

**Verdict:** reference. Records the grobx scaling and small-prime comparisons. The bounded-checker session was void.

**Measured at:** Zeebra `e1afad9d` (tag `measured/1566-m38-g`), grobx 0.202.1 `0ac297af` through
the driver at that commit, msolve 0.11.0 as provisioned; every binary built with `--release`
(`profile=release; opt-level=3; lto=thin; codegen-units=16`, the driver with
`-C target-cpu=x86-64-v3`). Four `tools/bench-job` jobs in publication mode on CPUs 8–23 of the
bench host (Threadripper PRO 5995WX), 2026-12-04, arm order rotated, a 300 s cap: `c8d2552c96a8`
(GF(65521)), `af6e6150c318` (threads), `50861bc44d07` (16-thread control) and `ce209eb3aed6`
(checker). **The checker job's session is void** under the contamination rules (§6); its figures
are a direction, not a result. 95 bench minutes against 90 planned (§8).
**Plan:** [`MILESTONE-SPARSE-LANE.md`](../MILESTONE-SPARSE-LANE.md) §1, §2a, §2b and §5.
**Scripts and records:** [`research/1566-m38-g/`](../../research/1566-m38-g/README.md).

#1549 ported the grobx driver to 0.202.1 and read it at 1 and 16 threads
([`grobx-0202-read.md`](grobx-0202-read.md)). Its §5 left three reads, which are this package's:
grobx at 4 and 8 threads, the bounded checker, and GF(65521). The laptop stage (#1578) built the
arms, the inputs and the manifests; the bench host ran all three.

**What they found.**

- **grobx's threads pay at 4 and 8 on every row where 16 did not** (§5). At 2³¹ − 1 its default
  arm at 8 threads takes 0.32 to 0.74 of its one-thread time and its exact arm 0.24 to 0.81; at 16
  threads both are slower than one thread on most of the same rows. #1549's "best of 1 and 16" is
  therefore not grobx's best, and the multicore score built on it flatters Zeebra.
- **The bounded checker costs grobx 1.4 to 10 times its unchecked solve** and every run certified
  (§6, void session). Zeebra's probabilistic route is within 0.5 to 2.0 of it where it finishes, and
  stops at its column cap on all four Noon cells.
- **At GF(65521) grobx is ahead of the dispatcher on all four rows**, and the dispatcher ahead of
  msolve on all four (§7).

## 1. What changed for the reads

- **The bounded checker arm** (`tools/external/grobx-driver`). At 0.202.1 the checker rules on
  the *derivation*, not on the cofactors (grobx `MANUAL.md`, *Checker*), so a certified request
  now takes `cofactors: false`. The arm `grobx-0202-checker` is grobx's default reduction, then
  `CheckerMode::Bounded(ε)` with ε = 2⁻³² and no cofactors. grobx states the bound as: a wrong
  result is certified with probability at most ε, over draws the checker takes from the operating
  system for each check. Every reply now states its guarantee class (`guarantee`) and its bound
  (`failure_bound`), in the classes of M36's scoreboard. The arm is `probabilistic, bound stated`,
  the class of Zeebra's probabilistic route (`m34_matrix --engine mc`, whose default bound is also
  2⁻³²), and it is never matched with an exact arm. Exact reduction under any checker, and the
  exact checker, are `exact`; the raw default is `probabilistic, no bound stated`.
- **The dispatcher on the command line.** `zeebra` computed every graded basis by conventional F4
  (`F4Options::default()`), so the GF(65521) column through the CLI would have read another engine
  than the dispatcher. `--engine adaptive` sets `GradedEngine::Adaptive`; `f4` stays the default.
  On the smoke row the default stopped at its 200,000-column matrix cap, and the dispatcher
  answered.
- **GF(65521) inputs.** `m33_qualify --field gf65521 --input-only` generates Katsura, Eco, Noon and
  dense MQ at that prime, and `research/1333-m36-panel/catalog.py` builds the records as M36 and
  M37 built theirs. No engine is instantiated at GF(65521) for this (#1462): the CLI serves the
  prime through `RuntimePrimeField`, the field type of every prime the binary does not compile in.

## 2. The reads as run

| Job | Rows | Arms (threads) | Repetitions | Attempts |
|---|---|---|--:|--:|
| `threads` | #1549's rows where 16 threads took more than 0.90 of one thread's time on either grobx arm: all 11 at `m31`, and Eco-12, Eco-13, Chandrasekhar-H 11 and 12, Noon-9 and 10 at `w59` | `grobx-0202`, `grobx-0202-exact`, each at 1, 4 and 8 | 2 | 204 |
| 16-thread control | the 11 `m31` rows of `threads` | `grobx-0202-t16`, `grobx-0202-exact-t16` | 1 | 22 |
| `checker` | M37's 11 development rows at `m31` and `w59` | `grobx-0202` (1), `grobx-0202-checker` (1), `zeebra-prob` (1) | 2 | 132 |
| `gf65521` | Chandrasekhar-H 12 (R1), Katsura-12 (R2), dense MQ-12 `mq-full-12-s0` (R3), Noon-9 (R4) | `zeebra-cli` = `zeebra --engine adaptive` (1), `grobx-0202` and `grobx-0202-exact` (1), msolve 0.11.0 `-l 2` exact and `-l 42`, `-l 44` probabilistic (1) | 2 | 48 |

**What the bench host changed in the laptop's manifests, and why.** As the laptop sized them the
three jobs were 726 attempts. From #1549's job (528 attempts in 2.1 hours) and one unpinned run of
each new arm, that is about three bench hours against the 1.5 the plan gives G. So:

- every job runs 2 repetitions, not 3 and 5. A median here is the mean of two attempts;
- the `threads` job leaves out the 16-thread arms (`reads.py manifest threads --threads 1,4,8`),
  which #1549 read on the same rows, host and grobx pin. This session's one-thread medians are
  0.94 to 1.04 of #1549's on all 17 rows;
- the corrective iteration is the 16-thread control: 4 and 8 threads paid where 16 had not, so 16
  was read again in this session at `m31`, one attempt a cell, to rule out a difference between
  the sessions. Its manifest is `threads --threads 1,16 --repetitions 1` with the one-thread arms
  and the `w59` rows taken out by hand.

Nothing else changed. M37's saved requests were read from #1549's copy
(`/buildcache/cargo-target/zeebra-1549/inputs`); the `record.json` and `grobx.json` of all 22 rows
hash as they did in #1549's job. Each row of the `threads` and `checker` jobs is that request,
changed only in `workers`, `exact_reduction`, or `mode: certified`, `checker_error` and
`cofactors`. The GF(65521) rows were regenerated here and match the declared digests
(`research/1566-m38-g/gf65521-digests.json`).

**Clocks.** Each record carries the arm's in-process clock: grobx's `solve_ns` (which covers the
checker), `m34_matrix`'s `call_ns`, the CLI's `basis` stage (`-v`) and msolve's F4
`overall(elapsed)` (`-v 2`). It also carries the harness's process wall. The GF(65521) comparison
is the in-process clocks: the CLI and msolve print the basis in msolve's layout, 58 MB on Noon-9,
and grobx prints a more compact text, so the process walls there differ by output. The CLI's
`basis` stage excludes parsing and printing; grobx's `solve_ns` includes rendering its basis text;
msolve's F4 time excludes output.

## 3. The session

```sh
C=e1afad9d7456e5d722654be2ce75587df7058b29
B=/buildcache/cargo-target/zeebra-1566; S=$B/src-${C:0:8}; mkdir -p "$S" "$B/tmp"
git archive -o "$S.tar" "$C"; tar -xf "$S.tar" -C "$S"
export RUSTC_WRAPPER="" TMPDIR="$B/tmp"
(cd "$S" && CARGO_TARGET_DIR=$B/target cargo build --release --features external-runners \
   --bin zeebra --example m33_qualify -j24)
(cd "$S" && CARGO_TARGET_DIR=$B/target-sig cargo build --release --features research-sigf4 \
   --example m34_matrix -j24)
(cd "$S/tools/external/grobx-driver" && CARGO_TARGET_DIR=$B/grobx \
   RUSTFLAGS='-C target-cpu=x86-64-v3' cargo build --release --locked -j24)
R=$B/target/release; DRV=$B/grobx/release/grobx-driver
M37=/buildcache/cargo-target/zeebra-1549/inputs       # M37's saved requests, as #1549 read them
IN=$B/inputs; AGENT=$(scripts/agent/zb-claim.sh id)
G=research/1566-m38-g/reads.py

python3 $G gf65521-inputs --qualify $R/examples/m33_qualify --out $IN
git diff --exit-code research/1566-m38-g/gf65521-digests.json   # the declared rows

python3 $G manifest threads --from $M37 --inputs $IN --driver $DRV --driver-commit $C --agent $AGENT \
    --threads 1,4,8 --repetitions 2 > threads.json
python3 $G manifest checker --from $M37 --inputs $IN --driver $DRV --driver-commit $C \
    --zeebra $B/target-sig/release/examples/m34_matrix --zeebra-commit $C --agent $AGENT \
    --repetitions 2 > checker.json
python3 $G manifest gf65521 --inputs $IN --driver $DRV --driver-commit $C --repetitions 2 \
    --cli $R/zeebra --cli-commit $C --msolve ~/.local/opt/zeebra-ext/bin/msolve --agent $AGENT > gf65521.json
for m in gf65521 threads checker; do tools/bench-job submit $m.json; done
tools/bench-job run <id>                              # each in turn, gf65521 first
python3 $G extract /buildcache/bench-jobs/<id> --inputs $IN --out research/1566-m38-g/<read>.jsonl.gz
python3 $G tables research/1566-m38-g/<read>.jsonl.gz
python3 $G ratios research/1566-m38-g/<read>.jsonl.gz --base <arm>
```

Binaries (SHA-256, first 16 hex): driver `4c13855bc2ca0c0b`, `zeebra` `34d89a0031797283`,
`m34_matrix` `e83594c03d1f9d98`, msolve `557470de2e13aaa2`.

## 4. Laptop plumbing smoke (not a result)

At `511d816e` on the laptop, each arm of the `gf65521` manifest ran once from the manifest's own
argv on every row, as did the bounded checker and grobx at 4 and 8 threads. Every arm returned the
same reduced basis on each row (`reduced-basis-v1`):

| Row | Basis digest, every arm |
|---|---|
| Noon-9 | `6268ef42f3942bb4be1c65294855a72309d5dbef1d74b777049978ff3c456e0c` |
| Katsura-12 | `e540a63bb0c78f28c9e7d019d2acb51039e53c7c99b2ca383536c3c6e4da3a95` |
| Chandrasekhar-H 12 | `f64b53097e9e3e9b7aa3d9beed0330d86ea354be4355fd0045bba34f5bc7e593` |
| Dense MQ-12 | `d4b8fc57ff0e38e64c71497aff1267957f7adb4f179a3235a60f2753dac36397` |

No laptop time is a figure (plan §4: a laptop timing is a direction, not a result).

## 5. Results: grobx at 4 and 8 threads

Jobs `af6e6150c318` (204 attempts, 2 a cell) and `50861bc44d07` (22 attempts, 1 a cell), at
`e1afad9d`, publication mode, `--release`. No attempt was flagged and every arm returned the same
basis on every row. Times are medians of grobx's in-process solve; each ratio is an arm's time at
that thread count over its own time at one thread, within this session. The last column of each
half is #1549's 16-thread ratio (3 repetitions, at `c2f02439`), for comparison.

| Row | default 1, s | 4 ÷ 1 | 8 ÷ 1 | 16 ÷ 1 | 16 ÷ 1, #1549 | exact 1, s | 4 ÷ 1 | 8 ÷ 1 | 16 ÷ 1 | 16 ÷ 1, #1549 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| `m31/eco-12` | 0.34 | 0.49 | 0.40 | 3.25 | 3.24 | 0.52 | 0.60 | 0.70 | 2.50 | 2.41 |
| `m31/eco-13` | 1.66 | 0.41 | 0.34 | 3.30 | 2.52 | 3.09 | 0.50 | 0.46 | 1.25 | 1.83 |
| `m31/gen-chandrasekhar-h-11` | 0.38 | 0.72 | 0.70 | 2.91 | 2.85 | 0.38 | 0.66 | 0.64 | 2.86 | 2.77 |
| `m31/gen-chandrasekhar-h-12` | 1.83 | 0.62 | 0.59 | 2.62 | 2.50 | 1.80 | 0.55 | 0.52 | 2.54 | 2.41 |
| `m31/gen-chandrasekhar-h-13` | 9.87 | 0.57 | 0.52 | 0.97 | 1.47 | 9.94 | 0.48 | 0.42 | 0.62 | 1.04 |
| `m31/katsura-12` | 0.69 | 0.58 | 0.54 | 2.38 | 2.28 | 0.80 | 0.46 | 0.38 | 1.93 | 1.88 |
| `m31/katsura-13` | 4.72 | 0.50 | 0.42 | 0.96 | 1.73 | 5.47 | 0.40 | 0.30 | 1.18 | 0.74 |
| `m31/mq-full-11-s0` | 0.39 | 0.51 | 0.45 | 1.46 | 2.39 | 0.60 | 0.40 | 0.31 | 1.71 | 1.67 |
| `m31/mq-full-12-s0` | 2.38 | 0.39 | 0.32 | 0.35 | 1.69 | 3.90 | 0.33 | 0.24 | 1.11 | 1.10 |
| `m31/noon-10` | 15.43 | 0.49 | 0.41 | 0.63 | 0.69 | 18.88 | 0.83 | 0.81 | 0.98 | 0.94 |
| `m31/noon-9` | 0.55 | 0.76 | 0.74 | 4.71 | 4.72 | 0.54 | 0.75 | 0.72 | 4.51 | 4.43 |
| `w59/eco-12` | 1.52 | 0.40 | 0.31 | – | 1.17 | 1.57 | 0.51 | 0.57 | – | 1.28 |
| `w59/eco-13` | 8.23 | 0.34 | 0.22 | – | 0.86 | 10.66 | 0.47 | 0.37 | – | 1.03 |
| `w59/gen-chandrasekhar-h-11` | 0.99 | 0.66 | 0.67 | – | 1.75 | 1.03 | 0.50 | 0.44 | – | 1.37 |
| `w59/gen-chandrasekhar-h-12` | 4.96 | 0.63 | 0.62 | – | 1.50 | 5.29 | 0.47 | 0.38 | – | 1.11 |
| `w59/noon-10` | 19.22 | 0.99 | 0.76 | – | 0.97 | 26.55 | 0.88 | 0.87 | – | 0.96 |
| `w59/noon-9` | 0.64 | 0.77 | 0.75 | – | 4.15 | 0.63 | 0.77 | 0.72 | – | 4.24 |

- **4 and 8 threads pay on every row read.** At `m31` the default arm takes 0.39 to 0.76 of its
  one-thread time at 4 threads and 0.32 to 0.74 at 8; the exact arm 0.33 to 0.83 and 0.24 to 0.81.
  On the six `w59` rows: default 0.34 to 0.99 and 0.22 to 0.76, exact 0.47 to 0.88 and 0.37 to
  0.87.
- **8 is the best count read on 31 of the 34 row and arm pairs.** The exceptions are the exact arm
  on Eco-12 at both fields (4) and the default arm on `w59` Chandrasekhar-H 11 (4 and 8 level).
  Noon-10's exact arm gains least (0.81 to 0.88).
- **The 16-thread penalty is real, and it is not a property of the session.** Read again here,
  16 threads are slower than one on 7 of 11 `m31` rows for the default arm and 9 of 11 for the
  exact arm, and the small rows repeat #1549's ratios closely (Noon-9 4.71 against 4.72, Eco-12
  3.25 against 3.24). The larger rows do not repeat (MQ-12 default 0.35 here, 1.69 there): 16
  threads on 16 pinned CPUs is unstable from session to session as well as slow. Why is not read
  here.

**What it does to the multicore score.** #1549 defined best against best as each engine at the
faster of 1 and 16 threads. For grobx that is the wrong pair. The table below is *cross-session
and not a score*: grobx at its best count here, against Zeebra's exact arm at the better of 1 and
16 workers from #1549's job (`c2f02439`). Zeebra has not been read at 4 or 8 workers.

| Row | grobx exact best, s (threads) | grobx default best, s (threads) | Zeebra exact best, s (#1549) | Zeebra ÷ grobx exact | Zeebra ÷ grobx default | #1549's ratios, 1 and 16 only: exact, default |
|---|--:|--:|--:|--:|--:|--:|
| `m31/eco-12` | 0.31 (4) | 0.14 (8) | 0.88 | 2.87 | 6.50 | 1.65, 2.46 |
| `m31/eco-13` | 1.43 (8) | 0.56 (8) | 4.68 | 3.26 | 8.40 | 1.42, 2.75 |
| `m31/gen-chandrasekhar-h-11` | 0.24 (8) | 0.27 (8) | 0.51 | 2.11 | 1.90 | 1.31, 1.31 |
| `m31/gen-chandrasekhar-h-12` | 0.93 (8) | 1.08 (8) | 2.07 | 2.24 | 1.92 | 1.11, 1.12 |
| `m31/gen-chandrasekhar-h-13` | 4.15 (8) | 5.09 (8) | 9.29 | 2.24 | 1.82 | 0.97, 0.97 |
| `m31/katsura-12` | 0.31 (8) | 0.37 (8) | 0.72 | 2.32 | 1.92 | 0.86, 0.99 |
| `m31/katsura-13` | 1.67 (8) | 1.99 (8) | 3.47 | 2.08 | 1.74 | 0.85, 0.72 |
| `m31/mq-full-11-s0` | 0.19 (8) | 0.18 (8) | 0.58 | 3.03 | 3.24 | 0.94, 1.42 |
| `m31/mq-full-12-s0` | 0.92 (8) | 0.77 (8) | 2.61 | 2.82 | 3.41 | 0.67, 1.09 |
| `m31/noon-10` | 15.38 (8) | 6.35 (8) | 6.13 | 0.40 | 0.97 | 0.34, 0.58 |
| `m31/noon-9` | 0.39 (8) | 0.40 (8) | 0.90 | 2.29 | 2.22 | 1.65, 1.64 |
| `w59/eco-12` | 0.80 (4) | 0.47 (8) | 1.06 | 1.32 | 2.25 | 0.67, 0.69 |
| `w59/eco-13` | 3.91 (8) | 1.83 (8) | 6.09 | 1.56 | 3.33 | 0.57, 0.85 |
| `w59/gen-chandrasekhar-h-11` | 0.46 (8) | 0.66 (4) | 0.53 | 1.17 | 0.82 | 0.52, 0.54 |
| `w59/gen-chandrasekhar-h-12` | 2.00 (8) | 3.06 (8) | 2.18 | 1.09 | 0.71 | 0.41, 0.44 |
| `w59/noon-10` | 23.03 (8) | 14.67 (8) | 6.17 | 0.27 | 0.42 | 0.24, 0.33 |
| `w59/noon-9` | 0.45 (8) | 0.48 (8) | 0.91 | 2.00 | 1.91 | 1.47, 1.43 |

Against grobx at 8 threads, Zeebra's exact arm at the better of 1 and 16 workers is behind on 10
of the 11 `m31` rows (2.08 to 3.26; Noon-10 0.40), where #1549 had it behind on 5 (1.12 to 1.65).
On the six `w59` rows read it is behind on 5 (1.09 to 2.00; Noon-10 0.27), where #1549 had it
ahead on all but Noon-9. The five `w59` rows this job did not read are those where 16 threads
already paid grobx; they are no better for Zeebra at 16 and may be worse at 8.

The plan's D31 row (§1) and M37's multicore reading rest on the 1-and-16 pair. A score that is
best against best needs grobx at 8 threads, and Zeebra at 4 and 8 workers, in one session. That
read is not in this package.

## 6. Results: the bounded checker

Job `ce209eb3aed6`, at `e1afad9d`, publication mode, `--release`; 132 attempts, 2 a cell.

**The session is void.** 34 of the 132 attempts (26%) were flagged by the clock rule (bench clock
more than 3% off the median of the arm's attempts), and more than 20% flagged voids a session
(`docs/guide/benchmarking.md`, *Measurement modes and contamination*). No attempt was flagged for
foreign load, a compiler or a sibling. The flags fall on 17 cells, both repetitions of each, 3.0%
to 4.9% off. The `threads` job read the same default arm on 17 of these rows half an hour earlier
with no flag. The budget does not hold a rerun (§8), so the read is **deferred**: the table below
is every complete attempt, flagged ones included (`reads.py tables --flagged`), and is a direction.
A 5% clock error cannot move a conclusion drawn from it; none of the ratios is a figure to quote.

Seconds, median of the in-process clock. `Flagged` counts the row's flagged attempts, of 6.

| Row | `grobx-0202` | `grobx-0202-checker` | `zeebra-prob` | checker ÷ default | `zeebra-prob` ÷ checker | Flagged |
|---|--:|--:|--:|--:|--:|--:|
| `m31/eco-12` | 0.35 | 1.98 | 2.69 | 5.7 | 1.36 | 0 |
| `m31/eco-13` | 1.69 | 10.91 | 12.73 | 6.5 | 1.17 | 0 |
| `m31/gen-chandrasekhar-h-11` | 0.39 | 2.80 | 2.59 | 7.2 | 0.92 | 0 |
| `m31/gen-chandrasekhar-h-12` | 1.84 | 16.22 | 13.31 | 8.8 | 0.82 | 0 |
| `m31/gen-chandrasekhar-h-13` | 9.89 | 102.45 | 62.66 | 10.4 | 0.61 | 0 |
| `m31/katsura-12` | 0.71 | 3.67 | 6.99 | 5.2 | 1.90 | 2 |
| `m31/katsura-13` | 4.94 | 21.46 | 42.59 | 4.3 | 1.98 | 4 |
| `m31/mq-full-11-s0` | 0.41 | 2.24 | 3.96 | 5.5 | 1.77 | 6 |
| `m31/mq-full-12-s0` | 2.43 | 11.93 | 23.98 | 4.9 | 2.01 | 4 |
| `m31/noon-10` | 15.96 | 66.20 | stopped | 4.1 | – | 2 |
| `m31/noon-9` | 0.58 | 5.63 | stopped | 9.7 | – | 4 |
| `w59/eco-12` | 1.54 | 3.17 | 2.91 | 2.1 | 0.92 | 2 |
| `w59/eco-13` | 8.46 | 18.87 | 13.79 | 2.2 | 0.73 | 4 |
| `w59/gen-chandrasekhar-h-11` | 1.02 | 3.37 | 2.63 | 3.3 | 0.78 | 0 |
| `w59/gen-chandrasekhar-h-12` | 5.01 | 19.03 | 13.25 | 3.8 | 0.70 | 0 |
| `w59/gen-chandrasekhar-h-13` | 26.56 | 118.67 | 63.47 | 4.5 | 0.53 | 0 |
| `w59/katsura-12` | 3.80 | 6.66 | 7.52 | 1.8 | 1.13 | 2 |
| `w59/katsura-13` | 26.30 | 42.97 | 45.99 | 1.6 | 1.07 | 0 |
| `w59/mq-full-11-s0` | 2.79 | 4.26 | 4.43 | 1.5 | 1.04 | 0 |
| `w59/mq-full-12-s0` | 20.00 | 27.72 | 29.11 | 1.4 | 1.05 | 0 |
| `w59/noon-10` | 19.58 | 69.00 | stopped | 3.5 | – | 2 |
| `w59/noon-9` | 0.68 | 5.87 | stopped | 8.6 | – | 0 |

- **The checker ran and certified every time.** All 44 `grobx-0202-checker` replies carry
  `certified: true`, `guarantee: probabilistic, bound stated` and `failure_bound` 2⁻³², and the
  basis of the unchecked arm. None reached the 300 s cap; the longest is 119 s. M37's
  `grobx-certified` never finished inside twice Zeebra's time, so C31 and C64 can now be read
  against a checker that finishes.
- **The bounded checker is not cheap.** It adds 4.1 to 10.4 times the unchecked solve at `m31` and
  1.4 to 8.6 times at `w59`: least on Katsura and dense MQ at 64 bits, most on Chandrasekhar-H and
  Noon.
- **Zeebra's probabilistic route against it, guarantee matched.** Where `zeebra-prob` finishes it
  takes 0.61 to 2.01 of the checker arm's time at `m31` (ahead on the three Chandrasekhar-H rows,
  behind on six) and 0.53 to 1.13 at `w59` (ahead on five, within 1.04 to 1.13 on four).
- **`zeebra-prob` stops on Noon.** All 8 attempts on Noon-9 and Noon-10 at both fields return
  `status: stopped`, `TooManyColumns { limit: 200000 }`, after 7 to 10 s. `--engine mc` is
  conventional F4's Monte Carlo route and meets the same matrix cap that stops the command line's
  default engine on Noon-9 (§1). The dispatcher does not take that route on Noon.
- **Zeebra's exact route is faster than its probabilistic one on these rows.** #1549 read the
  exact dispatcher at one worker on the same rows (`c2f02439`, another session): 1.01 s on
  `m31` Eco-12 against 2.69 s here, 6.25 s against 23.98 s on `m31` MQ-12. Across sessions, and so
  only as a direction, that exact arm takes 0.10 to 0.59 of the checker arm's time at `m31` and
  0.09 to 0.70 at `w59`, under M37's C threshold of 0.5 on 7 and 9 of the 11 rows.

## 7. Results: GF(65521)

Job `c8d2552c96a8`, at `e1afad9d`, publication mode, `--release`; 48 attempts, 2 a cell, one
worker or thread on every arm. No attempt was flagged, every arm returned the same basis on every
row, and the two attempts of a cell differ by at most 5%. Reported, not scored (plan §1). Seconds
are medians of the in-process clocks of §2.

| Row | `zeebra-cli` | `grobx-0202-exact` | `grobx-0202` | `msolve-exact` | `msolve-prob-42` | `msolve-prob-44` |
|---|--:|--:|--:|--:|--:|--:|
| Chandrasekhar-H 12 (R1) | 3.02 | 1.60 | 1.61 | 13.80 | 7.85 | 7.12 |
| Katsura-12 (R2) | 1.36 | 0.61 | 0.53 | 10.03 | 2.51 | 2.37 |
| Dense MQ-12 (R3) | 7.67 | 2.76 | 1.74 | 52.43 | 10.00 | 9.12 |
| Noon-9 (R4) | 1.04 | 0.53 | 0.54 | 5.97 | 6.81 | 5.29 |

Zeebra's dispatcher ÷ each comparand:

| Row | ÷ grobx `exact_reduction` | ÷ grobx default | ÷ msolve exact | ÷ msolve `-l 42` | ÷ msolve `-l 44` |
|---|--:|--:|--:|--:|--:|
| Chandrasekhar-H 12 (R1) | 1.89 | 1.88 | 0.22 | 0.39 | 0.42 |
| Katsura-12 (R2) | 2.23 | 2.56 | 0.14 | 0.54 | 0.58 |
| Dense MQ-12 (R3) | 2.78 | 4.40 | 0.15 | 0.77 | 0.84 |
| Noon-9 (R4) | 1.95 | 1.93 | 0.17 | 0.15 | 0.20 |

Guarantee classes: `zeebra-cli`, `grobx-0202-exact` and `msolve-exact` are exact; `grobx-0202`
and both msolve `-l 4x` arms are probabilistic with no bound stated. The first and third ratio
columns are guarantee-matched; the others set Zeebra's exact arm against a probabilistic one.

- **Against grobx the dispatcher is behind on all four rows**: 1.89 to 2.78 of `exact_reduction`'s
  time and 1.88 to 4.40 of the default's. At 2³¹ − 1 and one worker #1549 had the same four rows
  at 1.60 to 1.88 against the exact arm (another session), so the 16-bit prime is worse on each
  row, most on dense MQ.
- **Against msolve it is ahead on all four**: 0.14 to 0.22 of msolve's exact time and 0.15 to 0.84
  of its probabilistic time. This is the first read at a 16-bit prime (plan §2d), which is
  msolve's home field, and it shows no msolve lead on these rows.
- **A caveat on Zeebra's side.** The command line serves GF(65521) through `RuntimePrimeField`
  (§1), not through a field type the dispatcher's lanes are compiled for. The column is what the
  shipped binary does at that prime, not what a compiled-in 16-bit lane would do.
- **Process walls** tell the same story with output included (`reads.py tables`): the command
  line prints 35 to 121 MB of basis text, and its wall is 2.9 to 12.6 s against 0.6 to 3.0 s for
  grobx.

## 8. Budget, and what is not read

| Job | Bench minutes |
|---|--:|
| `gf65521` | 8.2 |
| `threads` | 30.8 |
| `checker` (void) | 47.8 |
| 16-thread control, with five waits for publication conditions | 8.7 |
| **Total** | **95.5** |

The plan gave G 1.5 hours and one corrective iteration. Both are spent, the hours by 5.5 minutes.

- **The checker read needs one clean session** (#1598): 48 minutes as sized here. Until then §6's
  ratios are a direction.
- **Best against best at the right thread counts** (§5, #1599): grobx at 8 threads and Zeebra at 4
  and 8 workers in one session, on all 22 rows.
- **Why 16 threads cost grobx** on 16 pinned CPUs, and whether the cliff sits at the CPU count or
  below it.
- Still unread from #1549's list: Eco-14 and Chandrasekhar-H 14, and BabyBear and KoalaBear under
  0.202.1.
