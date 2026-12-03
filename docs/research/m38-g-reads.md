# M38 package G: grobx at 4 and 8 threads, its bounded checker, and a GF(65521) column (#1566)

**Measured at:** not measured here — every read below is queued for the bench host, and each
result section names its own commit when it is filled. The tooling is at `511d816e`; the laptop
plumbing smoke of §4 ran there, on a 14-core Apple M-series laptop beside three other agents'
builds, and gives no timing figure.
**Plan:** [`MILESTONE-SPARSE-LANE.md`](../MILESTONE-SPARSE-LANE.md) §1, §2a, §2b and §5.
**Scripts:** [`research/1566-m38-g/`](../../research/1566-m38-g/README.md).

#1549 ported the grobx driver to 0.202.1 and read it at 1 and 16 threads
([`grobx-0202-read.md`](grobx-0202-read.md)). Its §5 left three reads, which are this package's:
grobx at 4 and 8 threads, the bounded checker, and GF(65521). The laptop stage built the arms, the
inputs and the manifests; the bench host runs all three.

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

## 2. The three reads

All three are publication mode on CPUs 8–23, `--release` on both sides (#1459), arms rotated, a
300 s cap. `reads.py manifest` writes each.

| Read | Rows | Arms (threads) | Repetitions | Attempts |
|---|---|---|--:|--:|
| `threads` | #1549's rows where 16 threads took more than 0.90 of one thread's time on either grobx arm: all 11 at `m31`, and Eco-12, Eco-13, Chandrasekhar-H 11 and 12, Noon-9 and 10 at `w59` | `grobx-0202`, `grobx-0202-exact`, each at 1, 4, 8, 16 | 3 | 408 |
| `checker` | M37's 11 development rows at `m31` and `w59` | `grobx-0202` (1), `grobx-0202-checker` (1), `zeebra-prob` (1) | 3 | 198 |
| `gf65521` | Chandrasekhar-H 12 (R1), Katsura-12 (R2), dense MQ-12 `mq-full-12-s0` (R3), Noon-9 (R4) | `zeebra-cli` = `zeebra --engine adaptive` (1), `grobx-0202` and `grobx-0202-exact` (1), msolve 0.11.0 `-l 2` exact and `-l 42`, `-l 44` probabilistic (1) | 5 | 120 |

Each row of the `threads` and `checker` reads is M37's saved request, changed only in `workers`,
`exact_reduction`, or `mode: certified`, `checker_error` and `cofactors`. The `threads` read
repeats 1 and 16 threads, so every ratio in it is within one session. The GF(65521) rows were
chosen one per regime at the size whose 31-bit time is a few seconds (#1549's table), so the
column fits the half hour the plan gives it; their input digests are in
`research/1566-m38-g/gf65521-digests.json`.

**Clocks.** Each record carries the arm's in-process clock: grobx's `solve_ns`, `m34_matrix`'s
`call_ns`, the CLI's `basis` stage (`-v`) and msolve's F4 `overall(elapsed)` (`-v 2`). It also
carries the harness's process wall. The GF(65521) comparison is the in-process clocks: the CLI and
msolve print the basis in msolve's layout, 58 MB on Noon-9, and grobx prints a more compact text,
so the process walls there differ by output. The CLI's `basis` stage excludes parsing and
printing; grobx's `solve_ns` includes rendering its basis text; msolve's F4 time excludes output.

## 3. What the bench host runs

```sh
C=<the commit this lands at on main>
B=/buildcache/cargo-target/zeebra-1566; S=$B/src-${C:0:8}; mkdir -p "$S" "$B/tmp"
git archive -o "$S.tar" "$C"; tar -xf "$S.tar" -C "$S"
export RUSTC_WRAPPER="" TMPDIR="$B/tmp"
(cd "$S" && CARGO_TARGET_DIR=$B/target cargo build --release --features external-runners \
   --bin zeebra --example m33_qualify -j24)
(cd "$S" && CARGO_TARGET_DIR=$B/target-sig cargo build --release --features research-sigf4 \
   --example m34_matrix -j24)
(cd "$S/tools/external/grobx-driver" && CARGO_TARGET_DIR=$B/grobx \
   RUSTFLAGS='-C target-cpu=x86-64-v3' cargo build --release --locked)
R=$B/target/release; DRV=$B/grobx/release/grobx-driver
M37=/buildcache/cargo-target/zeebra-1424/inputs      # M37's saved requests, as #1549 read them
IN=$B/inputs; AGENT=$(scripts/agent/zb-claim.sh id)
G=research/1566-m38-g/reads.py

python3 $G gf65521-inputs --qualify $R/examples/m33_qualify --out $IN
git diff --exit-code research/1566-m38-g/gf65521-digests.json   # the declared rows

python3 $G manifest threads --from $M37 --inputs $IN --driver $DRV --driver-commit $C --agent $AGENT > threads.json
python3 $G manifest checker --from $M37 --inputs $IN --driver $DRV --driver-commit $C \
    --zeebra $B/target-sig/release/examples/m34_matrix --zeebra-commit $C --agent $AGENT > checker.json
python3 $G manifest gf65521 --inputs $IN --driver $DRV --driver-commit $C \
    --cli $R/zeebra --cli-commit $C --msolve ~/.local/opt/zeebra-ext/bin/msolve --agent $AGENT > gf65521.json
for m in gf65521 checker threads; do tools/bench-job submit --unattended $m.json; done
tools/bench-job drain --once                          # or the systemd drain unit
# per job, once done:
python3 $G extract /buildcache/bench-jobs/<id> --inputs $IN --out research/1566-m38-g/<read>.jsonl.gz
python3 $G tables research/1566-m38-g/<read>.jsonl.gz
```

If M37's inputs have been pruned, `research/m37-scoreboard/m37_scoreboard.py inputs` rebuilds them
from the declared catalog (its README, *Session*). Tag the measured commit
`measured/1566-m38-g` and fill each section below with its job id.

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

The checker arm's reply carried `certified: true`, `guarantee: probabilistic, bound stated` and
`failure_bound` 2⁻³² on each. `zeebra` without `--engine adaptive` stopped on Noon-9 at its matrix
column cap (exit 3). All three manifests pass `tools/bench-job`'s own validator, publication rules
included. No laptop time is a figure (plan §4: a laptop timing is a direction, not a result).

## 5. Results: grobx at 4 and 8 threads

*Bench host. Not yet read.*

## 6. Results: the bounded checker

*Bench host. Not yet read.*

## 7. Results: GF(65521)

*Bench host. Not yet read.*
