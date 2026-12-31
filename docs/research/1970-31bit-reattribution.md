# The 31-bit gap to grobx by stage and per product, re-read on today's tree (#1970)

**Verdict:** superseded by [1970-product-attribution.md](1970-product-attribution.md): M48 restated #1970 against msolve's conventional F4 on three rows, and the bench-host read is there. On the laptop the elimination passes lead the one-worker gap to grobx on planted MQ only; elsewhere the first term is symbolic preprocessing, bookkeeping or final interreduction.

**Measured at:** Zeebra `83483a9fda0c99bbefb242e76cd68adfc1a9c774` (tag
`measured/1970-31bit-reattribution`), 2026-12-24 UTC. grobx 0.202.2 `4062aef6`, `exact_reduction`.
Apple M4 Pro (10 performance and 4 efficiency cores, 48 GB), macOS 15.7.3 arm64; Zeebra under
rustc 1.95.0 and the grobx driver under its pinned 1.99.1, both `--release` (thin LTO, 16 codegen
units) from one `git archive`. **Development figures, unpinned, laptop:** direct invocation on a
shared machine at a one-minute load of 4.4–26.6, and an 8-worker attempt has 8 threads on 10
performance cores beside that load.
[Records, tables and reproduction](../../research/1970-31bit-reattribution/README.md).

The figures of M38 quoted in §5 are that note's own, pinned on the bench host at `a70aa22a`
([`m38-stage-attribution.md`](m38-stage-attribution.md)); nothing here is compared with them as a
ratio.

This is the laptop stage of #1970: the harness for the read, validated offline, and a development
table from it. The pinned read on the bench host has not run, and the verdict waits for it. No
laptop figure transfers: the kernels are NEON here and AVX2 or AVX-512 there, and the machine was
shared.

## 1. What ran

Three repetitions a cell, arm order rotated, at 1 and 8 workers, at 2³¹ − 1 and BabyBear. 420
attempts; 405 gave a result.

| Arm | What |
|---|---|
| `zeebra-exact` | `m34_matrix --engine adaptive`, the scored dispatcher |
| `zeebra-sig` | `--engine sig --stages`: the signature route forced, with the stage clocks |
| `zeebra-team` | the `research-team-idle` build, `--stages --team-idle`, 8 workers only |
| `grobx-exact-t1`, `-t8` | the grobx driver, `exact_reduction`, digest only |

| | Rows |
|---|---|
| Ran, the issue's rungs | Katsura-13, Eco-13, Chandrasekhar-H 13, dense MQ-12, planted MQ-20 (2³¹ − 1 only) |
| Ran, one rung below | Katsura-12, Eco-12, Chandrasekhar-H 12, dense MQ-11, planted MQ-16 |
| Not run | dense MQ-14 (one probe: 32.6 s and 8.2 GiB at 8 workers; not probed at one worker, 27 attempts a field); every row at KoalaBear |
| Cannot run at this commit | planted MQ-20 at BabyBear: `m34_matrix` refuses, "no instantiation for p = 2013265921 with 20 variables" |

The dispatcher's route was the signature engine on all 19 cells that ran, so the staged arm's
clocks describe the scored arm. The staged arm costs 0–5% over the dispatcher, and 8–10% on
Chandrasekhar-H, where `--stages` clocks each criteria query (§3).

**Digests.** One `reduced-basis-v1` digest per row across every arm, both engines and both worker
counts on all 19 rows. Planted MQ-20 at BabyBear has only grobx's samples and is not compared.

## 2. Equal work, checked first

Zeebra's batch products against grobx's subtraction charges over its rounds, at one worker. A
charge counts a pivot row's lead, so it reads 0.1–0.4% above a product count. The rule is within
1%, or the row is a work difference. The counts are the same at both fields.

| Row | Zeebra products ÷ grobx charges | Reading |
|---|--:|---|
| Katsura-12, -13 | 0.839, 0.921 | work difference: Zeebra does less |
| Eco-12, -13 | 1.121, 1.136 (1.367, 1.401 at 8 workers) | work difference: Zeebra does more, and more again on the team |
| Chandrasekhar-H 12, 13 | 0.998, 0.999 | equal |
| dense MQ-11, -12 | 0.990, 0.997 | MQ-11 is at the line (0.9897); MQ-12 equal |
| planted MQ-16, -20 | 0.987, 0.993 | MQ-16 a work difference by 0.3 points; MQ-20 equal |

Final interreduction is counted apart. It is equal on Katsura, Chandrasekhar-H and dense MQ
(0.998–1.000). On Eco Zeebra spends 0.27–0.34 of grobx's interreduction charges.

So a time-per-product ratio is a throughput ratio on Chandrasekhar-H, dense MQ-12 and planted
MQ-20. On Katsura and Eco part of any stage ratio is work, in opposite directions.

## 3. The call and its terms

The scored dispatcher against grobx, median of three, paired ratio.

| Row | 2³¹ − 1, 1 worker | 8 workers | BabyBear, 1 worker | 8 workers |
|---|--:|--:|--:|--:|
| Katsura-13 | 1.13 | 0.99 | 1.09 | 1.08 |
| Eco-13 | 1.36 | 0.83 | 1.35 | 0.83 |
| Chandrasekhar-H 13 | 1.25 | 1.13 | 1.20 | 0.94 |
| dense MQ-12 | 1.39 | 1.11 | 1.37 | 1.06 |
| planted MQ-20 | 1.31 | 1.20 | not run | not run |

The 8-worker intervals are wide (Katsura-13 at 2³¹ − 1: 0.41–1.14), so an 8-worker ratio near 1
says nothing about which engine is ahead.

The terms at 2³¹ − 1, one worker, in seconds (Zeebra's staged arm, then grobx):

| Term | Katsura-13 | Eco-13 | Chandrasekhar-H 13 | dense MQ-12 | planted MQ-20 |
|---|---|---|---|---|---|
| bookkeeping | 0.13, 0.06 | 0.75, 0.25 | 4.95, 3.54 | 0.05, 0.03 | 5.03, 2.16 |
| symbolic preprocessing | 0.72, 0.24 | 0.43, 0.11 | 1.08, 0.45 | 0.33, 0.13 | 0.87, 0.36 |
| elimination: setup | 0.22, – | 0.12, – | 0.32, – | 0.11, – | 0.20, – |
| elimination: the passes | 3.52, 3.87 | 1.35, 1.50 | 3.76, 3.50 | 2.91, 2.88 | 94.0, 73.5 |
| elimination: settle | 0.02, 0.00 | 0.02, 0.00 | 0.09, 0.02 | 0.02, 0.00 | 0.17, 0.06 |
| final interreduction | 0.20, 0.04 | 0.22, 0.13 | 0.31, 0.10 | 1.08, 0.16 | 0.01, 0.00 |
| **call** | 4.84, 4.27 | 2.92, 2.01 | 10.56, 7.72 | 4.50, 3.24 | 100.4, 76.1 |

[`tables.md`](../../research/1970-31bit-reattribution/tables.md) §3 holds every row, field and
worker count, with each term's share of its call and of the gap.

Three things about the mapping:

- **grobx has no setup clock.** Its `encode` (0.01–0.05 s on these rows) is counted in symbolic,
  as M33 and M38 did, so Zeebra's setup reads as all excess. Symbolic and setup are best read
  together: 0.94 s against 0.24 s on Katsura-13.
- **Bookkeeping on Chandrasekhar-H is partly the instrument.** `criteria_ns` is 35.6% of the
  staged call on Chandrasekhar-H 13 and is clocked per query only under `--stages`; the staged
  arm is 8–10% slower than the dispatcher on that family at one worker. On Chandrasekhar-H 13 the
  staged median is 1.17 s above the dispatcher's, against a bookkeeping excess of 1.41 s.
- **Settle bounds normalisation.** A surviving row is made monic inside
  `elimination_settle_ns`; there is no separate clock. Settle is under 1% of every one-worker
  call, so normalisation is under 1% too.

## 4. Time per product

Passes per product against grobx's reduce + backsub per charge, one worker, 2³¹ − 1:

| Row | Zeebra, ns/product | grobx, ns/charge | Ratio | Zeebra target rows in a band |
|---|--:|--:|--:|--:|
| Katsura-13 | 0.31 | 0.31 | 0.99 (work differs) | 97.3% |
| Eco-13 | 0.31 | 0.39 | 0.80 (work differs) | 95.0% |
| Chandrasekhar-H 13 | 0.46 | 0.43 | 1.07 | 99.9% |
| dense MQ-12 | 0.24 | 0.23 | 1.01 | 3.5% |
| planted MQ-16 | 0.34 | 0.21 | 1.63 (work differs by 1.3%) | 13.3% |
| planted MQ-20 | 0.29 | 0.22 | 1.29 (1.28 on the stage clocks) | 29.3% |

BabyBear reads within 0.02 ns of these on every row.

**The sparse arm, the dense arm and the band cannot be separated at this commit.** The reply
under `--stages` has no per-arm clock and no per-arm product count. M38 read them with
`research-lane-census`, which left the tree in #1884; `6f22e1e7` is the last commit that carried
it. What the reply has is `band_rows` (target rows, not products), the lane's batch count, and
the batches by degree. The issue's "time per product in the sparse arm, the dense arm and the
band" and "the band's product share" therefore need the census back, or #1952's
`signature_matrix` capture and replay per batch. This is the one item of the issue the harness
does not deliver.

What the degree split shows instead (`tables.md` §4b, one worker, 2³¹ − 1):

- **Planted MQ-20:** two batches hold 99% of the products. At degree 5 Zeebra takes 42.3 s
  against grobx's 32.2 s (1.31), at degree 6 51.1 s against 40.5 s (1.26). grobx runs both rounds
  in bands; Zeebra has 29% of its target rows in one.
- **Dense MQ-12:** Zeebra is slower at degrees 5 to 8 (1.71 down to 1.21) and faster at degrees 10
  to 12 (0.81–0.91), which nets to 1.01.
- **Eco-13:** within 0.94–1.12 at the degrees that hold the products (7 to 12), and 1.4–2.7×
  slower in the small batches past degree 13.

Final interreduction per product, where the work is equal: Katsura-13 6.9 ns against 1.3,
Chandrasekhar-H 13 9.4 against 3.1, dense MQ-12 1.9 against 0.28.

## 5. The ranking by family, and what M38 said

Share of the one-worker gap (staged call less grobx's), mean of the family's two rungs at
2³¹ − 1, then BabyBear. A term under 10% of the gap on both rungs is recorded and not pursued;
`tables.md` §6 lists every term. **Small-rung laptop figures: they do not transfer to the bench
host.**

| Family | 1st | 2nd | 3rd | Owner of the 1st |
|---|---|---|---|---|
| Katsura (work differs) | symbolic 60%, 64% | setup 29%, 27% | interreduction 20%, 19% | none: #1960 is the 8-worker stall |
| Eco (work differs) | bookkeeping 51%, 52% | symbolic 33%, 33% | setup 14%, 12% | none: #1959 is the floor above one worker |
| Chandrasekhar-H | bookkeeping 47%, 50% (part instrument) | symbolic 22%, 24% | setup 12%, 11% | none: #1959, as above |
| dense MQ | interreduction 59%, 61% | symbolic 18%, 19% | the passes 14%, 12% | none: #1949 is the small-prime lane |
| planted MQ | the passes 88%, 91% | bookkeeping 8% (12% at MQ-20) | – | #1972 |

On Katsura-13 the passes are ahead of grobx's, so the other shares sum past 100%.

**At 8 workers** Eco is ahead of grobx at both fields and has no gap to rank, as are Katsura-13
at 2³¹ − 1 and Chandrasekhar-H 13 at BabyBear on the staged arm. Elsewhere the gap is small on
most rows and its shares are unstable (dense MQ reads 174–194% for its first term). With
that caveat: elimination setup leads Katsura (#1958), symbolic leads Chandrasekhar-H (#1960),
setup and interreduction lead dense MQ, and the passes lead planted MQ at 70–71% (#1972, #1973).
Planted MQ's elimination by term at 1, 2, 4 and 8 workers is
[`1973-elimination-scaling.md`](1973-elimination-scaling.md), on this harness.
On the team build, setup is one thread for 13.0% of dense MQ-12's 8-worker call and 6.1% of
Chandrasekhar-H 13's, and `select` one thread for 11.6% of the latter (`tables.md` §5).

**Against M38's table** (pinned, `a70aa22a`, excess as a share of the one-worker call):

| Family | M38's leader | Here, one worker | Changed? |
|---|---|---|---|
| Katsura | kernels, 32.4% | symbolic; the passes are at or ahead of grobx on Katsura-13 | yes |
| Eco | kernels, 25.0% | bookkeeping, then symbolic; the passes ahead on Eco-13 | yes |
| Chandrasekhar-H | kernels, 19.4% | bookkeeping (part instrument), then symbolic; the passes 4–14% of the gap | yes |
| dense MQ | interreduction, 13.1%, then symbolic, 9.2% | interreduction, about 20% of the call, then symbolic | no |
| planted MQ | not in M38's table | the passes | – |

The change on the first three is the kernel term dropping out. Whether that is the tree (the
band and lane work since M38) or the machine (NEON against the bench host's AVX kernels, where
M38 read the sparse arm at 0.80–0.98 ns a product against grobx's 0.38–0.67) is exactly what the
laptop cannot say and the pinned read decides.

## What remains

The pinned read, on the bench host, at the commit it is run from (`C`):

```sh
C=$(git rev-parse HEAD); B=/buildcache/cargo-target/zeebra-1970; R=$PWD
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
mkdir -p $B/src $B/bin/sig $B/bin/team
git archive "$C" | tar -x -C $B/src
tools/bench-job quiet-needed                    # exit 1 = no job a build would hold
(cd $B/src && CARGO_TARGET_DIR=$B/sig $R/tools/bench-job build-lock -- cargo build --release --locked \
    --features research-sigf4 --example m34_matrix --example m33_qualify --example sig_f4_study)
(cd $B/src && CARGO_TARGET_DIR=$B/team $R/tools/bench-job build-lock -- cargo build --release --locked \
    --features research-team-idle --example m34_matrix)
(cd $B/src/tools/external/grobx-driver && CARGO_TARGET_DIR=$B/grobx \
    $R/tools/bench-job build-lock -- cargo build --release --locked)
cp $B/sig/release/examples/{m34_matrix,m33_qualify,sig_f4_study} $B/bin/sig/
cp $B/team/release/examples/m34_matrix $B/bin/team/
cp $B/grobx/release/grobx-driver $B/bin/

python3 research/1970-31bit-reattribution/manifest.py plan --set bench --mode publication \
    --bin $B/bin/sig --matrix $B/bin/sig/m34_matrix --team $B/bin/team/m34_matrix \
    --grobx $B/bin/grobx-driver --inputs $B/inputs --commit "$C" \
    --agent "$(scripts/agent/zb-claim.sh id)" --budget-s 14400 > $B/job.json
python3 research/1970-31bit-reattribution/manifest.py check $B/job.json
tools/bench-job submit $B/job.json              # prints the job id
tools/bench-reserve.sh reserve
setsid nohup tools/bench-job run <job-id> > /buildcache/bench-jobs/<job-id>.log 2>&1 < /dev/null &
tools/bench-job status <job-id>
tools/bench-reserve.sh release
python3 research/1970-31bit-reattribution/tables.py extract /buildcache/bench-jobs/<job-id> \
    --out research/1970-31bit-reattribution/records.jsonl.gz
python3 research/1970-31bit-reattribution/tables.py tables \
    research/1970-31bit-reattribution/records.jsonl.gz > research/1970-31bit-reattribution/tables.md
```

Not verified here: the `build-lock` lines, `submit`, `run` and `reserve` (none runs on macOS),
and `extract` against a real journal (its parser is covered by `tables.py --self-test` only). `plan --set bench` and `check` were run on the laptop with the
laptop's binaries: 17 instances, 5 arms, 357 attempts, valid in publication mode.

Before or with that read:

1. **Planted MQ-20 at BabyBear** needs 20 added to BabyBear's list in `full_shapes!`
   (`examples/m34_matrix.rs`). Until then `plan` leaves the cell out and names it in
   `context.skipped`; 2³¹ − 1 and KoalaBear have the shape.
2. **The per-arm split** needs `research-lane-census` restored from `6f22e1e7` for the study, or
   a replay of the leading batches (#1952). Without it the read ranks "the passes" as one term.
3. **The wall budget.** The laptop took about 5.5 minutes a repetition of planted MQ-20 at one
   field (five arms); dense MQ-14 was not timed at one worker. `--budget-s 14400` is a guess to
   be checked against the first repetition.
4. **Chandrasekhar-H's bookkeeping** should be re-read with the dispatcher arm's call as the
   base, since the staged arm's criteria clock inflates it.
5. KoalaBear, dense MQ-14, and then the verdict and the per-family ranking this note owes.
