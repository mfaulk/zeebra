# Elimination at 2³¹ − 1 from 1 to 8 workers, by term, against grobx (#1973)

**Verdict:** pending. On the laptop the scaling gap does not appear (Zeebra's elimination gains 6.8× from 1 to 8 workers on planted MQ-20, grobx's 6.5×), no batch is redone, and the band sweeps the same batches at every count; setup is 6.7% of the 8-worker gap there.

**Measured at:** Zeebra `66f5eefdebfe3cbbf329aaeb03d1db6275f1caac` (tag
`measured/1973-elimination-scaling`), 2026-12-24 UTC. grobx 0.202.2 `4062aef6`, `exact_reduction`.
Apple M4 Pro (10 performance and 4 efficiency cores, 48 GB), macOS 15.7.3 arm64; Zeebra under
rustc 1.95.0 and the grobx driver under its pinned 1.99.1, both `--release` (thin LTO, 16 codegen
units) from one `git archive`. **Development figures, unpinned, laptop; 8 workers are 8 threads
on 10 performance cores,** by direct invocation on a shared machine at a one-minute load of
2.9–10.8.
[Records, tables and reproduction](../../research/1973-elimination-scaling/README.md).

The bench-host figures quoted in §6 are their notes' own, pinned at `6f22e1e7`
([`1787-small-field-gap.md`](1787-small-field-gap.md) §8) and `b49e7e85`
([`m43-n-attribution.md`](m43-n-attribution.md) §2.2); nothing measured here is compared with
them as a ratio.

This is the laptop stage of #1973: a development table at planted MQ-16, and at planted MQ-20
since it fits. The pinned read (planted MQ-20 and dense MQ-14 on one CCD and on two) has not run,
and the verdict waits for it. The harness is #1970's
([`1970-31bit-reattribution.md`](1970-31bit-reattribution.md)), with a worker ladder.

## 1. What ran

Three repetitions a cell, arm order rotated, at 1, 2, 4 and 8 workers, at 2³¹ − 1: the scored
dispatcher, the signature route forced with `--stages`, the `research-team-idle` build above one
worker, and grobx's exact arm at the same thread count. 90 cells, each with a result.

- **Rows:** planted MQ-16 and planted MQ-20. Dense MQ-14 was not run.
- **Route:** the dispatcher took the signature engine on a team of the asked size in every cell,
  and the staged arm is within 1.7% of it (0.998–1.017, paired), so the staged clocks describe
  the scored arm.
- **Digests:** one `reduced-basis-v1` digest per row across the four arms, both engines and the
  four counts.
- **A compiler rule.** Another session was building during the run. An attempt waited while a
  `rustc` was running, and one attempt that ran beside one was dropped and tried again; a first
  start without the rule is not in the records (the records' README).

## 2. Equal work, checked first

Zeebra's batch products over grobx's subtraction charges, the same at every count:

| Row | Products ÷ charges | Reading |
|---|--:|---|
| planted MQ-16 | 0.987 | a work difference by 0.3 points: Zeebra does 1.3% less |
| planted MQ-20 | 0.993 | equal |

No products are discarded at any count (`claim_discarded_products` is 0), so the count above one
worker is the one-worker count.

## 3. The call and elimination at each count

Seconds, medians of three. The call is the scored dispatcher's; elimination is the staged arm's
`elimination_ns` and grobx's reduce + backsub + decode.

| Planted MQ-20 | 1 | 2 | 4 | 8 | 1→2 | 2→4 | 4→8 | 1→8 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| Zeebra call | 99.59 | 51.69 | 26.92 | 14.85 | 1.93 | 1.92 | 1.81 | 6.71 |
| grobx call | 75.88 | 59.44 | 20.81 | 12.22 | 1.28 | 2.86 | 1.70 | 6.21 |
| Zeebra ÷ grobx (95%) | 1.31 (1.31–1.33) | 0.87 (0.87–0.88) | 1.27 (1.22–1.29) | 1.22 (1.15–1.22) | | | | |
| Zeebra elimination | 93.91 | 49.16 | 25.38 | 13.76 | 1.91 | 1.94 | 1.84 | 6.82 |
| grobx elimination | 73.32 | 57.69 | 19.61 | 11.29 | 1.27 | 2.94 | 1.74 | 6.49 |
| Zeebra, G products/s | 3.50 | 6.69 | 12.96 | 23.90 | | | | |
| grobx, G charges/s | 4.52 | 5.75 | 16.94 | 29.47 | | | | |

| Planted MQ-16 | 1 | 2 | 4 | 8 | 1→2 | 2→4 | 4→8 | 1→8 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| Zeebra call | 2.104 | 1.157 | 0.604 | 0.338 | 1.82 | 1.92 | 1.79 | 6.22 |
| grobx call | 1.290 | 1.073 | 0.381 | 0.253 | 1.20 | 2.82 | 1.51 | 5.11 |
| Zeebra ÷ grobx (95%) | 1.64 (1.63–1.64) | 1.07 (1.06–1.08) | 1.56 (1.53–1.59) | 1.34 (1.34–1.43) | | | | |
| Zeebra elimination | 2.000 | 1.062 | 0.540 | 0.290 | 1.88 | 1.97 | 1.87 | 6.91 |
| grobx elimination | 1.230 | 1.021 | 0.341 | 0.210 | 1.20 | 2.99 | 1.63 | 5.86 |

- **The ratio falls from one worker to eight on both rows** (1.31 to 1.22, 1.64 to 1.34). The
  bench host read it rising, 1.31 to 1.84 (§6). The laptop does not reproduce the thing the
  issue is about.
- **Elimination itself scales better than grobx's here:** 6.82× against 6.49× on planted MQ-20,
  6.91× against 5.86× on MQ-16. On the bench host it was 6.2× against 6.7×.
- **grobx at two threads is out of line with its other counts:** 1.27–1.28× from one thread and
  then 2.9× from two to four, on both rows and in all three repetitions. Zeebra is ahead of it at
  two workers on planted MQ-20 for that reason. Nothing here says why; a two-worker ratio on this
  machine is a statement about grobx.

## 4. Elimination by term

The table the issue asks for, planted MQ-20, seconds. MQ-16 is in
[`tables.md`](../../research/1973-elimination-scaling/tables.md) §3 and reads the same way.

| Term | Reply field | 1 | 2 | 4 | 8 | 2→8 | of elimination at 8 |
|---|---|--:|--:|--:|--:|--:|--:|
| setup | `elimination_setup_ns` | 0.179 | 0.172 | 0.181 | 0.187 | 0.92 | 1.4% |
| phase A | `claim_phase_a_ns` | – | 41.640 | 21.238 | 11.321 | 3.68 | 82.3% |
| cascade | `claim_cascade_ns` | – | 7.175 | 3.792 | 2.090 | 3.43 | 15.2% |
| redo: promoted rows | `claim_promoted_ns` | 0 | 0 | 0 | 0 | | 0 |
| redo: its parallel pass | `elimination_prereduce_ns` | 0 | 0 | 0 | 0 | | 0 |
| serial pass | none: `elimination_ns` less the others | 93.560 | 0.002 | 0.003 | 0.002 | | 0.0% |
| settle | `elimination_settle_ns` | 0.168 | 0.168 | 0.169 | 0.168 | 1.00 | 1.2% |
| **elimination** | `elimination_ns` | 93.909 | 49.156 | 25.379 | 13.762 | 3.57 | |
| grobx reduce + backsub | its round report | 73.268 | 57.637 | 19.550 | 11.238 | 5.13 | |
| grobx decode | | 0.053 | 0.053 | 0.055 | 0.056 | | |

- **Setup and settle keep their seconds at every count**, 0.17–0.19 s each on planted MQ-20 and
  0.012 s and 0.006 s on MQ-16. On the team build each is one busy thread of the team (12.5% of
  the seats at 8 workers). Together they are 2.6% of the 8-worker elimination on planted MQ-20
  and 6.4% on MQ-16.
- **There is no redo on these rows.** No batch is redone, kept or ranked at any count
  (`claim_promotion_fallbacks`, `_kept` and `_ranked` are 0), no row is promoted, and the time
  no clock names is 2–3 ms.
- **Phase A is 82–85% of the 8-worker elimination and the cascade pass 8–15%.** From 2 to 8
  workers phase A shortens 3.68× and the cascade 3.43× on planted MQ-20 (3.9× and 3.4× on
  MQ-16): the cascade pass scales a little worse than phase A.

**What the reply has and what it lacks, against the issue's list:**

| Asked for | In today's `--stages` reply |
|---|---|
| setup, phase A, cascade, settle | yes: the four clocks above; phase A and cascade are zero at one worker, where a batch runs the serial pass |
| redo | in parts: `elimination_prereduce_ns` and `claim_promoted_ns` have clocks; the serial pass of a redone batch has none and is read as the rest of `elimination_ns`; the counts are `claim_promotion_fallbacks`, `_kept`, `_ranked` and `claim_discarded_products` |
| products per second in each | no: `coefficient_products` is one count for the whole elimination, so a rate exists for elimination and for the passes together only |
| the share of products in band rounds | no: `band_rows` counts target rows; the product share needs the retired `research-lane-census` (last at `6f22e1e7`) or a replay of the batches (#1952) |
| any of it per batch | no: a batch reports `elimination_ns` only |
| thread-seconds in each | yes, on the `research-team-idle` build: stages `setup`, `phase_a`, `cascade`, `serial_pass` and `settle` |

## 5. The band, and the gap

**Band admission does not move with the worker count.** `band_rows` is 8,678 of 29,618 target
rows (29.3%) on planted MQ-20 and 775 of 5,810 (13.3%) on MQ-16 at 1, 2, 4 and 8 workers. The
admission test reads a batch's reducer block and nothing of the team, and `band_cascade` sweeps
in the cascade the batches the serial pass would. That is a count, not a timing, so it should
hold on the bench host; the pinned read's own `band_rows` will say.

Which batches those are can be inferred, since `band_rows` is a sum of whole batches' targets and
one set of batches sums to it: degrees 3 to 5 on planted MQ-20 and degrees 3 and 4 on MQ-16. The
largest batch of each row is outside the band at every count (degree 6 on MQ-20, degree 5 on
MQ-16). Priced with grobx's charges at those degrees, the band's batches hold 43.9% of the
products on planted MQ-20, where the work is equal, and about 7% on MQ-16. grobx ran every round
in bands. By degree on planted MQ-20:

| Degree | In Zeebra's band | Zeebra ÷ grobx at 1 | at 8 | Zeebra 1→8 | grobx 1→8 |
|--:|---|--:|--:|--:|--:|
| 5 | yes | 1.30 | 1.27 | 6.62 | 6.46 |
| 6 | no | 1.26 | 1.21 | 6.99 | 6.67 |

The batch outside the band is not the one further behind, and it scales the better of the two.

**The 8-worker gap by term** (staged call less grobx's; grobx has no setup clock, so setup is
all excess, and its 0.014 s of encode at 8 workers is in symbolic):

| Term | Planted MQ-20: s | of the gap | Planted MQ-16: s | of the gap |
|---|--:|--:|--:|--:|
| the passes | +2.175 | 78.3% | +0.063 | 69.5% |
| bookkeeping | +0.255 | 9.2% | +0.006 | 6.3% |
| **setup** | +0.187 | **6.7%** | +0.012 | **13.5%** |
| settle less grobx's decode | +0.111 | 4.0% | +0.004 | 4.4% |
| symbolic preprocessing | +0.040 | 1.4% | +0.006 | 6.5% |
| **gap** | +2.778 | | +0.091 | |

**The growth of the ratio, by term.** The staged call over grobx's call is the sum of Zeebra's
terms over grobx's call, so each term's part of (ratio at 8 − ratio at 1) is its seconds over
grobx's call at 8 less the same at one worker, and the parts sum to the growth (within 0.003
here, each term being its own median). The passes are split into what they would add if they
shortened exactly as grobx's passes do, and the rest, their scaling deficit.

| Term | Planted MQ-20, ratio points | Planted MQ-16 |
|---|--:|--:|
| setup | +0.013 | +0.040 |
| settle | +0.012 | +0.019 |
| bookkeeping | +0.015 | +0.088 |
| symbolic, interreduction, other | +0.006 | +0.037 |
| the passes, shortening as grobx's do | −0.058 | −0.209 |
| the passes: scaling deficit | −0.077 | −0.255 |
| **growth of the ratio, 1 to 8** | **−0.089** (1.316 to 1.227) | **−0.282** (1.643 to 1.361) |

**The issue's 5%, on the laptop:**

- **Setup: at least 5% of the 8-worker gap on both rows**, 6.7% and 13.5%. It adds 0.013 and
  0.040 to the ratio from 1 to 8 workers, on rows where the ratio falls.
- **Band admission: none of the growth.** The band sweeps the same batches at every count and
  nothing is redone, so no term of the growth is admission at higher counts. What it costs at
  every count, one worker included, is #1972's question and not this one.
- **The passes' scaling deficit is negative here** (−0.94 s of a 2.78 s gap on planted MQ-20):
  there is no deficit on this machine to divide between the hypothesis's terms and memory.

## 6. What the laptop can and cannot say about memory bandwidth

The team build gives thread-seconds. For the same products, phase A and the cascade together
take, against the one-worker serial pass:

| Workers | Planted MQ-20: busy thread-s | ÷ one worker | waiting + empty | Planted MQ-16: busy thread-s | ÷ one worker |
|--:|--:|--:|--:|--:|--:|
| 1 | 93.56 | 1.000 | | 1.983 | 1.000 |
| 2 | 98.05 | 1.048 | 0.02 | 2.113 | 1.066 |
| 4 | 98.30 | 1.051 | 0.10 | 2.105 | 1.062 |
| 8 | 108.51 | 1.160 | 0.23 | 2.165 | 1.092 |

- **Threads are not waiting:** 0.2% of the seats at 8 workers on planted MQ-20. What the team
  loses is in the busy time: a thread takes 5% longer per product beside one or three others and
  16% longer beside seven.
- **That 16% is what memory or cache contention would look like, and the laptop cannot say it is
  that.** Busy is wall-clock on a seat. On this machine it also holds a descheduled seat (8
  threads on 10 performance cores beside a load of 3–11), the cores' frequency under an
  all-core load, and the cascade's own bookkeeping.
- **grobx loses at least as much here.** It reports no thread-seconds; its reduce clock times
  its thread count is 89.9 thread-seconds at 8 against 73.3 at one, 1.23 if every thread were
  busy throughout.
- **An M4 Pro is not the bench host.** Its memory system and the way its cores share caches
  are not the 5995WX's, which has a 32 MB L3 per CCD and eight DDR4 channels for 64 cores.
  Whether eight workers on one CCD are short of bandwidth is a question about that machine, and
  one CCD against two is the experiment that answers it. Nothing here transfers.

**What the published pinned figures already bound.** Arithmetic on two other reads, at two other
commits, not a measurement:

- At `6f22e1e7` Zeebra's elimination ran at 2.81 and 17.6 G products per second at 1 and 8
  workers and grobx's at 3.69 and 24.6. Had Zeebra's elimination shortened as grobx's did, it
  would have taken about 1.1 s less at 8 workers, which is 9% of that read's 12.9 s gap.
- At `b49e7e85` setup and settle were 0.525 s and 0.392 s at 8 workers on this row and kept
  their seconds from 1 to 32. Not shortening costs them about 0.8 s at 8 workers against
  shortening as grobx's elimination does: most of the 1.1 s.
- Setup alone is 4% of the 12.9 s gap and the two ends 7%. That gap was mostly the remainder
  outside elimination, which M43 has since shortened: the call at 8 workers was 20.1 s (staged)
  at `b49e7e85` against 28.3 s. Against a gap that much smaller, setup's share is larger.

So the two calling-thread ends are a candidate for most of the deficit the issue names, and
which side of 5% setup falls on depends on the gap at the commit of the read.

## What remains

The pinned read, on the bench host, at the commit it is run from (`C`). The build is #1970's.

```sh
C=$(git rev-parse HEAD); B=/buildcache/cargo-target/zeebra-1973; R=$PWD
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

plan() {  # plan <name> <budget seconds> <placement arguments...>
    name=$1; budget=$2; shift 2
    python3 research/1973-elimination-scaling/scaling.py plan "$@" --mode publication \
        --bin $B/bin/sig --matrix $B/bin/sig/m34_matrix --team $B/bin/team/m34_matrix \
        --grobx $B/bin/grobx-driver --inputs $B/inputs --commit "$C" \
        --agent "$(scripts/agent/zb-claim.sh id)" --budget-s "$budget" > $B/$name.json
    python3 research/1970-31bit-reattribution/manifest.py check $B/$name.json
}
plan one-ccd 10800 --placement one-ccd                   # 1, 2, 4, 8 workers on CPUs 8-15
plan two-ccd-w2 5400 --placement two-ccd --workers 2     # CPUs 8,16
plan two-ccd-w4 3600 --placement two-ccd --workers 4     # CPUs 8-9,16-17
plan two-ccd-w8 1800 --placement two-ccd --workers 8     # CPUs 8-11,16-19

tools/bench-reserve.sh reserve                  # CCDs 1-2
for name in one-ccd two-ccd-w2 two-ccd-w4 two-ccd-w8; do
    tools/bench-job submit $B/$name.json        # prints the job id
done
setsid nohup tools/bench-job run <job-id> > /buildcache/bench-jobs/<job-id>.log 2>&1 < /dev/null &
tools/bench-job status <job-id>                 # each job in turn
tools/bench-reserve.sh release
python3 research/1970-31bit-reattribution/tables.py extract /buildcache/bench-jobs/<one-ccd job> \
    --out research/1973-elimination-scaling/one-ccd.jsonl.gz
python3 research/1970-31bit-reattribution/tables.py extract /buildcache/bench-jobs/<two-ccd jobs>... \
    --out research/1973-elimination-scaling/two-ccd.jsonl.gz
python3 research/1973-elimination-scaling/scaling.py tables research/1973-elimination-scaling/one-ccd.jsonl.gz
```

Verified here: the four `plan` lines and their `check`, with the laptop's binaries, in
publication mode (2 instances; 90 attempts on one CCD, 24 a count on two). Not verified: the
`build-lock` lines, `submit`, `run` and `reserve` (none runs on macOS), `extract` against a real
journal, and whether `bench-job` and the reservation take a CPU list that is two half-CCDs. The
budgets are guesses: dense MQ-14 was not timed at one worker on any machine in this study.

Before or with that read:

1. **The one-worker cell is shared.** A two-CCD manifest holds one count; its one-worker base is
   the one-CCD job's. `scaling.py tables` reads one records file, so the two placements are two
   tables, to be set side by side by hand or by a small extension.
2. **The decision the read owes.** With the 8-worker gap of that read: setup's share (the issue
   sends it to #1958 at 5% or more), the passes' scaling deficit on one CCD and on two, and the
   busy thread-seconds of phase A and the cascade over the one-worker pass on each. A deficit
   that is there on one CCD and gone on two is memory or cache; one that is the same on both is
   not.
3. **The per-phase product counts** the issue asks for need a counter in the cascade's report
   (products in phase A and in the cascade pass), or #1952's replay. Without one, "products per
   second in each" stays one rate for the passes together.
4. **grobx at two threads** should be looked at on the bench host before a two-worker ratio is
   read.
5. Dense MQ-14, where the lane and the band differ from planted MQ, and then the verdict.
