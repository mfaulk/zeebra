# #1898: the signature call's remainder on planted MQ, by stage (laptop stage)

The finding is [`docs/research/1898-remainder-attribution.md`](../../docs/research/1898-remainder-attribution.md).

**Measured at:** Zeebra `b96e1d2e32cf307d548480e9f56c0e06db04fe94` (`main`, after #1919).
`m34_matrix` SHA-256 `6a6feca517a34ea4…`, built `--release --locked` (thin LTO, 16 codegen
units) with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0` and no feature, in an empty target directory;
rustc 1.99.1. The row generator, `sig_f4_study` with `research-sigf4`, is a second build in its
own directory and times nothing. AMD Threadripper PRO 5995WX (64 cores, 8 CCDs), Linux 7.3.3,
2026-12-12.
**Mode:** development figures. `taskset`-pinned, one worker on cpu 44 and eight on cpus 56–63
(CCD 7), with no reservation and no `tools/bench-job`: other sessions were compiling and one ran
an unpinned 26-thread comparand, load average 22–47 (`sessions.log`, and `load_before` on every
attempt). A share is a ratio inside one attempt; a second is not a quiet-box figure. The
`m34_matrix` build took 12 min 03 s beside those compiles, over the ten-minute budget.

## Rows and arms

Planted dense MQ, m = 2n (`sig_f4_study --generate`, #1033): `mq-dense-{16,18,20}-s{16,18,20}`
at GF(31) and at 2³¹ − 1. Every attempt is `--engine adaptive`, which takes the signature route
on all six rows. A GF(31) row adds `--lane16 --lane16-min-reuse 4`: the small-prime lane under
#1843's rule, which is what `SignatureTuning::SMALL_PRIME_LANE_BY_DEFAULT` would ship. The lane
is off by default today.

| Arm | Flags | What it is |
|---|---|---|
| `staged` | `--stages` | the remainder's split (#1907); attributes time, not a timing |
| `staged-team` | `--stages --pairs-team` | the same with the pair loop's team (#1806, #1874) |
| `wall` | | the unstaged call |
| `wall-team` | `--pairs-team` | the unstaged call with the team |

Three repetitions a cell, arm order rotated, medians; MQ-20 at one worker is one `staged`
attempt a field. Every attempt of a row returned one basis digest.

## Files

| File | What |
|---|---|
| `run.py` | generates a row's input, runs the arms pinned, one line an attempt without the input's text |
| `w1.jsonl.gz` | one worker, MQ-16 and MQ-18, both fields |
| `w8.jsonl.gz` | eight workers, MQ-16, MQ-18 and MQ-20, both fields |
| `w1-mq20.jsonl.gz` | one worker, MQ-20, both fields, `staged` once |
| `tables.py`, `tables.md` | the shares, the seconds, the unstaged calls and the extrapolation to 32 workers |
| `profile.py` | the calling thread's symbols from a `perf script` stream |
| `perf-{gf31,m31}-{serial,team}.md` | `perf record -e cycles:u` of one unstaged MQ-20 attempt at 8 workers, without and with `--pairs-team`: the calling thread's twenty largest symbols |
| `pack.sh` | working files to the files here |
| `sessions.log` | each session's cpu list, start, end and load average |

## What is not here

- **A first one-worker session on cpu 48** shared its core with another session's pinned
  process: CPU time was half the wall on every attempt. It was discarded whole and re-run on
  cpu 44. The CPU ÷ (wall × workers) column of `tables.md` is the check.
- **Call chains.** The build has no frame pointers, and `perf record --call-graph dwarf` returned
  leaf-only chains for the harness's frames, so the profiles are flat: a symbol called from two
  stages (`SyzygyStore::admit`, `first_hit`) is not divided between them.
- **32 workers.** The bench host's stage, under a reservation.

## Reproduction

```sh
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
B=/buildcache/cargo-target/zeebra-1898
CARGO_TARGET_DIR=$B/plain cargo build -j16 --locked --release --example m34_matrix
CARGO_TARGET_DIR=$B/gen cargo build -j16 --locked --release --example sig_f4_study \
  --features research-sigf4
P=$B/plain/release/examples/m34_matrix G=$B/gen/release/examples/sig_f4_study
R=research/1898-remainder-attribution
python3 $R/run.py $P $G $B/work $B/t/w1.jsonl --workers 1 --cpus 44 \
  --row mq-dense-16-s16@gf31 --row mq-dense-18-s18@gf31 \
  --row mq-dense-16-s16@m31 --row mq-dense-18-s18@m31
python3 $R/run.py $P $G $B/work $B/t/w8.jsonl --workers 8 --cpus 56-63 \
  --row mq-dense-16-s16@gf31 --row mq-dense-18-s18@gf31 --row mq-dense-20-s20@gf31 \
  --row mq-dense-16-s16@m31 --row mq-dense-18-s18@m31 --row mq-dense-20-s20@m31
python3 $R/run.py $P $G $B/work $B/t/w1-mq20.jsonl --workers 1 --cpus 44 --repetitions 1 \
  --arm staged --row mq-dense-20-s20@gf31 --row mq-dense-20-s20@m31
perf record -q -e cycles:u -o $B/t/perf-gf31-team.data -- taskset -c 56-63 $P \
  --catalog $B/work/mq-dense-20-s20_at_gf31/catalog.json --id mq-dense-20-s20@gf31 \
  --engine adaptive --workers 8 --wall-s 1200 --memory-ceiling 24G \
  --lane16 --lane16-min-reuse 4 --pairs-team     # and the three other cells
bash $R/pack.sh $B/t
```

Check `grep Cpus_allowed_list /proc/self/status` before pinning, and that nothing else is pinned
to the same cores. One `perf record` at a time.
