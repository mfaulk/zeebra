# #1874: the store's compaction left on the calling thread, counted, and the small-rung guards

The finding is
[`docs/research/1874-pairs-team-compaction-count.md`](../../docs/research/1874-pairs-team-compaction-count.md).

**Measured at:** the count at Zeebra `f770589e` (tag `measured/1874-compaction-count`), which is
`main` at `b96e1d2e` plus `count-instrument.patch`: fourteen counters in the syzygy store that
`m34_matrix` prints on standard error. The guards at `50dce94c` (tag `measured/1874-pairs-team-guards`), whose
engine source is `b96e1d2e`'s. Both `m34_matrix` binaries built in the checkout into an empty target directory with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --features research-sigf4
-j16` (rustc 1.99.1; thin LTO and 16 codegen units from `Cargo.toml`). SHA-256: the count's
`cbf7a90ad2552e77…`, the guards' `d3a3361df77d7650…`.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
2026-12-12, with no reservation and no `bench-job`: other sessions' builds and runs on the machine
throughout (load average 8 to 33), and from 17:38 package A's reservation of CCDs 1–4 moved every
other process onto the CCDs these reads used. Attempts are `taskset`-pinned, 8 workers on CPUs
40–47 and one worker on CPU 48 (the count) or 56 (the guards), `--require-pinned`. **Development
figures**: an absolute second here is not a bench-host figure, and a ratio is between two arms
that ran back to back, their order rotated by repetition.

| File | What |
|---|---|
| `count-instrument.patch` | the measuring commit's diff against `b96e1d2e` |
| `gen_records.py` | writes one catalog file per row from `research/1442-campaign/manifest.json` |
| `run.sh`, `record.py` | one pinned attempt under `/usr/bin/time -v`, killed by its PID past 900 s; appends the reply, the peak RSS and the counters to a JSONL file |
| `count.sh`, `count8.sh` | the count: `--engine sig --stages` with and without `--pairs-team` at 8 workers, and at one worker (`count.sh` only) |
| `count_table.py` | the count's table; its docstring names the fourteen counters |
| `count.jsonl.gz`, `count-gate.jsonl.gz` | the count: four small rungs (24 attempts) and the three gate rows at 8 workers (12) |
| `count-table.md` | `count_table.py` over both |
| `guard.sh`, `guard_table.py` | the guards: `--engine adaptive` with and without `--pairs-team`, no stage clocks |
| `guard-w8.jsonl.gz`, `guard-w1.jsonl.gz`, `guard-probe.jsonl.gz` | the guards at 8 workers and at one, and the single pair that sized the read |
| `guard-table.md` | `guard_table.py` over the two guard files |

A record's `label` is its arm (`off`, or `on` for `--pairs-team`), `count` the counters (null
for a guard attempt), `reply` the `m34_matrix` reply.

## Reproduce

```sh
git switch --detach measured/1874-compaction-count      # or apply count-instrument.patch
export CARGO_TARGET_DIR=<empty dir> RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
cargo build --release --locked --features research-sigf4 -j16 \
    --example m34_matrix --example sig_f4_study --example m33_qualify
here=research/1874-pairs-team-compaction
python3 $here/gen_records.py "$PWD" $CARGO_TARGET_DIR/release/examples rows \
    'bilinear-7x7-s1@babybear' 'mq-dense-16-s16@m31' 'mq-dense-18-s18@m31' 'mq-dense-18-s18@gf31' \
    'mq-dense-20-s20@m31' 'mq-dense-20-s20@gf31' 'bilinear-4x12-s1@babybear'
bash $here/count.sh $CARGO_TARGET_DIR/release/examples/m34_matrix rows count.jsonl 2 \
    'mq-dense-16-s16@m31' 'mq-dense-18-s18@m31' 'mq-dense-18-s18@gf31' 'bilinear-7x7-s1@babybear'
bash $here/count8.sh $CARGO_TARGET_DIR/release/examples/m34_matrix rows count-gate.jsonl 2 \
    'mq-dense-20-s20@m31' 'mq-dense-20-s20@gf31' 'bilinear-4x12-s1@babybear'
python3 $here/count_table.py count.jsonl count-gate.jsonl
```

The guards are `guard.sh BIN rows OUT PAIRS WORKERS CPUS ROW...` with the binary of `50dce94c`
(or any later `main`: the switch is a flag), then `guard_table.py`.
