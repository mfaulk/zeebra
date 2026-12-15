# Signature matrix inputs (#1952)

Use the [capture and replay commands](../../docs/guide/f4-matrix-files.md#signature-claim-matrices).
These are input recipes. The two MQ-20 sizes refer to degrees 5 and 6
on each field. Confirm the printed degree before a timing comparison.
The largest captures belong on the bench host.

| Case | Field | Input | Batch |
|---|---|---|---|
| mq20-31 | GF(31) | planted dense MQ-20 | 4, 5 |
| mq20-m31 | Mersenne31 | planted dense MQ-20 | 4, 5 |
| minrank | GF(32003) | gamba MinRank d=3, p=2, q=8, r=2 | 9 |
| mq12 | BabyBear | planted dense MQ-12 | 3 |
| mq14 | BabyBear | planted dense MQ-14 | 3 |
| katsura12 | BabyBear | benchmark_systems::katsura | 4 |
| eco13 | BabyBear | benchmark_systems::eco | 4 |

All runs use grevlex in generator order. MQ uses `dense_mq_instance`
with seed N, 2N equations and planted=true, matching #1787 on MQ-20.
For MinRank set `ZEEBRA_MINRANK` to
`minrank_d_3_p_2_q_8_r_2-15.txt` from the
[fixture source](../../docs/research/minrank-fixtures.md).
The driver checks the #1787 SHA-256 before parsing.

The acceptance test is a replay time within 5% of the recorded claim
time on each pinned batch, after exact row verification. Compare the
same band setting and worker count. A single laptop run does not
establish that result. Keep generated files out of version control.

## Local verification

The [pins](pins.txt) cover the four BabyBear batches above and two
smaller MQ-20 controls (batch 2, degree 3 on each lane). Captured at
`22fb994f9f30fa3569ccb334506b72e2c949df77` on 2026-12-14 UTC, Apple M4 Pro,
macOS 15.7.3 arm64, rustc 1.95.0, release with LTO off, one worker.
See the [guide](../../docs/guide/f4-matrix-files.md#signature-claim-matrices)
for the clock boundaries and file layout.

```sh
CARGO_PROFILE_RELEASE_LTO=false cargo build --release --locked --example signature_matrix
python3 -B research/1952-signature-matrix/check.py "${CARGO_TARGET_DIR:-target}/release/examples/signature_matrix"
```

Each pin gives the case, one-based batch and SHA-256 of the entire
versioned file except the final 12 bytes (elapsed seconds and nanoseconds).
The checker regenerates one matrix at a time, verifies the fingerprint,
then compares both the recorded schedule and single-row claims against
the captured answers. It fails unless each replay's `replayed` pivot and
output digests equal the capture's, and prints one `match` line per pin.
Use `--case mq12` to limit the check.

At `1fc24769` on 2026-12-15 UTC the checker passed all six pins on the
Linux x86_64 bench host (rustc 1.99.1, release, one worker): every file
fingerprint equalled the macOS arm64 pin, so capture is deterministic
across machines, and both replay modes reproduced the captured pivots
and output on the GF(31) and 2^31 - 1 lanes alike. MinRank and
degree-5/6 MQ-20 still need bench-host fingerprints.

The [laptop timing note](../../docs/research/signature-matrix-replay.md)
reports five consecutive checker invocations on the observer version
`3da14cbe79630d6d6be0ca27d291ae3b6a7f537c` with the same build settings
after the local test jobs stopped. Their concatenated standard output is
`laptop.txt.gz`. Run `python3 -B research/1952-signature-matrix/summarize.py`
to reproduce the table.
