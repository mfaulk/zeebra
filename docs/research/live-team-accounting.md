# Live F4 stage accounting (#1953)

**Verdict:** pending. The counters are opt-in. The pinned share and overhead checks remain open.

**Measured at:** `26319445`, local macOS debug build, narrow shapes.
This is a functional check under development load. The
[M42 study](m42-t-team-idle-count.md) remains the reference for occupancy.

## Reading a reply

The caller partitions the solve into stages. A helper contributes one
seat from entry to exit. Each seat and each explicit wait contributes
only its overlap with a stage, even when a helper survives several stage
changes. For wall W, team size n, helper time S and waits Q, busy time
is W + S − Q and idle time is nW − busy. The [harness](../../tools/bench_team.py)
nets any overlapping caller join against the last occupied seat before
separating waiting and empty capacity. It compares busy plus spinning
with process CPU on each attempt. Descheduling, thread creation and
unmarked waits can move that ratio away from one.

The signature stages retain M42's names. Pair insertion now includes
the pair team's seats when it runs. Conventional F4 reports setup,
selection, criteria, symbolic preprocessing, matrix construction,
elimination, separate backward work where available, extraction, basis
updates, new pairs and interreduction. A fused pass stays in elimination.
The `f4_` prefix keeps those stages distinct on adaptive fallback.
Forced conventional replies have no dispatcher team decision, so the
harness uses the requested workers when `team` is null.

## Reproduce the smoke check

Set `CARGO_TARGET_DIR` outside the checkout. From the repository root run

```sh
set -e
D=research/1953-stage-accounting
bash tools/ci-research.sh research-team-idle
cargo build --locked --example m34_matrix --features research-team-idle,m34-narrow-shapes
python3 -B "$D/smoke.py" "$CARGO_TARGET_DIR/debug/examples/m34_matrix" > "$CARGO_TARGET_DIR/attempts.jsonl"
python3 -B tools/bench_team.py --check "$CARGO_TARGET_DIR/attempts.jsonl" > "$CARGO_TARGET_DIR/stages.jsonl"
```

The [driver](../../research/1953-stage-accounting/smoke.py) takes four
Mersenne31 inputs from the [MinRank smoke panel](../../research/1789-minrank/smoke.jsonl).
It checks one and eight workers on `sig`, `adaptive`, `f4` and `cap16`.
Each attempt runs once with the counters and once without. Both reduced
basis digests must match the archived Singular result. The last command
exits 1 on any CPU discrepancy beyond two percent. It still emits all
stage records.

## Development results

Across two passes, all 64 measured replies reconciled by stage and all
128 basis digests agreed with Singular. The CPU check flagged three
attempts in the first pass and nine in the second. The largest ratio,
22.27, came from an eight-worker adaptive attempt on
`minrank-sm-m5-n5-k4-r2-s1@m31`. It charged 1.532 thread-seconds to
spinning over 250 ms of wall while the process used only 72 ms of CPU.
In particular, the [claim loop](../../src/grobner/sigf4/claim.rs)
switches from spinning to yielding. For compatibility with M42 the
counter classifies that entire wait as spinning, even if the scheduler
runs another process. Reject the CPU comparison on such attempts.
The development passes overlapped other test workloads.

## Adoption gate

Repeat the six M42 cases with the full harness, first at eight workers
for shape, then pinned at 8, 16 and 32. Use the
[paired comparison](../guide/benchmarking.md)
to check the two percentage point share tolerance and the strict 0.5%
overhead threshold. Keep counters off for ordinary timing reads.
