# #1653: the round table and the lookup traces

The note is [`docs/research/1653-round-table.md`](../../docs/research/1653-round-table.md).

The note's header names the commit. `counts.md` is counts; the note's §5 timings are development
reads and no gate's. §8 is the gate read, and it fails on the reader clause. §9 is the one
corrective iteration, which passes; its reader clause reads the one-worker dispatch and not a
lone reader, as §9 says.

| File | What |
|---|---|
| `screen.py` | `capture` writes the five kernel rows' lookup traces, `manifest` writes the `bench-job` manifest of #1652's screen, `verdict` reads a finished screen under the gate |
| `traces.sha256` | What `capture` printed: each trace's basis, size and SHA-256. The traces are not committed (26 to 116 MB each, 275 MB together); the capture is deterministic, and two processes wrote identical files |
| `counts.md` | What `table_screen --counts-only` printed for the five traces, as the note quotes it |
| `screen.jsonl` | The gate read (#1652 step 1, note §8): `bench-job` `b2b3c5c65cc3`, one `table-screen-v1` reply line a process, five clean and none flagged. `screen.py verdict --lines` wants one file a process; split it by line to re-read the verdict |
| `screen-manifest.json`, `screen-report.md` | That job's manifest as submitted and `bench-job report`'s provenance for it |
| `screen-dispatch.jsonl`, `screen-dispatch-manifest.json`, `screen-dispatch-report.md` | The same three for the corrective iteration (note §9): `bench-job` `d796206fcdd4` at `3fed41c7`, where `rounds@1` takes the shipped lookups |

## The instruments

- `sigf4::table_trace` (feature `research-table-trace`): the monomial table records its own
  lookup stream, inside `table_trace::record` or, for a binary nobody changed, to the file
  `ZEEBRA_TABLE_TRACE` names. The format is in `TableTrace::to_bytes`.
- `sigf4::table_rounds` (feature `research-table-rounds`): the readers, the merge and the replay.
- `examples/table_screen.rs`: the replay as a process, one JSON line (`table-screen-v1`) a run.

```sh
cargo test --features research-table-trace --lib grobner::sigf4::table
cargo test --features research-table-rounds --example table_screen
```

## Reproducing

The catalog is M37's panel, rebuilt, not committed
([`research/1424-m37-panel`](../1424-m37-panel/README.md)).

```sh
export CARGO_TARGET_DIR=<private target> RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
E=$CARGO_TARGET_DIR/release/examples

# The traces. The capture build takes a lock a lookup and is never timed.
cargo build --release --locked -j24 --features research-table-trace,m34-narrow-shapes \
  --example m34_matrix --example m33_qualify
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify $E/m33_qualify --out catalog.json
cp $E/m34_matrix m34_trace
python3 research/1653-table-rounds/screen.py capture --matrix ./m34_trace --catalog catalog.json \
  --out traces --check                              # about a minute; compares with traces.sha256

# The screen binary: the round table without the recorder.
cargo build --release --locked -j24 --features research-table-rounds --example table_screen

# The counts, on any machine.
T=traces
$E/table_screen --counts-only --traces \
  $T/eco-13.tabletrace,$T/katsura-13.tabletrace,$T/gen-chandrasekhar-h-13.tabletrace,$T/mq-full-12-s0.tabletrace,$T/noon-9.tabletrace

# A look outside the queue, on eight CPUs off the measurement cores:
taskset -c 40-47 $E/table_screen --traces $T/eco-13.tabletrace --workers 1,8
```

## The screen (#1652 step 1, bench host)

Build `table_screen` from a `git archive` of the commit in an empty target directory, as above,
then:

```sh
python3 research/1653-table-rounds/screen.py manifest --binary $E/table_screen \
  --commit $(git rev-parse HEAD) --agent "$(scripts/agent/zb-claim.sh id)" --traces traces \
  > manifest.json
tools/bench-job submit --unattended manifest.json
python3 research/1653-table-rounds/screen.py verdict <job directory> --save screen.jsonl
```

One process reads the five traces at 1 and 8 workers, five rounds an arm, pinned to eight CPUs;
the job is five processes of about a minute and a half each, so under ten minutes once it has
the host. `verdict` states the gate as it reads it and prints `VERDICT: pass` or `fail`.

The screen replays products, lookups, the merge, the column sort and the renumbering. It does
not replay the reducer searches, which read the engine's basis; they are #1652 step 2's to time.
