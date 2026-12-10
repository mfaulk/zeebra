# #1798: the idle-time instrument's development read

The note is
[`docs/research/m42-t-idle-time-instrument.md`](../../docs/research/m42-t-idle-time-instrument.md).

**Measured at:** Zeebra `9b5317b0` (tag `measured/1798-team-idle`); see the note's header. An
unpinned development read beside other sessions' builds: it shows that the instrument reads
sensibly, and none of its figures is a timing record. The count on the workstation rows is #1806's and is not here.

| File | What |
|---|---|
| `table.py` | `collect` keeps the fields of `m34_matrix` replies that the tables read; `table` prints `tables.md`; `cost` prints `cost.md`. Tested by `tools/test/team-idle-table-test.py` |
| `records.jsonl` | One line per attempt, 18 in all: three small rungs at 8, 16 and 32 workers, twice each, `--engine sig --team-idle` |
| `tables.md` | What `table.py table records.jsonl` prints; CI's `research-team-idle` set held the two together until the instrument was retired with #1806 |
| `cost.jsonl` | The instrument's own cost, 36 attempts: dense MQ-13 at 8 and 32 workers, six attempts of each of three arms, interleaved with the arm order rotated. `off` is a build without the feature, `compiled` the feature built and not recording, `recording` with `--team-idle` |
| `cost.md` | What `table.py cost cost.jsonl` prints |

## Reproduce

```bash
T=/buildcache/cargo-target/zeebra-1798
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
CARGO_TARGET_DIR=$T/idle cargo build --release --locked --features research-team-idle \
    --example m34_matrix --example m33_qualify --example sig_f4_study
CARGO_TARGET_DIR=$T/plain cargo build --release --locked --features research-sigf4 \
    --example m34_matrix
rows="bilinear-7x7-s1@babybear mq-full-13-s0@babybear gamba-minrank_d_3_p_2_q_7_r_2-15"
tools/campaign_manifest.py catalog --bin $T/idle/release/examples --gamba <gamba examples> \
    $(printf -- '--row %s ' $rows) > catalog.json
flags=$(tools/campaign_manifest.py flags --tier discovery --engine sig | head -1)
for rep in 1 2; do for row in $rows; do for w in 8 16 32; do
    $T/idle/release/examples/m34_matrix --catalog catalog.json --id $row --workers $w $flags \
        --team-idle > $row.w$w.r$rep.json
done; done; done
python3 research/1798-team-idle/table.py collect *.json > records.jsonl
python3 research/1798-team-idle/table.py table records.jsonl
```

The cost read runs the same command on one row from both binaries, without `--team-idle` for
`off` and `compiled`, and labels each reply for `collect` as `arm=NAME:PATH`.
