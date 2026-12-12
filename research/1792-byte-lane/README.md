# #1792: the byte lane at matrix level

Reported in [`docs/research/1792-byte-lane.md`](../../docs/research/1792-byte-lane.md).

- **Commit:** Zeebra `1fd49589`. `lane_matrix_gate` and `sig_f4_study` were built with
  `--release --features research-sigf4`, thin LTO and 16 codegen units, rustc 1.95.0, into a
  scratch target. The dense read (`read-dense.jsonl.gz`) ran on an earlier build of the same
  kernel. Its gate took every threshold as an argument, printed no `initial_nonzeros`, and had no
  11-variable shape. The control and held-out reads ran on the committed gate.
- **Machine:** Apple M4 Pro, macOS 15.7.3, unpinned, on 2026-12-12. Development figures.
- **Captures:** `captures.json` lists the 55 `.zmat` archives with their SHA-256 and size. They
  are not committed (2.4 GB); the commands regenerate them. The four MQ-18 and MQ-20 archives are
  byte-identical to #1033's (`research/1033-dense-rebaseline/captures.json`).

## Files

| File | What |
|---|---|
| `read-dense.jsonl.gz` | MQ-18 and MQ-20 batches 2 and 3. Arms `lane` at 25% and 10%, `byte` at 25%, `byte16` at 25% and 10%; three repetitions, arm order rotated |
| `read-controls.jsonl.gz` | Every batch of `mq-random-10-s10` and `mq-random-11-s11`. Arms `lane` (25%), `byte16` (its policy, 10%), `byte16` at 25%; three repetitions, rotated |
| `read-held.jsonl.gz` | The same arms on every batch of `mq-random-11-s12`, `mq-dense-15-s15` and `katsura-11`, read after the rule's threshold was fixed |
| `batches.jsonl.gz` | One `byte` run per control and dense batch, for `initial_nonzeros` |
| `rule.py` | Per-row totals for each arm and for the pair-share rule: `python3 rule.py 0.075 read-*.jsonl.gz` |

Each line of a read is `{"rep": n, "result": <lane_matrix_gate's JSON>}`.
