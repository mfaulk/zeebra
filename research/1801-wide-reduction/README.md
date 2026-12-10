# #1801: reductions per product over 4-limb fields, and a 9-limb lane at matrix level

The note is [`docs/research/bn254-reduction-count.md`](../../docs/research/bn254-reduction-count.md).

**Measured at:** see the note's header. Every figure here is an unpinned development figure from
the bench host with other sessions building beside it.

| File | Commit | What |
|---|---|---|
| `count.jsonl.gz` | `edd9bf68` | The count and the unit costs, before the prototype existed: Katsura-9 and `mq-dense-12` over BN254 Fr and BLS12-381 Fr |
| `control.jsonl.gz` | `51fe45cd` | The same with the lane and the shape control, three arms rotating: the note's earlier read |
| `run.jsonl.gz` | `18a98271` | The same with the default route's call beside it. The note's figures are these |

One line per run of `wide_reduction_count <system> <field> --reps 3`. Durations are the sum over
batches of the best of three repetitions.

## Reproducing

```sh
cargo test --example wide_reduction_count
cargo build --release --example wide_reduction_count
for system in katsura-9 mq-dense-12; do
  for field in bn254 bls12-381; do
    "$CARGO_TARGET_DIR"/release/examples/wide_reduction_count "$system" "$field" --reps 3
  done
done
```

The counts are exact and repeat. The durations do not: read the ratios, which are taken between
arms of one process on the same batches.
