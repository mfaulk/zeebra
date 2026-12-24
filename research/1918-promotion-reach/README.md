# #1918, first step: what a promotion reaches in an abandoned batch

The note is
[`docs/research/1918-promotion-reach.md`](../../docs/research/1918-promotion-reach.md).

**Measured at:** `6339228e` (tag `measured/1918-promotion-reach`). Counts only: nothing here is a
time or a memory figure.

Apple M4 Pro laptop, macOS 15.7.3, rustc 1.95.0, the crate's `release` profile,
`--features research-promotion-reach`. The machine was shared and loaded, which a count does not
see.

| File | What |
|---|---|
| `records.jsonl.gz` | The lines of ten runs of `signature_promotion_reach <KxL> --workers W`, in the order run: 5x5 and 6x6 at 8, 2 and 4 workers, then 7x7 and 4x12 at 8 and 4. One line per batch the parallel cascade gave up, then one for the run |
| `table.py` | Prints `tables.md` from the records, and asserts the identities a record holds by construction |
| `tables.md` | What `table.py records.jsonl.gz` prints; CI's `default` research set holds the two together |

## Rows

`KxL` is `bilinear-KxL-s1@babybear`, #1034's census row as `sig_f4_study --generate` builds it:
`benchmark_systems::bilinear` with `K` variables in the `x` block, `K + L` affine equations, full
support, no perturbation, a planted point, seed 1, over BabyBear. The run is the default graded
route, `F4Options::recommended()` on `W` threads; the instrument refuses a row that route does not
send to the signature engine.

## A batch record

Every count of products is of the serial pass alone (`later` in `Engine::eliminate`'s loop), and
the products of a set of targets are given with the promoted rows' added. The definitions are in
the note, §2, and in `src/grobner/sigf4/promotion_reach.rs`.

| Field | What |
|---|---|
| `batch`, `degree`, `team`, `columns`, `reducers`, `targets` | The batch: its number in the run, its signature degree, its team, and its matrix |
| `promoted`, `promoted_elements` | Rows the redo promoted, and those that ended as elements |
| `pass_products` | The pass's products on the batch |
| `replay_mismatches` | Targets whose cascade row the one-thread replay of the cascade did not reproduce |
| `reached_targets`, `reached_products` | #1224's reached set |
| `changed_targets`, `changed_products` | Targets whose redo row is not their cascade row |
| `changed_unreached`, `reached_unchanged` | Changed targets the redo did not reach (the premise fails for each); reached targets that did not change |
| `depth`, `waves` | The promotion depth, and per wave from 1: promoted rows, promoted elements, reached targets, products |
| `triggers` | Promoted rows by trigger: an unreached target, a reached target, a promoted row |
| `foreseen_promoted`, `foreseen_promoted_right` | Promoted rows the cascade's outcomes show, and those the redo promoted with the same end |
| `foreseen_targets`, `foreseen_products` | The reached set as foreseen |
| `escaped`, `escaped_products`, `escaped_changed`, `escapes`, `first_escapes` | Reached targets not foreseen; by reason (`unforeseen_promotion`, `moved_promotion`, `moved_target`, `inherited`, `other`); the first eight |
| `over_reach`, `over_reach_products` | Foreseen targets not reached |
| `frontier_targets`, `frontier_products`, `frontier_misses` | The frontier, and changed targets outside it |
| `prefix_targets`, `prefix_products` | Targets before the first promoted row that ends as an element |

## Reproducing

```sh
cargo test --features research-promotion-reach --lib grobner::sigf4::promotion_reach
cargo test --features research-promotion-reach --example signature_promotion_reach
cargo build --release --features research-promotion-reach --example signature_promotion_reach
for shape in 5x5 6x6; do
  for workers in 8 2 4; do
    "$CARGO_TARGET_DIR"/release/examples/signature_promotion_reach "$shape" --workers "$workers"
  done
done
for shape in 7x7 4x12; do
  for workers in 8 4; do
    "$CARGO_TARGET_DIR"/release/examples/signature_promotion_reach "$shape" --workers "$workers"
  done
done
```

The counts repeat exactly and do not depend on the worker count: `tables.md` holds each row's
runs against one another. As a guide to whoever runs them, and not a figure of record: with the
instrument compiled in, 7x7 and 4x12 take a minute or two each at 8 workers and hold a few
gigabytes, and 5x5 and 6x6 take seconds.
