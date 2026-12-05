# #1576: the symbolic-split instrument before and after its row build was fixed

The note is [`docs/research/split-instrument-per-row-vector.md`](../../docs/research/split-instrument-per-row-vector.md).

`read.py BEFORE AFTER [--reps N] [--field wide64] [--id-terms] ROW ...` reads generated rows with
two `sig_f4_study` binaries, alternating, and prints the instrument's counts, its symbolic total
and each part's share. It stops if the two builds differ in a basis digest or a count.

```sh
cargo build --release --features research-sigf4-split,research-sigf4-usage --example sig_f4_study
python3 research/1576-split-instrument/read.py <before>/sig_f4_study <after>/sig_f4_study \
    noon-9 katsura-12 eco-13 mq-random-11-s0
python3 research/1576-split-instrument/read.py <before>/sig_f4_study <after>/sig_f4_study \
    --id-terms noon-9 katsura-12 eco-13 mq-random-11-s0
```

Before is `9ec3a06b`, after `8ac3dc79` (tag `measured/1576-split-instrument`).
