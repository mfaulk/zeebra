# #1918: keeping the rows no promotion reaches, timed

The finding is [`docs/research/1918-keep-unreached.md`](../../docs/research/1918-keep-unreached.md).

**Measured at:** branch `aaa07a37` (tag `measured/1918-keep-unreached`) against `main` `e02d70a4`.
Both `m34_matrix` binaries built `cargo build --release --locked --features research-sigf4
--example m34_matrix` with `RUSTC_WRAPPER=""`, rustc 1.95.0, each in its own empty target
directory; `main`'s from `git archive e02d70a4`. The branch binary was built from the tree of
`aaa07a37` before `cargo fmt` ran on it.

**Machine and mode:** Apple M4 Pro laptop (14 cores, 48 GB), macOS, 2026-12-28. Unpinned, no
reservation, another agent's builds running at times. Every second here is a development figure.

| File | What |
|---|---|
| `drive.py` | the interleaved driver: per repetition, each row and team runs `main` then the branch, the order reversed on odd repetitions |
| `summ.py` | medians, per-pair ratio range and digest agreement from a JSONL |
| `timings.jsonl.gz`, `timings.md` | `main` against the branch with `--keep-unreached`, `--engine adaptive`; bilinear rows with `--no-ranked-on-bilinear` on both arms |
| `ranked.jsonl.gz`, `ranked.md` | the branch binary alone: the default route (ranked cascade, labelled `main`) against `--no-ranked-on-bilinear --keep-unreached` (labelled `branch`), 8 workers |
| `counts.txt` | `--engine sig --stages --keep-unreached` counters at 2, 4 and 8 workers (7×7 and 4×12 at 8 only, from the binary before the second commit, whose change is codegen alone) |

## Reproduce

```sh
B=$CARGO_TARGET_DIR/release/examples
( for n in bilinear-5x5-s1 bilinear-6x6-s1 bilinear-7x7-s1 bilinear-4x12-s1; do
    $B/sig_f4_study --generate --engine f4 --field babybear --name $n --input-only; done
  for n in katsura-11 cyclic-7 eco-13 eco-12; do
    $B/sig_f4_study --generate --engine f4 --field m31 --name $n --input-only; done
) | python3 tools/campaign_record.py --tool sig_f4_study > catalog.json
$B/m34_matrix --catalog catalog.json --id bilinear-7x7-s1@babybear --engine adaptive \
    --workers 8 --no-ranked-on-bilinear --keep-unreached
```

`sig_f4_study --generate` has no BabyBear Katsura, Cyclic or Eco, so the guard rows are at
2³¹ − 1 (`m31`). `drive.py` takes the plan as JSON, `[[id, workers, repetitions, [flags]], …]`,
and the paths of its two binaries at its top.
