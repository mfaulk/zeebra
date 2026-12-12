# #1224: bilinear's serial pass, counted by signature bidegree

The finding is
[`docs/research/1224-bilinear-serial-pass-count.md`](../../docs/research/1224-bilinear-serial-pass-count.md).

**Measured at:** Zeebra `3760bc1f` (tag `measured/1224-serial-pass-count`), which is
`main` `d048561f` with the instrument. `m34_matrix` built in the worktree, in an empty target
directory, with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build -j16 --release --locked
--features research-pass-count --example m34_matrix`, rustc 1.99.1 (SHA-256 `1111aebcfe9e6225…`).
The stage reads are the same tree built with `--features research-sigf4`, in which the
instrument is compiled out. Both binaries were built from that tree before `rustfmt` rewrapped
one assertion in the instrument's test module.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores, 502 GB), 2026-12-12,
**unpinned, no reservation, beside five other sessions' builds** (load 15–46). A count is exact
and the same at every worker count above one. Every second here is a development figure.

| File | What |
|---|---|
| `table.py` | `table` and `summary` from `pass-count` lines |
| `counts/bilinear-KxL-wW.txt` | the `pass-count` lines of one attempt: `--engine adaptive --workers W --stages` with `ZEEBRA_PASS_COUNT_X=K`, one line per batch the serial pass reduced |
| `counts/bilinear-KxL-wW.reply.json` | that attempt's reply (route, digest, call) |
| `stages/bilinear-KxL-wW.json` | `--engine sig --workers W --stages` without the instrument: the stage clocks at 1 and 8 workers |
| `tables.md` | `table.py table` over the four 8-worker counts |

A `pass-count` line's `classes` are `[d_x, d_y, rows, promoted, elements, zeros, singular,
earlier, later, reducer, same, cross, reached_rows, reached]`; `promoted_components` and
`class_groups` are `[later, rows, promoted, classes]`. `later` is the pass's own
multiply-accumulates and `earlier` those of the team's pass before it.

## Reproduce

```sh
git checkout measured/1224-serial-pass-count
cargo build --release --locked --features research-pass-count --example m34_matrix --example sig_f4_study
for s in 5x5 6x6 7x7 4x12; do
  sig_f4_study --generate --engine f4 --field babybear --name bilinear-$s-s1 --input-only
done | tools/campaign_record.py --tool sig_f4_study > catalog.json
ZEEBRA_PASS_COUNT_X=7 m34_matrix --catalog catalog.json --id bilinear-7x7-s1@babybear \
    --engine adaptive --workers 8 --stages 2> bilinear-7x7-w8.txt
python3 research/1224-serial-pass-count/table.py table bilinear-7x7-w8.txt
```

`ZEEBRA_PASS_COUNT_X` is the size of the `x` block, the first `K` variables of `bilinear-KxL`.
The instrument was never merged; the tag is the only commit that carries it.
