# #2147: signature-safe pivot groups in the serial pass

The finding is
[`docs/research/2147-signature-pivot-groups.md`](../../docs/research/2147-signature-pivot-groups.md).

**Measured at:** Zeebra `874d8ad7` (tag `measured/2147-pivot-groups`), which is `main` `b7ed49be`
with the instrument. `m34_matrix` and `sig_f4_study` built in the worktree, in an empty target
directory, with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build -j16 --release --locked
--features research-pivot-groups --example m34_matrix --example sig_f4_study`. The binaries were
built from that tree a minute before `cargo fmt` rewrapped the instrument's source; the tagged
commit is the formatted one.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores, 502 GB), 2026-12-15,
**unpinned, no reservation, beside other sessions' builds**. Every count is exact and does not
depend on the field or the team; every second is a development figure.

| File | What |
|---|---|
| `table.py` | `batches`, `claims` and `summary` tables from the lines below |
| `counts/bilinear-KxL-FIELD-wW.txt` | standard error of one `--engine adaptive --workers W --stages` call with `ZEEBRA_PIVOT_GROUPS_X=K`: a `pivot-groups-claim` line per batch the cascade took, a `pivot-groups` line per batch the serial pass reduced |
| `counts/bilinear-KxL-FIELD-wW.reply.json` | that call's reply (route, digest) |
| `tables.md` | `table.py` over every count |

A `pivot-groups` line holds the pass in products: `serial` (one thread), `oracle` (the span of
the realized dependency graph), `cascade_inf` and `cascade` `[workers, makespan, idle]` (the
dynamic-rank cascade), `prefix` (products before a row first needs a row of the batch), `depth`
and `groups` (products of rows by the size of their depth group: 1, 2–7, 8–31, 32–255, 256+), and
the same for the dominant signature bidegree class alone (`dominant_*`; a dependency outside the
class is taken as met).

## Reproduce

```sh
git checkout measured/2147-pivot-groups
cargo build --release --locked --features research-pivot-groups --example m34_matrix --example sig_f4_study
for f in babybear goldilocks; do for s in 5x5 6x6 7x7 4x12 8x8; do
  sig_f4_study --generate --engine f4 --field $f --name bilinear-$s-s1 --input-only
done; done | tools/campaign_record.py --tool sig_f4_study > catalog.json
ZEEBRA_PIVOT_GROUPS_X=7 m34_matrix --catalog catalog.json --id bilinear-7x7-s1@babybear \
    --engine adaptive --workers 8 --stages 2> bilinear-7x7-babybear-w8.txt
python3 research/2147-pivot-groups/table.py summary bilinear-7x7-babybear-w8.txt
```

The 8×8 count ran with `--workers 16 --wall-s 7200 --memory-ceiling 64G --live-budget-mb 48000`;
under the harness's default limits it stops in its degree-10 batch. It took 52 minutes.

The instrument is not on `main`; the tag is the only commit that carries it.
