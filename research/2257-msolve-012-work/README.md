# #2257: msolve 0.12.0's work in three arms

Per-round counts of msolve 0.12.0 (default and `--signature-f4 0`), msolve 0.11.0 and Zeebra on
the 16 rows of #1352. The note is
[`docs/research/msolve-012-work.md`](../../docs/research/msolve-012-work.md); the source reading
is [`msolve-implementation.md`](../../docs/research/msolve-implementation.md) §7.

- **Commit:** Zeebra `7249f332` (`main`), library unchanged.
- **msolve:** 0.12.0 at tag `v0.12.0` (commit `ee8e27aa`; the GitHub tag archive, SHA-256
  `7978575742e06ca64053cbe7c6f3e8afdab8a0b474560b0cde9fe89768a50375`) and 0.11.0 from the pinned
  tarball (SHA-256 `0f32011c…`).
- **Machine:** the bench host (Threadripper PRO 5995WX), one thread per run, twelve to fourteen
  runs side by side on CPUs 40–55, 2026-12-23. **Counts only**: no time and no memory figure is
  recorded, and every count is deterministic.
- **Build:** `cargo build --release --features research-work --example small_prime_work` and
  `cargo build --release --features research-sigf4 --example sig_f4_study`. Each msolve tree was
  configured with its autotools recipe (`./autogen.sh`, `./configure`, no `-march=native`, so
  msolve's SSE2 kernels) and then passed to `tools/external/msolve-count.py <tree> <copy>`.

## Files

| Path | What |
|---|---|
| `counts.py` | `run` takes the counts for one field's rows; `table` writes `tables.md` from the records |
| `records/<row>@<field>.json` | one record per row and field: Zeebra's batches, three msolve arms round by round, the two no-linear arms as totals, Zeebra's signature engine |
| `tables.md` | every table, generated; CI diffs it against the records |
| `fixtures/` | two 0.12.0 counting logs (a finished signature run and a hand-over), timings zeroed, for `test_counts.py` |
| `test_counts.py` | the log parser's tests |

## Reproduce

```bash
python3 tools/external/msolve-count.py <configured msolve-0.12.0 tree> <copy012>
python3 tools/external/msolve-count.py <configured msolve-0.11.0 tree> <copy011>
python3 research/2257-msolve-012-work/counts.py run \
    --example <target>/release/examples/small_prime_work \
    --sig-study <target>/release/examples/sig_f4_study \
    --m012 <copy012>/.libs/msolve --m011 <copy011>/.libs/msolve \
    --field gf32003 --row katsura-9
python3 research/2257-msolve-012-work/counts.py table | diff - research/2257-msolve-012-work/tables.md
```

`katsura-10` and `eco-11` are held out at `m31`, as in #1352. The Chandrasekhar-H rows have no
signature-engine count at `gf32003`: the catalog `sig_f4_study` reads holds them at 2³¹ − 1 only.
