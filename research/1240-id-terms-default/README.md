# #1240: id-backed signature-basis terms, the default decision

Evidence for [`docs/research/m37-id-terms-default.md`](../../docs/research/m37-id-terms-default.md).

## The gate, written before any read

`SigF4Options::id_terms` becomes the default if all of these hold:

1. **Time.** No row's median paired ratio, on ÷ off, is above 1.02 at 1 worker or at 16, read
   through the polynomial entry point and through `--column-basis`.
2. **Same work.** Every `reduced-basis-v1` digest is unchanged, and so is every work counter.
3. **Memory.** With `--column-basis` on both arms, the library's peak (`call_peak_rss_bytes`)
   falls by at least 20% on two of the three memory rows: Eco-13, Chandrasekhar-H 13, Katsura-12.

A pair above 1.02 is re-read once, with more rounds, before it counts as a miss: the read is
development mode on a shared host. A row that still misses gets one corrective change at most.

## Files

| File | What it is |
|---|---|
| `read.py` | `run`: the timed attempts. `counters`: the work counters. `tables`: the tables and the gate |
| `records/` | One JSON line per attempt |
| `tables.md` | `read.py tables` over the records |
