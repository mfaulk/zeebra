# #2751: AIR chain heights 5–8, a model from heights 1–4 and the probes that check it

Reported in [`docs/research/2751-air-tall-chains.md`](../../docs/research/2751-air-tall-chains.md).

- **Commit:** Zeebra `b288d196` (tag `measured/2749-air-stage-attribution`). `memprobe/` is a
  scratch crate over that checkout (`zeebra = { path = ... }`, the checkout's `Cargo.lock`),
  built `--release` with thin LTO and 16 codegen units, rustc 1.95.0. SHA-256 `e948f2ecdd916687…`.
  It includes `examples/support/air_chain_system.rs` by path. It is not built by CI.
- **grobx:** 0.202.2 at `4062aef6` through #1909's probe, as in #2749.
- **Inputs:** the Plonky3 export at `0d803737` from `tests/fixtures/air/export.rs --poseidon2
  --chain-rows 8`; `air_chain DIR h` for the msolve-format inputs of heights 5–8 (`3b9b1a91…`,
  `2925006a…`, `81a134fc…`, `ef0edecb…`).
- **Machine:** Apple M4 Pro (48 GiB), macOS 15.7.3, unpinned, 2027-01-01. Development figures.

## Files

| File | What |
|---|---|
| `predictions.json` | `model.py`'s output, written from heights 1–4 before any probe above height 4 ran |
| `model.py` | The fits: per-stage power laws on #2749's stage clocks, exact count polynomials, memory fits. Reads `runs.jsonl` from #2749's records and the probe's heights 1–4 |
| `probes.jsonl.gz` | One line per probe run: height, workers, call, physical footprint before and at peak, counters, route. Heights 1–4 twice per worker count, heights 5–8 once |
| `grobx/h<h>-e<0\|1>-w<w>.txt.gz` | grobx's call report for heights 5–8: `e0` plain, `e1` default; `h8-e0-w8-r2`, `-r3` are the repeats of the slow cell |
| `check.py`, `tables.md` | The frozen predictions against the probes, as in the note's §2 and §3 |
| `memprobe/` | The probe's source: `memprobe DIR HEIGHT WORKERS` |
