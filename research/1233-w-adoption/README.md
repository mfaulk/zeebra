# #1233: M42 package W, the pinned adoption read

The finding is [`docs/research/m42-w-adoption.md`](../../docs/research/m42-w-adoption.md).

**Measured at:** Zeebra `49757a2ae30d95b3b1a4c54a4f17f839178e9d16` (`main` at `b0ee9d31` with
#1835's commit; `m34_matrix` SHA-256 `32336f7a…`) and Z0 `610eb940` (tag `measured/1804-z0`, its
frozen binary, SHA-256 `772262ed…`). The candidate was built from a `git archive` of its commit
in an empty target directory with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release
--locked --example m34_matrix -j24`.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
2026-12-10 UTC, `tools/bench-job` in **dev mode beside other sessions**, on CCDs 5–6 (the
record's `lane`) while package A's jobs held CCDs 1–4. A ratio is paired inside one job.

| File | What |
|---|---|
| `jobs/` | the manifests as submitted, named by job id: the sparse row at 1 and 8 workers, its nine-pair team diagnostic, Katsura-14 at 8 |
| `records.jsonl.gz`, `tables.md` | the read; `tables.md` is every cell with each arm over the Z0 binary on the conversion |
| `reread.jsonl.gz` | the re-read of 2026-12-12 (the note's §4): `d291ebe5` (#1835 on `main` at `17054353`), `main` at `fc1c40f5` and the Z0 binary, on CPUs 24–39; its five manifests are in `jobs/` (`f9edc54d8eb9`, `f9e3a0bc58f4`, `311d3b498bdd`, `ba5ab521d930`, `d18d74e91993`) |
| `preset-assertion-*.log` | #1835's preset test against the old preset (fails) and on the candidate (passes) |

Katsura-13's cells are in `research/1779-s-adoption/katsura-13.jsonl.gz`. The manifests were
derived and the records tabulated with `adoption_manifest.py` and `adoption_tables.py` in
`research/1805-r-adoption/`:

```sh
python3 research/1805-r-adoption/adoption_tables.py tables research/1233-w-adoption/records.jsonl.gz --baseline z0 --clock conversion_ns
```
