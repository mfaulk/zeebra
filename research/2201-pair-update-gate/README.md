# #2201: pinned re-read of the pair update after the lcm gate

The finding is [`docs/research/2201-pair-update-gate.md`](../../docs/research/2201-pair-update-gate.md).
`named` and `air` ran on 2026-12-17 06:08–07:17Z under a reservation of CCDs 1–4: 432 attempts, none
flagged, 0.80 h of child wall. `cyclic5` ran 18:25–18:34Z the same day: 108 attempts, none flagged;
its records are `records-cyclic5.jsonl.gz` and `tables-cyclic5.md`.

Three arms of `m34_matrix` on the rows and command line of [#2018](../2018-pair-update-guards/README.md),
so the cells pair with its tables:

| Arm | Commit | SHA-256 of `m34_matrix` |
|---|---|---|
| `before` | `2e0c4a201a2e4b7ebcbf6a791355c0f05d3ee9b6` (`measured/2018-before`) | `ad6799d9e2a89b75d2a672fcb3798dcc964147170f81a8b68f32364182e8705c` |
| `after` (#1936) | `1844c5e96b209694a89edc63941b2727fd537d73` (`measured/2018-after`) | `3a54e31490da662d365b059ad101f47c3aee02762b354c9533cbfd0e2b8c0442` |
| `fix` (#2201) | `65c9294dea8266474ff65ff2d6ee6c42a8df824b` (`measured/2201-fix-on-1936`) | `88d2d83dfa6c4f575f2ba1984a2f41747986ba68bafcad5d989608b268365744` |

`fix` is #1936's tree with only `src/grobner/pairs.rs` replaced by the change of PR #2241, so the
read varies nothing else; its unit tests are not updated. `before` and `after` reproduce #2018's
binaries byte for byte. Each was built from a `git archive` of its commit into an empty target
directory with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j16 --example m34_matrix`
(`fix` with `-j24`).

| Job | Id | Rows | Cells |
|---|---|---|--:|
| `named` | `b2f1a7df050a` | Cyclic-5, Cyclic-7, Katsura-7, Katsura-11 at 2³¹ − 1, forced conventional F4, 1 and 8 workers | 216 |
| `air` | `dfd69bc053e9` | AIR chains 1 and 2, 1 and 8 workers, the three arms and their `--stages` twins | 216 |
| `cyclic5` | `8c5116a5556e` | Cyclic-5 at 2³¹ − 1, 1 and 8 workers, `before` and `fix` only, 27 repetitions | 108 |

Publication mode, CPUs 8–39, 9 repetitions a cell unless noted, submitted attended. `plan.py` wraps
#2018's `plan.py`; `jobs/` holds the manifests as submitted. `tables.py extract` (#2018's) writes
`records.jsonl.gz`, and `tables.py tables` writes `tables.md`:

```sh
R=research/2201-pair-update-gate
python3 $R/tables.py extract /buildcache/bench-jobs/{b2f1a7df050a,dfd69bc053e9} --out $R/records.jsonl.gz
python3 $R/tables.py tables $R/records.jsonl.gz > $R/tables.md
``` The adoption rule is #2018's: no guard row
past 1.02× of `before`, and AIR chain 2's gain kept.
