# #1424: the M37 panel

This is the panel of plan §5
([`MILESTONE-PRIME-FIELD-THROUGHPUT.md`](../../docs/MILESTONE-PRIME-FIELD-THROUGHPUT.md)), declared
by package A before any M37 read. [`panel.json`](panel.json) declares it. Nothing here is a
measurement: the directory holds a declaration, input digests and tests.

The catalog is built by M36's [`catalog.py`](../1333-m36-panel/catalog.py) with `--panel-dir`, and
is rebuilt rather than committed. Every record digest is in
[`catalog-digests.json`](catalog-digests.json).

```sh
C=research/1333-m36-panel/catalog.py
python3 $C --panel-dir research/1424-m37-panel build --qualify <m33_qualify> --out catalog.json
python3 $C --panel-dir research/1424-m37-panel rows      # the scoreboard rows, checked against the families
python3 research/1424-m37-panel/test_panel.py
```

`build` rewrites `catalog-digests.json`; `git diff` on it is the check that a rebuild is the same
catalog. `panel.json`'s `rows` is the scoreboard's panel shape
([`research/m37-scoreboard`](../m37-scoreboard/README.md)): `id`, `regime`, `lineage`, `bits`,
`split`, and `scored: false` on a reported row.

## Fields

| Label | Prime | Role |
|---|---|---|
| `w59` | 2⁶⁴ − 59 | scored, 64-bit |
| `wide64` | 2⁶⁴ − 353 | scored, 64-bit |
| `m31` | 2³¹ − 1 | scored, 31-bit; stored as a canonical residue |
| `babybear` | 2013265921 | scored, 31-bit; stored in Montgomery form |
| `koalabear` | 2130706433 | reported, not scored; takes BabyBear's Montgomery path |

Goldilocks is not in the M37 panel (plan §5). Every prime is above 46341, so grobx's default route
is probabilistic on every row.

## Families

The families, regimes, rungs and frontier rows are M36's, unchanged
([`research/1333-m36-panel`](../1333-m36-panel/README.md)): R1 Chandrasekhar-H 11–14, R2 Katsura
12–13 and Eco 12–14, R3 dense MQ 11–12, R4 Noon 9–10. MQ 13–14 and Noon 11 are frontier rows:
generated and digested, not on the scoreboard.

## Split (the rule fixed before any read)

- Every row at 2⁶⁴ − 353 is **untouched**, as in M36.
- At 2⁶⁴ − 59, Chandrasekhar-H 14, Katsura-13 and Eco-14 are **untouched**, as in M36. The other
  ten rows are development.
- Every row at BabyBear is **untouched**. This is the untouched 31-bit support the plan asks for.
- Every row at 2³¹ − 1 is **development**. M36 tuned on these rows, so they cannot confirm.
- Every row at KoalaBear is **development** and **reported, not scored**. It takes BabyBear's code
  path, so it is the development proxy for the untouched BabyBear rows.

Tuning touches development rows only. A row that both panels hold has the same split in each.

| | Development | Untouched |
|---|--:|--:|
| Scored, 64-bit (`w59`, `wide64`) | 10 | 16 |
| Scored, 31-bit (`m31`, `babybear`) | 13 | 13 |
| Reported (`koalabear`) | 13 | 0 |

That is 65 scoreboard rows, 52 of them scored. Every regime has development and untouched scored
rows at each width. The catalog has 80 records: the 65 rows and 15 frontier records.

## Agreement with M36's catalog

The 48 records this catalog shares with M36's (every row and frontier row at `w59`, `wide64` and
`m31`) have M36's `normalized_input_digest`; `test_panel.py` holds the two digest files to that.
Their `lineage.panel` label differs, which the digest does not read.

`catalog.py counts`, `reference` and `grobx` still refuse an untouched row.
