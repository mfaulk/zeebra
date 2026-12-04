# #1351: the scored small-prime panel against msolve and Singular

The declaration is [`docs/research/small-prime-panel.md`](../../docs/research/small-prime-panel.md).
Nothing in this directory is a measurement: it holds the declared panel, its digests, the split,
the development counts that chose the rungs, and the tooling the bench host runs.

| File | What |
|---|---|
| `panel.json` | the fields, families, split rule, tasks, arms, limits and score cells; `rows` is the scoreboard shape (`catalog.py rows --write` regenerates it) |
| `catalog-digests.json` | every record's `normalized_input_digest` and the catalog's SHA-256, written by `catalog.py build` |
| `split-s5-field.json` | the `corpus-split-v1` assignments: every row at 2³⁰ + 3 and at 40009 (#1588) evaluation, every other development |
| `counts.json` | the development counts at GF(32003): sizes, degrees, Bézout bound, Krull dimension and quotient dimension D |
| `input-digests.json` | the SHA-256 of every input file `panel.py inputs` writes, per row |
| `panel.py` | `counts`, `lineage`, `inputs`, `manifest`, `extract`, `scores`, `smoke` |
| `test_panel.py` | the declaration, the honest rows, the answer digests across engines, the score arithmetic and the manifests |

```sh
Q=<m33_qualify built with --features external-runners>
python3 research/1333-m36-panel/catalog.py --panel-dir research/1351-small-prime-panel build --qualify $Q --out catalog.json
python3 research/1351-small-prime-panel/panel.py lineage --catalog catalog.json
python3 research/1351-small-prime-panel/panel.py inputs --catalog catalog.json --out inputs
python3 research/1351-small-prime-panel/test_panel.py
```

`build` and `inputs` rewrite `catalog-digests.json` and `input-digests.json`; `git diff` on them is
the check that a rebuild is the declared panel. `counts` reads GF(32003) only, a development field,
and `smoke` runs tiny rows that are not in the panel. Nothing here reads an untouched row before
the bench host's baseline.

## Answers

Each task's answer is digested so that engines printing the same answer differently agree:

- **T1** `reduced-basis-v1` (`m34_public_corpus.basis_digest`): each element monic at its grevlex
  leading term, sorted.
- **T2** `eliminant-v1`: the eliminant made monic, coefficients constant first. msolve's comes from
  the first polynomial of its rational parametrization, and only when the output keeps the
  variables in order and parametrizes by the last one.
- **T3** `points-v1`: the sorted set of points, residues in `[0, p)`.

Singular exits 0 after a script error, so a Singular answer needs its `END` marker and no `? `
error line.
