# The frozen permutation catalog (#2532)

One `corpus-instance-v1` record per permutation row of
[`research/1442-campaign/manifest.json`](../manifest.json): the 39 rows of source kind
`permutation` (#1731) and the 24 of kind `permutation-slice` (#2478), under their row ids. The
rows are data here, the way `src/grobner/f4/test-data/anemoi17-cico-n5-fcico.system` is: a
polynomial system with no cipher implementation beside it.

Nothing in this repository rebuilds a row. `tools/campaign_manifest.py check` reads each record
and refuses a row whose digest is not the manifest's frozen identity, and the campaign tools
(`tools/campaign_manifest.py`, `tools/external/point_pipeline.py`) read these records in place of
the generators that wrote them. The generators, their verifier, their tests and their fixtures
moved to the repository that owns the models (#2533), which names the last commit that carried
them here.

## Provenance

Every record carries

- `generator.revision`, the commit of the generator that wrote the row, and
- `generator_digests`, the SHA-256 of each generator source file at that commit
  (`tools/permutation_models.py`, and `tools/permutation_corpus.py` or
  `tools/permutation_slice_corpus.py`).

The rows were frozen at Zeebra `0fa7db16` with

```sh
tools/campaign_manifest.py freeze-catalog --revision 0fa7db16
```

which runs each generator's own `catalog` command at that revision, checks the record against the
manifest's frozen identity, stamps the digests, and validates the record. The command itself left
the repository with the generators (#2533). A repository that holds the generator sources
verbatim reproduces any record byte for byte, and the digests prove it holds the exact code;
`tools/corpus_lineage.py`, which the generators import, is public here at the named revision.

The row ids are keys in committed records, so they are kept as they are: the catalog offers no
neutral aliases, and renaming ids in historical records is out of scope (#2532).
