# Challenge campaign manifest (#1442, for #1441)

`manifest.json` names every row of the campaign's family issues, with its frozen identity, role,
task contract and first tier. It holds no result. `tools/campaign_manifest.py` validates it and
builds the `m34_matrix --catalog` file; `docs/guide/benchmarking.md`, *The challenge campaign's
manifest and tiers*, has the commands.

- **Identity** is what #1441 asks of every row: characteristic, order, variable and equation counts,
  degree profile, whether a field equation is present, and the normalized input digest. `catalog`
  refuses a row that regenerates differently.
- **Roles:** `smoke` (a small row per family for the end-to-end check), `control`, `initial`,
  `next`, `stretch`, `separate` (MinRank's `d = 3` target), and `quoted`. A `quoted` row is an M36 or
  M37 panel size: the campaign cites its record and does not run it, so it has no tier. #1452's
  Katsura-13 is a `control` for the conversion and not a basis read.
- **Tiers:** `default`, `discovery` and `selected` are a row's first tier. `selected-384` (#1729)
  is a retry tier: one re-attempt of a rung that stopped on `selected`'s 256 GiB ceiling alone,
  recorded under its own name. No row names it.
- **The second-field and fresh-seed rows** that depend on which rung completes are not here. Add them
  with `catalog --freeze` once that is known. `katsura-14@m31` is here because #1444 fixes it
  before any run.
- **M41's rows** (#1731) carry a `split`, `development` or `confirmation`: by field for MQ and
  bilinear (2^31 - 1 and 2^64 - 59 develop, BabyBear and Goldilocks confirm), by seed at GF(31) and
  GF(2), and by seed or round parity for the permutation models. The `-31` MinRank rows are the
  `-15` fixtures over a second prime and confirm them. Rows from before M41 name no split.
- **The permutation rows** (`"kind": "permutation"`) and the permutation-slice rows
  (`"kind": "permutation-slice"`, #2478) are frozen data (#2532): one `corpus-instance-v1` record
  per row in [`catalog/`](catalog/), checked by `check` against the manifest's frozen identity.
  Nothing rebuilds a row here; each record names the commit of the generator that wrote it and
  carries the digests of its generator sources. The generators moved out of this repository with
  the model implementations (#2533); each record's `generator.parameters.frontier` names the best
  published attack the row sits below.
- **A `T-PT1` permutation row may have no base-field point** (#1827). The rows are CICO slices,
  not planted, so a seed's variety can have no point over its field (probability about 1/e).
  Such a row stays here under its id, marked `"base_field_point": false`, and is scored
  `no-base-field-point`, the time to decide; it enters no point-time figure. The P row of that
  shape is then the next seed with a point, s2, then s3, …, never s1, which is the confirmation
  seed, and it names the row it `"replaces"`. The choice reads existence only
  (`docs/MILESTONE-SOLVING-AT-SCALE.md` §5); `check` enforces the shape of the rule.
  `pt-poseidon2-rf2-rp2-s0@koalabear` has none and s6 replaces it
  (`docs/research/koalabear-point-seeds.md`, moved out in #2534).
- **The #1451 MinRank rows** are public gamba fixtures under GPL-3.0. The manifest holds their revision,
  SHA-256 and digest, not their equations. Their parameters are the file name's;
  `docs/research/minrank-fixtures.md` says what they mean (#1451).
- **The #1789 planted MinRank rows** use `minrank-pencil`. The id encodes the modelling,
  shape, seed and field. The generator writes all three presentations with the same
  formulation id per pencil and `check` keeps them on one split. See the
  [discovery ladder](../../docs/research/minrank-modellings.md#discovery-ladder-1789).
- **The smoke job** ran on the bench host on 2026-12-12: the eleven original smoke rows through
  `bench-job` in dev mode, 70 of 70 attempts complete with one digest per row. The record is
  [`smoke/`](smoke/README.md).
