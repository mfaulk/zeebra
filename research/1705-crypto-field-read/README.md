# #1705: the cryptographic-field read against grobx 0.202.1

The deciding read #1189 left open: its structured rows at BabyBear, KoalaBear, Mersenne31 and
Goldilocks, in publication mode, against grobx 0.202.1's default and `exact_reduction` routes.
The finding is [`docs/research/crypto-field-read.md`](../../docs/research/crypto-field-read.md).

**Binaries:** M40's, by verified hash, so the ratios sit beside the README chart's. Zeebra is F,
`420b39ee` (tag `measured/1657-f`, `m34_matrix` sha256 `8450f544…`, `--engine adaptive`); grobx
0.202.1 is M40 package A's driver (sha256 `9d23bd71…`). **Inputs:** #1189's catalog, rebuilt by
`../1189-ao-field-panel/catalog.py build`, SHA-256 `fe3a480f…` as declared.

| File | What |
|---|---|
| `manifest.py` | writes each instance's one-record catalog, the four grobx requests, and the job manifest |
| `tables.py` | `extract JOB_DIR records.jsonl.gz`, then `tables records.jsonl.gz > tables.md` |
| `records.jsonl.gz` | one line per attempt of job `c9816dcd1a71` |
| `tables.md` | the tables, generated |
| `comparands.py` | the msolve and Singular job: `manifest`, `extract`, `tables` |
| `comparand-records.jsonl.gz` | one line per attempt of job `97afbc9f8db2` |
| `comparand-tables.md` | its tables, generated |

## Job

`c9816dcd1a71`, submitted 2026-12-07 unattended: 28 instances (7 rows × 4 fields), Zeebra at 1, 8
and 16 workers, grobx `exact_reduction` and default at 1 and 8 threads, 3 repetitions, 300 s
wall, CPUs 8–23 of the reserved bench host.

```sh
W=/buildcache/cargo-target/zeebra-1705
python3 research/1189-ao-field-panel/catalog.py build --qualify <m33_qualify> --out $W/catalog.json
python3 research/1705-crypto-field-read/manifest.py --catalog $W/catalog.json --inputs $W/inputs \
  --zeebra <M40 F m34_matrix> --grobx <M40 grobx-driver> --agent "$(scripts/agent/zb-claim.sh id)" \
  > $W/manifest.json
tools/bench-job submit --unattended $W/manifest.json
```

## Second job: msolve and Singular

`97afbc9f8db2`, submitted 2026-12-07 unattended: #1351's task T1 (exact reduced basis) on the 21
rows at BabyBear, KoalaBear and Mersenne31. M40 I's `zeebra` command line (`--engine adaptive`)
and msolve 0.11.0 (`-l 2`) at 1 and 8 threads, Singular 4.4.1 `std` at 1, 3 repetitions.
`comparands.py` writes it, reusing #1351's inputs, command lines and answer digests:

```sh
python3 research/1705-crypto-field-read/comparands.py manifest --catalog $W/catalog.json \
  --inputs $W/comparand-inputs --cli <M40 I zeebra> --msolve <msolve 0.11.0> \
  --singular /usr/bin/Singular --agent "$(scripts/agent/zb-claim.sh id)" > $W/comparands.json
tools/bench-job submit --unattended $W/comparands.json
```
