# #2278: M45 package L, the matched 32-worker cells (comparand arms)

The note is [`docs/research/m45-l-matched-cells.md`](../../docs/research/m45-l-matched-cells.md).
This directory holds the comparand arms' queue as code (`plan.py`), the runner of the two lex
cells (`lex_arm.py`), the staged manifests (`jobs/`) and the records. Zeebra's arms run on the
final no-flag tree after #2277 and are not here.

**Comparands:** grobx 0.202.2 `4062aef6` through the scored driver of #2304 (SHA-256
`eba286ec…456d`); msolve 0.12.0 (`dd49faeb…242f`), which refuses all three fields.

**Runners:** `comparand_arm` (`comparand-arm-v3`, built at `559a2b7f`, SHA-256 `7256d4c4…548e`)
on the `T-GB` cell; `lex_arm.py` at `e1933dcf` (SHA-256 `63bfe971…60c5`) on the two cells that
need grobx's lex basis. All three are run from the pinned store (`tools/pinned_store.py`). Nothing
was built for this study.

**Machine and mode:** the bench host, `tools/bench-job` publication jobs on CPUs 8–39 (the
physical cores of CCDs 1–4), 32 workers, selected tier: a 13,920 s wall on the comparand's solve,
450 s of output grace, 256 GiB.

| Cell | Job | Row | Task | Arms |
|---|---|---|---|---|
| `point` | `0a5174d0cd38` | `pt-poseidon2-rf2-rp3-s0@goldilocks` (D = 16,807) | `T-PT1` | grobx lex, basis text kept |
| `bilinear` | `6e6aea9518de` | `bilinear-8x8-s1@goldilocks` | `T-GB` | grobx; msolve and msolve-f4 (typed refusals) |
| `feistel` | `64f3f752d8ce` | `feistel-mimc-r10@w59` | `T-GB-conv` | grobx lex, digest only |

## Why `lex_arm.py`

`comparand_arm` reads the grevlex basis of a `T-GB` row and refuses any other. M44 ran grobx's
lex request on Feistel-MiMC by handing the driver to `bench-job` directly; the job wall killed it
with no reply, which #2163's rule reads as unattributed. `lex_arm.py` is `tier_arm`'s rule for the
lex request: the request sets `announce_solve`, the supervisor reads the announcements at the
wall, kills a solve that has not returned (`timeout`, `solve_returned: false`) and gives one that
has the output grace. Under `order: lex` the driver's `solve_ns` is the whole lex computation. Its
record is `lex-arm-2278-v1`, with `comparand-arm-v3`'s outcome classes and field names.

```sh
python3 research/2278-matched-cells/lex_arm_test.py     # eight tests over stand-in drivers
```

The point cell's arm stops at the lex basis. A completion's reply is kept under the job's work
directory, and the point is then read from it with `tools/external/point_pipeline.py`'s extraction
and verifier; that step is outside the arm's clock and is reported apart.

## Regenerating the manifests

```sh
W=/buildcache/bench-jobs/work-2278; A="$(scripts/agent/zb-claim.sh id)"
L="$(tools/pinned_store.py get 63bfe971bd0c)"
python3 research/2278-matched-cells/plan.py cells
python3 research/2278-matched-cells/plan.py job point   --work $W --agent "$A" --commit e1933dcf2c1db772011e83e2c65398bfe288e16f --lex-arm "$L"
python3 research/2278-matched-cells/plan.py job feistel --work $W --agent "$A" --commit e1933dcf2c1db772011e83e2c65398bfe288e16f --lex-arm "$L"
python3 research/2278-matched-cells/plan.py job bilinear --work $W --agent "$A" --bin <dir holding sig_f4_study>
```

`bilinear` is `tools/campaign_manifest.py comparand-arms` with the mode set to `publication`. Its
record was regenerated with Z0's `sig_f4_study` (`7c194615`) and checked against the campaign
manifest's frozen identity; the two permutation rows are generated in Python.

## Capability probes (development runs, unreserved CPUs, 2026-12-24)

- msolve 0.12.0 on the Feistel-MiMC and bilinear inputs, with and without `-g 2`: `Warning:
  characteristic must be < 2^62`, exit 1. `comparand_arm --arm msolve` and `--arm msolve-f4` on all
  three records: `refused`, `characteristic<4611686018427387904`.
- The scored grobx driver `--parse-only` reads both lex requests (`grobx_order: lex`,
  `lex_route: auto`). Under a 20 s wall at four workers all three cells are `timeout` with
  `solve_returned: false`.

## Records

| File | Holds |
|---|---|
| `records/attempts.jsonl` | Each attempt's record as its runner printed it, with the job, attempt id, verdict and start and end times, and each job's stop record |
| `records/report-<job>.md` | `tools/bench-job report <job>` |
| `records/point-from-reply.json` | The point read from grobx's kept lex basis by `point_from_reply.py` (`point-from-reply-2278-v1`) |

Outcomes: grobx completes the point cell's lex basis (8,539.1 s) and the bilinear basis
(9,578.8 s) and is stopped at the wall on Feistel-MiMC r10 (`timeout`, solve not returned). The
bilinear job stopped at its aggregate wall before the two msolve cells, which are refusals and
were not resubmitted. The replies and work directories are under
`/buildcache/bench-jobs/work-2278/kept/` on the bench host and are not committed.

```sh
python3 research/2278-matched-cells/point_from_reply.py --reply <kept dir>/reply.json \
    --record <job inputs>/record.json --roots ~/.local/opt/zeebra-ext/bin/flint-primitives-driver
```
