# #2278: M45 package L, the matched 32-worker cells

The note is [`docs/research/m45-l-matched-cells.md`](../../docs/research/m45-l-matched-cells.md).
This directory holds the comparand arms' queue as code (`plan.py`), the runner of the two lex
cells (`lex_arm.py`), Zeebra's arms and the returned-hours cells (`zplan.py`), the checks of
Zeebra's answers (`feistel_check.py`, `point_check.py`), the manifests as submitted (`jobs/`) and
the records.

**Zeebra:** `m34_matrix` at `1d0cf1e0` (the final tree of #2277, tag `measured/m45-final-tree`),
SHA-256 `3ae82ea4…2101`, `--release`, built by `research/2277-combined/build.sh` and run from the
pinned store. No switch is passed.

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

## Zeebra's arms and the returned hours

`zplan.py` writes one publication manifest a job. A Zeebra arm is `m34_matrix --engine adaptive`
with the selected tier's flags (`campaign_manifest.py flags`): `--task gb --stages --heartbeat
--memory-ceiling` on a basis row (M44 F's command line), `--task lex --stages --heartbeat` on the
converting row (M43 F's) and `--task point --stages` on the point row (#2276's), which takes the
default `orchestrated` point route. Every cell reads the record file its comparand arm read, from
the pinned store by SHA-256; the MQ-16 records are M43 F's.

| Job | Id | Row | Attempts | Session |
|---|---|---|--:|---|
| `z-feistel` | `c462ba7f33ff` | `feistel-mimc-r10@w59` | 3 | void: one attempt's clock 3.1% off the median |
| `z-feistel`, rerun | `b01929160806` | | 5 | clean |
| `z-point` | `beacc65af7d1` | `pt-poseidon2-rf2-rp3-s0@goldilocks` | 2 | void: a compiler process beside one attempt |
| `z-point`, rerun | `441dd90f0385` | | 3 | clean |
| `z-bilinear` | `e8b2d4dbd9d5` | `bilinear-8x8-s1@goldilocks` | 1 | clean |
| `z-bilinear`, second attempt | `df6b34500d4a` | | 1 | clean |
| `z-mq16-gl` | `8bd97ed7bdd8` | `mq-full-16-s0@goldilocks` | 1 | clean |
| `c-mq16-gl` | `69e973d7a551` | `mq-full-16-s0@goldilocks` | 1 | grobx 0.202.2 through `comparand_arm`; clean |

```sh
W=/buildcache/bench-jobs/work-2278; A="$(scripts/agent/zb-claim.sh id)"
python3 research/2278-matched-cells/zplan.py cells
python3 research/2278-matched-cells/zplan.py job z-feistel --work $W --agent "$A" [--repetitions 5 --expect-s 60]
python3 research/2278-matched-cells/zplan.py job c-mq16-gl --work $W --agent "$A"
python3 research/2278-matched-cells/collect.py <job id>... > records/<name>.jsonl
```

`z-mq16-m31` and `c-mq16-m31` are defined and were not run: the budget did not reach them.

**Checks, outside every arm's clock.**

```sh
python3 research/2278-matched-cells/feistel_check.py --record <feistel record.json> --expect <lex basis_sha256>
python3 research/2278-matched-cells/feistel_check_test.py        # five tests over small chains
python3 research/2278-matched-cells/point_check.py --attempts <attempts.jsonl> --record <point record.json> \
    --comparand research/2278-matched-cells/records/point-from-reply.json
```

- `feistel_check.py` derives the reduced lex basis of the Feistel-MiMC chain by back-substitution
  in Python integers and prints its `reduced-basis-v1` digest; exit 1 when `--expect` differs.
- `point_check.py` holds each point Zeebra returned to the reference permutation, to every
  equation of the record and to the point read from grobx's basis.

msolve 0.12.0 refuses MQ-16 at Goldilocks as it refuses the three cells: `comparand_arm --arm
msolve` and `--arm msolve-f4` on that record reply `refused`,
`characteristic<4611686018427387904`, and spawn nothing (`records/msolve-refusal-mq16-goldilocks.jsonl`,
a development probe on 2026-12-25).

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
| `records/zeebra-attempts.jsonl.gz` | `collect.py` over Zeebra's seven jobs and the grobx MQ-16 job: each attempt's reply as printed, with its verdict, contamination verdict, process wall and peak, and each job's stop record |
| `records/feistel-check.json` | `feistel_check.py` on the Feistel-MiMC record against Zeebra's digest (`feistel-check-2278-v1`) |
| `records/point-check.json` | `point_check.py` over the point attempts (`point-check-2278-v1`) |
| `records/msolve-refusal-mq16-goldilocks.jsonl` | the two typed refusals on MQ-16 at Goldilocks |

Outcomes: grobx completes the point cell's lex basis (8,539.1 s) and the bilinear basis
(9,578.8 s) and is stopped at the wall on Feistel-MiMC r10 (`timeout`, solve not returned). The
bilinear job stopped at its aggregate wall before the two msolve cells, which are refusals and
were not resubmitted. The replies and work directories are under
`/buildcache/bench-jobs/work-2278/kept/` on the bench host and are not committed.

```sh
python3 research/2278-matched-cells/point_from_reply.py --reply <kept dir>/reply.json \
    --record <job inputs>/record.json --roots ~/.local/opt/zeebra-ext/bin/flint-primitives-driver
```
