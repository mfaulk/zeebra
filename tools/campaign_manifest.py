#!/usr/bin/env python3
"""#1442 gaps 5 and 7: the challenge campaign's rows and tier presets (research/1442-campaign/).

    tools/campaign_manifest.py check
    tools/campaign_manifest.py catalog --bin DIR [--gamba DIR] [--air DIR] [--row ID ...] > catalog.json
    tools/campaign_manifest.py flags --tier discovery --engine adaptive
    tools/campaign_manifest.py arms --row ID ... --matrix BIN --commit C --inputs DIR --agent ID
        --issue N --budget-s S [--tier discovery] [--workers 1,8,16,32 [--workers-reason TEXT]]
        [--cpus LIST] [--park LIST] [--bin DIR] [--gamba DIR] [--air DIR] [--stages] [--conversion-team]
        [--heartbeat] > manifest.json
    tools/campaign_manifest.py comparand-arms --row ID --comparand grobx=8 --comparand msolve=32 \
        --runner BIN --commit SHA --inputs DIR --agent ID --issue N --budget-s S [--tier selected]
        > manifest.json

`check` validates the manifest, rebuilds the Chandrasekhar-H and planted MinRank rows without
binaries, and reads every permutation and permutation-slice row from its frozen catalog record
(`research/1442-campaign/catalog/`), refusing any whose digest is not the manifest's frozen
identity (#2532: the rows are data; the generators that wrote them moved out).
`catalog` regenerates rows with the `sig_f4_study` and `m33_qualify` examples in DIR, refuses any
whose identity is not the frozen one, and writes the `m34_matrix --catalog` file. Gamba fixtures
are GPL-3.0 and are read from `--gamba DIR`; the catalog then holds them, so do not commit it.
`catalog --freeze` writes the identities into the manifest instead: for new rows only.
`freeze-catalog` wrote the committed permutation catalog once, with the generators at `--revision`;
it is the record of how the frozen rows were produced, and left with the generators (#2533).
`flags` prints a tier's `m34_matrix` flags and the limits of its `bench-job` manifest.
`arms` (#1803, M42 package 0) writes a `bench-job` manifest that reads every row on every route the
dispatcher could have taken (`route_arms`), at each count of the tier's preset (`preset`: 1, 8, 16
and 32 workers; more only with `--workers-reason`). `--matrix` is `m34_matrix` built with
`--release --features research-sigf4` at `--commit`. `--park` (#1795) makes the job a whole-box
session on `--cpus` that leaves the parked CPUs to every other process: the 56-worker arm.

`comparand-arms` (#1907) writes the manifest of the comparands' attempts at the same rungs: each
of grobx and msolve through `examples/comparand_arm`, under the tier's wall and memory ceiling, at
the worker count stated for it (M43 plan §5 and §6). `msolve-f4=N` is msolve with
`--signature-f4 0`, its plain F4 beside its default engine (#2256).

`selected-384` (#1729) is not a row's tier: it is one re-attempt of a rung that stopped on
`selected`'s 256 GiB ceiling alone, and its records are labelled with its own name.
"""
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import air_chain_corpus  # noqa: E402
import bench_placement  # noqa: E402
import campaign_record  # noqa: E402
import corpus_lineage  # noqa: E402
import m34_public_corpus as public  # noqa: E402
import minrank_corpus  # noqa: E402

MANIFEST = ROOT / 'research/1442-campaign/manifest.json'
# #2532: the admitted permutation rows, frozen as one `corpus-instance-v1` record per row. The
# generators that wrote them moved out (#2533); nothing here rebuilds a row, and `check` compares
# each record's digest to the manifest's frozen identity.
CATALOG = ROOT / 'research/1442-campaign/catalog'
SCHEMA = 'campaign-manifest-v1'
TIERS = ('default', 'discovery', 'selected', 'selected-384')
# tier -> the tier it re-attempts once, with only the memory ceiling raised (M41 plan §5).
RETRY_TIERS = {'selected-384': 'selected'}
TASKS = ('T-GB', 'T-GB-conv', 'T-PT1', 'T-PTALL')
# `quoted` rows are M36/M37 panel rows: the campaign cites their records and never runs them (#1441).
ROLES = ('smoke', 'control', 'quoted', 'initial', 'next', 'stretch', 'separate')
# 1731 is M41's permutation-model family; 2478 is M47's two-variable slices of the same models.
# Their MQ, MinRank and bilinear rows stay under their issues.
FAMILY_ISSUES = (1443, 1444, 1445, 1446, 1447, 1448, 1449, 1450, 1451, 1452, 1731, 1746, 1789, 2478)
GENERATORS = ('sig_f4_study', 'm33_qualify')
# Rows that need no binary: `check` rebuilds them.
SELF_BUILT = ('chandrasekhar-h', 'minrank-pencil')
# Rows read from the frozen catalog of #2532: `check` compares their digest, nothing rebuilds them.
FROZEN = ('permutation', 'permutation-slice')
# M41 plan, section 5: a row's side, declared before any run. Rows from before M41 name none.
SPLITS = ('development', 'confirmation')
# A permutation shape's confirmation seed; a replacement for an empty seed never takes it (#1827).
CONFIRMATION_SEED = 1
ADMISSION = ('live_budget_mb', 'matrix_side', 'conversion_mb', 'conversion_dimension')
# M42 plan §5 (#1803): a tier's preset reads 1, 8, 16 and 32 workers, each on whole CCDs with SMT
# siblings idle. No scored read is whole-box, so a count above the cap needs a stated reason.
TEAM_SIZES = (1, 8, 16, 32)
MAX_WORKERS = bench_placement.WORKER_CAP
# The routes a forced arm pins, as `m34_matrix` flags (#1803). `adaptive` is the dispatcher
# (`GradedEngine::Adaptive`); `sig` and `f4` are the two routes it picks between
# (`SignatureRoute::Signature`, and `Shipping`, conventional F4 with the caller's options).
GRADED_ROUTES = {'dispatcher': 'adaptive', 'signature': 'sig', 'conventional': 'f4'}
# `ConversionStrategy`: `adaptive` is the conversion's own dispatcher, the default; these force a route.
CONVERSION_ROUTES = ('classical', 'wiedemann')
# The contracts `m34_matrix --task` computes. T-PTALL has no runner task.
RUNNER_TASKS = {'T-GB': 'gb', 'T-GB-conv': 'lex', 'T-PT1': 'point'}
# The bench host's CCDs 1 to 4: 32 workers on whole CCDs, CCD 0 left to the system.
FORCED_CPUS = '8-39'
# #1907: the comparands a tier arm runs, and the binary each is looked up as when none is named.
# `msolve-f4` is msolve 0.12.0 with `--signature-f4 0`: its plain F4, apart from its default engine.
COMPARANDS = {'grobx': 'grobx-driver', 'msolve': 'msolve', 'msolve-f4': 'msolve'}


def field_equation(equation, p):
    """Whether `equation` is `x^p - x` up to a scalar."""
    terms = {tuple(t['exponents']): int(t['coefficient'][0]) for t in equation}
    if len(terms) != 2 or sum(terms.values()) % p:
        return False
    (a, b) = sorted(terms, key=sum)
    return sum(a) == 1 and tuple(p * e for e in a) == b


def identity(record):
    """The frozen identity of a `corpus-instance-v1` record (#1441, *Instance identity*)."""
    p = int(record['field']['characteristic'])
    degrees = Counter(max((sum(t['exponents']) for t in e), default=0) for e in record['equations'])
    return dict(
        characteristic=str(p), order=record['order'], variables=len(record['variables']),
        equations=len(record['equations']),
        degrees={str(d): n for d, n in sorted(degrees.items())},
        field_equations=any(field_equation(e, p) for e in record['equations']),
        normalized_input_digest=record['normalized_input_digest'])


def chandrasekhar_record(source):
    """H-N from the M34 generator, as the panel's problems are built."""
    panel = json.loads((ROOT / 'research/m34-public-corpus/panel.json').read_text())
    n, c = source['n'], source['c']
    problem = dict(id=f'gen-chandrasekhar-h-{n}', source='chandrasekhar-h', generator='chandrasekhar-h',
                   generator_parameters=dict(n=n, c=c), family_id='app/chandrasekhar-h',
                   source_id='chandrasekhar-h/kelley-1980',
                   formulation_id=f'chandrasekhar-h/n={n},c={c[0]}/{c[1]}', family_parameters=dict(n=n))
    record = public.reduce_record(problem, public.problem_entry(problem, panel, {}), source['field'],
                                  int(source['characteristic']))
    corpus_lineage.validate_record(record)
    return record


def frozen_record(row_id):
    """The frozen `corpus-instance-v1` record of one permutation row (#2532). The catalog is
    committed data written once by `freeze-catalog`; a row without a record is an error."""
    path = CATALOG / f'{row_id}.json'
    if not path.is_file():
        raise ValueError(f'{row_id}: no frozen catalog record at {path.relative_to(ROOT)}')
    return json.loads(path.read_text())


def build(row, binaries=None, gamba=None, air=None):
    """The row's record from its source, under the row's id. `None` when its inputs were not given."""
    source, kind = row['source'], row['source']['kind']
    if kind == 'chandrasekhar-h':
        record = chandrasekhar_record(source)
    elif kind == 'minrank-pencil':
        record = minrank_corpus.record(row['id'], campaign_record.head(), task=row['task'])
    elif kind in FROZEN:
        record = frozen_record(row['id'])
    elif kind == 'air-chain':
        if binaries is None or air is None:
            return None
        record = air_chain_corpus.record(
            source['height'], Path(binaries) / 'air_chain', air, campaign_record.head())
    elif kind == 'gamba':
        if gamba is None:
            return None
        path = Path(gamba) / source['file']
        data = path.read_bytes()
        if source.get('sha256') and hashlib.sha256(data).hexdigest() != source['sha256']:
            raise ValueError(f'{row["id"]}: {path} is not the pinned fixture')
        record = campaign_record.gamba_record(data, source['file'], source['revision'])
    else:
        if binaries is None:
            return None
        call = [str(Path(binaries) / kind)]
        if kind == 'sig_f4_study':
            call += ['--generate', '--engine', 'f4']
        call += ['--field', source['field'], '--name', source['name'], '--input-only']
        out = subprocess.run(call, capture_output=True, text=True)
        if out.returncode:
            raise ValueError(f'{row["id"]}: {" ".join(call)}: {out.stderr.strip()[-300:]}')
        record = campaign_record.record(json.loads(out.stdout), kind, campaign_record.head())
    return dict(record, id=row['id'], task=row['task'])


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def validate(m):
    _require(m.get('schema') == SCHEMA, f'schema must be {SCHEMA}')
    _require(tuple(m['tiers']) == TIERS, f'tiers must be {TIERS}')
    for name, tier in m['tiers'].items():
        _require(0 < tier['solver_wall_seconds'] < tier['wall_seconds'] and tier['rss_bytes'] > 0,
                 f'tier {name}: the solver wall must be inside the job wall, and the RSS ceiling positive')
        admission = tier['admission']
        _require(set(admission) == (set() if name == 'default' else set(ADMISSION)),
                 f'tier {name}: admission must name {ADMISSION}, and nothing at the default tier')
        for key in ('live_budget_mb', 'conversion_mb'):
            _require(not admission or admission[key] * 10**6 >= tier['rss_bytes'] - 10**6,
                     f'tier {name}: {key} would bind before the RSS ceiling')
    for name, tier in m['tiers'].items():
        _require(tier.get('retry_of') == RETRY_TIERS.get(name), f'tier {name}: retry_of must be {RETRY_TIERS.get(name)}')
        if name in RETRY_TIERS:
            base = m['tiers'][RETRY_TIERS[name]]
            _require(tier['rss_bytes'] > base['rss_bytes'] and all(
                tier[k] == base[k] for k in ('wall_seconds', 'solver_wall_seconds')),
                f'tier {name}: a retry tier raises the memory ceiling of {RETRY_TIERS[name]} and nothing else')
    pencil_splits = {}
    ids = [r['id'] for r in m['rows']]
    _require(len(set(ids)) == len(ids), 'row ids must be unique')
    for r in m['rows']:
        name, source = r['id'], r['source']
        _require(re.fullmatch('[A-Za-z0-9._@-]+', name), f'{name}: not a plain id')
        _require(r['issue'] in FAMILY_ISSUES, f'{name}: {r["issue"]} is not a family issue')
        _require(r['role'] in ROLES and r['task'] in TASKS, f'{name}: unknown role or task')
        _require(r['tier'] in TIERS and r['tier'] not in RETRY_TIERS if r['role'] != 'quoted' else r['tier'] is None,
                 f'{name}: a row names its first tier, never a retry tier, and a quoted row names none')
        _require(source['kind'] in GENERATORS + SELF_BUILT + FROZEN + ('gamba', 'air-chain'),
                 f'{name}: unknown source')
        _require(r.get('split', SPLITS[0]) in SPLITS, f'{name}: split must be one of {SPLITS}')
        if r['issue'] == 1789:
            _require(source['kind'] == 'minrank-pencil' and r['task'] == 'T-GB',
                     f'{name}: expected a planted MinRank basis row')
        if source['kind'] == 'minrank-pencil':
            _, pencil = minrank_corpus.parse(name)
            _require('split' in r, f'{name}: missing pencil split')
            _require(pencil_splits.setdefault(pencil, r['split']) == r['split'],
                     f'{pencil}: keep all modellings of a pencil on one split')
        # A permutation row's admission is its frozen catalog record: the frontier rule that
        # admitted it is part of the generator that moved out (#2533), and `check` refuses a row
        # whose record is missing or whose digest differs.
        _require(source['kind'] != 'gamba' or re.fullmatch('[0-9a-f]{64}', source.get('sha256', '')),
                 f'{name}: a fixture needs its sha256')
        if source['kind'] == 'air-chain':
            _require(source.get('height') in air_chain_corpus.HEIGHTS
                     and r.get('split') in SPLITS and r['task'] == 'T-GB',
                     f'{name}: invalid AIR chain height, split or task')
        i = r.get('identity') or {}
        _require(re.fullmatch('[0-9a-f]{64}', i.get('normalized_input_digest', '')),
                 f'{name}: no frozen identity')
        _require(sum(i['degrees'].values()) == i['equations'], f'{name}: degree profile and equation count differ')
        _validate_point_seed(r, m['rows'])
    for issue in FAMILY_ISSUES:
        roles = {r['role'] for r in m['rows'] if r['issue'] == issue}
        _require('initial' in roles, f'#{issue} has no initial rung')


def _validate_point_seed(r, rows):
    """#1827: a `T-PT1` row shown to have no base-field point keeps its id and says so; the row
    that takes its place in P is a later seed of the same shape, never the confirmation seed."""
    name = r['id']
    if 'base_field_point' in r:
        _require(r['task'] == 'T-PT1' and r['base_field_point'] is False,
                 f'{name}: only a T-PT1 row records base_field_point, and only as false')
    if 'replaces' not in r:
        return
    old = next((o for o in rows if o['id'] == r['replaces']), None)
    _require(old is not None and old.get('base_field_point') is False,
             f'{name}: replaces a row that is not marked base_field_point false')
    _require(r.get('base_field_point', True) and r['task'] == 'T-PT1'
             and r.get('split') == old.get('split'),
             f'{name}: a replacement is a T-PT1 row on the same split, with a point')
    new_shape, old_shape = seed_shape(r), seed_shape(old)
    _require(new_shape is not None and old_shape is not None and new_shape[0] == old_shape[0]
             and new_shape[1] > old_shape[1] and new_shape[1] != CONFIRMATION_SEED,
             f'{name}: a replacement is a later seed of the same shape, never s{CONFIRMATION_SEED}')


# The seeded permutation rows the point-seed rule of #1827 names: `poseidon2-rf...-rp...-s...`.
PERMUTATION_SEEDED = re.compile(r'poseidon2-rf(?P<rf>[0-9]+)-rp(?P<rp>[0-9]+)-s(?P<seed>[0-9]+)$')


def seed_shape(row):
    """A seeded Poseidon2 permutation row as ((field, r_f, r_p), seed), or `None` for any other row."""
    source = row['source']
    if source['kind'] != 'permutation':
        return None
    m = PERMUTATION_SEEDED.fullmatch(source['name'])
    if not m:
        return None
    return (source['field'], int(m['rf']), int(m['rp'])), int(m['seed'])


def point_rows(m):
    """The `T-PT1` rows a P figure reads: every one but those with no base-field point (#1827)."""
    return [r for r in m['rows'] if r['task'] == 'T-PT1' and r.get('base_field_point', True)]


def check_identity(row, record):
    got = identity(record)
    if got != row['identity']:
        changed = sorted(k for k in got if got[k] != row['identity'].get(k))
        raise ValueError(f'{row["id"]}: regenerated row differs from the manifest in {", ".join(changed)}')


def generator_digests(paths, revision):
    """The sha256 of each generator source file at `revision` (#2532). A frozen record carries
    these beside the generator's revision, so the repository the generators moved to can check it
    holds the exact code that wrote the row."""
    digests = {}
    for path in sorted(paths):
        blob = subprocess.run(['git', 'show', f'{revision}:{path}'], capture_output=True, text=True,
                              check=True).stdout
        digests[path] = hashlib.sha256(blob.encode()).hexdigest()
    return digests


def freeze_catalog(m, directory, rows=None, revision=None):
    """Write one frozen record per permutation row into `directory` (#2532), validated and checked
    against the manifest's frozen identity. Each record is built by its generator's own `catalog`
    command at `revision`, carries `generator_digests`, and is then validated; `freeze-catalog` is
    the record of how the committed catalog was written, and it leaves with the generators (#2533)."""
    revision = revision or campaign_record.head()
    written = []
    for row in m['rows']:
        source, kind = row['source'], row['source']['kind']
        if kind not in FROZEN:
            continue
        if rows is not None and row['id'] not in rows:
            continue
        script = {'permutation': 'tools/permutation_corpus.py',
                  'permutation-slice': 'tools/permutation_slice_corpus.py'}[kind]
        # The generator CLI writes the row at its own task; the manifest's is stamped on after,
        # as `build` did when it still rebuilt rows.
        call = [sys.executable, str(ROOT / script), 'catalog', f'{source["name"]}@{source["field"]}',
                '--revision', revision]
        out = subprocess.run(call, capture_output=True, text=True)
        if out.returncode:
            raise ValueError(f'{row["id"]}: {" ".join(call)}: {out.stderr.strip()[-300:]}')
        record = dict(json.loads(out.stdout)[0], id=row['id'], task=row['task'])
        check_identity(row, record)
        record['generator_digests'] = generator_digests(
            {record['generator']['path'], 'tools/permutation_models.py'}, revision)
        corpus_lineage.validate_record(record)
        path = directory / f'{row["id"]}.json'
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(record, indent=1) + '\n')
        written.append(row['id'])
    return written


def flags(m, tier, engine):
    """`m34_matrix` flags of a tier. The wall is the solver's, inside the job's."""
    t = m['tiers'][tier]
    out = ['--engine', engine, '--wall-s', str(t['solver_wall_seconds'])]
    for key, value in t['admission'].items():
        out += ['--' + key.replace('_', '-'), str(value)]
    return out


def job_limits(m, tier):
    """`run.limits` of a tier's `bench-job` manifest. The RSS guard stops a solver at the tier's
    ceiling; the cgroup cap sits 1/16 above it, so the guard's typed stop comes first for one
    process and the cap still bounds the solver, its children and the verifier together (#1729)."""
    t = m['tiers'][tier]
    return dict(wall_seconds=t['wall_seconds'], rss_bytes=t['rss_bytes'],
                memory_max_bytes=t['rss_bytes'] + t['rss_bytes'] // 16)


def preset(m, tier, workers=TEAM_SIZES, reason=None):
    """`run` keys of a tier's preset: its worker counts and its job limits. A count above
    `MAX_WORKERS` is refused unless `reason` says why, and the reason is then carried as
    `workers_reason`, which `bench-job submit` asks for (M42 plan §5)."""
    counts = sorted(set(workers))
    if not counts or counts[0] < 1:
        raise ValueError(f'worker counts must be positive, not {counts}')
    out = dict(workers=counts, limits=job_limits(m, tier))
    if counts[-1] > MAX_WORKERS:
        if not (isinstance(reason, str) and reason.strip()):
            raise ValueError(f'{counts[-1]} workers is above {MAX_WORKERS} workers: no scored read is whole-box '
                             '(M42 plan §5); state why with a workers reason')
        out['workers_reason'] = reason
    return out


def route_arms(task):
    """`[(name, flags)]` of the forced arms that read a `task` row, the dispatcher's first: each
    graded route, and on a converting task each conversion route behind the dispatcher's graded
    route. The two stages are forced apart because the conversion starts from the same reduced
    basis whichever graded route made it, so the fastest pair is the fastest of each."""
    if task not in RUNNER_TASKS:
        raise ValueError(f'{task} has no m34_matrix task; forced arms read {", ".join(RUNNER_TASKS)}')
    arms = [('dispatcher' if route == 'dispatcher' else f'graded-{route}', ['--engine', engine])
            for route, engine in GRADED_ROUTES.items()]
    if task != 'T-GB':
        arms += [(f'conversion-{route}', ['--engine', 'adaptive', '--conversion', route])
                 for route in CONVERSION_ROUTES]
    return arms


def name(row):
    """An instance's name: `field/base` of the row id."""
    base, _, field = row['id'].partition('@')
    return f"{field or row['source']['kind']}/{base}"


def _sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def instance(row, record, inputs):
    """A `bench-job` instance holding `record`, written under `inputs`."""
    out = Path(inputs) / name(row)
    out.mkdir(parents=True, exist_ok=True)
    (out / 'record.json').write_text(json.dumps([record]))
    return dict(name=name(row), params=dict(id=row['id']),
                inputs=dict(record=dict(path=str(out / 'record.json'), sha256=_sha(out / 'record.json'))))


NEEDS = {'gamba': '--gamba', 'air-chain': '--air and --bin'}


def forced_job(m, rows, matrix, commit, inputs, agent, issue, budget_s, tier='discovery',
               workers=TEAM_SIZES, workers_reason=None, binaries=None, gamba=None, air=None,
               stages=False, conversion_team=False, cpus=FORCED_CPUS, park=None, heartbeat=False):
    """A `bench-job` manifest reading `rows` on every forced arm (#1803). Every arm states the
    tier's limits (plan §5). `stages` adds the stage clocks, which cost 4-12%, so a staged job
    attributes time and is not a timing record. `conversion_team` gives the Wiedemann sequence
    the attempt's workers (`--wiedemann-workers`, #1779) on the converting tasks. `park` makes it a
    whole-box session that leaves those CPUs to every other process (`run.park`, #1795).
    `heartbeat` has every attempt write its stage heartbeat to the file `bench-job` names (#1907)."""
    by_id = {r['id']: r for r in m['rows']}
    unknown = [r for r in rows if r not in by_id]
    if unknown:
        raise ValueError(f'no row {", ".join(unknown)}')
    run = preset(m, tier, workers, workers_reason)
    instances, by_task = [], {}
    for rid in rows:
        row = by_id[rid]
        route_arms(row['task'])
        record = build(row, binaries, gamba, air)
        if record is None:
            raise ValueError(f'{rid} needs {NEEDS.get(row["source"]["kind"], "--bin")}')
        check_identity(row, record)
        instances.append(instance(row, record, inputs))
        by_task.setdefault(row['task'], []).append(name(row))
    recipe = (f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release '
              '--locked --features research-sigf4 --example m34_matrix')
    arms = []
    for task, names in sorted(by_task.items()):
        for route, route_flags in route_arms(task):
            argv = (['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                     '--task', RUNNER_TASKS[task]] + (['--stages'] if stages else [])
                    + (['--heartbeat', '{heartbeat}'] if heartbeat else [])
                    + flags(m, tier, route_flags[1]) + route_flags[2:])
            if conversion_team and task != 'T-GB':
                argv += ['--wiedemann-workers', '{workers}']
            arms.append(dict(name=f'zeebra-{RUNNER_TASKS[task]}-{route}', commit=commit, binary=str(matrix),
                             sha256=_sha(matrix), contract=task, instances=names, workers=run['workers'],
                             library='zeebra', configuration=route,
                             build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                                        recipe=recipe),
                             argv=argv))
    limits = dict(run.pop('limits'), kill_after_seconds=60, live_bytes=None,
                  aggregate_wall_seconds=budget_s, output_bytes=1 << 30)
    run.update(cpus=cpus, placement='whole-ccd', repetitions=1, interleave='rotate', seeds=[0], retries=0,
               limits=limits)
    if park:
        run.update(session='whole-box', park=park)
    return dict(schema='bench-job-manifest-v1', mode='dev',
                context=dict(issue=issue, agent=agent, job=f'forced-routes-{tier}'),
                arms=arms, instances=instances, run=run)


# What a comparand's runner keeps of the job wall for itself: the spawn, the kill and its reply.
RUNNER_RESERVE_SECONDS = 30


def comparand_grace(m, tier, output_grace_s=None):
    """(output grace, job wall) of a comparand arm (#2163). The tier's solver wall bounds the
    comparand's solve; a solve that returned gets the grace to write its answer. The default is the
    slack a Zeebra arm's post-call work has, the job wall past the solver wall, less the runner's
    reserve. A longer one raises the job wall, so the runner always ends the attempt itself and a
    job-wall kill with no reply never stands in for an outcome."""
    t = m['tiers'][tier]
    slack = t['wall_seconds'] - t['solver_wall_seconds'] - RUNNER_RESERVE_SECONDS
    grace = slack if output_grace_s is None else output_grace_s
    if grace < 0:
        raise ValueError(f'tier {tier}: an output grace of {grace} s; state one of 0 or more (--output-grace-s)')
    return grace, max(t['wall_seconds'], t['solver_wall_seconds'] + grace + RUNNER_RESERVE_SECONDS)


def comparand_flags(m, tier, comparand, output_grace_s=None):
    """`comparand_arm` flags of a tier: the solver's wall and the RSS ceiling, the ones a Zeebra
    attempt of the tier runs under (M43 plan §5). `output_grace_s` adds the output grace a runner
    since #2163 requires; the committed plans of older, frozen runners call this without it."""
    t = m['tiers'][tier]
    grace = [] if output_grace_s is None else ['--output-grace-s', str(output_grace_s)]
    return ['--arm', comparand, '--tier', tier, '--wall-s', str(t['solver_wall_seconds']), *grace,
            '--rss-bytes', str(t['rss_bytes'])]


def comparand_job(m, rows, runner, commit, inputs, agent, issue, budget_s, comparands, tier='selected',
                  binaries=None, workers_reason=None, generators=None, gamba=None, air=None,
                  cpus=FORCED_CPUS, output_grace_s=None):
    """A `bench-job` manifest of the comparands' attempts at `rows` (#1907). `comparands` maps
    `grobx` or `msolve` to the worker count it runs at, the one it was fastest at on the rung
    below (plan §5). `runner` is the built `comparand_arm` example; `binaries` names a
    comparand's own binary, looked up on PATH otherwise. Only `T-GB` rows: a converting task's
    comparand route is `tools/external/point_pipeline.py`'s. `output_grace_s` is
    `comparand_grace`'s."""
    by_id = {r['id']: r for r in m['rows']}
    unknown = [r for r in rows if r not in by_id]
    if unknown:
        raise ValueError(f'no row {", ".join(unknown)}')
    strange = sorted(set(comparands) - set(COMPARANDS))
    if strange or not comparands:
        raise ValueError(f'comparands are {", ".join(COMPARANDS)}, not {", ".join(strange) or "none"}')
    run = preset(m, tier, comparands.values(), workers_reason)
    grace, job_wall = comparand_grace(m, tier, output_grace_s)
    instances = []
    for rid in rows:
        row = by_id[rid]
        if row['task'] != 'T-GB':
            raise ValueError(f"{rid} is a {row['task']} row: a tier arm reads the grevlex basis of a T-GB row")
        record = build(row, generators, gamba, air)
        if record is None:
            raise ValueError(f'{rid} needs {NEEDS.get(row["source"]["kind"], "--bin")}')
        check_identity(row, record)
        instances.append(instance(row, record, inputs))
    recipe = (f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release '
              '--locked --example comparand_arm')
    arms = []
    for comparand, count in sorted(comparands.items()):
        binary = (binaries or {}).get(comparand) or shutil.which(COMPARANDS[comparand])
        if binary is None or not Path(binary).is_file():
            raise ValueError(f'{comparand}: no binary {binary or COMPARANDS[comparand]} (name it, or source '
                             'tools/external/env.sh)')
        binary = str(Path(binary).resolve())
        arms.append(dict(
            name=f'{comparand}-gb-{tier}', commit=commit, binary=str(runner), sha256=_sha(runner),
            contract='T-GB', instances=[i['name'] for i in instances], workers=[count], library=comparand,
            configuration=tier,
            build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)', recipe=recipe,
                       comparand=f'{comparand} at {binary}, sha256 {_sha(binary)}'),
            # #2272: the job copies and re-hashes the comparand's binary; argv never names it in place.
            pinned={comparand: dict(path=binary, sha256=_sha(binary))},
            argv=(['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}']
                  + comparand_flags(m, tier, comparand, grace) + ['--binary', f'{{pinned[{comparand}]}}'])))
    limits = dict(run.pop('limits'), wall_seconds=job_wall, kill_after_seconds=60, live_bytes=None,
                  aggregate_wall_seconds=budget_s, output_bytes=1 << 30)
    run.update(cpus=cpus, placement='whole-ccd', repetitions=1, interleave='rotate', seeds=[0], retries=0,
               limits=limits)
    return dict(schema='bench-job-manifest-v1', mode='dev',
                context=dict(issue=issue, agent=agent, job=f'comparand-arms-{tier}'),
                arms=arms, instances=instances, run=run)


def _counts(text):
    return [int(w) for w in text.split(',') if w]


def _comparand(text):
    name, _, count = text.partition('=')
    if name not in COMPARANDS or not count.isdigit() or int(count) < 1:
        raise argparse.ArgumentTypeError(f'{text!r}: NAME=WORKERS with NAME one of {", ".join(COMPARANDS)}')
    return name, int(count)


def main():
    parser = argparse.ArgumentParser(description='The challenge campaign manifest (#1442).')
    sub = parser.add_subparsers(dest='command', required=True)
    check = sub.add_parser('check', help='validate the manifest and the rows that need no binary')
    check.add_argument('--air', help='directory holding the pinned Poseidon2 chain AIR export')
    check.add_argument('--bin', help='directory holding the air_chain example for --air')
    cat = sub.add_parser('catalog', help='regenerate rows, verify their identity, write a catalog')
    cat.add_argument('--bin', help='directory holding the built generator examples')
    cat.add_argument('--air', help='directory holding the pinned Poseidon2 chain AIR export')
    cat.add_argument('--gamba', help='directory holding the gamba fixtures')
    cat.add_argument('--row', action='append', help='only these row ids')
    cat.add_argument('--freeze', action='store_true', help='write identities of rows that have none')
    freeze = sub.add_parser('freeze-catalog',
                            help='write the frozen permutation catalog (#2532); one-shot, and it '
                                 'left with the generators it reads (#2533)')
    freeze.add_argument('--dir', type=Path, default=CATALOG, help='the catalog directory')
    freeze.add_argument('--row', action='append', help='only these row ids')
    freeze.add_argument('--revision', help='the commit to record as the generator (default: HEAD)')
    show = sub.add_parser('flags', help="a tier's runner flags and job limits")
    show.add_argument('--tier', choices=TIERS, required=True)
    show.add_argument('--engine', default='adaptive')
    arms = sub.add_parser('arms', help="a bench-job manifest of every row's forced-route arms (#1803)")
    arms.add_argument('--row', action='append', required=True, help='a row id; repeat for more')
    for flag in ('--matrix', '--commit', '--inputs', '--agent'):
        arms.add_argument(flag, required=True)
    arms.add_argument('--issue', type=int, required=True)
    arms.add_argument('--budget-s', type=int, required=True, help="the job's aggregate wall")
    arms.add_argument('--tier', choices=TIERS, default='discovery')
    arms.add_argument('--workers', type=_counts, default=list(TEAM_SIZES))
    arms.add_argument('--workers-reason', help=f'why the job needs more than {MAX_WORKERS} workers')
    arms.add_argument('--cpus', default=FORCED_CPUS)
    arms.add_argument('--park', help='a whole-box session parking every other process on these CPUs (#1795)')
    arms.add_argument('--bin', help='directory holding the built generator examples')
    arms.add_argument('--gamba', help='directory holding the gamba fixtures')
    arms.add_argument('--air', help='directory holding the pinned Poseidon2 chain AIR export')
    arms.add_argument('--stages', action='store_true', help='add the stage clocks: not a timing record')
    arms.add_argument('--conversion-team', action='store_true',
                      help='give the Wiedemann sequence the workers (--wiedemann-workers, #1779)')
    arms.add_argument('--heartbeat', action='store_true',
                      help="write each attempt's stage heartbeat to the job's file for it (#1907)")
    others = sub.add_parser('comparand-arms',
                            help="a bench-job manifest of the comparands' attempts under a tier (#1907)")
    others.add_argument('--row', action='append', required=True, help='a T-GB row id; repeat for more')
    others.add_argument('--comparand', action='append', required=True, type=_comparand,
                        help='NAME=WORKERS, grobx, msolve or msolve-f4 (msolve --signature-f4 0) at '
                             'its worker count; repeat for more')
    for flag in ('--runner', '--commit', '--inputs', '--agent'):
        others.add_argument(flag, required=True)
    others.add_argument('--issue', type=int, required=True)
    others.add_argument('--budget-s', type=int, required=True, help="the job's aggregate wall")
    others.add_argument('--tier', choices=TIERS, default='selected')
    others.add_argument('--output-grace-s', type=int,
                        help="seconds a returned solve may take to write its answer (#2163); default the "
                             "tier's job wall past its solver wall, less the runner's reserve")
    others.add_argument('--grobx', help='grobx-driver, when it is not on PATH')
    others.add_argument('--msolve', help='msolve, when it is not on PATH')
    others.add_argument('--workers-reason', help=f'why the job needs more than {MAX_WORKERS} workers')
    others.add_argument('--cpus', default=FORCED_CPUS)
    others.add_argument('--bin', help='directory holding the built generator examples')
    others.add_argument('--gamba', help='directory holding the gamba fixtures')
    others.add_argument('--air', help='directory holding the pinned Poseidon2 chain AIR export')
    args = parser.parse_args()
    if args.command == 'comparand-arms':
        try:
            job = comparand_job(json.loads(MANIFEST.read_text()), args.row, Path(args.runner).resolve(),
                                args.commit, Path(args.inputs).resolve(), args.agent, args.issue,
                                args.budget_s, dict(args.comparand), args.tier,
                                {'grobx': args.grobx, 'msolve': args.msolve, 'msolve-f4': args.msolve},
                                args.workers_reason, args.bin,
                                args.gamba, args.air, args.cpus, args.output_grace_s)
        except (ValueError, OSError) as e:
            print(f'campaign_manifest comparand-arms: {e}', file=sys.stderr)
            return 2
        print(json.dumps(job, indent=1))
        return 0
    if args.command == 'arms':
        try:
            job = forced_job(json.loads(MANIFEST.read_text()), args.row, Path(args.matrix).resolve(),
                             args.commit, Path(args.inputs).resolve(), args.agent, args.issue, args.budget_s,
                             args.tier, args.workers, args.workers_reason, args.bin, args.gamba, args.air,
                             args.stages, args.conversion_team, args.cpus, args.park, args.heartbeat)
        except (ValueError, OSError) as e:
            print(f'campaign_manifest arms: {e}', file=sys.stderr)
            return 2
        print(json.dumps(job, indent=1))
        return 0
    if args.command in ('check', 'catalog') and args.air and args.bin is None:
        parser.error('--air requires --bin')
    m = json.loads(MANIFEST.read_text())
    if args.command == 'freeze-catalog':
        try:
            written = freeze_catalog(m, args.dir, args.row, args.revision)
        except (ValueError, OSError, subprocess.CalledProcessError) as e:
            print(f'campaign_manifest freeze-catalog: {e}', file=sys.stderr)
            return 2
        print(f'wrote {len(written)} records to {args.dir.relative_to(ROOT)}')
        return 0
    if args.command == 'flags':
        print(' '.join(flags(m, args.tier, args.engine)))
        print(json.dumps(job_limits(m, args.tier)))
        return
    if args.command == 'check':
        validate(m)
        for row in m['rows']:
            if row['source']['kind'] in SELF_BUILT + FROZEN:
                check_identity(row, build(row))
            if row['source']['kind'] == 'air-chain' and args.air:
                check_identity(row, build(row, args.bin, air=args.air))
        print(f'{len(m["rows"])} rows valid')
        return
    unknown = set(args.row or ()) - {r['id'] for r in m['rows']}
    if unknown:
        raise SystemExit(f'no row {", ".join(sorted(unknown))}')
    records = []
    for row in m['rows']:
        if args.row and row['id'] not in args.row:
            continue
        record = build(row, args.bin, args.gamba, args.air)
        if record is None:
            kind = row['source']['kind']
            missing = {'gamba': '--gamba', 'air-chain': '--air and --bin'}.get(kind, '--bin')
            print(f'skipped {row["id"]}: needs {missing}',
                  file=sys.stderr)
            continue
        if args.freeze and 'identity' not in row:
            row['identity'] = identity(record)
            if row['source']['kind'] == 'gamba':
                data = (Path(args.gamba) / row['source']['file']).read_bytes()
                row['source'].setdefault('sha256', hashlib.sha256(data).hexdigest())
        else:
            check_identity(row, record)
        records.append(record)
    if args.freeze:
        rows = ',\n'.join('  ' + json.dumps(r) for r in m['rows'])
        head = json.dumps({k: v for k, v in m.items() if k != 'rows'}, indent=1)
        MANIFEST.write_text(head[:-2] + ',\n "rows": [\n' + rows + '\n ]\n}\n')
        return
    json.dump(records, sys.stdout)
    sys.stdout.write('\n')


if __name__ == '__main__':
    sys.exit(main())
