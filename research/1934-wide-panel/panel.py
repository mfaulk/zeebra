#!/usr/bin/env python3
"""The wide-system panel against grobx at equal counts, and the wide-N switches' adoption read (#1934).

    panel.py list
    panel.py records --bin DIR --commit SHA --out DIR [--air DIR] [--gamba DIR] ROW...
    panel.py plan JOB --matrix BIN --grobx BIN --commit SHA --agent ID --inputs DIR
                  (--records DIR | --store) [--mode publication|dev] [--workers 1,8,16,32]
                  [--repetitions N] [--wall-s S] [--budget-s S] [--cpus LIST] [--switch KEY ...]
                  [--held-out ID] > job.json
    panel.py check job.json
    panel.py --self-test

`list` prints the declaration: the rows, the switches, the arms and the jobs with their allowances.
`records` writes one catalog record a row (`<row id>.json`) from the generators in `--bin`
(`m33_qualify`, `sig_f4_study`, `air_chain`), the Plonky3 export in `--air` and the gamba checkout
in `--gamba`; a row of the challenge campaign is held to its frozen identity. `plan` writes one
`tools/bench-job submit` manifest: `--store` takes each row's record from the pinned store under
the SHA-256 an earlier job recorded (the bench host), `--records` takes the files `records` wrote.
`check` runs `tools/bench-job`'s own `validate` offline: exit 0 valid, 1 refused, 2 when the
validator could not be loaded.

Rows (`ROWS`):

    chain     poseidon2-air-chain-{1,2}@babybear (314 and 612 variables)
    tall      poseidon2-air-chain-{3,4}@babybear (910 and 1,208), a discovery-tier job of its own
    m40       M40's 24 guard rows, as research/2161-integration/job-95a5a066c982.json holds them
    m42       M42's panel, `PANEL` of research/1804-z0/manifest.py, at one worker
    held-out  the slot `--held-out` fills once the builds are frozen (`held_out_problem`)

Arms. `--matrix` is `m34_matrix` built `--release --locked` from a `git archive` of `--commit`,
with no feature; every Zeebra arm is that one binary under other flags. `--grobx` is
`tools/external/grobx-driver` at the pin in its `Cargo.toml`.

    <p>-default       `--engine adaptive`, no switch flag: the default route
    <p>-f4            `--engine f4`: conventional F4 forced
    <p>-none          every switch off
    <p>-only-K        switch K on, the others off: K read alone
    <p>-without-K     every switch on but K: what K adds to the others
    <p>-all           every switch on
    <arm>-stages      the same with `--stages`: #1935's clocks, not a timing record
    grobx-plain-tN    grobx with `signatures: false`, its public plain F4, N threads
    grobx-default-tN  grobx's default engine, N threads

`<p>` is `zeebra` on the wide rows, `guard` on M40's rows and `panel` on M42's: the three groups
keep the command lines of the reads they continue (#2145's AIR job, M40's guards, M43's panel).
Both grobx arms set `exact_reduction` and reply with the `reduced-basis-v1` digest only.
"""
import argparse
import importlib.machinery
import importlib.util
import json
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402
import campaign_record  # noqa: E402
import m34_public_corpus as public  # noqa: E402
from research_records import sha256_file  # noqa: E402

ISSUE = 1934
GIB = 1 << 30
COUNTS = [1, 8, 16, 32]
TIER = 'discovery'
# key, option, issue, default, the flag that turns it on, the flag that turns it off. A state with
# no flag is the default, so every switch is read in both states from one binary.
SWITCHES = (
    ('mask', 'F4Reduction::reducer_support_mask', 1937, True, None, '--no-reducer-support-mask'),
    ('leads', 'F4Pairs::sparse_leads', 1939, True, '--sparse-pair-leads', '--no-sparse-pair-leads'),
    ('ordered', 'F4Reduction::ordered_row_insert', 2177, True, '--ordered-row-insert',
     '--no-ordered-row-insert'),
    ('indexed', 'F4Reduction::indexed_term_sort', 1941, True, '--indexed-term-sort', '--no-indexed-term-sort'),
    ('symbolic', 'F4Reduction::sparse_symbolic', 1939, True, '--sparse-symbolic', '--no-sparse-symbolic'),
    ('support', 'F4Reduction::support_term_sort', 2262, False, '--support-term-sort', None),
)
KEYS = tuple(s[0] for s in SWITCHES)
# The issue's rules, read by `tables.py`.
SWITCH_GAIN = 1.10      # on by default if the chain rows gain at least this from it,
GUARD_TIME = 1.02       # no guard is slower than this,
GUARD_PEAK = 1.10       # nor over this in peak RSS, and every digest is unchanged.
GOAL = 2.0              # the workstream: at most this of grobx's plain F4,
GOAL_COUNTS = (1, 8)    # at one worker and at 8, on both chain rows and the held-out family.
HELD_OUT_PAIRS = 9

CHAIN = ('poseidon2-air-chain-1@babybear', 'poseidon2-air-chain-2@babybear')
TALL = ('poseidon2-air-chain-3@babybear', 'poseidon2-air-chain-4@babybear')
# Six of M40's rows across its five families and both fields: the laptop's digest sample.
GUARD_SAMPLE = ('eco-12@babybear', 'mq-full-11-s0@babybear', 'noon-9@babybear',
                'katsura-12@w59', 'gen-chandrasekhar-h-11@w59', 'noon-9@w59')
M40_JOB = ROOT / 'research/2161-integration/job-95a5a066c982.json'
M42_JOB = ROOT / 'research/1911-integration/jobs/90152a532f94.json'
CENSUS = ROOT / 'research/1977-structure/table.md'
CHARACTERISTIC = {'babybear': 2013265921, 'w59': 2**64 - 59}
M33_FAMILIES = ('katsura', 'eco', 'noon', 'mq-full')
CHANDRASEKHAR_C = [51, 50]

# The held-out slot's rule: structural facts only, declared before any engine runs the row.
HELD_OUT_MIN_VARIABLES = 100
GROBX_MODULUS_BITS = 64     # the driver's request carries `modulus` as a u64 prime
IMPORTER_FIELD = {'r1cs': 'BN254 Fr (254 bits)', 'acir': 'BN254 Fr (254 bits)',
                  'halo2': 'Pallas Fq (255 bits)', 'air': 'BabyBear (31 bits)'}
FIELD_BITS = {'r1cs': 254, 'acir': 254, 'halo2': 255, 'air': 31}


def load(name, path):
    """A sibling study's script as a module: its row lists are read, not retyped."""
    loader = importlib.machinery.SourceFileLoader(name, str(path))
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader(name, loader))
    loader.exec_module(module)
    return module


def row_id(name):
    field, row = name.split('/')
    return row if field == 'gamba' else f'{row}@{field}'


def instance_name(rid):
    base, _, field = rid.partition('@')
    return f"{field or 'gamba'}/{base}"


def frozen():
    """{row id: SHA-256 of the record an earlier publication job ran}: the pinned store's key."""
    s45 = load('m45_f4_switches', ROOT / 'research/2274-f4-switches/plan.py')
    out = {row_id(n): d for n, d in s45.AIR.items()}                      # #2145 and M44 F
    out.update({row_id(n): d for n, d in s45.m40_rows().items()})         # M44 I's guard job
    job = json.loads(M42_JOB.read_text())                                 # M43 I
    held = {i['name']: i['inputs']['record']['sha256'] for i in job['instances']}
    out.update({rid: held[instance_name(rid)] for rid in m42_rows()})
    return out


def m40_rows():
    job = json.loads(M40_JOB.read_text())
    return tuple(row_id(n) for n in next(a for a in job['arms'] if a['name'] == 'guard-final')['instances'])


def m42_rows():
    return tuple(load('m42_z0', ROOT / 'research/1804-z0/manifest.py').PANEL)


def rows(group):
    return {'chain': CHAIN, 'tall': TALL, 'm40': m40_rows(), 'm42': m42_rows(),
            'sample': GUARD_SAMPLE}[group]


def candidates():
    """The importer fixtures #1977 counted, widest first: (name, importer, variables, generators,
    field). Only the census table's first three columns are read: no clock, no basis."""
    out = []
    for line in CENSUS.read_text().splitlines():
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        importer = cells[0].split('/')[0]
        if importer in IMPORTER_FIELD and cells[1].isdigit():
            field = 'Mersenne-31' if cells[0].endswith('mersenne31') else IMPORTER_FIELD[importer]
            out.append((cells[0], importer, int(cells[1]), int(cells[2]), field))
    return sorted(out, key=lambda c: (-c[2], -c[3], c[0]))


def held_out_problem(name, variables, characteristic):
    """Why a row cannot fill the held-out slot, or None. The rule, in order: not a Poseidon2 AIR;
    at least `HELD_OUT_MIN_VARIABLES` variables; a prime field grobx's driver accepts. Among rows
    that pass, the one with the most variables, then the most generators, then the first name."""
    if 'poseidon2-air' in name or 'poseidon2_chain' in name:
        return 'a Poseidon2 AIR: the family the chain rows already read'
    if variables < HELD_OUT_MIN_VARIABLES:
        return f'{variables} variables, under the {HELD_OUT_MIN_VARIABLES} that make a row wide'
    if characteristic.bit_length() > GROBX_MODULUS_BITS:
        return (f'a {characteristic.bit_length()}-bit field: grobx\'s driver takes a u64 modulus, so the row '
                'has no grobx arm')
    return None


def switch_flags(on):
    """The flags that put exactly the switches in `on` on."""
    out = []
    for key, _, _, default, on_flag, off_flag in SWITCHES:
        flag = on_flag if key in on else off_flag
        if flag is None:
            assert default == (key in on), f'{key}: no flag for this state and it is not the default'
        elif default != (key in on) or on_flag and off_flag:
            out.append(flag)
    return out


def variant_flags(variant):
    """(engine, switch flags) of a Zeebra arm's variant."""
    if variant in ('default', 'f4'):
        return ('f4' if variant == 'f4' else 'adaptive'), []
    if variant == 'none':
        return 'adaptive', switch_flags(set())
    if variant == 'all':
        return 'adaptive', switch_flags(set(KEYS))
    kind, _, key = variant.partition('-')
    if key not in KEYS or kind not in ('only', 'without'):
        raise ValueError(f'no arm variant {variant}')
    return 'adaptive', switch_flags({key} if kind == 'only' else set(KEYS) - {key})


COMPARE = ('default', 'f4')
ALONE = tuple(f'only-{k}' for k in KEYS)
WITHOUT = tuple(f'without-{k}' for k in KEYS)
SWITCH_ARMS = ('none',) + ALONE + WITHOUT + ('all',)
GUARD_ARMS = ('none', 'default', 'all')
# job: the row groups, each (rows, arm prefix, Zeebra variants, grobx arms?), and the read's shape.
# `allowance_s` is 1.15 times the expected child wall, from the process walls of earlier pinned
# reads: 3.3, 12, 24 and 50 s an attempt at heights 1-4 (#2274, most of it reading the record),
# 392 s an arm a repetition over M40's rows at 1 and 8 workers (M44 I), 1,476 s an arm over M42's
# panel at one worker (M43 A), and 3 s a grobx attempt on the chain rows (10 s on the tall ones).
JOBS = {
    'chain': dict(groups=[('chain', 'zeebra', COMPARE, True)], workers=COUNTS, repetitions=9,
                  wall_s=600, allowance_s=1520,
                  what='the comparison: default route and forced F4 against grobx plain and default'),
    'switches': dict(groups=[('chain', 'zeebra', SWITCH_ARMS, False)], workers=COUNTS, repetitions=7,
                     wall_s=600, allowance_s=6900,
                     what='each switch alone, each left out, none and all, on one binary'),
    'stages': dict(groups=[('chain', 'zeebra', COMPARE + SWITCH_ARMS, False)], workers=COUNTS,
                   repetitions=3, wall_s=600, stages=True, allowance_s=3380,
                   what="#1935's stage clocks in every Zeebra cell (not a timing record)"),
    'guards': dict(groups=[('m40', 'guard', GUARD_ARMS, False)], workers=[1, 8], repetitions=3,
                   wall_s=300, rss_bytes=16 * GIB, allowance_s=4060,
                   what="M40's 24 guard rows; --switch K adds guard-without-K for a switch that "
                        'passed the chain bar (450 s each)'),
    'panel-w1': dict(groups=[('m42', 'panel', GUARD_ARMS, False)], workers=[1], repetitions=1,
                     allowance_s=5100, what="M42's panel at one worker, read once a cell as M43 read it"),
    'tall': dict(groups=[('tall', 'zeebra', COMPARE + ('none', 'all'), True)], workers=COUNTS,
                 repetitions=3, allowance_s=4640,
                 what='heights 3 and 4 under the discovery tier, in a job of its own'),
    'held-out': dict(groups=[('held-out', 'zeebra', COMPARE + SWITCH_ARMS, True)], workers=COUNTS,
                     repetitions=HELD_OUT_PAIRS, wall_s=600, allowance_s=None,
                     what='the held-out family, nine pairs: declared, its row not chosen'),
    'laptop': dict(groups=[('chain', 'zeebra', COMPARE + SWITCH_ARMS, True),
                           ('sample', 'guard', GUARD_ARMS, False)], workers=[1, 4], repetitions=1,
                   wall_s=1800, allowance_s=None,
                   what='the digest check: one run a cell, development figures'),
}
ORDER = ('chain', 'switches', 'stages', 'guards', 'panel-w1', 'tall', 'held-out')


def generate(rid, binaries, commit, air=None, gamba=None):
    """The catalog record of a row, under its id."""
    campaign_record.head = lambda: commit   # the generators are the commit's, not this checkout's
    m = json.loads(campaign.MANIFEST.read_text())
    row = next((r for r in m['rows'] if r['id'] == rid and r['task'] == 'T-GB'), None)
    if row is not None:
        record = campaign.build(row, binaries, gamba, air)
        if record is None:
            raise ValueError(f'{rid} needs {campaign.NEEDS.get(row["source"]["kind"], "--bin")}')
        campaign.check_identity(row, record)
        return record
    base, _, field = rid.partition('@')
    if field not in CHARACTERISTIC:
        raise ValueError(f'{rid}: not a campaign row and not one of M40\'s fields')
    if base.startswith('gen-chandrasekhar-h-'):
        record = campaign.chandrasekhar_record(dict(n=int(base.rsplit('-', 1)[1]), c=CHANDRASEKHAR_C,
                                                    field=field, characteristic=str(CHARACTERISTIC[field])))
    elif any(re.fullmatch(f + r'-\d+(-s\d+)?', base) for f in M33_FAMILIES):
        call = [str(pathlib.Path(binaries) / 'm33_qualify'), '--field', field, '--name', base, '--input-only']
        out = subprocess.run(call, capture_output=True, text=True)
        if out.returncode:
            raise ValueError(f'{rid}: {" ".join(call)}: {out.stderr.strip()[-300:]}')
        record = campaign_record.record(json.loads(out.stdout.splitlines()[-1]), 'm33_qualify', commit)
    else:
        raise ValueError(f'{rid}: no generator for this row')
    return dict(record, id=rid, task='T-GB')


def grobx_request(record, threads, wall_s, rss_bytes, signatures):
    """grobx on `record`, exact: no row ruled zero by a random draw, digest-only reply.
    `signatures: false` is its public plain-F4 route (#1332)."""
    return dict(variables=record['variables'], generators=public.generator_texts(record),
                modulus=int(record['field']['characteristic']), order='grevlex', workers=threads,
                mode='raw', exact_reduction=True, digest_only=True, signatures=signatures,
                wall_ns=wall_s * 10**9, rss_bytes=rss_bytes)


def store_path(digest):
    done = subprocess.run([sys.executable, str(ROOT / 'tools/pinned_store.py'), 'get', digest],
                          capture_output=True, text=True)
    if done.returncode:
        raise ValueError(f'pinned store: {digest[:12]} rc {done.returncode}: {done.stderr.strip()}')
    return done.stdout.strip()


def instance(rid, a, grobx, workers, wall_s, rss_bytes):
    """A bench-job instance: the row's record, and grobx's requests when it has grobx arms."""
    known = frozen().get(rid)
    if a.store:
        if known is None:
            raise ValueError(f'{rid}: no earlier job recorded its record; give --records')
        path = pathlib.Path(store_path(known))
    else:
        path = pathlib.Path(a.records).resolve() / f'{rid}.json'
        if not path.is_file():
            raise ValueError(f'{path}: no record (panel.py records writes it)')
    digest = sha256_file(path)
    record = json.loads(path.read_text())[0]
    if record['id'] != rid:
        raise ValueError(f'{path} holds {record["id"]}, not {rid}')
    lineage = dict(normalized_input_digest=record['normalized_input_digest'],
                   variables=str(len(record['variables'])),
                   record='the frozen file' if digest == known else
                          ('regenerated' if known else 'no earlier record'))
    inputs = dict(record=dict(path=str(path), sha256=digest))
    if grobx:
        out = pathlib.Path(a.inputs).resolve() / instance_name(rid).replace('/', '__')
        out.mkdir(parents=True, exist_ok=True)
        for kind, signatures in (('plain', False), ('default', True)):
            for t in workers:
                file = out / f'grobx_{kind}_t{t}.json'
                file.write_text(json.dumps(grobx_request(record, t, wall_s, rss_bytes, signatures)) + '\n')
                inputs[f'grobx_{kind}_t{t}'] = dict(path=str(file), sha256=sha256_file(file))
    return dict(name=instance_name(rid), params=dict(id=rid), lineage=lineage, inputs=inputs)


def zeebra_argv(prefix, variant, wall_s, stages):
    head = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}']
    engine, switches = variant_flags(variant)
    if prefix == 'guard':   # M40's guard command line, as M44 I ran it (job 95a5a066c982)
        argv = head + ['--wall-s', str(wall_s), '--engine', engine]
    else:                   # the tier's explicit limits, as #2145's AIR job and M43's panel state them
        flags = campaign.flags(json.loads(campaign.MANIFEST.read_text()), TIER, engine)
        flags[flags.index('--wall-s') + 1] = str(wall_s)
        argv = head + ['--task', 'gb'] + flags + ['--memory-ceiling', '{rss_bytes}']
    return argv + (['--stages'] if stages else []) + switches


def zeebra_arm(prefix, variant, a, names, workers, wall_s, stages):
    recipe = (f'git archive {a.commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release '
              '--locked --example m34_matrix')
    engine, _ = variant_flags(variant)
    return dict(name=f'{prefix}-{variant}' + ('-stages' if stages else ''), commit=a.commit,
                binary=str(a.matrix), sha256=sha256_file(a.matrix), contract='T-GB', library='zeebra',
                configuration='conventional' if engine == 'f4' else 'dispatcher', instances=names,
                workers=list(workers),
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)', recipe=recipe),
                argv=zeebra_argv(prefix, variant, wall_s, stages))


def grobx_pin():
    """The grobx revision `tools/external/grobx-driver/Cargo.toml` links."""
    text = (ROOT / 'tools/external/grobx-driver/Cargo.toml').read_text()
    return re.search(r'grobx = \{[^}]*rev = "([0-9a-f]{40})"', text)[1]


def grobx_arm(kind, threads, a, names):
    recipe = (f'grobx {grobx_pin()}: git archive {a.commit} tools/external/grobx-driver | tar -x; '
              'cargo build --release --locked')
    return dict(name=f'grobx-{kind}-t{threads}', commit=grobx_pin(), binary=str(a.grobx),
                sha256=sha256_file(a.grobx), contract='T-GB', library=f'grobx-{kind}', instances=names,
                workers=[threads],
                build=dict(profile='release', flags="thin LTO, codegen-units 16 (the driver's Cargo.toml)",
                           recipe=recipe, comparand=recipe),
                argv=['{inputs[grobx_' + kind + '_t' + str(threads) + ']}'])


def job(a):
    spec = JOBS[a.job]
    m = json.loads(campaign.MANIFEST.read_text())
    tier = m['tiers'][TIER]
    wall_s = a.wall_s or spec.get('wall_s') or tier['solver_wall_seconds']
    workers = a.workers or spec['workers']
    rss = spec.get('rss_bytes') or tier['rss_bytes']
    slack = 30 if 'rss_bytes' in spec else tier['wall_seconds'] - tier['solver_wall_seconds']
    limits = dict(wall_seconds=wall_s + slack, kill_after_seconds=slack, rss_bytes=rss, live_bytes=None,
                  output_bytes=GIB)
    if rss > 16 * GIB:
        limits['memory_max_bytes'] = rss + rss // 16
    budget = a.budget_s or spec['allowance_s']
    if budget:
        limits['aggregate_wall_seconds'] = budget + wall_s + 2 * slack
    arms, instances = [], []
    for group, prefix, variants, grobx in spec['groups']:
        if group == 'held-out':
            if not a.held_out:
                raise ValueError('the held-out job needs --held-out ID, chosen once the builds are frozen')
            ids = (a.held_out,)
        else:
            ids = tuple(r for r in rows(group) if not a.row or r in a.row)
        if not ids:
            continue
        new = [instance(rid, a, grobx, workers, wall_s, rss) for rid in ids]
        if group == 'held-out':
            lineage = new[0]['lineage']
            record = json.loads(pathlib.Path(new[0]['inputs']['record']['path']).read_text())[0]
            problem = held_out_problem(a.held_out, int(lineage['variables']),
                                       int(record['field']['characteristic']))
            if problem:
                raise ValueError(f'{a.held_out} cannot fill the held-out slot: {problem}')
        instances += new
        names = [i['name'] for i in new]
        variants = list(variants) + ([f'without-{k}' for k in a.switch] if prefix == 'guard' else [])
        arms += [zeebra_arm(prefix, v, a, names, workers, wall_s, bool(spec.get('stages')))
                 for v in dict.fromkeys(variants)]
        if grobx:
            arms += [grobx_arm(kind, t, a, names) for kind in ('plain', 'default') for t in workers]
    run = dict(workers=list(workers), cpus=a.cpus, repetitions=a.repetitions or spec['repetitions'],
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=1800, limits=limits)
    if a.cpus == campaign.FORCED_CPUS:
        run['placement'] = 'whole-ccd'
    return dict(schema='bench-job-manifest-v1', mode=a.mode,
                context=dict(issue=ISSUE, agent=a.agent, job=f'wide-panel-{a.job}'),
                arms=arms, instances=instances, run=run)


def bench_job():
    """`tools/bench-job` as a module: its `validate`, `expand` and `argv` are the job's own."""
    return load('bench_job', ROOT / 'tools' / 'bench-job')


def check(path):
    try:
        bj = bench_job()
    except Exception as e:  # the validator itself did not load: not a verdict on the manifest
        print(f'panel.py: could not load tools/bench-job: {e}', file=sys.stderr)
        return 2
    m = json.loads(pathlib.Path(path).read_text())
    note = ''
    try:
        try:
            bj.validate(m)
        except bj.JobError as e:
            # `whole-ccd` is checked against /sys, which only the bench host has: everything else
            # is still validated here, and the placement is left to `bench-job submit`.
            if 'cannot read the CPU topology' not in str(e):
                raise
            bj.validate(dict(m, run={k: v for k, v in m['run'].items() if k != 'placement'}))
            note = f" (run.placement {m['run']['placement']!r} not checked: no CPU topology on this machine)"
    except bj.JobError as e:
        print(f'refused: {e}', file=sys.stderr)
        return 1
    print(f"valid{note}: {m['mode']} job {m['context']['job']}, {len(m['instances'])} instances, "
          f"{len(m['arms'])} arms, {len(bj.expand(m))} attempts")
    return 0


def listing():
    print('rows')
    for group in ('chain', 'tall', 'm40', 'm42'):
        print(f'  {group}: ' + ', '.join(rows(group)))
    print('  held-out: not chosen; candidates from the importers, widest first (variables, generators, field):')
    for name, _, variables, generators, field in candidates()[:6]:
        bits = 31 if field == 'Mersenne-31' else FIELD_BITS[name.split('/')[0]]
        print(f'    {name}: {variables}, {generators}, {field}: '
              f'{held_out_problem(name, variables, (1 << bits) - 1) or "passes the rule"}')
    print('switches (key, option, issue, default, on, off)')
    for key, option, issue, default, on, off in SWITCHES:
        print(f"  {key}: {option} (#{issue}), {'on' if default else 'off'} by default, "
              f"{on or 'no flag (the default)'}, {off or 'no flag (the default)'}")
    print('jobs')
    for name in ORDER:
        spec = JOBS[name]
        allowance = f"{spec['allowance_s']} s" if spec['allowance_s'] else 'not estimated'
        for group, prefix, variants, grobx in spec['groups']:
            print(f"  {name}: {group} at {spec['workers']}, {spec['repetitions']} repetitions, "
                  f"{len(variants)} {prefix} arms{' and grobx plain and default' if grobx else ''}, "
                  f"allowance {allowance}: {spec['what']}")
    total = sum(JOBS[n]['allowance_s'] or 0 for n in ORDER)
    print(f'allowance without the held-out job: {total} s ({total / 3600:.1f} h)')


def self_test():
    assert variant_flags('default') == ('adaptive', []) and variant_flags('f4') == ('f4', [])
    none, every = variant_flags('none')[1], variant_flags('all')[1]
    assert '--no-reducer-support-mask' in none and '--support-term-sort' not in none
    assert '--support-term-sort' in every and not any(f.startswith('--no-') for f in every)
    assert len(none) == 5 and len(every) == 5      # the mask has no on flag, the support sort no off flag
    only = variant_flags('only-leads')[1]
    assert '--sparse-pair-leads' in only and sum(f.startswith('--no-') for f in only) == 4
    without = variant_flags('without-support')[1]
    assert '--support-term-sort' not in without and not any(f.startswith('--no-') for f in without)
    assert variant_flags('without-mask')[1].count('--no-reducer-support-mask') == 1
    try:
        variant_flags('only-nothing')
        raise AssertionError('an unknown switch was accepted')
    except ValueError:
        pass
    # Every flag the arms pass is one `examples/m34_matrix.rs` parses.
    source = (ROOT / 'examples/m34_matrix.rs').read_text()
    for _, option, _, _, on, off in SWITCHES:
        assert option.split('::')[1] in source
        assert all(f'"{flag}" =>' in source for flag in (on, off) if flag), option
    assert len(m40_rows()) == 24 and set(GUARD_SAMPLE) <= set(m40_rows())
    assert len(m42_rows()) == 6 and 'mq-dense-20-s20@m31' in m42_rows()
    known = frozen()
    assert all(r in known and re.fullmatch('[0-9a-f]{64}', known[r])
               for r in CHAIN + TALL + m40_rows() + m42_rows())
    m = json.loads(campaign.MANIFEST.read_text())
    widths = {r['id']: r['identity']['variables'] for r in m['rows']}
    assert [widths[r] for r in CHAIN + TALL] == [314, 612, 910, 1208]
    assert row_id('gamba/x-15') == 'x-15' and instance_name('x-15') == 'gamba/x-15'
    assert instance_name('eco-12@w59') == 'w59/eco-12' and row_id('w59/eco-12') == 'eco-12@w59'
    # The held-out rule on declared facts: no committed importer fixture passes it.
    found = candidates()
    assert found[0][:4] == ('air/poseidon2-air-chain-4', 'air', 1208, 1208)
    assert held_out_problem('air/poseidon2-air-chain-4', 1208, 2013265921).startswith('a Poseidon2 AIR')
    assert 'u64 modulus' in held_out_problem('halo2/poseidon', 141, (1 << 255) - 1)
    assert 'under the 100' in held_out_problem('acir/logic', 39, (1 << 254) - 1)
    assert held_out_problem('some/circuit', 400, 2013265921) is None
    bits = {name: (31 if field == 'Mersenne-31' else FIELD_BITS[importer])
            for name, importer, _, _, field in found}
    assert not [n for n, _, v, _, _ in found if held_out_problem(n, v, (1 << bits[n]) - 1) is None]
    record = generate('gen-chandrasekhar-h-4@w59', None, 'a' * 40)
    assert record['id'] == 'gen-chandrasekhar-h-4@w59' and len(record['variables']) == 4
    plain = grobx_request(record, 8, 60, GIB, False)
    assert plain['signatures'] is False and plain['exact_reduction'] and plain['workers'] == 8
    assert plain['modulus'] == CHARACTERISTIC['w59'] and plain['wall_ns'] == 60 * 10**9
    assert zeebra_argv('guard', 'none', 300, False)[6:10] == ['--wall-s', '300', '--engine', 'adaptive']
    wide = zeebra_argv('zeebra', 'f4', 600, True)
    assert wide[wide.index('--engine') + 1] == 'f4' and wide[wide.index('--wall-s') + 1] == '600'
    assert '--stages' in wide and '{rss_bytes}' in wide and wide[6:8] == ['--task', 'gb']
    assert set(ORDER) | {'laptop'} == set(JOBS) and re.fullmatch('[0-9a-f]{40}', grobx_pin())
    print('panel.py: self-test passed')


def main():
    if sys.argv[1:] == ['--self-test']:
        return self_test()
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    sub.add_parser('list')
    rec = sub.add_parser('records')
    for flag in ('--bin', '--commit', '--out'):
        rec.add_argument(flag, required=True)
    rec.add_argument('--air')
    rec.add_argument('--gamba')
    rec.add_argument('rows', nargs='+')
    plan = sub.add_parser('plan')
    plan.add_argument('job', choices=sorted(JOBS))
    for flag in ('--matrix', '--grobx', '--commit', '--agent', '--inputs'):
        plan.add_argument(flag, required=True)
    source = plan.add_mutually_exclusive_group(required=True)
    source.add_argument('--records')
    source.add_argument('--store', action='store_true')
    plan.add_argument('--mode', choices=('publication', 'dev'), default='publication')
    plan.add_argument('--workers', type=lambda s: [int(w) for w in s.split(',')])
    plan.add_argument('--repetitions', type=int)
    plan.add_argument('--wall-s', type=int, help="the solver's wall, in place of the job's")
    plan.add_argument('--budget-s', type=int, help="the child-wall allowance, in place of the job's")
    plan.add_argument('--cpus', default=campaign.FORCED_CPUS, help='CCDs 1 to 4 of the bench host')
    plan.add_argument('--row', action='append', help='only these rows of the job')
    plan.add_argument('--switch', action='append', default=[], choices=KEYS,
                      help='guards: also read this switch left out')
    plan.add_argument('--held-out', help='the row id that fills the held-out slot')
    chk = sub.add_parser('check')
    chk.add_argument('manifest')
    a = p.parse_args()
    if a.command == 'list':
        return listing()
    if a.command == 'check':
        return check(a.manifest)
    if not re.fullmatch('[0-9a-f]{40}', a.commit):
        p.error('--commit takes the full 40-hex commit the binaries were built from')
    try:
        if a.command == 'records':
            out = pathlib.Path(a.out)
            out.mkdir(parents=True, exist_ok=True)
            for rid in a.rows:
                record = generate(rid, a.bin, a.commit, a.air, a.gamba)
                (out / f'{rid}.json').write_text(json.dumps([record]))
                print(rid, record['normalized_input_digest'], len(record['variables']))
            return 0
        print(json.dumps(job(a), indent=1))
    except ValueError as e:
        print(f'panel.py: {e}', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
