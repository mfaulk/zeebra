#!/usr/bin/env python3
"""M36's scoreboard (#1331, for package A #1321): the seven-arm job manifests and the five-score reader.

    scoreboard.py inputs   --panel PANEL --catalog CATALOG --out DIR [--times RECORDS ...]
    scoreboard.py manifest --panel PANEL --inputs DIR --job probe|r-5|r-3|certified|extend \\
                           --zeebra BIN --zeebra-commit SHA --exact ARGS --probabilistic ARGS \\
                           --grobx BIN --grobx-gated BIN --gated-patch SHA256 \\
                           [--times RECORDS ...] [--rows ID,...] [--reps N] > manifest.json
    scoreboard.py extract  --job-dir DIR --inputs DIR --out RECORDS
    scoreboard.py score    --panel PANEL RECORDS [RECORDS ...] [--split development|untouched]

The plan is `docs/MILESTONE-PROBABILISTIC-SOLVING.md`; `README.md` here states how each of its rules
is read. Run `test_scoreboard.py` for the reader's behaviour on synthetic records.
"""
import argparse
import gzip
import json
import math
import random
import statistics
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import bench_stats  # noqa: E402
sys.path.insert(0, str(ROOT / 'tools' / 'external' / 'grobx-driver' / 'research' / 'm36-gates'))
import observe  # noqa: E402

CAP_S = 300                      # the in-solver cap, as M35
CAP_BYTES = 16 * 2**30
OUTPUT_BYTES = 32 << 30          # grobx prints its basis (research/1200-m35-publication/campaign.py)
LONG_S = 60                      # plan §8 rule 5: three repetitions over 60 s, five elsewhere
SEED = 1331
GROBX = dict(commit='8005a2a1670a7264617a6f49eeb2618d7fa21701',
             comparand='grobx 0.155.1 (M33 pin): research/m33-baseline/grobx-pin.sh, pins.json')

# The seven arms of plan §8 rule 4, as (manifest arm, workers). The two Zeebra arms run at 1 and 16.
EXACT, PROB = 'zeebra-exact', 'zeebra-prob'
GROBX_DEFAULT, GROBX_GATED, GROBX_CERTIFIED = 'grobx', 'grobx-gated', 'grobx-certified'
GROBX_PLAIN = observe.PLAIN      # unmodified grobx with `signatures: false` (#1332): its plain F4 route
ARMS = [(EXACT, 1), (PROB, 1), (EXACT, 16), (PROB, 16),
        (GROBX_DEFAULT, 1), (GROBX_GATED, 1), (GROBX_CERTIFIED, 1)]
PROBABILISTIC = {PROB}
# The arms of the `r-5`, `r-3` and `extend` jobs. M37 (`research/m37-scoreboard`) passes its own.
TIMED = [EXACT, PROB, GROBX_DEFAULT, GROBX_GATED]

# #1335: msolve's arms for the published scoreboard's unscored columns, as (arm, `-l` value). `2` is
# its exact sparse linear algebra and its default; 42 and 44 are its probabilistic linearizations.
MSOLVE = {'msolve-exact': '2', 'msolve-prob-42': '42', 'msolve-prob-44': '44'}
MSOLVE_PIN = dict(commit='b364edcb',
                  comparand='msolve 0.11.0 release tarball: tools/external/provision.sh, pins.json')
MSOLVE_BITS = 31                 # msolve reads primes below 2^31
# Groebner.jl's arms, as (arm, the driver's mode). Its default reducer is randomized and states no
# bound; `certify=true` is its exact route. `tools/external/groebner-jl-m36.jl` is the driver.
GROEBNER_JL = {'groebner-jl': 'default', 'groebner-jl-certified': 'certified'}
# `commit` is the package's git-tree-sha1 in the provisioned depot's Manifest.toml.
GROEBNER_JL_PIN = dict(commit='c9197abb898233928ea1c110a1882629920a6b7c',
                       comparand='Groebner.jl 0.10.11 under Julia 1.11.7: tools/external/provision.sh')
# What each arm's result is guaranteed to be. A table never puts two classes in one column
# (#1222, #1201). Only Zeebra's probabilistic arm states a failure bound.
EXACT_CLASS, STATED, UNSTATED = 'exact', 'probabilistic, bound stated', 'probabilistic, no bound stated'
GUARANTEE = {EXACT: EXACT_CLASS, PROB: STATED, GROBX_DEFAULT: UNSTATED, GROBX_GATED: EXACT_CLASS,
             GROBX_CERTIFIED: EXACT_CLASS, 'msolve-exact': EXACT_CLASS, 'msolve-prob-42': UNSTATED,
             'msolve-prob-44': UNSTATED, 'groebner-jl': UNSTATED, 'groebner-jl-certified': EXACT_CLASS,
             GROBX_PLAIN: UNSTATED}

# Plan §1. Each score is (Zeebra arm, grobx arm); Q2 and Q4 are read against both exact grobx arms.
SCORES = [
    ('Q1', 'one worker, probabilistic', (PROB, 1), (GROBX_DEFAULT, 1)),
    ('Q2a', 'one worker, exact; grobx-certified', (EXACT, 1), (GROBX_CERTIFIED, 1)),
    ('Q2b', 'one worker, exact; grobx random tests off (modified)', (EXACT, 1), (GROBX_GATED, 1)),
    ('Q3', '16 workers, probabilistic', (PROB, 16), (GROBX_DEFAULT, 1)),
    ('Q4a', '16 workers, exact; grobx-certified', (EXACT, 16), (GROBX_CERTIFIED, 1)),
    ('Q4b', '16 workers, exact; grobx random tests off (modified)', (EXACT, 16), (GROBX_GATED, 1)),
    ('P', 'one point, verified', ('zeebra-point', 1), ('grobx-point', 1)),
]
# Plan §6.
GEO_MAX, UPPER_MAX, ROW_MAX = 1.00, 1.05, 1.10
Q3_SHARE, Q3_FAMILIES = 0.87, 2
TRUNCATED_R = 0.5                # plan §8 rule 3: certified still running at 2x Zeebra's median
BOUND_TARGET = {64: 2.0 ** -32, 31: 2.0 ** -30}


def name(arm, workers):
    return f'{arm}@{workers}'


def read_jsonl(path):
    opener = gzip.open if str(path).endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f if line.strip()]


def load_panel(path):
    panel = json.loads(Path(path).read_text())
    for row in panel['rows']:
        missing = {'id', 'regime', 'lineage', 'bits', 'split'} - set(row)
        if missing:
            raise SystemExit(f'panel row {row.get("id")!r} lacks {sorted(missing)}')
    return panel


def key(record_id):
    row, field = record_id.split('@')
    return f'{field}/{row}'


# ------------------------------------------------------------------------------------------------
# Inputs and manifests.
# ------------------------------------------------------------------------------------------------

def medians(paths, arm=EXACT, workers=1):
    """Median library-call seconds per row for one arm, over complete clean attempts."""
    by = defaultdict(list)
    for path in paths or []:
        for r in read_jsonl(path):
            if (r['arm'], r.get('workers', 1)) == (arm, workers) and r['status'] == 'complete' \
                    and not r.get('contaminated'):
                by[r['id']].append(r['call_ns'] / 1e9)
    return {rid: statistics.median(v) for rid, v in by.items()}


def slowest(paths):
    """The slowest arm's median per row, which rule 5's 60 s class is read from. A row with
    attempts and none complete is infinitely slow: it belongs to the long class."""
    by = defaultdict(lambda: defaultdict(list))
    seen = set()
    for path in paths or []:
        for r in read_jsonl(path):
            seen.add(r['id'])
            if r['status'] == 'complete' and not r.get('contaminated'):
                by[r['id']][name(r['arm'], r.get('workers', 1))].append(r['call_ns'] / 1e9)
    slow = {rid: max(statistics.median(v) for v in arms.values()) for rid, arms in by.items()}
    return {**{rid: float('inf') for rid in seen}, **slow}


def certified_deadline_s(zeebra_median_s):
    return 2 * zeebra_median_s


def write_inputs(panel, catalog, out, times):
    """One directory per panel row: the record and the grobx requests.

    `grobx-certified.json`'s deadline is twice Zeebra's exact one-worker median from `times`, or the cap
    on a row Zeebra did not finish. It is written only when `times` is given.
    """
    records = {r['id']: r for r in json.loads(Path(catalog).read_text())}
    zeebra = medians(times)
    sys.path.insert(0, str(ROOT / 'tools'))
    import m34_public_corpus as public  # noqa: E402
    written = []
    for row in panel['rows']:
        record = records[row['id']]
        d = Path(out, key(row['id']))
        d.mkdir(parents=True, exist_ok=True)
        (d / 'record.json').write_text('[\n' + json.dumps(record, sort_keys=True) + '\n]\n')
        base = dict(variables=record['variables'], modulus=int(record['field']['characteristic']),
                    order='grevlex', workers=1, generators=public.generator_texts(record),
                    wall_ns=CAP_S * 10**9, rss_bytes=CAP_BYTES)
        # #1476: every grobx request asks for the digest and not the basis text. A full reply's
        # texts made one 680-attempt journal 11 GB, and `extract` parsed them for over an hour.
        (d / 'grobx.json').write_text(json.dumps(dict(base, mode='raw', digest_only=True)))
        (d / 'grobx-plain.json').write_text(json.dumps(dict(base, mode='raw', signatures=False,
                                                            digest_only=True)))
        if True:  # msolve's input format, which the Groebner.jl driver reads too
            (d / 'in.ms').write_text(','.join(record['variables']) + '\n' + record['field']['characteristic']
                                     + '\n' + ',\n'.join(base['generators']) + '\n')
        if times:
            # A row Zeebra did not finish has no median to double: the arm runs to the cap.
            deadline = min(CAP_S, certified_deadline_s(zeebra.get(row['id'], CAP_S)))
            (d / 'grobx-certified.json').write_text(json.dumps(
                dict(base, mode='certified', digest_only=True, wall_ns=int(deadline * 1e9))))
        written.append(row['id'])
    return written


# What each profile is, for the manifest's `build.flags` (#1173, #1459).
PROFILES = {'release': 'thin LTO, codegen-units 16', 'release-fat': 'fat LTO, codegen-units 1'}


def zeebra_arm(arm, binary, commit, engine_args, workers, profile='release'):
    return dict(name=arm, commit=commit, binary=str(binary), sha256=sha(binary),
                build=dict(profile=profile,
                           flags=f'--features research-sigf4; {PROFILES[profile]} (Cargo.toml)',
                           recipe=f'git archive {commit} | tar -x; cargo build --profile {profile} '
                                  '--features research-sigf4 --example m34_matrix'),
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                      '--wall-s', str(CAP_S), *engine_args],
                workers=workers, library='zeebra')


def grobx_arm(arm, binary, request, patch=None, profile='release'):
    comparand = GROBX['comparand'] if patch is None else \
        f'{GROBX["comparand"]}; MODIFIED: #714 random-test gates, patch sha256 {patch} (#1332)'
    out = dict(name=arm, commit=GROBX['commit'], binary=str(binary), sha256=sha(binary),
               # The driver restates Zeebra's two profiles and is built with the one the Zeebra
               # arms use, so no ratio mixes them.
               build=dict(profile=profile, flags=f'{PROFILES[profile]}, -C target-cpu=x86-64-v3',
                          recipe=comparand, comparand=comparand),
               argv=[f'{{inputs[{request}]}}'], workers=[1], library=arm)
    if patch is not None:
        out['configuration'] = 'modified'
        out['patch_sha256'] = patch  # the provisioner's identity digest (m36-gates/provision.py)
    return out


def msolve_arm(arm, binary):
    return dict(name=arm, commit=MSOLVE_PIN['commit'], binary=str(binary), sha256=sha(binary),
                build=dict(profile='release', flags='as provisioned (pins.json)',
                           recipe=MSOLVE_PIN['comparand'], comparand=MSOLVE_PIN['comparand']),
                argv=['-f', '{inputs[ms]}', '-o', '/dev/stdout', '-t', '{workers}', '-g', '2',
                      '-l', MSOLVE[arm]],
                workers=[1, 16], library='msolve', guarantee=GUARANTEE[arm])


def write_groebner_jl_launcher(path, julia, depot):
    """A launcher `tools/bench-job` can copy: a copied `julia` cannot find its libraries, so the
    arm's binary is this script, with the interpreter, its depot and the driver by absolute path."""
    driver = ROOT / 'tools/external/groebner-jl-m36.jl'
    path = Path(path)
    path.write_text('#!/bin/sh\n# usage: THREADS IN.ms default|certified\n'
                    f'# driver sha256 {sha(driver)}\n'
                    f'JULIA_DEPOT_PATH="{depot}" exec "{julia}" --startup-file=no -t "$1" "{driver}" "$2" "$3"\n')
    path.chmod(0o755)
    return path


def groebner_jl_arm(arm, launcher):
    return dict(name=arm, commit=GROEBNER_JL_PIN['commit'], binary=str(launcher), sha256=sha(launcher),
                build=dict(profile='release', flags='as provisioned (pins.json)',
                           recipe=GROEBNER_JL_PIN['comparand'], comparand=GROEBNER_JL_PIN['comparand']),
                argv=['{workers}', '{inputs[ms]}', GROEBNER_JL[arm]],
                workers=[1, 16], library='groebner-jl', guarantee=GUARANTEE[arm])


def sha(path):
    import hashlib
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def cells(job, panel, times, rows, groebner_jl=False, timed=None):
    """(row id, arm) for one job. `probe` is Zeebra exact at one worker, once, for rule 5's class
    and the certified deadline; `r-5` and `r-3` are the six timed arms by class; `certified` is the
    truncated exact arm; `extend` adds repetitions to the rows named."""
    ids = [r['id'] for r in panel['rows']]
    if job == 'probe':
        return [(rid, EXACT) for rid in ids]
    if job == 'certified':
        return [(rid, GROBX_CERTIFIED) for rid in ids]
    if job == 'plain':
        return [(rid, arm) for rid in ids for arm in (PROB, GROBX_PLAIN)]
    if job == 'comparands':
        return [(r['id'], arm) for r in panel['rows'] if r['bits'] <= MSOLVE_BITS for arm in MSOLVE] \
            + [(r['id'], arm) for r in panel['rows'] for arm in (GROEBNER_JL if groebner_jl else ())]
    timed = TIMED if timed is None else timed
    if job == 'extend':
        return [(rid, arm) for rid in rows for arm in timed]
    slow = slowest(times)
    missing = [rid for rid in ids if rid not in slow]
    if missing:
        raise SystemExit(f'{job}: no completed time for {missing}; run the probe job first')
    want_long = job == 'r-3'
    return [(rid, arm) for rid in ids if (slow[rid] > LONG_S) == want_long for arm in timed]


def manifest(a):
    panel = load_panel(a.panel)
    if getattr(a, 'split', None):
        panel = dict(panel, rows=[r for r in panel['rows'] if r['split'] == a.split])
        if not panel['rows']:
            raise SystemExit(f'no {a.split} rows in the panel')
    rows = a.rows.split(',') if a.rows else []
    chosen = cells(a.job, panel, a.times, rows, groebner_jl=bool(getattr(a, 'groebner_jl', None)),
                   timed=getattr(a, 'timed', None))
    if a.job == 'certified':
        absent = [rid for rid, _ in chosen if not Path(a.inputs, key(rid), 'grobx-certified.json').is_file()]
        if absent:
            raise SystemExit(f'certified: no deadline written for {absent}; rerun inputs with --times')
    by_arm = defaultdict(list)
    for rid, arm in chosen:
        by_arm[arm].append(key(rid))
    builders = {
        EXACT: lambda: zeebra_arm(EXACT, a.zeebra, a.zeebra_commit, a.exact.split(),
                                  [1] if a.job == 'probe' else [1, 16], a.profile),
        PROB: lambda: zeebra_arm(PROB, a.zeebra, a.zeebra_commit, a.probabilistic.split(), [1, 16], a.profile)
        if a.job != 'plain' else
        zeebra_arm(PROB, a.zeebra, a.zeebra_commit, [*a.probabilistic.split(), '--stages'], [1], a.profile),
        GROBX_PLAIN: lambda: grobx_arm(GROBX_PLAIN, a.grobx, 'grobx_plain', profile=a.profile),
        GROBX_DEFAULT: lambda: grobx_arm(GROBX_DEFAULT, a.grobx, 'grobx', profile=a.profile),
        GROBX_GATED: lambda: grobx_arm(GROBX_GATED, a.grobx_gated, 'grobx', patch=a.gated_patch,
                                       profile=a.profile),
        GROBX_CERTIFIED: lambda: grobx_arm(GROBX_CERTIFIED, a.grobx, 'grobx_certified', profile=a.profile),
    }
    builders.update({arm: (lambda arm=arm: msolve_arm(arm, a.msolve)) for arm in MSOLVE})
    builders.update({arm: (lambda arm=arm: groebner_jl_arm(arm, a.groebner_jl)) for arm in GROEBNER_JL})
    arms = [dict(builders[arm](), instances=sorted(names)) for arm, names in sorted(by_arm.items())]
    files = dict(record='record.json', grobx='grobx.json')
    if a.job == 'comparands':
        files = dict(record='record.json', ms='in.ms')
    if a.job == 'plain':
        files = dict(record='record.json', grobx_plain='grobx-plain.json')
    if a.job == 'certified':
        files['grobx_certified'] = 'grobx-certified.json'
    instances = []
    for rid in sorted({rid for rid, _ in chosen}):
        d = Path(a.inputs, key(rid))
        instances.append(dict(name=key(rid), params=dict(id=rid),
                              inputs={k: dict(path=str((d / f).resolve()), sha256=sha(d / f))
                                      for k, f in files.items()}))
    reps = dict(probe=1, certified=1, extend=a.reps or 4, comparands=a.reps or 3, plain=a.reps or 3).get(
        a.job, {'r-5': 5, 'r-3': 3}.get(a.job))
    workers = sorted({w for arm in arms for w in arm['workers']})
    m = dict(schema='bench-job-manifest-v1', mode=a.mode,
             context=dict(issue=a.issue, agent=a.agent, job=a.job), arms=arms, instances=instances,
             run=dict(workers=workers, cpus=a.cpus, repetitions=reps, interleave='rotate', seeds=[0],
                      retries=0, mode_wait_seconds=3600,
                      limits=dict(wall_seconds=CAP_S + 30, kill_after_seconds=30, rss_bytes=CAP_BYTES,
                                  live_bytes=None, output_bytes=OUTPUT_BYTES)))
    return m


# ------------------------------------------------------------------------------------------------
# Extraction: a job's journal to attempt records.
# ------------------------------------------------------------------------------------------------

def parse_reply(arm, stdout, record, patch=None):
    """(status, call_ns, digest, extra) from one attempt's last stdout line. `patch` is the gated
    arm's patch digest from its manifest; a gated reply from another build is not counted."""
    if arm in MSOLVE:
        # msolve prints its basis as text and no clock of its own: the row is timed by the
        # process, startup and printing included, which `extract` records as `clock`.
        text = stdout.decode(errors='replace')
        if '[' not in text or ']' not in text:
            return 'unparsed', None, None, {}
        sys.path.insert(0, str(ROOT / 'tools'))
        import m34_public_corpus as public  # noqa: E402
        basis = public.parse_grobx_basis(text[text.find('['):text.rfind(']') + 1], record['variables'])
        return 'complete', None, public.basis_digest(record, basis), dict(clock='process')
    try:
        reply = json.loads(stdout.decode(errors='replace').strip().splitlines()[-1])
    except (ValueError, IndexError):
        return 'unparsed', None, None, {}
    if arm in GROEBNER_JL:
        sys.path.insert(0, str(ROOT / 'tools'))
        import m34_public_corpus as public  # noqa: E402
        if reply.get('status') != 'complete' or reply.get('certify') != (arm == 'groebner-jl-certified'):
            return 'unparsed', None, None, {}
        basis = public.parse_grobx_basis(reply['basis'], record['variables'])
        return 'complete', reply.get('solve_ns'), public.basis_digest(record, basis), {}
    if arm in (EXACT, PROB):
        status = reply.get('status')
        # `call_peak_rss_bytes` is the library's peak plus the parsed input, read before the digest
        # renders the basis (#1294); M37's memory table reads it (#1424).
        extra = dict(route=reply.get('route'), error=reply.get('error'),
                     call_peak_rss_bytes=reply.get('call_peak_rss_bytes'))
        if arm in PROBABILISTIC:
            # The probabilistic arm's whole-call bound, as the M36 contract (#1326) states it.
            # m34_matrix prints it as a decimal string: its record format has no floats.
            bound = reply.get('failure_bound')
            extra['failure_bound'] = None if bound is None else float(bound)
            if reply.get('stages') is not None:
                extra['stages'] = reply['stages']
        return status, reply.get('call_ns'), reply.get('basis_sha256') if status == 'complete' else None, extra
    deadline = (reply.get('input') or {}).get('wall_ns')
    extra = dict(deadline_ns=deadline, stopped=reply.get('stopped'),
                 kernel_peak_rss_bytes=reply.get('kernel_peak_rss_bytes'))
    if reply.get('call_peak_rss_bytes') is not None:
        # The driver's peak when grobx returned, before the reply is digested or printed (#1476).
        extra['call_peak_rss_bytes'] = reply['call_peak_rss_bytes']
    if arm == GROBX_GATED:
        identity = json.loads(reply.get('research_identity') or '{}')
        extra['patch_digest'] = identity.get('digest')
    if reply.get('stopped'):
        return 'stopped', reply.get('solve_ns'), None, extra
    # #1332: an arm is what its run reports, not what its request asked for.
    reason = observe.observed(arm, reply)
    if reason is None and arm == GROBX_GATED and patch is not None and extra['patch_digest'] != patch:
        reason = f'patch digest {extra["patch_digest"]} is not the manifest\'s {patch}'
    if reason is not None:
        return 'unobserved', reply.get('solve_ns'), None, dict(extra, unobserved=reason)
    if arm == GROBX_CERTIFIED:
        return ('complete' if reply.get('certified') else 'uncertified'), reply.get('solve_ns'), None, extra
    if reply.get('basis') is None:
        # A digest-only reply (#1476): the driver computed `reduced-basis-v1` itself. One without
        # the digest is from a driver older than the request and cannot be compared.
        digest = reply.get('basis_reduced_v1')
        return ('complete' if digest else 'unparsed'), reply.get('solve_ns'), digest, extra
    sys.path.insert(0, str(ROOT / 'tools'))
    import m34_public_corpus as public  # noqa: E402
    digest = public.basis_digest(record, public.parse_grobx_basis(reply['basis'], record['variables']))
    return 'complete', reply.get('solve_ns'), digest, extra


def extract(a):
    sys.path.insert(0, str(ROOT / 'tools' / 'external'))
    import attempt_journal as aj  # noqa: E402
    state = aj.load(Path(a.job_dir) / 'journal')
    manifest_arms = {arm['name']: arm for arm in json.loads((Path(a.job_dir) / 'manifest.json').read_text())['arms']}
    session = (state['stop'] or {}).get('contamination') or {}
    out = []
    for attempt in state['attempts']:
        cell, md = attempt['cell'], attempt['metadata']
        field, row = cell['instance'].split('/')
        record = json.loads(Path(a.inputs, cell['instance'], 'record.json').read_text())[0]
        verdict = (md.get('contamination') or {}).get('verdict')
        if attempt['status'] == 'ok':
            status, call_ns, digest, extra = parse_reply(cell['arm'], attempt['stdout'], record,
                                                         patch=manifest_arms[cell['arm']].get('patch_sha256'))
        else:
            status, call_ns, digest, extra = attempt['status'], None, None, {}
        if extra.get('clock') == 'process':
            call_ns = md['process_wall_ns']
        out.append(dict(id=f'{row}@{field}', arm=cell['arm'], workers=cell['workers'], rep=cell['rep'],
                        job=state['header']['bench_job']['job_id'], attempt=md['attempt_id'],
                        harness_status=attempt['status'], status=status, call_ns=call_ns,
                        process_wall_ns=md['process_wall_ns'], peak_rss_bytes=md['observed_peak_rss_bytes'],
                        solver_peak_rss_bytes=md.get('solver_peak_rss_bytes'),
                        basis_sha256=digest, guarantee=GUARANTEE.get(cell['arm']),
                        modified=manifest_arms[cell['arm']].get('configuration') == 'modified',
                        contaminated=bool(verdict and verdict['contaminated'])
                        or md['attempt_id'] in session.get('flagged', {}), **extra))
    write_jsonl(a.out, out)
    print(f'{len(out)} attempts -> {a.out}', file=sys.stderr)


def write_jsonl(path, records):
    payload = ''.join(json.dumps(r, sort_keys=True) + '\n' for r in records).encode()
    path = Path(path)
    path.write_bytes(gzip.compress(payload, mtime=0) if path.suffix == '.gz' else payload)


# ------------------------------------------------------------------------------------------------
# The reader.
# ------------------------------------------------------------------------------------------------

def geo(values):
    return math.exp(statistics.mean(math.log(v) for v in values))


class Rows:
    """Attempts by row and by arm@workers. Clean complete attempts are the samples."""

    def __init__(self, records):
        self.all = defaultdict(lambda: defaultdict(list))
        self.ok = defaultdict(lambda: defaultdict(list))
        for r in records:
            arm = name(r['arm'], r.get('workers', 1))
            self.all[r['id']][arm].append(r)
            if r['status'] == 'complete' and not r.get('contaminated'):
                self.ok[r['id']][arm].append(r)

    def truncated(self, rid, arm):
        """A certified arm with no completion and an attempt stopped at its deadline (rule 3)."""
        return not self.ok[rid][arm] and any(
            r['status'] == 'stopped' and not r.get('contaminated') and r.get('deadline_ns')
            and r.get('call_ns') is not None and r['call_ns'] >= r['deadline_ns'] * 0.99
            for r in self.all[rid][arm])

    def digests(self, rid):
        return {r['basis_sha256'] for arm in self.ok[rid].values() for r in arm if r.get('basis_sha256')}


def by_rep(recs):
    """Seconds by (job, repetition): repetitions restart in each job, and the rotation interleaves
    a job's arms within one repetition, which is what pairs them."""
    out = {}
    for r in recs:
        out.setdefault((r.get('job'), r['rep']), r['call_ns'] / 1e9)
    return out


def row_ratio(rows, rid, num, den, seed, draws=bench_stats.DRAWS):
    """`(kind, Interval or None)` for one row: 'ratio', 'truncated', or 'incomplete'.

    Paired by repetition where both arms hold the same repetitions, as the rotation interleaves them;
    otherwise each side is resampled independently (a one-attempt arm, such as the certified one).
    """
    a, b = rows.ok[rid][num], rows.ok[rid][den]
    if a and not b and den.startswith(GROBX_CERTIFIED) and rows.truncated(rid, den):
        return 'truncated', bench_stats.Interval(TRUNCATED_R, TRUNCATED_R, TRUNCATED_R, len(a), 0)
    if not (a and b):
        return 'incomplete', None
    pa, pb = by_rep(a), by_rep(b)
    common = sorted(set(pa) & set(pb))
    if len(common) >= 3 and len(common) == len(pa) == len(pb):
        return 'ratio', bench_stats.paired_ratio(bench_stats.paired_ratios(pa, pb), seed=seed, draws=draws)
    return 'ratio', bench_stats.independent_ratio([r['call_ns'] / 1e9 for r in a],
                                                  [r['call_ns'] / 1e9 for r in b], seed=seed, draws=draws)


def regime_geo(rows, ids, lineage_of, num, den, rng, draws=bench_stats.DRAWS):
    """Geometric mean within each lineage, then across lineages, with a bootstrap over each row's
    repetitions (paired where the row's ratio is). A truncated row enters at its 0.5 bound, which
    overstates its R, so the aggregate errs against Zeebra."""
    samplers = {}
    for rid in ids:
        kind, ci = row_ratio(rows, rid, num, den, seed=f'{SEED}/{rid}/{num}/{den}', draws=draws)
        a, b = by_rep(rows.ok[rid][num]), by_rep(rows.ok[rid][den])
        common = sorted(set(a) & set(b))
        if kind == 'truncated':
            samplers[rid] = (TRUNCATED_R, lambda: TRUNCATED_R)
        elif len(common) >= 3 and len(common) == len(a) == len(b):
            ratios = [a[k] / b[k] for k in common]
            samplers[rid] = (ci.median, lambda r=ratios: statistics.median(rng.choices(r, k=len(r))))
        else:
            av, bv = list(a.values()), list(b.values())
            samplers[rid] = (ci.median, lambda av=av, bv=bv: statistics.median(rng.choices(av, k=len(av)))
                             / statistics.median(rng.choices(bv, k=len(bv))))

    def point(resample):
        by = defaultdict(list)
        for rid in ids:
            fixed, draw = samplers[rid]
            by[lineage_of[rid]].append(draw() if resample else fixed)
        return geo([geo(v) for v in by.values()])

    est = point(False)
    boot = sorted(point(True) for _ in range(draws))
    return est, boot[int(0.025 * len(boot))], boot[int(0.975 * len(boot)) - 1]


def bound_check(rows, ids, arm, bits_of):
    """(ok, worst, missing rows) for a probabilistic arm's stated whole-call bound (plan §6)."""
    worst, missing, ok = 0.0, [], True
    for rid in ids:
        for r in rows.ok[rid][arm]:
            bound = r.get('failure_bound')
            if bound is None:
                missing.append(rid)
                ok = False
                break
            worst = max(worst, bound)
            if bound > BOUND_TARGET[64 if bits_of[rid] > 32 else 31]:
                ok = False
    return ok, worst, sorted(set(missing))


def read_score(rows, panel_rows, num, den, rng, draws=bench_stats.DRAWS):
    """Plan §6 for one (Zeebra arm, grobx arm): per row, per regime, and the verdict."""
    lineage_of = {r['id']: r['lineage'] for r in panel_rows}
    bits_of = {r['id']: r['bits'] for r in panel_rows}
    regimes = defaultdict(list)
    for r in panel_rows:
        regimes[r['regime']].append(r['id'])
    per_row, reasons = {}, []
    for rid in lineage_of:
        kind, ci = row_ratio(rows, rid, num, den, seed=f'{SEED}/{rid}/{num}/{den}', draws=draws)
        per_row[rid] = (kind, ci)
        if len(rows.digests(rid)) > 1:
            reasons.append(f'{rid}: bases disagree')
    incomplete = [rid for rid, (kind, _) in per_row.items() if kind == 'incomplete']
    if incomplete:
        reasons.append(f'incomplete: {", ".join(sorted(incomplete))}')
    over = [rid for rid, (kind, ci) in per_row.items() if kind == 'ratio' and ci.median > ROW_MAX]
    if over:
        reasons.append(f'row median above {ROW_MAX}: {", ".join(sorted(over))}')
    per_regime = {}
    for regime, ids in sorted(regimes.items()):
        have = [rid for rid in ids if per_row[rid][0] != 'incomplete']
        if not have:
            per_regime[regime] = None
            continue
        est, lo, hi = regime_geo(rows, have, lineage_of, num, den, rng, draws)
        per_regime[regime] = (est, lo, hi, len(have) == len(ids))
        if len(have) == len(ids) and not (est <= GEO_MAX and hi <= UPPER_MAX):
            reasons.append(f'{regime}: geometric mean {est:.3f} (upper {hi:.3f}) misses '
                           f'≤ {GEO_MAX:.2f} / ≤ {UPPER_MAX:.2f}')
    bound = None
    if num.split('@')[0] in PROBABILISTIC:
        ok, worst, missing = bound_check(rows, list(lineage_of), num, bits_of)
        bound = (ok, worst, missing)
        if missing:
            reasons.append(f'bound unstated: {", ".join(missing)}')
        elif not ok:
            reasons.append(f'bound {worst:.3g} above the target')
    met = not reasons
    stretch = met and all(kind == 'truncated' or ci.hi < 1.0 for kind, ci in per_row.values())
    return dict(per_row=per_row, per_regime=per_regime, met=met, stretch=stretch, reasons=reasons,
                bound=bound)


def q3_condition(rows, panel_rows, rng, draws=bench_stats.DRAWS):
    """Plan §6: probabilistic ÷ exact at 16 workers at most 0.87 on two families (lineages).

    A family qualifies when every one of its rows completed on both arms and its geometric mean is at
    most 0.87. Returns (passed, {lineage: (estimate, lo, hi) or None})."""
    by = defaultdict(list)
    for r in panel_rows:
        by[r['lineage']].append(r['id'])
    num, den = name(PROB, 16), name(EXACT, 16)
    out = {}
    for lineage, ids in sorted(by.items()):
        if any(not (rows.ok[rid][num] and rows.ok[rid][den]) for rid in ids):
            out[lineage] = None
            continue
        est, lo, hi = regime_geo(rows, ids, {rid: lineage for rid in ids}, num, den, rng, draws)
        out[lineage] = (est, lo, hi)
    passed = sum(1 for v in out.values() if v and v[0] <= Q3_SHARE) >= Q3_FAMILIES
    return passed, out


def straddling(result):
    """Rows whose interval contains the row gate, where rule 5 allows more repetitions."""
    return sorted(rid for rid, (kind, ci) in result['per_row'].items()
                  if kind == 'ratio' and ci.lo <= ROW_MAX <= ci.hi)


def score_all(records, panel_rows, draws=bench_stats.DRAWS):
    rows = Rows(records)
    rng = random.Random(SEED)
    results = {}
    present = {arm for rid in rows.all for arm in rows.all[rid]}
    for label, what, num, den in SCORES:
        num, den = name(*num), name(*den)
        if num not in present and den not in present:
            results[label] = dict(unread=True, what=what, num=num, den=den)
            continue
        results[label] = dict(read_score(rows, panel_rows, num, den, rng, draws), what=what, num=num, den=den)
    if not results['Q3'].get('unread'):
        passed, families = q3_condition(rows, panel_rows, rng, draws)
        results['Q3']['condition'] = (passed, families)
        if not passed:
            exact = read_score(rows, panel_rows, name(EXACT, 16), name(GROBX_DEFAULT, 1), rng, draws)
            results['Q3']['exact_engine'] = exact
    return results


def verdict(result):
    if result.get('unread'):
        return 'not read (no attempts)'
    if 'condition' in result and not result['condition'][0]:
        exact = result['exact_engine']
        return ('met by the exact engine' if exact['met'] else 'missed') + \
            ' (second condition failed: probabilistic ÷ exact at 16 workers > 0.87 on fewer than two families)'
    if result['met']:
        return 'met' + ('; strict dominance' if result['stretch'] else '')
    return 'missed: ' + '; '.join(result['reasons'])


def render(results, panel_rows):
    regime_of = {r['id']: r['regime'] for r in panel_rows}
    lines = ['## Scores (plan §6)', '',
             '| Score | Arms | Regime geometric means (95%) | Verdict |', '|---|---|---|---|']
    for label, result in results.items():
        if result.get('unread'):
            lines.append(f'| {label} | `{result["num"]}` ÷ `{result["den"]}` | — | {verdict(result)} |')
            continue
        regimes = '; '.join(
            f'{g}: —' if v is None else f'{g}: {"" if v[3] else "("}{v[0]:.3f} ({v[1]:.3f}–{v[2]:.3f})'
                                        f'{"" if v[3] else ", completed rows only)"}'
            for g, v in result['per_regime'].items())
        lines.append(f'| {label} | `{result["num"]}` ÷ `{result["den"]}` | {regimes} | {verdict(result)} |')
    for label, result in results.items():
        if result.get('unread'):
            continue
        lines += ['', f'### {label}: {result["what"]}', '']
        if result.get('bound'):
            ok, worst, missing = result['bound']
            stated = 'none stated' if missing and not worst else f'worst stated {worst:.3g}'
            lines.append(f'Whole-call failure bound: {stated}; '
                         f'{"within the target" if ok else "NOT within the target"}'
                         f'{"; unstated on " + ", ".join(missing) if missing else ""}.')
            lines.append('')
        lines += ['| Row | Regime | R | 95% | n |', '|---|---|--:|---|---|']
        for rid, (kind, ci) in result['per_row'].items():
            if kind == 'incomplete':
                lines.append(f'| `{rid}` | {regime_of[rid]} | incomplete | | |')
            elif kind == 'truncated':
                lines.append(f'| `{rid}` | {regime_of[rid]} | < {TRUNCATED_R} (certified truncated) | | {ci.n}/0 |')
            else:
                lines.append(f'| `{rid}` | {regime_of[rid]} | {ci.median:.3f} | {ci.lo:.3f}–{ci.hi:.3f} '
                             f'| {ci.n}/{ci.n_ref} |')
        more = straddling(result)
        if more:
            lines += ['', f'Intervals straddling {ROW_MAX}: {", ".join(more)} (rule 5 allows more repetitions).']
        if 'condition' in result:
            passed, families = result['condition']
            fam = '; '.join(f'{k}: —' if v is None else f'{k}: {v[0]:.3f} ({v[1]:.3f}–{v[2]:.3f})'
                            for k, v in families.items())
            lines += ['', f'Second condition (probabilistic ÷ exact at 16 workers ≤ {Q3_SHARE} on '
                          f'{Q3_FAMILIES} families): {"passed" if passed else "failed"}. {fam}']
    return '\n'.join(lines)


def score(a):
    panel = load_panel(a.panel)
    panel_rows = [r for r in panel['rows'] if a.split is None or r['split'] == a.split]
    records = [r for path in a.records for r in read_jsonl(path)]
    print(render(score_all(records, panel_rows), panel_rows))


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='cmd', required=True)
    i = sub.add_parser('inputs')
    i.add_argument('--panel', required=True)
    i.add_argument('--catalog', required=True)
    i.add_argument('--out', required=True)
    i.add_argument('--times', nargs='*')
    i.add_argument('--groebner-jl-launcher', nargs=2, metavar=('JULIA', 'DEPOT'),
                   help='also write OUT/groebner-jl.sh for this julia binary and depot')
    m = sub.add_parser('manifest')
    m.add_argument('--panel', required=True)
    m.add_argument('--inputs', required=True)
    m.add_argument('--job', required=True, choices=('probe', 'r-5', 'r-3', 'certified', 'extend', 'comparands', 'plain'))
    m.add_argument('--zeebra', required=True)
    m.add_argument('--zeebra-commit', required=True)
    m.add_argument('--profile', default='release', choices=sorted(PROFILES),
                   help='the cargo profile every Rust arm was built with (#1459)')
    m.add_argument('--exact', default='--engine adaptive')
    m.add_argument('--probabilistic', required=True,
                   help='the m34_matrix flags of the probabilistic route, once B/F provide one')
    m.add_argument('--grobx', required=True)
    m.add_argument('--grobx-gated', required=True)
    m.add_argument('--gated-patch', required=True, help='sha256 of the #714 gate patch (#1332)')
    m.add_argument('--msolve', default=str(Path.home() / '.local/opt/zeebra-ext/bin/msolve'))
    m.add_argument('--groebner-jl', help='the launcher `inputs --groebner-jl-launcher` wrote; '
                                         'adds the Groebner.jl arms to the comparands job')
    m.add_argument('--times', nargs='*')
    m.add_argument('--split', choices=('development', 'untouched'),
                   help='restrict the job to one split of the panel')
    m.add_argument('--rows')
    m.add_argument('--reps', type=int)
    m.add_argument('--mode', default='publication', choices=('dev', 'publication'))
    m.add_argument('--issue', type=int, default=1321)
    m.add_argument('--agent', required=True)
    m.add_argument('--cpus', default='8-23')
    e = sub.add_parser('extract')
    e.add_argument('--job-dir', required=True)
    e.add_argument('--inputs', required=True)
    e.add_argument('--out', required=True)
    s = sub.add_parser('score')
    s.add_argument('--panel', required=True)
    s.add_argument('records', nargs='+')
    s.add_argument('--split', choices=('development', 'untouched'))
    a = p.parse_args()
    if a.cmd == 'inputs':
        rows = write_inputs(load_panel(a.panel), a.catalog, a.out, a.times)
        if a.groebner_jl_launcher:
            write_groebner_jl_launcher(Path(a.out, 'groebner-jl.sh'), *a.groebner_jl_launcher)
        print(f'{len(rows)} rows -> {a.out}', file=sys.stderr)
    elif a.cmd == 'manifest':
        m = manifest(a)
        json.dump(m, sys.stdout, indent=1)
        print()
        attempts = sum(len(arm['instances']) * len(arm['workers']) for arm in m['arms']) * m['run']['repetitions']
        print(f'{a.job}: {len(m["instances"])} instances, {attempts} attempts', file=sys.stderr)
    else:
        {'extract': extract, 'score': score}[a.cmd](a)


if __name__ == '__main__':
    main()
