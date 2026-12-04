#!/usr/bin/env python3
"""M38 package G's three reads (#1566): grobx 0.202.1 at 4 and 8 threads, its bounded checker, and
a reported GF(65521) column. The note is `docs/research/m38-g-reads.md`.

    reads.py rows                                      # the threads read's rows, from #1549's records
    reads.py gf65521-inputs --qualify BIN --out DIR    # the GF(65521) rows' records and inputs
    reads.py manifest threads --from M37 --inputs DIR --driver BIN --driver-commit SHA --agent ID \\
                              [--threads 1,4,8] [--repetitions N]
    reads.py manifest checker --from M37 --inputs DIR --driver BIN --driver-commit SHA \\
                              --zeebra M34BIN --zeebra-commit SHA --agent ID
    reads.py manifest gf65521 --inputs DIR --driver BIN --driver-commit SHA \\
                              --cli BIN --cli-commit SHA --msolve BIN --agent ID
    reads.py extract JOB_DIR --inputs DIR --out RECORDS.jsonl.gz
    reads.py tables RECORDS.jsonl.gz ...
    reads.py ratios RECORDS.jsonl.gz ... --base ARM     # each arm's median over ARM's, per row

`--from` holds M37's saved requests (`<field>/<row>/grobx.json` and `record.json`), as #1549's
`manifest.py` reads them. Every manifest is publication mode on CPUs 8-23 and `--release` on both
sides (#1459). A job writes its derived requests under `--inputs` and never compiles.
"""
import argparse
import collections
import gzip
import hashlib
import json
import shutil
import statistics
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'tools' / 'external'))
sys.path.insert(0, str(ROOT / 'research' / '1333-m36-panel'))

GROBX = '0ac297af76c594162e0de80578be9a84e0d3d795'  # grobx 0.202.1, the driver's pin (#1549)
FLAGS = 'thin LTO, codegen-units 16'
X86 = ', -C target-cpu=x86-64-v3'
CAP_S = 300
RSS = 16 << 30
OUTPUT = 1 << 30

# The guarantee classes of `research/m36-scoreboard/scoreboard.py`; the driver's reply states its own.
EXACT, STATED, UNSTATED = 'exact', 'probabilistic, bound stated', 'probabilistic, no bound stated'

# --- The threads read (#1549 §5): grobx at 4 and 8 threads where 16 did not pay. ---------------
THREADS = (1, 4, 8, 16)
# A row is read when 16 threads took more than this share of the one-thread time on either grobx
# arm, default or `exact_reduction`, in #1549's job.
DID_NOT_PAY = 0.90
RECORDS_1549 = ROOT / 'research/1549-grobx-0202/records.jsonl.gz'

# --- The checker read: the bounded checker against Zeebra's probabilistic route. ---------------
# Zeebra's `--engine mc` states 2^-32 by default (`MonteCarloZeros::DEFAULT_BOUND_BITS`), and M36's
# §6 target is 2^-32 at 64 bits and 2^-30 at 31: one bound, the stricter, on both sides.
CHECKER_ERROR = 2.0 ** -32
CHECKER_ROWS = ('eco-12', 'eco-13', 'gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12',
                'gen-chandrasekhar-h-13', 'katsura-12', 'katsura-13', 'mq-full-11-s0',
                'mq-full-12-s0', 'noon-9', 'noon-10')
FIELDS = ('m31', 'w59')

# --- The GF(65521) column (plan §1, §5): one row per regime, through the command line. ---------
P16 = 65521
GF65521_ROWS = (('R1', 'app/chandrasekhar-h', 'chandrasekhar-h', 'gen-chandrasekhar-h-12'),
                ('R2', 'katsura', 'qualify', 'katsura-12'),
                ('R3', 'mq/dense', 'qualify', 'mq-full-12-s0'),
                ('R4', 'noon', 'qualify', 'noon-9'))
MSOLVE = {'msolve-exact': '2', 'msolve-prob-42': '42', 'msolve-prob-44': '44'}
MSOLVE_COMPARAND = 'msolve 0.11.0 release tarball: tools/external/provision.sh, pins.json'
GUARANTEE = {'zeebra-cli': EXACT, 'grobx-0202': UNSTATED, 'grobx-0202-exact': EXACT,
             'grobx-0202-checker': STATED, 'zeebra-prob': STATED, 'msolve-exact': EXACT,
             'msolve-prob-42': UNSTATED, 'msolve-prob-44': UNSTATED}
for _t in THREADS[1:]:
    GUARANTEE[f'grobx-0202-t{_t}'] = UNSTATED
    GUARANTEE[f'grobx-0202-exact-t{_t}'] = EXACT
# Arms that print the basis in msolve's layout. Their in-process clock is on standard error:
# `zeebra -v`'s basis stage, msolve `-v 2`'s F4 `overall(elapsed)`.
TEXT_ARMS = {'zeebra-cli', *MSOLVE}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def derive(request, **overrides):
    """The request with `overrides` applied; every other field unchanged."""
    return dict(request, **overrides)


def threads_rows(path=RECORDS_1549):
    """#1549's instances where 16 threads did not pay on either grobx arm, in its order."""
    ns = collections.defaultdict(list)
    for line in gzip.open(path, 'rt'):
        r = json.loads(line)
        if not r['flagged'] and r['ns'] is not None and r['digest'] is not None and not r['stopped']:
            ns[(r['instance'], r['arm'])].append(r['ns'])
    instances = sorted({i for i, _ in ns}, key=lambda i: i.split('/'))
    keep = []
    for inst in instances:
        med = lambda arm: statistics.median(ns[(inst, arm)])  # noqa: E731
        shares = (med('grobx-0202-t16') / med('grobx-0202'),
                  med('grobx-0202-exact-t16') / med('grobx-0202-exact'))
        if max(shares) > DID_NOT_PAY:
            keep.append(inst)
    return keep


def grobx_arm(name, binary, commit, key, workers):
    recipe = (f'grobx 0.202.1 ({GROBX[:8]}): git archive {commit} tools/external/grobx-driver | '
              'tar -x; cargo build --release --locked')
    return dict(name=name, commit=commit, binary=str(binary), sha256=sha(binary),
                build=dict(profile='release', flags=FLAGS + X86, recipe=recipe, comparand=recipe),
                argv=['{inputs[' + key + ']}'], workers=[workers], library='grobx',
                library_version='0.202.1', guarantee=GUARANTEE[name])


def copy_m37(source, inputs, field, row, derived):
    """M37's two saved requests for one row, and `derived` requests made from `grobx.json`."""
    out = Path(inputs, field, row)
    out.mkdir(parents=True, exist_ok=True)
    for name in ('record.json', 'grobx.json'):
        shutil.copyfile(Path(source, field, row, name), out / name)
    base = json.loads((out / 'grobx.json').read_text())
    for key, overrides in derived.items():
        (out / f'{key}.json').write_text(json.dumps(derive(base, **overrides)))
    files = dict(record='record.json', grobx='grobx.json', **{k: f'{k}.json' for k in derived})
    return dict(name=f'{field}/{row}', params=dict(id=f'{row}@{field}'),
                inputs={k: dict(path=str(out / f), sha256=sha(out / f)) for k, f in files.items()})


def run_block(repetitions, workers):
    return dict(workers=sorted(set(workers)), cpus='8-23', repetitions=repetitions, interleave='rotate',
                seeds=[0], retries=0, mode_wait_seconds=3600,
                limits=dict(wall_seconds=CAP_S + 30, kill_after_seconds=30, rss_bytes=RSS,
                            live_bytes=None, output_bytes=OUTPUT))


def manifest(job, a):
    if job == 'threads':
        # 1 is every ratio's denominator; a count #1549 already read can be left out (--threads).
        threads = tuple(sorted(set(getattr(a, 'threads', None) or THREADS)))
        if threads[0] != 1 or not set(threads) <= set(THREADS):
            raise SystemExit(f'--threads takes 1 and any of {THREADS[1:]}')
        derived = {}
        for t in threads[1:]:
            derived[f'grobx_t{t}'] = dict(workers=t)
            derived[f'grobx_exact_t{t}'] = dict(workers=t, exact_reduction=True)
        derived['grobx_exact'] = dict(exact_reduction=True)
        instances = [copy_m37(a.source, a.inputs, *inst.split('/'), derived) for inst in threads_rows()]
        arms = [grobx_arm('grobx-0202', a.driver, a.driver_commit, 'grobx', 1),
                grobx_arm('grobx-0202-exact', a.driver, a.driver_commit, 'grobx_exact', 1)]
        for t in threads[1:]:
            arms += [grobx_arm(f'grobx-0202-t{t}', a.driver, a.driver_commit, f'grobx_t{t}', t),
                     grobx_arm(f'grobx-0202-exact-t{t}', a.driver, a.driver_commit, f'grobx_exact_t{t}', t)]
        workers = threads
    elif job == 'checker':
        derived = {'grobx_checker': dict(mode='certified', checker_error=CHECKER_ERROR, cofactors=False)}
        instances = [copy_m37(a.source, a.inputs, f, r, derived) for f in FIELDS for r in CHECKER_ROWS]
        recipe = (f'git archive {a.zeebra_commit} | tar -x; cargo build --release --features '
                  'research-sigf4 --example m34_matrix')
        arms = [grobx_arm('grobx-0202', a.driver, a.driver_commit, 'grobx', 1),
                grobx_arm('grobx-0202-checker', a.driver, a.driver_commit, 'grobx_checker', 1),
                dict(name='zeebra-prob', commit=a.zeebra_commit, binary=str(a.zeebra), sha256=sha(a.zeebra),
                     build=dict(profile='release', flags=f'--features research-sigf4; {FLAGS} (Cargo.toml)',
                                recipe=recipe),
                     argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                           '--wall-s', str(CAP_S), '--engine', 'mc'],
                     workers=[1], library='zeebra', guarantee=GUARANTEE['zeebra-prob'])]
        workers = (1,)
    elif job == 'gf65521':
        instances = []
        for _, _, _, row in GF65521_ROWS:
            d = Path(a.inputs, 'gf65521', row)
            files = dict(record='record.json', ms='in.ms', grobx='grobx.json', grobx_exact='grobx_exact.json')
            instances.append(dict(name=f'gf65521/{row}', params=dict(id=f'{row}@gf65521'),
                                  inputs={k: dict(path=str(d / f), sha256=sha(d / f)) for k, f in files.items()}))
        recipe = (f'git archive {a.cli_commit} | tar -x; cargo build --release --features '
                  'external-runners --bin zeebra')
        arms = [dict(name='zeebra-cli', commit=a.cli_commit, binary=str(a.cli), sha256=sha(a.cli),
                     build=dict(profile='release', flags=f'{FLAGS} (Cargo.toml)', recipe=recipe),
                     argv=['-f', '{inputs[ms]}', '--engine', 'adaptive', '--threads', '{workers}',
                           '--time-limit', str(CAP_S), '-v'],
                     workers=[1], library='zeebra', guarantee=GUARANTEE['zeebra-cli']),
                grobx_arm('grobx-0202', a.driver, a.driver_commit, 'grobx', 1),
                grobx_arm('grobx-0202-exact', a.driver, a.driver_commit, 'grobx_exact', 1)]
        arms += [dict(name=arm, commit='b364edcb', binary=str(a.msolve), sha256=sha(a.msolve),
                      build=dict(profile='release', flags='as provisioned (pins.json)',
                                 recipe=MSOLVE_COMPARAND, comparand=MSOLVE_COMPARAND),
                      argv=['-f', '{inputs[ms]}', '-o', '/dev/stdout', '-t', '{workers}', '-g', '2',
                            '-l', flag, '-v', '2'],
                      workers=[1], library='msolve', guarantee=GUARANTEE[arm])
                 for arm, flag in MSOLVE.items()]
        workers = (1,)
    else:
        raise SystemExit(f'unknown job {job}')
    return dict(schema='bench-job-manifest-v1', mode='publication',
                context=dict(issue=1566, agent=a.agent, job=f'm38-g-{job}'),
                arms=arms, instances=instances, run=run_block(a.repetitions, workers))


def ms_text(record):
    import m34_public_corpus as public
    return (','.join(record['variables']) + '\n' + record['field']['characteristic'] + '\n'
            + ',\n'.join(public.generator_texts(record)) + '\n')


def gf65521_inputs(a):
    """The four GF(65521) rows as `corpus-instance-v1` records, with each engine's input file."""
    import catalog  # research/1333-m36-panel: M36's and M37's generators and lineage
    import m34_public_corpus as public
    declared = dict(fields={'gf65521': dict(characteristic=str(P16))},
                    split=dict(untouched_support=[], untouched_rows=[]),
                    lineage_label='m38-g-gf65521 (#1566)')
    digests = {}
    for regime, lineage, generator, row in GF65521_ROWS:
        family = dict(regime=regime, lineage=lineage, generator=generator)
        record = catalog.record(declared, family, row, 'gf65521', a.qualify)
        d = Path(a.out, 'gf65521', row)
        d.mkdir(parents=True, exist_ok=True)
        (d / 'record.json').write_text('[\n' + json.dumps(record, sort_keys=True) + '\n]\n')
        (d / 'in.ms').write_text(ms_text(record))
        # Full replies, not digest-only: the command line and msolve print the basis, so grobx
        # prints it too and the column's process walls carry the same output.
        base = dict(variables=record['variables'], modulus=P16, order='grevlex', workers=1,
                    generators=public.generator_texts(record), wall_ns=CAP_S * 10**9, rss_bytes=RSS,
                    mode='raw')
        (d / 'grobx.json').write_text(json.dumps(base))
        (d / 'grobx_exact.json').write_text(json.dumps(derive(base, exact_reduction=True)))
        digests[f'{row}@gf65521'] = dict(normalized_input_digest=record['normalized_input_digest'],
                                         ms_sha256=sha(d / 'in.ms'))
        print(row, len(record['variables']), len(record['equations']), file=sys.stderr)
    (HERE / 'gf65521-digests.json').write_text(json.dumps(digests, indent=1, sort_keys=True) + '\n')


def text_basis_digest(stdout, record):
    """`reduced-basis-v1` of a basis printed in msolve's `-g 2` layout, by msolve or `zeebra`."""
    import m34_public_corpus as public
    text = '\n'.join(line for line in stdout.splitlines() if not line.startswith('#'))
    if '[' not in text or ']' not in text:
        return None
    basis = public.parse_grobx_basis(text[text.find('['):text.rfind(']') + 1], record['variables'])
    return public.basis_digest(record, basis)


def stderr_clock(arm, stderr):
    """The in-process clock a text arm prints on standard error, in ns, or None."""
    for line in stderr.decode(errors='replace').splitlines():
        if arm == 'zeebra-cli' and line.startswith('[zeebra] basis:') and line.endswith(' ms'):
            return round(float(line.split(':')[1].split()[0]) * 1e6)
        if arm in MSOLVE and line.startswith('overall(elapsed)'):
            return round(float(line.split()[1]) * 1e9)
    return None


def parse_reply(arm, stdout, record, stderr=b''):
    """(clock ns or None, basis digest, extra) from one completed attempt's output."""
    text = stdout.decode(errors='replace')
    if arm in TEXT_ARMS:
        return stderr_clock(arm, stderr), text_basis_digest(text, record), {}
    try:
        reply = json.loads(text.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return None, None, dict(unparsed=True)
    if arm == 'zeebra-prob':
        bound = reply.get('failure_bound')
        return (reply.get('call_ns'), reply.get('basis_sha256') if reply.get('status') == 'complete' else None,
                dict(failure_bound=None if bound is None else float(bound), route=reply.get('route')))
    digest = reply.get('basis_reduced_v1')
    if digest is None and reply.get('basis') is not None:
        digest = text_basis_digest(reply['basis'], record)
    return reply.get('solve_ns'), digest, dict(
        stopped=reply.get('stopped'), certified=reply.get('certified'), threads=reply.get('threads'),
        reply_guarantee=reply.get('guarantee'), failure_bound=reply.get('failure_bound'),
        call_peak_rss_bytes=reply.get('call_peak_rss_bytes'))


def extract(a):
    import attempt_journal as aj
    state = aj.load(Path(a.job_dir) / 'journal')
    flagged = set(((state['stop'] or {}).get('contamination') or {}).get('flagged', {}))
    out = []
    for attempt in state['attempts']:
        cell, md = attempt['cell'], attempt['metadata']
        record = json.loads(Path(a.inputs, cell['instance'], 'record.json').read_text())[0]
        verdict = (md.get('contamination') or {}).get('verdict')
        ns, digest, extra = (parse_reply(cell['arm'], attempt['stdout'], record, attempt['stderr'])
                             if attempt['status'] == 'ok' else (None, None, {}))
        out.append(dict(instance=cell['instance'], arm=cell['arm'], workers=cell['workers'], rep=cell['rep'],
                        attempt=md['attempt_id'], status=attempt['status'], ns=ns,
                        process_wall_ns=md['process_wall_ns'],
                        solver_peak_rss_bytes=md.get('solver_peak_rss_bytes'), digest=digest,
                        guarantee=GUARANTEE.get(cell['arm']),
                        contaminated=bool(verdict and verdict['contaminated']) or md['attempt_id'] in flagged,
                        **extra))
    payload = ''.join(json.dumps(r, sort_keys=True) + '\n' for r in out).encode()
    Path(a.out).write_bytes(gzip.compress(payload, mtime=0))
    print(f'{len(out)} attempts -> {a.out}', file=sys.stderr)


def usable(r, flagged=False):
    """A complete attempt with a basis. `flagged` also takes attempts the contamination rules
    flagged, which is how a void session is read: as a direction, never as a figure."""
    return (r['status'] == 'ok' and (flagged or not r['contaminated']) and r['digest'] is not None
            and not r.get('stopped') and r.get('certified') is not False)


def tables(paths, flagged=False):
    """Medians per row and arm: the in-process clock where the arm has one, and process wall."""
    cells = collections.defaultdict(list)
    left = collections.Counter()
    for path in paths:
        for line in gzip.open(path, 'rt'):
            r = json.loads(line)
            if usable(r, flagged):
                cells[(r['instance'], r['arm'])].append(r)
            else:
                left[r['status'] if r['status'] != 'ok' else 'stopped, unparsed or contaminated'] += 1
    rows = sorted({k[0] for k in cells}, key=lambda i: i.split('/'))
    arms = sorted({k[1] for k in cells})

    def med(inst, arm, key):
        values = [r[key] for r in cells.get((inst, arm), []) if r[key] is not None]
        return statistics.median(values) / 1e9 if values else None

    show = lambda x: '–' if x is None else f'{x:.2f}'  # noqa: E731
    for title, key in (('Seconds, in-process clock, median', 'ns'), ('Seconds, process wall, median', 'process_wall_ns')):
        print(f'\n## {title}\n')
        print('| Row | ' + ' | '.join(f'`{a}`' for a in arms) + ' | n | Digests |' + (' Flagged |' if flagged else ''))
        print('|---|' + '--:|' * (len(arms) + 2 + flagged))
        for inst in rows:
            n = min(len(cells.get((inst, a), [])) for a in arms)
            digests = len({r['digest'] for a in arms for r in cells.get((inst, a), [])})
            dirty = sum(r['contaminated'] for a in arms for r in cells.get((inst, a), []))
            print(f'| `{inst}` | ' + ' | '.join(show(med(inst, a, key)) for a in arms) + f' | {n} | {digests} |'
                  + (f' {dirty} |' if flagged else ''))
    print('\n## Guarantee classes\n')
    for a in arms:
        print(f'- `{a}`: {GUARANTEE.get(a, "?")}')
    print(f'\nAttempts left out: {dict(left) or "none"}.')


def ratios(paths, base, flagged=False):
    """Each arm's median in-process time over `base`'s, per row, with every clean time behind it."""
    cells = collections.defaultdict(list)
    for path in paths:
        for line in gzip.open(path, 'rt'):
            r = json.loads(line)
            if usable(r, flagged) and r['ns'] is not None:
                cells[(r['instance'], r['arm'])].append(r['ns'] / 1e9)
    rows = sorted({k[0] for k in cells}, key=lambda i: i.split('/'))
    arms = [a for a in sorted({k[1] for k in cells}) if a != base]
    out = {}
    print(f'| Row | `{base}`, s | ' + ' | '.join(f'`{a}` ÷' for a in arms) + ' |')
    print('|---|--:|' + '--:|' * len(arms))
    for inst in rows:
        if (inst, base) not in cells:
            continue
        b = statistics.median(cells[(inst, base)])
        out[inst] = {a: statistics.median(cells[(inst, a)]) / b for a in arms if (inst, a) in cells}
        print(f'| `{inst}` | {b:.2f} | '
              + ' | '.join(f'{out[inst][a]:.2f}' if a in out[inst] else '–' for a in arms) + ' |')
    return out


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest='command', required=True)
    sub.add_parser('rows')
    g = sub.add_parser('gf65521-inputs')
    g.add_argument('--qualify', required=True, help='m33_qualify, for --input-only')
    g.add_argument('--out', type=Path, required=True)
    m = sub.add_parser('manifest')
    m.add_argument('job', choices=('threads', 'checker', 'gf65521'))
    m.add_argument('--from', dest='source', type=Path)
    m.add_argument('--inputs', type=Path, required=True)
    m.add_argument('--driver', required=True)
    m.add_argument('--driver-commit', required=True)
    m.add_argument('--zeebra')
    m.add_argument('--zeebra-commit')
    m.add_argument('--cli')
    m.add_argument('--cli-commit')
    m.add_argument('--msolve', default=str(Path.home() / '.local/opt/zeebra-ext/bin/msolve'))
    m.add_argument('--agent', required=True)
    m.add_argument('--repetitions', type=int)
    m.add_argument('--threads', type=lambda v: tuple(int(t) for t in v.split(',')),
                   help='threads read only: the thread counts, e.g. 1,4,8 (default 1,4,8,16)')
    e = sub.add_parser('extract')
    e.add_argument('job_dir')
    e.add_argument('--inputs', type=Path, required=True)
    e.add_argument('--out', required=True)
    t = sub.add_parser('tables')
    t.add_argument('records', nargs='+')
    t.add_argument('--flagged', action='store_true', help='also read attempts flagged contaminated')
    q = sub.add_parser('ratios')
    q.add_argument('records', nargs='+')
    q.add_argument('--base', required=True, help='the arm every other arm is divided by')
    q.add_argument('--flagged', action='store_true', help='also read attempts flagged contaminated')
    a = p.parse_args()
    if a.command == 'rows':
        print('\n'.join(threads_rows()))
    elif a.command == 'gf65521-inputs':
        gf65521_inputs(a)
    elif a.command == 'manifest':
        need = dict(threads=('source',), checker=('source', 'zeebra', 'zeebra_commit'),
                    gf65521=('cli', 'cli_commit'))[a.job]
        missing = [n for n in need if getattr(a, n) is None]
        if missing:
            raise SystemExit(f'manifest {a.job} needs ' + ', '.join('--' + n.replace('_', '-') for n in missing))
        if a.repetitions is None:
            a.repetitions = dict(threads=3, checker=3, gf65521=5)[a.job]
        print(json.dumps(manifest(a.job, a), indent=1))
    elif a.command == 'extract':
        extract(a)
    elif a.command == 'ratios':
        ratios(a.records, a.base, a.flagged)
    else:
        tables(a.records, a.flagged)


if __name__ == '__main__':
    main()
