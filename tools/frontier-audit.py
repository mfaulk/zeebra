#!/usr/bin/env python3
"""Audit saved frontier cells before reporting. Never open a writable journal or run an arm.

Pass a bench-job directory, or a saved job manifest and --records (JSONL or JSONL.gz,
filtered by job = manifest filename stem). Missing legacy details are listed as unknown.
Exit 0 for coverage, 1 for findings, 2 for unreadable inputs. No scoring or adoption.
"""
import argparse
from collections import defaultdict
import hashlib
import json
import re
from pathlib import Path
import runpy
import sys

from campaign_manifest import RUNNER_TASKS
from research_records import iter_jsonl

job = runpy.run_path(str(Path(__file__).with_name('bench-job')))
KEY = ('instance', 'arm', 'workers', 'rep', 'seed')


def journal_rows(directory, manifest):
    # StudyJournal.open can quarantine a torn tail. load only reads and verifies.
    state = job['aj'].load(directory / 'journal')
    header = state['header']['bench_job']
    digest = hashlib.sha256(job['canonical'](manifest)).hexdigest()
    if header['manifest_sha256'] != digest or state['plan'] != job['expand'](manifest):
        raise ValueError('journal does not belong to this manifest')
    # Campaign instances stage a one-row record. Use only the saved, pinned copy.
    digests = {}
    for inst in manifest['instances']:
        record = inst.get('inputs', {}).get('record')
        if record:
            path = job['input_path'](directory, inst, 'record')
            if path.is_file() and directory.resolve() in path.resolve().parents:
                data = path.read_bytes()
                if hashlib.sha256(data).hexdigest() != record['sha256']:
                    raise ValueError(f'changed input: {path}')
                for item in json.loads(data):
                    if item.get('id') == inst.get('params', {}).get('id'):
                        digests[inst['name']] = item.get('normalized_input_digest')
    for entry in state['attempts']:
        meta = entry['metadata']
        child = job['_child_report'](entry)
        status = job['classify'](meta)
        yield {**entry['cell'], 'try': entry['try'], 'attempt_id': meta.get('attempt_id'),
               'guard': meta['guard'], 'cgroup': meta.get('cgroup'),
               'heartbeat': meta.get('heartbeat'), 'process_wall_ns': meta['process_wall_ns'],
               'saved_digest': digests.get(entry['cell']['instance']),
               'process': status, 'child': child, 'verdict': entry['status']}


def typed_stop(child):
    """The `F4Error` variant a Zeebra child's `error` names, past any `Budget(` wrapper."""
    found = re.match(r'(?:(?:Budget|Grobner|Fglm)\()*([A-Za-z]+)', child.get('error') or '')
    return found.group(1) if found else None


def outcome(row):
    child = row.get('child', row)
    process = row.get('process')
    if process and process != 'ok':
        return {'rss-limit': 'memory-stop', 'timeout': 'timeout'}.get(process, 'process-failure')
    tag = child.get('outcome') or child.get('status')
    if tag not in ('refused', 'unsupported', 'unsupported-field'):
        tag = child.get('selection_outcome') or tag or row.get('stop')
    if tag == 'refused':
        return 'refused'
    if tag == 'stopped':
        # #1759: a derived limit refusing the rung is not the resource running out; only the
        # engine's resident read (or the guard's kill, above) is.
        name = typed_stop(child)
        if name in job['_RESOURCE_STOPS']:
            return 'internal-limit-refusal'
        if name == job['_RESIDENT_STOP']:
            return 'memory-stop'
    if tag in ('stopped', 'stopped-by-limit') or child.get('stopped'):
        tag, _ = job['_legacy_outcome'](child)
    if tag in ('timeout', 'time-stop'):
        return 'timeout'
    if tag == 'output-unfinished':
        return tag
    if tag in ('memory', 'memory-stop', 'memory-refusal', 'rss-limit', 'memory-cap'):
        return 'memory-stop'
    if tag in ('unsupported', 'unsupported-field'):
        return 'unsupported'
    if (tag in ('invalid', 'incorrect-output', 'rejected-point') or child.get('accepted') is False
            or child.get('certified') is False or child.get('mutations_rejected') is False):
        return 'invalid'
    if (tag in ('unverified', 'completed-unverified') or row.get('verdict') == 'unverified'
            or child.get('verified') is False):
        return 'unverified'
    if (tag in ('complete', 'completed', 'verified', 'verified-point', 'completed-verified')
            or child.get('complete')):
        if (child.get('verified') is True or child.get('certified') is True or child.get('accepted') is True
                or tag in ('verified', 'verified-point', 'completed-verified')):
            return 'verified'
        return 'unverified'
    return 'process-failure'


def heartbeat(row, interval):
    """A last beat more than two reporting periods behind exit is stale."""
    beat = row.get('heartbeat')
    if beat is None:
        return dict(state='absent')
    wall, elapsed = row.get('process_wall_ns'), beat.get('elapsed_ns')
    state = 'unknown'
    if isinstance(wall, int) and isinstance(elapsed, int) and 0 <= elapsed <= wall:
        state = 'stale' if wall - elapsed > 2 * interval * 10**9 else 'last'
    return dict(state=state, elapsed_ns=elapsed, open_stage=beat.get('open_stage'))


def flag(arm, name):
    argv = arm.get('argv', [])
    return argv[argv.index(name) + 1] if name in argv else None


def inspect(row, cell, arm, instance, run):
    problems, unknown = [], [k for k in (*KEY, 'try') if row.get(k) is None]

    def check(name, expected, actual):
        if expected is None or actual is None:
            unknown.append(name)
        elif expected != actual:
            problems.append(name)

    child = row.get('child', row)
    params = instance.get('params', {})
    task = arm.get('contract')
    observed = child.get('task') or child.get('kind')
    check('task', RUNNER_TASKS.get(task, task), RUNNER_TASKS.get(observed, observed))
    check('tier', arm.get('tier') or flag(arm, '--tier') or run.get('tier'), child.get('tier'))
    check('guarantee', arm.get('guarantee'), child.get('guarantee'))
    # In the frozen integration tables digest identifies the answer, not the input.
    digest = child.get('normalized_input_digest')
    if 'child' in row:
        digest = digest or child.get('digest')
        for key, expected in [('workers', cell['workers']), ('arm', arm.get('library')),
                              ('id', params.get('id'))]:
            if key in child:
                check('reply.' + key, expected, child[key])
    expected_digest = (instance.get('normalized_input_digest') or params.get('normalized_input_digest')
                       or row.get('saved_digest'))
    check('input', expected_digest, digest)

    # Solver limits and harness guards can deliberately differ.
    limits = child.get('limits') or {}
    wall, rss, mib = (flag(arm, k) for k in ('--wall-s', '--rss-bytes', '--rss-mib'))
    check('wall_seconds', int(wall) if wall and wall.isdigit() else None, limits.get('wall_seconds'))
    cap = int(mib) * 2**20 if mib and mib.isdigit() else int(rss) if rss and rss.isdigit() else None
    check('rss_bytes', cap, limits.get('rss_bytes'))
    for key in ('wall_seconds', 'rss_bytes', 'memory_max_bytes'):
        source = 'cgroup' if key == 'memory_max_bytes' else 'guard'
        field = 'memory_cap_bytes' if source == 'cgroup' else key
        check(source + '.' + key, run['limits'].get(key), (row.get(source) or {}).get(field))

    result = outcome(row)
    if result in ('invalid', 'unverified', 'process-failure'):
        problems.append(result)
    interval = int(flag(arm, '--heartbeat-s') or 10)
    return {**cell, 'try': row.get('try'), 'attempt_id': row.get('attempt_id'), 'outcome': result,
            'heartbeat': heartbeat(row, interval), 'problems': problems, 'unknown': unknown}


def audit(manifest, rows):
    plan = job['expand'](manifest)
    if not plan:
        raise ValueError('empty plan')
    arms = {a['name']: a for a in manifest['arms']}
    instances = {i['name']: i for i in manifest['instances']}
    groups = defaultdict(list)
    cells, extras = [], []
    seeds = manifest['run'].get('seeds', [0])
    expected = {tuple(c[k] for k in KEY) for c in plan}
    if len(expected) != len(plan):
        raise ValueError('duplicate scheduled cell')
    for row in rows:
        key = tuple(row.get(k) for k in KEY)
        # A legacy row can identify a unique scheduled seed only in a single-seed job.
        if key[-1] is None and len(seeds) == 1:
            key = (*key[:-1], seeds[0])
        if key not in expected:
            extras.append({**dict(zip(KEY, key)), 'try': row.get('try'), 'outcome': outcome(row),
                           'problems': ['unexpected'], 'unknown': []})
        else:
            groups[key].append(row)
    for cell in plan:
        attempts = groups[tuple(cell[k] for k in KEY)]
        if not attempts:
            cells.append(dict(cell, outcome='missing', problems=['missing'], unknown=[]))
        attempts.sort(key=lambda r: r.get('try') or 0)
        seen = set()
        for row in attempts:
            result = inspect(row, cell, arms[cell['arm']], instances[cell['instance']], manifest['run'])
            retry = row.get('try') or 0
            if retry in seen:
                result['problems'].append('duplicate')
            elif retry > manifest['run'].get('retries', 0) or retry < 0 or (retry and retry - 1 not in seen):
                result['problems'].append('retry')
            seen.add(retry)
            cells.append(result)
    cells.extend(extras)
    return dict(expected=len(plan), findings=sum(bool(c['problems']) for c in cells), cells=cells)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path)
    parser.add_argument('--records', type=Path)
    parser.add_argument('--json', action='store_true')
    args = parser.parse_args()
    try:
        if args.records:
            manifest = json.loads(args.path.read_bytes())
            rows = (r for r in iter_jsonl(args.records) if r.get('job', args.path.stem) == args.path.stem)
        else:
            manifest = job['load_manifest'](args.path)
            rows = journal_rows(args.path, manifest)
        report = audit(manifest, rows)
    except (OSError, EOFError, ValueError, TypeError, KeyError, IndexError, AttributeError) as exc:
        print(f'frontier-audit: {exc}', file=sys.stderr)
        return 2
    if args.json:
        print(json.dumps(report, sort_keys=True))
    else:
        print(f"{report['expected']} scheduled, {report['findings']} findings")
        unknown = sorted({k for c in report['cells'] for k in c['unknown']})
        if unknown:
            print('unknown:', ', '.join(unknown))
        for c in report['cells']:
            if c['problems']:
                print(*(f"{k}={c.get(k)}" for k in (*KEY, 'try')), ','.join(c['problems']))
            elif c['outcome'] in ('timeout', 'memory-stop', 'internal-limit-refusal'):
                beat = c['heartbeat']
                print(*(f"{k}={c.get(k)}" for k in (*KEY, 'try')), c['outcome'],
                      'heartbeat', beat['state'], beat.get('open_stage') or '')
    return int(bool(report['findings']))


if __name__ == '__main__':
    sys.exit(main())
