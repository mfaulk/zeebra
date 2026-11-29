#!/usr/bin/env python3
"""#1249 / #1151: the deciding read of the `DegreeSpread` rule, as declared on #1249.

    campaign.py inputs --out DIR
    campaign.py manifest --base BIN --base-commit SHA --rule BIN --rule-commit SHA --inputs DIR \\
        [--only ID,ID --workers W --repetitions 12 --job extension] > manifest.json
    campaign.py extract --job-dir DIR [--job-dir DIR ...] > attempts.jsonl
    campaign.py table attempts.jsonl

Dev mode, 1 and 16 workers, 9 interleaved repetitions. `base` and `rule` are `sig_f4_study --engine
entry` (`grobner::f4_signature`, the dispatcher `GradedEngine::Adaptive` runs) built from `main` and
from the candidate; `f4` and forced `sig` run on the development rows only and are diagnostic.
`table` scores the pass rule: `rule / base` on the library call, paired per repetition.
"""
import argparse
import hashlib
import json
import statistics
import sys
from collections import defaultdict
from math import exp, log
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'tools' / 'external'))
sys.path.insert(0, str(HERE))
import attempt_journal as aj  # noqa: E402
import bench_stats as bs  # noqa: E402
import rows  # noqa: E402

FIELDS = {'p31': 'm31', 'p64': 'w59', 'goldilocks': 'goldilocks', 'w353': 'wide64', 'gf32003': 'gf32003'}
CAP_S, CAP_BYTES, BOUND, REGIME, RSS_BOUND = 120, 16 * 2**30, 1.05, 0.80, 1.15
# Development rows the job re-reads: the issues' rows, reported, and the rows the refusal was
# introduced for, which are adverse controls wherever the candidate leaves their route alone.
DEVELOPMENT = {'cyclic-7@p31': 'homogeneous', 'cyclic-8@p31': 'homogeneous', 'pd-6-8-d2d4-s1@p31': 'dense',
               'pd-7-7-d2d4-s1@p31': 'dense', 'pd-6-6-d3d5-s1@p31': 'dense', 'reimer-6@p31': 'adverse',
               'sd-hairer-2@p31': 'adverse', 'sd-butcher@p31': 'adverse', 'sd-fourbodyproblem@p31': 'adverse'}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def key(record_id):
    name, field = record_id.split('@')
    return f'{field}/{name}'


def selected():
    """(record, split, role) for every row of the job."""
    out = [(r, 'held-out', r['read']['role']) for r in rows.records(rows.HELD_OUT, 'held-out')]
    dev = {r['id']: r for r in rows.records(rows.DEVELOPMENT, 'development')}
    return out + [(dev[rid], 'development', role) for rid, role in DEVELOPMENT.items()]


def inputs(a):
    for record, _, _ in selected():
        d = Path(a.out, key(record['id']))
        d.mkdir(parents=True, exist_ok=True)
        (d / 'record.json').write_text('[\n' + json.dumps(record, sort_keys=True) + '\n]\n')
    print(f'wrote {a.out}', file=sys.stderr)


def arm(name, binary, commit, flags, **extra):
    return dict(name=name, commit=commit, binary=str(binary), sha256=sha(binary),
                build=dict(profile='release',
                           flags='--features research-sigf4; fat LTO, codegen-units 1 (Cargo.toml); '
                                 '-C target-cpu=x86-64-v3 (.cargo/config.toml); RUSTC_WRAPPER="" CARGO_INCREMENTAL=0',
                           recipe=f'git archive {commit} | tar -x; cargo build --release --features research-sigf4 '
                                  '--example sig_f4_study'),
                argv=['--catalog', '{inputs[record]}', '--name', '{id}', '--field', '{field}', *flags,
                      '--workers', '{workers}', '--wall-s', str(CAP_S), '--digest-only'],
                library='zeebra', **extra)


def manifest(a):
    dev = [key(rid) for rid in DEVELOPMENT]
    arms = [arm('base', a.base, a.base_commit, ['--engine', 'entry']),
            arm('rule', a.rule, a.rule_commit, ['--engine', 'entry']),
            arm('f4', a.base, a.base_commit, ['--engine', 'f4'], instances=dev),
            arm('sig', a.base, a.base_commit, ['--engine', 'sigf4'], instances=dev, workers=[1])]
    only = set(a.only.split(',')) if a.only else None
    if only:  # the one predeclared extension: the imprecise cells' rows, scored arms only
        arms = arms[:2]
    instances = []
    for record, _, _ in selected():
        if only and record['id'] not in only:
            continue
        path = Path(a.inputs, key(record['id']), 'record.json')
        instances.append(dict(name=key(record['id']),
                              params=dict(id=record['id'], field=FIELDS[record['id'].split('@')[1]]),
                              inputs=dict(record=dict(path=str(path), sha256=sha(path)))))
    m = dict(schema='bench-job-manifest-v1', mode='dev',
             context=dict(issue=1249, agent=a.agent, job=a.job), arms=arms, instances=instances,
             run=dict(workers=a.workers, cpus=a.cpus, repetitions=a.repetitions, interleave='rotate', seeds=[0],
                      retries=0, limits=dict(wall_seconds=CAP_S + 30, kill_after_seconds=30, rss_bytes=CAP_BYTES,
                                             live_bytes=None, output_bytes=1 << 30)))
    json.dump(m, sys.stdout, indent=1)
    print()


def extract(a):
    meta = {key(r['id']): (r['id'], split, role) for r, split, role in selected()}
    for n, job_dir in enumerate(a.job_dir):
        state = aj.load(Path(job_dir) / 'journal')
        session = (state['stop'] or {}).get('contamination') or {}
        for att in state['attempts']:
            cell, md = att['cell'], att['metadata']
            rid, split, role = meta[cell['instance']]
            verdict = (md.get('contamination') or {}).get('verdict')
            rec = dict(id=rid, split=split, role=role, arm=cell['arm'], workers=cell['workers'],
                       rep=f'{n}:{cell["rep"]}', job=Path(job_dir).name, harness_status=att['status'],
                       process_wall_ns=md.get('process_wall_ns'),
                       peak_rss_bytes=md.get('solver_peak_rss_bytes') or md.get('observed_peak_rss_bytes'),
                       contaminated=bool(verdict and verdict['contaminated'])
                       or md['attempt_id'] in session.get('flagged', {}))
            try:
                reply = json.loads(att['stdout'].decode(errors='replace'))
            except ValueError:
                print(json.dumps(dict(rec, status='unparsed'), sort_keys=True))
                continue
            st = reply.get('statistics') or {}
            rec.update(status=reply.get('status'), call_ns=reply.get('call_ns'), basis=reply.get('basis_m33'),
                       error=reply.get('error'), route=st.get('route'), team=st.get('team'))
            print(json.dumps(rec, sort_keys=True))


def load(path):
    cells = defaultdict(lambda: defaultdict(dict))
    meta = {}
    for line in open(path):
        r = json.loads(line)
        meta[r['id']] = (r['split'], r['role'])
        cells[r['id'], r['workers']][r['arm']][r['rep']] = r
    return cells, meta


def clean(reps, field):
    return {k: r[field] for k, r in reps.items()
            if r.get('status') == 'complete' and not r['contaminated'] and r.get(field)}


def kind(role, workers, base_route, rule_route):
    """How a cell is scored: by its part's regime gate when the candidate changes its route, as an
    adverse control when it does not."""
    if base_route != rule_route:
        return role if role in ('dense', 'homogeneous') else 'CHANGED'
    return 'control'


def table(a):
    cells, meta = load(a.attempts)
    print('| row | split | w | scored as | base route | rule route | base ms | rule ms | rule / base (95%) | n | '
          'verdict | wall ratio | RSS ratio | digests |')
    print('|---|---|---:|---|---|---|---:|---:|---|---:|---|---:|---:|---|')
    parts = defaultdict(list)
    failures = []
    for (rid, w), arms in sorted(cells.items(), key=lambda kv: (kv[0][1], meta[kv[0][0]], kv[0][0])):
        split, role = meta[rid]
        base, rule = arms.get('base', {}), arms.get('rule', {})
        routes = [sorted({r.get('route') or r.get('status') for r in reps.values()}) for reps in (base, rule)]
        base_route, rule_route = ('/'.join(map(str, r)) for r in routes)
        scored = kind(role, w, base_route, rule_route)
        tb, tr = clean(base, 'call_ns'), clean(rule, 'call_ns')
        digests = {r['basis'] for reps in arms.values() for r in reps.values() if r.get('basis')}
        agree = 'agree' if len(digests) == 1 else 'DIVERGENT' if digests else '-'
        stopped = [f'{arm}: {r.get("error") or r.get("status") or r["harness_status"]}'[:60]
                   for arm, reps in (('base', base), ('rule', rule)) for r in reps.values()
                   if r.get('status') != 'complete']
        pairs = bs.paired_ratios(tr, tb)
        if not pairs:
            print(f'| `{rid}` | {split} | {w} | {scored} | {base_route} | {rule_route} | - | - | - | 0 | '
                  f'{"; ".join(sorted(set(stopped))) or "no clean pair"} | - | - | {agree} |')
            if tb and not tr:
                failures.append(f'{rid} at {w} w: rule did not complete')
            continue
        ci = bs.paired_ratio(pairs, seed=f'{rid} {w} rule base')
        wall = statistics.median(bs.paired_ratios(clean(rule, 'process_wall_ns'), clean(base, 'process_wall_ns')))
        rss = statistics.median(clean(rule, 'peak_rss_bytes').values()) / statistics.median(
            clean(base, 'peak_rss_bytes').values())
        if scored == 'control':
            v = bs.regression_verdict(ci, BOUND, extended=a.extended)
            verdict = v.outcome + ('; extend once' if v.extend else '')
            ok = v.outcome == 'no-regression'
        else:
            ok = ci.hi <= BOUND and ci.n >= bs.BASE_N
            verdict = f'upper {"≤" if ci.hi <= BOUND else ">"} {BOUND}' + ('' if ci.n >= bs.BASE_N else f'; n < {bs.BASE_N}')
        ok = ok and rss <= RSS_BOUND and agree == 'agree' and not stopped
        if split == 'held-out' or scored == 'control':
            parts[scored, w].append((rid, ci, ok))
            if not ok:
                failures.append(f'{rid} at {w} w ({scored}): {verdict}, RSS {rss:.2f}, {agree}'
                                + (f', {stopped[0]}' if stopped else ''))
        print(f'| `{rid}` | {split} | {w} | {scored} | {base_route} | {rule_route} | '
              f'{statistics.median(tb.values()) / 1e6:,.1f} | {statistics.median(tr.values()) / 1e6:,.1f} | '
              f'{ci.median:.3f} ({ci.lo:.3f}–{ci.hi:.3f}) | {ci.n} | {verdict} | {wall:.3f} | {rss:.2f} | {agree} |')
    print()
    print('| scored as | w | rows | geometric mean of medians | worst upper bound | rows failing |')
    print('|---|---:|---:|---:|---:|---:|')
    for (scored, w), entries in sorted(parts.items()):
        geo = exp(sum(log(ci.median) for _, ci, _ in entries) / len(entries))
        print(f'| {scored} | {w} | {len(entries)} | {geo:.3f} | {max(ci.hi for _, ci, _ in entries):.3f} | '
              f'{sum(not ok for _, _, ok in entries)} |')
    print()
    for line in failures:
        print(f'- FAIL {line}')


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='cmd', required=True)
    i = sub.add_parser('inputs')
    i.add_argument('--out', required=True)
    m = sub.add_parser('manifest')
    for flag in ('--base', '--base-commit', '--rule', '--rule-commit', '--inputs'):
        m.add_argument(flag, required=True)
    m.add_argument('--agent', default='agent-a25cbafebd8a78bf7@fix/1249-degree-spread-dispatch')
    m.add_argument('--job', default='held-out-read')
    m.add_argument('--cpus', default='8-23')
    m.add_argument('--repetitions', type=int, default=9)
    m.add_argument('--workers', default=[1, 16], type=lambda v: [int(x) for x in v.split(',')])
    m.add_argument('--only', help='comma-separated record ids: the extension job (12 repetitions, pooled)')
    e = sub.add_parser('extract')
    e.add_argument('--job-dir', required=True, action='append')
    t = sub.add_parser('table')
    t.add_argument('attempts')
    t.add_argument('--extended', action='store_true', help='the pooled read after the one extension: final')
    a = p.parse_args()
    {'inputs': inputs, 'manifest': manifest, 'extract': extract, 'table': table}[a.cmd](a)


if __name__ == '__main__':
    main()
