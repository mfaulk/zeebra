#!/usr/bin/env python3
"""#1249 / #1151: the second held-out read of the `DegreeSpread` candidate, as declared on #1249.

    second.py inputs --out DIR
    second.py manifest --base BIN --base-commit SHA --rule BIN --rule-commit SHA --inputs DIR \\
        --mode publication|dev [--only ID@W,ID@W --repetitions 12 --job extension] > manifest.json
    second.py extract --job-dir DIR [--job-dir DIR ...] > attempts.jsonl
    second.py table attempts.jsonl [--extended]
    second.py short attempts.jsonl            # the cells the one predeclared extension re-reads

The rule is the first read's, unchanged. What differs is declared up front: fresh rows
(`rows.SECOND`), a 20 ms floor on the base median below which a cell is reported and does not gate,
and peak RSS read against the base arm's own spread. The first read's rows are re-read as a
reproduction and gate nothing where the candidate changes their route.
"""
import argparse
import json
import statistics
import sys
from collections import defaultdict
from math import exp, log
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import campaign as first  # noqa: E402
import rows  # noqa: E402

aj, bs, key, sha = first.aj, first.bs, first.key, first.sha
FIELDS = dict(first.FIELDS, gf31='gf31')
CAP_S, CAP_BYTES, BOUND, REGIME, RSS_BOUND = 120, 16 * 2**30, 1.05, 0.80, 1.15
FLOOR_NS, MIN_ROWS = 20e6, 4
# The worker counts at which each part changes a route, and so must pass.
PARTS = {'dense': (1, 16), 'homogeneous': (1,)}


def selected():
    """(record, split, role) for every row of the job."""
    # The development targets carry the role `target` in `rows.py`; here they are reproduction rows of
    # the part that admits them.
    part = lambda r: (r['read']['role'] if r['read']['role'] in PARTS  # noqa: E731
                      else 'homogeneous' if r['id'].startswith('cyclic') else 'dense')
    return ([(r, 'second', r['read']['role']) for r in rows.records(rows.SECOND, 'second')]
            + [(r, 'reproduction', part(r)) for r in rows.records(rows.REPRODUCTION, 'reproduction')])


def inputs(a):
    for record, _, _ in selected():
        d = Path(a.out, key(record['id']))
        d.mkdir(parents=True, exist_ok=True)
        (d / 'record.json').write_text('[\n' + json.dumps(record, sort_keys=True) + '\n]\n')
    print(f'wrote {a.out}', file=sys.stderr)


def arm(name, binary, commit):
    return dict(name=name, commit=commit, binary=str(binary), sha256=sha(binary),
                build=dict(profile='release-fat',
                           flags='--features research-sigf4; fat LTO, codegen-units 1 (Cargo.toml release-fat); '
                                 '-C target-cpu=x86-64-v3 (.cargo/config.toml); RUSTC_WRAPPER="" CARGO_INCREMENTAL=0',
                           recipe=f'git archive {commit} | tar -x; cargo build --profile release-fat '
                                  '--features research-sigf4 --example sig_f4_study'),
                argv=['--catalog', '{inputs[record]}', '--name', '{id}', '--field', '{field}', '--engine', 'entry',
                      '--workers', '{workers}', '--wall-s', str(CAP_S), '--digest-only'],
                library='zeebra')


def manifest(a):
    only = defaultdict(set)
    for cell in a.only.split(',') if a.only else []:
        rid, w = cell.rsplit('/', 1)
        only[int(w)].add(rid)
    workers = sorted(only) if only else a.workers
    assert len(workers) == 1 or not only, 'an extension manifest holds one worker count'
    instances = []
    for record, _, _ in selected():
        if only and record['id'] not in only[workers[0]]:
            continue
        path = Path(a.inputs, key(record['id']), 'record.json')
        instances.append(dict(name=key(record['id']),
                              params=dict(id=record['id'], field=FIELDS[record['id'].split('@')[1]]),
                              inputs=dict(record=dict(path=str(path), sha256=sha(path)))))
    run = dict(workers=workers, cpus=a.cpus, repetitions=a.repetitions, interleave='rotate', seeds=[0], retries=0,
               limits=dict(wall_seconds=CAP_S + 30, kill_after_seconds=30, rss_bytes=CAP_BYTES, live_bytes=None,
                           output_bytes=1 << 30))
    if a.mode == 'publication':
        run['mode_wait_seconds'] = a.mode_wait
    m = dict(schema='bench-job-manifest-v1', mode=a.mode, context=dict(issue=1249, agent=a.agent, job=a.job),
             arms=[arm('base', a.base, a.base_commit), arm('rule', a.rule, a.rule_commit)],
             instances=instances, run=run)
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


def score(attempts, extended):
    """One dict per (row, workers) cell, scored as declared."""
    cells, meta = first.load(attempts)
    out = []
    for (rid, w), arms in sorted(cells.items(), key=lambda kv: (kv[0][1], meta[kv[0][0]], kv[0][0])):
        split, role = meta[rid]
        base, rule = arms.get('base', {}), arms.get('rule', {})
        routes = ['/'.join(sorted({str(r.get('route') or r.get('status')) for r in reps.values()}))
                  for reps in (base, rule)]
        changed = routes[0] != routes[1]
        if not changed:
            scored = 'control'
        elif role not in PARTS:
            scored = 'CHANGED'
        else:
            scored = role if split == 'second' else 'reproduction'
        tb, tr = first.clean(base, 'call_ns'), first.clean(rule, 'call_ns')
        digests = {r['basis'] for reps in arms.values() for r in reps.values() if r.get('basis')}
        agree = 'agree' if len(digests) == 1 else 'DIVERGENT' if digests else '-'
        stops = {arm: sorted({str(r.get('error') or r.get('status') or r['harness_status'])[:50]
                              for r in reps.values() if r.get('status') != 'complete'})
                 for arm, reps in (('base', base), ('rule', rule))}
        c = dict(id=rid, w=w, split=split, role=role, scored=scored, routes=routes, agree=agree, stops=stops,
                 base_ms=statistics.median(tb.values()) / 1e6 if tb else None,
                 rule_ms=statistics.median(tr.values()) / 1e6 if tr else None, ci=None, reasons=[])
        out.append(c)
        # Wrong output, or a stop the base arm does not have, fails whatever the row's size or role.
        if agree == 'DIVERGENT':
            c['reasons'].append('digests diverge')
        if stops['rule'] and not stops['base']:
            c['reasons'].append(f'rule stops: {stops["rule"][0]}')
        if scored == 'CHANGED':
            c['reasons'].append('an adverse control changed route')
        # The floor is read on the clean base attempts, or on all of them when none is clean.
        sample = tb or {k: r['call_ns'] for k, r in base.items() if r.get('status') == 'complete' and r.get('call_ns')}
        c['evidence'] = bool(sample) and not stops['base']
        c['floor'] = bool(sample) and statistics.median(sample.values()) < FLOOR_NS
        c['gates'] = c['evidence'] and not c['floor'] and scored != 'reproduction'
        pairs = bs.paired_ratios(tr, tb)
        if not pairs:
            c['verdict'] = '; '.join(stops['base'] + stops['rule']) or 'no clean pair'
            # A gating cell must be read: none of its pairs being clean is not a pass.
            if c['gates'] and not stops['rule']:
                c['reasons'].append('stopped: no clean pair')
            continue
        ci = c['ci'] = bs.paired_ratio(pairs, seed=f'{rid} {w} rule base')
        rb, rr = first.clean(base, 'peak_rss_bytes'), first.clean(rule, 'peak_rss_bytes')
        c['rss'] = statistics.median(rr.values()) / statistics.median(rb.values())
        c['rss_spread'] = max(rb.values()) / min(rb.values())
        c['rss_mib'] = statistics.median(rb.values()) / 2**20
        c['wall'] = statistics.median(bs.paired_ratios(first.clean(rule, 'process_wall_ns'),
                                                       first.clean(base, 'process_wall_ns')))
        if scored == 'control':
            v = bs.regression_verdict(ci, BOUND, extended=extended)
            c['verdict'], timed, c['extend'] = v.outcome, v.outcome == 'no-regression', v.outcome != 'no-regression'
        else:
            timed = ci.hi <= BOUND and ci.n >= bs.BASE_N
            c['extend'] = ci.n < bs.BASE_N or ci.lo <= BOUND < ci.hi
            c['verdict'] = f'upper {"≤" if ci.hi <= BOUND else ">"} {BOUND}' + ('' if ci.n >= bs.BASE_N else f'; n < {bs.BASE_N}')
        if c['gates'] and not timed:
            c['reasons'].append(c['verdict'])
        if c['gates'] and c['rss'] > RSS_BOUND and c['rss'] > c['rss_spread']:
            c['reasons'].append(f'RSS {c["rss"]:.3f} > {RSS_BOUND} and > base spread {c["rss_spread"]:.3f}')
    return out


def table(a):
    cells = score(a.attempts, a.extended)
    print('| row | set | w | scored as | base route | rule route | base ms | rule ms | rule / base (95%) | n | '
          'verdict | wall ratio | RSS ratio | base RSS MiB (max ÷ min) | digests | gates |')
    print('|---|---|---:|---|---|---|---:|---:|---|---:|---|---:|---:|---|---|---|')
    for c in cells:
        ci = c['ci']
        if ci is None:
            gate = 'FAIL' if c['reasons'] else 'under floor' if c['floor'] else 'not evidence'
            print(f'| `{c["id"]}` | {c["split"]} | {c["w"]} | {c["scored"]} | {c["routes"][0]} | {c["routes"][1]} | - | - '
                  f'| - | 0 | {c["verdict"]} | - | - | - | {c["agree"]} | {gate} |')
            continue
        gate = ('FAIL' if c['reasons'] else 'pass') if c['gates'] else (
            'FAIL' if c['reasons'] else 'under floor' if c['floor'] else 'reproduction' if c['evidence'] else 'not evidence')
        print(f'| `{c["id"]}` | {c["split"]} | {c["w"]} | {c["scored"]} | {c["routes"][0]} | {c["routes"][1]} | '
              f'{c["base_ms"]:,.1f} | {c["rule_ms"]:,.1f} | {ci.median:.3f} ({ci.lo:.3f}–{ci.hi:.3f}) | {ci.n} | '
              f'{c["verdict"]} | {c["wall"]:.3f} | {c["rss"]:.2f} | {c["rss_mib"]:,.0f} ({c["rss_spread"]:.2f}) | '
              f'{c["agree"]} | {gate} |')
    print()
    print('| scored as | w | cells | gating | under floor | geometric mean, gating | worst upper bound, gating | '
          'geometric mean, all | failing |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|')
    groups = defaultdict(list)
    for c in cells:
        groups[c['scored'], c['w']].append(c)
    geo = lambda cs: exp(sum(log(c['ci'].median) for c in cs) / len(cs)) if cs else float('nan')  # noqa: E731
    summary = {}
    for (scored, w), cs in sorted(groups.items()):
        timed = [c for c in cs if c['ci']]
        gating = [c for c in timed if c['gates']]
        failing = [c for c in cs if c['reasons']]
        summary[scored, w] = (gating, failing)
        print(f'| {scored} | {w} | {len(cs)} | {len(gating)} | {sum(c["floor"] for c in cs)} | {geo(gating):.3f} | '
              f'{max((c["ci"].hi for c in gating), default=float("nan")):.3f} | {geo(timed):.3f} | {len(failing)} |')
    print()
    common = [c for c in cells if c['reasons'] and c['scored'] in ('control', 'CHANGED', 'reproduction')]
    for part, workers in PARTS.items():
        why = [f'{c["id"]} at {c["w"]} w ({c["scored"]}): {"; ".join(c["reasons"])}' for c in common]
        for w in workers:
            gating, failing = summary.get((part, w), ([], []))
            why += [f'{c["id"]} at {w} w: {"; ".join(c["reasons"])}' for c in failing]
            if len(gating) < MIN_ROWS:
                why.append(f'{len(gating)} gating rows at {w} w, fewer than {MIN_ROWS}: inconclusive')
            elif geo(gating) > REGIME:
                why.append(f'geometric mean {geo(gating):.3f} at {w} w exceeds {REGIME}')
        print(f'- part ({"A" if part == "dense" else "B"}) {part}: {"PASS" if not why else "FAIL"}')
        for line in why:
            print(f'  - {line}')


def short(a):
    """`id/workers` of every gating cell the one predeclared extension re-reads."""
    print(','.join(f'{c["id"]}/{c["w"]}' for c in score(a.attempts, False)
                   if c['gates'] and (c['ci'] is None or c['extend'])))


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='cmd', required=True)
    i = sub.add_parser('inputs')
    i.add_argument('--out', required=True)
    m = sub.add_parser('manifest')
    for flag in ('--base', '--base-commit', '--rule', '--rule-commit', '--inputs', '--mode', '--agent'):
        m.add_argument(flag, required=True)
    m.add_argument('--job', default='second-read')
    m.add_argument('--cpus', default='8-23')
    m.add_argument('--repetitions', type=int, default=9)
    m.add_argument('--mode-wait', type=int, default=4 * 3600)
    m.add_argument('--workers', default=[1, 16], type=lambda v: [int(x) for x in v.split(',')])
    m.add_argument('--only', help='comma-separated `id/workers` cells of one worker count: the extension job')
    e = sub.add_parser('extract')
    e.add_argument('--job-dir', required=True, action='append')
    for name in ('table', 'short'):
        t = sub.add_parser(name)
        t.add_argument('attempts')
        t.add_argument('--extended', action='store_true', help='the pooled read after the one extension: final')
    a = p.parse_args()
    {'inputs': inputs, 'manifest': manifest, 'extract': extract, 'table': table, 'short': short}[a.cmd](a)


if __name__ == '__main__':
    main()
