#!/usr/bin/env python3
"""Tables for M39's worker-scaling attribution against grobx (#1609).

    table.py extract JOB_DIR... records.jsonl.gz    one line per attempt, from the jobs' journals
    table.py tables records.jsonl.gz [JOB...]       the tables in tables.md, from those sessions

A session is one bench-job job. `tables` reads the sessions named (default: every session that
is not void under the 20% rule, or all of them when every one is void).

A sample is an attempt that completed and was not flagged contaminated. A time is the in-process
call: `call_ns` for Zeebra, `solve_ns` for grobx. A stage's figure is the median over a cell's
samples (row, arm, worker count). grobx's report is read and mapped onto Zeebra's stages as
`research/1568-m38-attribution/table.py` does, whose parser this imports.

"Unshrunk" seconds of a stage at `w` workers are its seconds at `w` less its one-worker seconds
divided by `w`: what perfect scaling would have removed and did not.
"""
import collections
import gzip
import importlib.util
import json
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve()
sys.path.insert(0, str(HERE.parents[2] / 'tools'))
import bench_stats  # noqa: E402

_spec = importlib.util.spec_from_file_location(
    'm38_attribution', HERE.parents[1] / '1568-m38-attribution' / 'table.py')
m38 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(m38)

ROWS = ('eco-12', 'eco-13', 'mq-full-11-s0', 'mq-full-12-s0', 'gen-chandrasekhar-h-11',
        'gen-chandrasekhar-h-12', 'gen-chandrasekhar-h-13', 'katsura-12', 'katsura-13', 'noon-9')
# B4 names Eco and dense MQ; the larger row of each is the one the issue lists.
B4_ROWS = ('eco-13', 'mq-full-12-s0')
WORKERS = (1, 4, 8)
TOP = 8
SEED = 'm39-t'
SIG, EXACT, Z0 = 'zeebra-sig', 'zeebra-exact', 'z0-exact'
GROBX = {1: 'grobx-exact-t1', 8: 'grobx-exact-t8'}
# Zeebra's call split so that each part runs either on the calling thread or on the team.
SERIAL = ('bookkeeping', 'symbolic', 'setup', 'settle', 'serial pass', 'interreduction', 'other')
TEAM = ('phase A', 'cascade', 'redo pass')
PARTS = ('bookkeeping', 'symbolic', 'setup', 'phase A', 'cascade', 'redo pass', 'serial pass',
         'settle', 'interreduction', 'other')
LABEL = {'setup': 'elimination: setup', 'phase A': 'elimination: phase A (team)',
         'cascade': 'elimination: cascade (team)',
         'redo pass': 'elimination: redone batches, parallel pass (team)',
         'serial pass': 'elimination: serial pass',
         'settle': 'elimination: settle', 'other': 'other (call less the four stages)'}
# The same nine parts folded onto the four stage clocks grobx's report can be mapped to.
STAGES = ('bookkeeping', 'symbolic', 'elimination', 'interreduction', 'other')
GROBX_CLOCKS = ('select', 'update', 'record', 'symbolic', 'encode', 'reduce', 'backsub', 'decode',
                'inter', 'text', 'other')


def extract(jobs, out):
    with gzip.open(out, 'wt') as sink:
        for job in jobs:
            extract_job(job.rstrip('/'), sink)


def extract_job(job, sink):
    rows = [json.loads(line) for line in open(f'{job}/journal/journal.jsonl')]
    name = pathlib.Path(job).name
    flagged, void = {}, None
    for r in rows:
        if r['kind'] == 'stop':
            verdict = r['values'].get('contamination', {})
            flagged.update(verdict.get('flagged', {}))
            void = verdict.get('void', void)
    verdict = {r['exit_digest']: (r['details']['attempt_id'], r['status'])
               for r in rows if r['kind'] == 'verdict'}
    for e in (r for r in rows if r['kind'] == 'exit'):
        c, meta = e['cell'], e['metadata']
        attempt, status = verdict.get(e['digest'], (None, None))
        record = dict(job=name, session_void=void, row=c['instance'].split('/')[1], arm=c['arm'],
                      workers=c['workers'], rep=c['rep'], attempt=attempt, harness=status,
                      flagged=attempt in flagged,
                      flags=[' '.join(w for w in reason.split() if not w[0].isdigit())
                             for reason in flagged.get(attempt, [])],
                      khz=(meta.get('perf') or {}).get('effective_khz'),
                      cpus=meta.get('cpus'), process_cpu_s=meta.get('cpu_seconds'),
                      process_wall_ns=meta.get('process_wall_ns'))
        try:
            text = gzip.open(f"{job}/journal/blobs/{e['stdout']}.gz", 'rt').read().strip()
            rec = json.loads(text.splitlines()[-1])
        except (OSError, ValueError, IndexError):
            rec = {}
        if c['arm'].startswith('grobx'):
            done = rec.get('basis_reduced_v1') is not None and not rec.get('stopped')
            record.update(ns=rec.get('solve_ns'), digest=rec.get('basis_reduced_v1'),
                          complete=done, version=rec.get('version'), threads=rec.get('threads'),
                          exact_reduction=rec.get('exact_reduction'),
                          grobx=m38.grobx_summary(rec['report']) if rec.get('report') else None,
                          fanned=fanned(rec.get('report') or ''))
        else:
            record.update(ns=rec.get('call_ns'), digest=rec.get('basis_sha256'),
                          complete=rec.get('status') == 'complete', route=rec.get('route'),
                          team=rec.get('team'), call_cpu_ns=rec.get('call_cpu_ns'),
                          counters=rec.get('counters'))
        sink.write(json.dumps(record, sort_keys=True) + '\n')


def fanned(report):
    """Rounds of a grobx report, and how many of them fanned each of its three parallel loops."""
    out = collections.Counter()
    for kind, f in m38.report_lines(report):
        if kind == 'round':
            out['rounds'] += 1
            for key in ('fanned', 'backsub-fanned', 'update-fanned'):
                out[key] += f.get(key, 0) > 0
    return dict(out)


class Records:
    def __init__(self, records):
        self.all = records
        self.ok = collections.defaultdict(list)
        self.dropped = collections.Counter()
        for r in records:
            if r['flagged']:
                self.dropped['contaminated'] += 1
            elif not r['complete'] or r['ns'] is None:
                self.dropped['incomplete'] += 1
            else:
                self.ok[(r['row'], r['arm'], r['workers'])].append(r)

    def of(self, row, arm, workers):
        return self.ok.get((row, arm, workers), [])

    def seconds(self, row, arm, workers):
        return med([r['ns'] / 1e9 for r in self.of(row, arm, workers)])


def med(values):
    values = [v for v in values if v is not None]
    return statistics.median(values) if values else None


def show(x, digits=2):
    return '–' if x is None else f'{x:.{digits}f}'


def pct(x, digits=0):
    return '–' if x is None else f'{100 * x:.{digits}f}%'


def div(a, b):
    return a / b if a is not None and b else None


def parts_of(record):
    """One Zeebra attempt's call as the nine parts, in seconds."""
    c = record['counters']
    s = {k: c[f'{k}_ns'] / 1e9 for k in ('bookkeeping', 'symbolic', 'elimination',
                                         'interreduction')}
    out = {'bookkeeping': s['bookkeeping'], 'symbolic': s['symbolic'],
           'interreduction': s['interreduction'],
           'setup': c['elimination_setup_ns'] / 1e9, 'settle': c['elimination_settle_ns'] / 1e9,
           'phase A': c['claim_phase_a_ns'] / 1e9, 'cascade': c['claim_cascade_ns'] / 1e9,
           'redo pass': c['elimination_prereduce_ns'] / 1e9}
    out['serial pass'] = s['elimination'] - sum(out[k] for k in ('setup', 'settle') + TEAM)
    out['other'] = record['ns'] / 1e9 - sum(s.values())
    return out


def zeebra(R, row, workers):
    """Median seconds of each part, with the call, its CPU time and the cascade's counts."""
    recs = [r for r in R.of(row, SIG, workers) if r.get('counters')]
    if not recs:
        return None
    each = [parts_of(r) for r in recs]
    out = {k: med([p[k] for p in each]) for k in PARTS}
    out['call'] = med([r['ns'] / 1e9 for r in recs])
    out['cpu'] = med([r['call_cpu_ns'] / 1e9 for r in recs if r.get('call_cpu_ns') is not None])
    out['serial'] = med([sum(p[k] for k in SERIAL) for p in each])
    out['team'] = med([sum(p[k] for k in TEAM) for p in each])
    for k in ('claim_announcement_waits', 'claim_final_waits', 'claim_promotion_fallbacks',
              'batches', 'targets', 'coefficient_products'):
        out[k] = med([r['counters'][k] for r in recs])
    out['elimination'] = sum(out[k] for k in ('setup', 'serial pass', 'settle') + TEAM)
    return out


def grobx(R, row, threads):
    """Median seconds of each report clock and of Zeebra's stages, from grobx's own report."""
    recs = [r for r in R.of(row, GROBX[threads], threads) if r.get('grobx')]
    if not recs:
        return None

    def one(r):
        g = r['grobx']
        p = {c: sum(run[f'{c}_ns'] for run in g['runs']) / 1e9 for c in m38.ROUND_CLOCKS}
        p['inter'] = sum(g['inter'][f'{c}_ns'] for c in m38.INTER_CLOCKS) / 1e9
        p['text'] = g['text_ns'] / 1e9
        p['call'] = r['ns'] / 1e9
        p['other'] = p['call'] - sum(p[c] for c in m38.ROUND_CLOCKS) - p['inter'] - p['text']
        stage = {s: sum(p[c] for c in clocks) for s, clocks in m38.GROBX_STAGE.items()}
        stage['interreduction'] = p['inter']
        stage['other'] = p['other'] + p['text']
        return p, stage

    each = [one(r) for r in recs]
    out = {c: med([p[c] for p, _ in each]) for c in each[0][0]}
    out['stage'] = {s: med([st[s] for _, st in each]) for s in STAGES}
    out['fanned'] = recs[0].get('fanned') or {}
    out['route'] = '→'.join(run['engine'] for run in recs[0]['grobx']['runs'])
    return out


def stage_of(z):
    """Zeebra's nine parts folded onto the five stages grobx's report maps to."""
    return {'bookkeeping': z['bookkeeping'], 'symbolic': z['symbolic'],
            'elimination': z['elimination'], 'interreduction': z['interreduction'],
            'other': z['other']}


def paired(R, row, num, den, workers):
    a = {(r['job'], r['rep']): r['ns'] / 1e9 for r in R.of(row, num, workers)}
    b = {(r['job'], r['rep']): r['ns'] / 1e9 for r in R.of(row, den, workers)}
    common = sorted(set(a) & set(b))
    if len(common) < 3:
        return None, len(common)
    ratios = bench_stats.paired_ratios({k: a[k] for k in common}, {k: b[k] for k in common})
    return bench_stats.paired_ratio(ratios, seed=f'{SEED}/{row}/{num}/{den}/{workers}'), len(common)


def sessions(everything, used, out):
    reasons = collections.Counter(f for r in everything for f in r['flags'])
    out += ['## 0. Sessions', '',
            'A session with more than 20% of its attempts flagged is void. Flags by reason, all '
            'sessions: ' + ('; '.join(f'{n} × "{k}"' for k, n in reasons.most_common()) or 'none')
            + '.', '', '| Session | Attempts | Flagged | Void | Read here |',
            '|---|--:|--:|---|---|']
    for job in dict.fromkeys(r['job'] for r in everything):
        recs = [r for r in everything if r['job'] == job]
        out.append(f"| `{job}` | {len(recs)} | {sum(r['flagged'] for r in recs)} | "
                   f"{'yes' if recs[0]['session_void'] else 'no'} | "
                   f"{'yes' if job in used else 'no'} |")
    by_cell = collections.Counter()
    for r in everything:
        if r['job'] in used and r['flagged']:
            by_cell[(r['arm'], r['workers'])] += 1
    out += ['', 'Flagged attempts of the sessions read, by arm and worker count: '
            + ('; '.join(f'{n} × `{a}`@{w}' for (a, w), n in sorted(by_cell.items())) or 'none')
            + '.', '']


def calls(R, out):
    out += ['## 1. The call at each count, and the two factors', '',
            'Seconds, medians. Zeebra: `zeebra-exact` (`--engine adaptive`, the scored arm). grobx: '
            'its exact arm. Gap = Zeebra ÷ grobx at equal counts; deficit = grobx\'s 1→8 speedup ÷ '
            'Zeebra\'s, so gap@8 = gap@1 × deficit. Route and team are the dispatcher\'s at 8 '
            'workers.', '',
            '| Row | Z@1 | Z@4 | Z@8 | Z 1→4 | Z 1→8 | G@1 | G@8 | G 1→8 | gap@1 | gap@8 | deficit '
            '| route, team@8 | n |', '|---|' + '--:|' * 11 + '---|---|']
    for row in ROWS:
        z = {w: R.seconds(row, EXACT, w) for w in WORKERS}
        g = {t: R.seconds(row, GROBX[t], t) for t in GROBX}
        zs, gs = div(z[1], z[8]), div(g[1], g[8])
        at8 = R.of(row, EXACT, 8)
        route = f"{at8[0].get('route')}, {at8[0].get('team')}" if at8 else '–'
        n = '/'.join(str(len(R.of(row, EXACT, w))) for w in WORKERS) + ' · ' + '/'.join(
            str(len(R.of(row, GROBX[t], t))) for t in GROBX)
        out.append(f"| `{row}` | {show(z[1])} | {show(z[4])} | {show(z[8])} | "
                   f"{show(div(z[1], z[4]))} | {show(zs)} | {show(g[1])} | {show(g[8])} | "
                   f"{show(gs)} | {show(div(z[1], g[1]))} | {show(div(z[8], g[8]))} | "
                   f"{show(div(gs, zs))} | {route} | {n} |")
    out.append('')


def controls(R, off_arm, out):
    out += ['## 2. Controls', '',
            '**The clocks cost nothing.** `zeebra-exact` (the measured commit, no feature) ÷ '
            '`z0-exact` (M39\'s Z0) at one worker, paired by repetition, median and 95% interval. This table alone also reads '
            'the corrective off-arm session, which holds these two arms only; the off-arm rule '
            '(plan §6) asks that no row\'s interval lie wholly above 1.01.',
            '', '| Row | measured ÷ Z0 | 95% | pairs |', '|---|--:|---|--:|']
    for row in list(ROWS) + sorted({r for r, _, _ in off_arm.ok} - set(ROWS)):
        ci, n = paired(off_arm, row, EXACT, Z0, 1)
        out.append(f"| `{row}` | {show(ci and ci.median, 3)} | "
                   f"{'–' if ci is None else f'{ci.lo:.3f}–{ci.hi:.3f}'} | {n} |")
    out += ['', '**The forced signature engine is the scored arm.** `zeebra-sig` (`--engine sig '
            '--stages`, whose clocks §3 reads) ÷ `zeebra-exact`, paired, at each count; and whether '
            'every arm of the row returned one basis digest per solver.', '',
            '| Row | @1 | @4 | @8 | Zeebra digests | grobx digests |', '|---|--:|--:|--:|--:|--:|']
    for row in ROWS:
        cells = []
        for w in WORKERS:
            ci, _ = paired(R, row, SIG, EXACT, w)
            cells.append(show(ci and ci.median, 3))
        zd = {r['digest'] for (rw, arm, _), v in R.ok.items() if rw == row
              and not arm.startswith('grobx') for r in v}
        gd = {r['digest'] for (rw, arm, _), v in R.ok.items() if rw == row
              and arm.startswith('grobx') for r in v}
        out.append(f"| `{row}` | " + ' | '.join(cells) + f" | {len(zd)} | {len(gd)} |")
    out.append('')


def zeebra_tables(R, out):
    out += ['## 3. Zeebra by part, at 1, 4 and 8 workers', '',
            'From `zeebra-sig`. Seconds, medians. Phase A, the cascade and the redone batches\' '
            'parallel pass are the team\'s wall; every other part runs on the calling thread. At '
            'one worker the serial pass is all of elimination\'s reduction. Above one it is the '
            'serial pass of the batches the cascade abandoned at a promotion and design 2 redid '
            '(parallel pass, then serial pass); the cascade\'s two clocks keep the abandoned '
            'attempts\' wall. Unshrunk@8 = s@8 − s@1 ÷ 8; for elimination\'s reduction it is '
            'taken on the four parts together.', '']
    table = {}
    for row in ROWS:
        z = {w: zeebra(R, row, w) for w in WORKERS}
        if not all(z.values()):
            continue
        table[row] = z
        out += [f'### `{row}`', '',
                '| Part | s@1 | s@4 | s@8 | 1→8 | unshrunk@8 | of the 8-worker call |',
                '|---|--:|--:|--:|--:|--:|--:|']
        for k in PARTS:
            s = [z[w][k] for w in WORKERS]
            lone = k in TEAM + ('serial pass',)
            out.append(f"| {LABEL.get(k, k)} | {show(s[0], 3)} | {show(s[1], 3)} | {show(s[2], 3)} "
                       f"| {'' if lone else show(div(s[0], s[2]))} | "
                       f"{'' if lone else show(s[2] - s[0] / 8, 3)} | {pct(s[2] / z[8]['call'])} |")
        red = [sum(z[w][k] for k in TEAM + ('serial pass',)) for w in WORKERS]
        out.append(f"| *elimination: reduction (the four)* | {show(red[0], 3)} | {show(red[1], 3)} "
                   f"| {show(red[2], 3)} | {show(div(red[0], red[2]))} | "
                   f"{show(red[2] - red[0] / 8, 3)} | {pct(red[2] / z[8]['call'])} |")
        c = [z[w]['call'] for w in WORKERS]
        out.append(f"| **call** | {show(c[0], 3)} | {show(c[1], 3)} | {show(c[2], 3)} | "
                   f"{show(c[0] / c[2])} | {show(c[2] - c[0] / 8, 3)} | 100% |")
        out.append('')
    return table


def serial_table(table, out):
    out += ['## 4. Serial seconds and team wall at 8 workers', '',
            'Serial = every part but the three team passes. CPU ÷ wall is `call_cpu_ns` ÷ '
            '`call_ns`; team occupancy is (CPU − serial seconds) ÷ (8 × team wall), the share of '
            'eight workers the team passes kept busy, waits spun included. Amdahl 8 is the 1→8 '
            'speedup the call would have if the one-worker reduction scaled 8× and every serial '
            'part stayed at its 8-worker seconds.', '',
            '| Row | call@8 | serial | serial share | team wall | reduction 1→8 | CPU ÷ wall @1 '
            '| @4 | @8 | team occupancy@8 | call 1→8 | Amdahl 8 |',
            '|---|' + '--:|' * 11]
    for row, z in table.items():
        e = z[8]
        red1 = z[1]['serial pass']
        occupancy = div(e['cpu'] - e['serial'], 8 * e['team']) if e['cpu'] is not None else None
        ceiling = z[1]['call'] / (e['serial'] + red1 / 8)
        out.append(f"| `{row}` | {show(e['call'], 3)} | {show(e['serial'], 3)} | "
                   f"{pct(e['serial'] / e['call'])} | {show(e['team'], 3)} | "
                   f"{show(div(red1, e['team']))} | "
                   + ' | '.join(show(div(z[w]['cpu'], z[w]['call'])) for w in WORKERS)
                   + f" | {pct(occupancy)} | {show(z[1]['call'] / e['call'])} | {show(ceiling)} |")
    out += ['', '**Serial parts ranked by seconds at 8 workers**, with each part\'s share of the '
            'serial seconds.', '', '| Row | 1st | 2nd | 3rd | 4th | top two |', '|---|---|---|---|---|--:|']
    for row, z in table.items():
        e = z[8]
        ranked = sorted(SERIAL, key=lambda k: -e[k])
        total = sum(e[k] for k in SERIAL)
        out.append(f"| `{row}` | " + ' | '.join(
            f"{k} {show(e[k], 3)} ({pct(e[k] / total)})" for k in ranked[:4])
            + f" | {pct((e[ranked[0]] + e[ranked[1]]) / total)} |")
    out += ['', '**The same serial work, slower beside the team.** A part that does identical work '
            'at every count, seconds at 4 and at 8 workers ÷ seconds at one.', '',
            '| Row | symbolic @4 | @8 | bookkeeping @4 | @8 | interreduction @4 | @8 | setup @4 | @8 '
            '| settle @4 | @8 |', '|---|' + '--:|' * 10]
    for row, z in table.items():
        out.append(f"| `{row}` | " + ' | '.join(
            show(div(z[w][k], z[1][k])) for k in ('symbolic', 'bookkeeping', 'interreduction',
                                                  'setup', 'settle') for w in (4, 8)) + ' |')
    out += ['', '**The cascade.** Batches, targets, the waits the cascade counted and the batches '
            'redone serially, at 8 workers; phase A and cascade wall beside the one-worker serial '
            'pass they replace.', '',
            '| Row | batches | targets | announcement waits | final-row waits | redone | serial '
            'pass@1 | phase A@8 | cascade@8 | redo pass@8 | serial pass@8 | products @8 ÷ @1 |',
            '|---|' + '--:|' * 11]
    for row, z in table.items():
        e = z[8]
        out.append(f"| `{row}` | {e['batches']:.0f} | {e['targets']:.0f} | "
                   f"{e['claim_announcement_waits']:.0f} | {e['claim_final_waits']:.0f} | "
                   f"{e['claim_promotion_fallbacks']:.0f} | {show(z[1]['serial pass'], 3)} | "
                   f"{show(e['phase A'], 3)} | {show(e['cascade'], 3)} | "
                   f"{show(e['redo pass'], 3)} | {show(e['serial pass'], 3)} | "
                   f"{show(e['coefficient_products'] / z[1]['coefficient_products'], 3)} |")
    out += ['', '**Extra work apart from scaling loss.** Above one worker every target meets the '
            'reducer block first, which changes the products made (`m39-band-census.md` §4). '
            'Reduction = phase A, cascade, redo pass and serial pass. Its 1→8 speedup as clocked; '
            'the same on equal work (one-worker seconds scaled by products @8 ÷ @1); and its '
            '8-worker seconds split into what perfect scaling of the 8-worker work would leave '
            '(s@1 × ratio ÷ 8), the extra work\'s share of that, and the loss (the rest). The '
            'counted products leave out a cascade attempt abandoned at a promotion, whose wall is '
            'in the loss. The last column prices the extra work at the rate the team achieved '
            'instead: reduction@8 × (1 − 1 ÷ ratio).', '',
            '| Row | products @8 ÷ @1 | reduction@1 | reduction@8 | 1→8 clocked | 1→8 on equal work '
            '| ideal@8, one-worker work | extra work ÷ 8 | scaling loss | loss of the 8-worker call '
            '| extra work at the achieved rate |', '|---|' + '--:|' * 10]
    for row, z in table.items():
        e = z[8]
        ratio = e['coefficient_products'] / z[1]['coefficient_products']
        red1 = z[1]['serial pass']
        red8 = e['team'] + e['serial pass']
        ideal, extra = red1 / 8, red1 * (ratio - 1) / 8
        loss = red8 - ideal - extra
        out.append(f"| `{row}` | {show(ratio, 3)} | {show(red1, 3)} | {show(red8, 3)} | "
                   f"{show(red1 / red8)} | {show(red1 * ratio / red8)} | {show(ideal, 3)} | "
                   f"{show(extra, 3)} | {show(loss, 3)} | {pct(loss / e['call'])} | "
                   f"{show(red8 * (1 - 1 / ratio), 3)} |")
    out.append('')


def grobx_tables(R, out):
    out += ['## 5. grobx by report clock, at 1 and 8 threads', '',
            'From its exact arm\'s report: each round clock summed over rounds, the final '
            'interreduction, the basis text, and the rest of `solve_ns`. Zeebra\'s stage in '
            'brackets, as M38\'s attribution mapped them. Unshrunk@8 = s@8 − s@1 ÷ 8.', '']
    table = {}
    stage = {c: s for s, clocks in m38.GROBX_STAGE.items() for c in clocks}
    stage.update(inter='interreduction', text='other', other='other')
    for row in ROWS:
        g = {t: grobx(R, row, t) for t in GROBX}
        if not all(g.values()):
            continue
        table[row] = g
        f = g[8]['fanned']
        out += [f'### `{row}`', '',
                f"Route {g[8]['route']}. At 8 threads {f.get('rounds', 0)} rounds, of which "
                f"{f.get('fanned', 0)} fanned the reduction, {f.get('backsub-fanned', 0)} the "
                f"back-substitution and {f.get('update-fanned', 0)} the pair update.", '',
                '| Clock | s@1 | s@8 | 1→8 | unshrunk@8 | of the 8-thread call |',
                '|---|--:|--:|--:|--:|--:|']
        for c in GROBX_CLOCKS:
            a, b = g[1][c], g[8][c]
            out.append(f"| {c} [{stage[c]}] | {show(a, 3)} | {show(b, 3)} | {show(div(a, b))} | "
                       f"{show(b - a / 8, 3)} | {pct(b / g[8]['call'])} |")
        a, b = g[1]['call'], g[8]['call']
        out.append(f"| **call** | {show(a, 3)} | {show(b, 3)} | {show(a / b)} | "
                   f"{show(b - a / 8, 3)} | 100% |")
        out.append('')
    return table


def side_by_side(ztable, gtable, out):
    out += ['## 6. Both engines by stage', '',
            'Zeebra\'s nine parts folded onto the four stages grobx\'s report maps to. Seconds at '
            'one worker and at 8, each engine\'s 1→8 speedup, and Zeebra − grobx at 8: the stage\'s '
            'part of the 8-worker gap in seconds, and as a share of the row\'s gap.', '']
    for row in ROWS:
        if row not in ztable or row not in gtable:
            continue
        z1, z8 = stage_of(ztable[row][1]), stage_of(ztable[row][8])
        g1, g8 = gtable[row][1]['stage'], gtable[row][8]['stage']
        gap = ztable[row][8]['call'] - gtable[row][8]['call']
        out += [f'### `{row}`', '',
                '| Stage | Z@1 | Z@8 | Z 1→8 | G@1 | G@8 | G 1→8 | Z − G @8 | of the gap |',
                '|---|--:|--:|--:|--:|--:|--:|--:|--:|']
        for s in STAGES:
            out.append(f"| {s} | {show(z1[s], 3)} | {show(z8[s], 3)} | {show(div(z1[s], z8[s]))} | "
                       f"{show(g1[s], 3)} | {show(g8[s], 3)} | {show(div(g1[s], g8[s]))} | "
                       f"{show(z8[s] - g8[s], 3)} | {pct(div(z8[s] - g8[s], gap))} |")
        zc = (ztable[row][1]['call'], ztable[row][8]['call'])
        gc = (gtable[row][1]['call'], gtable[row][8]['call'])
        out.append(f"| **call** | {show(zc[0], 3)} | {show(zc[1], 3)} | {show(zc[0] / zc[1])} | "
                   f"{show(gc[0], 3)} | {show(gc[1], 3)} | {show(gc[0] / gc[1])} | {show(gap, 3)} | "
                   f"100% |")
        out.append('')
    out += ['**Where Zeebra\'s 8-worker serial seconds sit against grobx.** Zeebra\'s serial '
            'seconds at 8 workers ÷ grobx\'s whole 8-thread call, and what the 8-worker gap would '
            'be with Zeebra\'s team wall at zero.', '',
            '| Row | Z serial@8 | G call@8 | serial ÷ G call | gap@8 | gap@8 with no team wall |',
            '|---|--:|--:|--:|--:|--:|']
    for row in ROWS:
        if row not in ztable or row not in gtable:
            continue
        e, g = ztable[row][8], gtable[row][8]['call']
        out.append(f"| `{row}` | {show(e['serial'], 3)} | {show(g, 3)} | {show(e['serial'] / g)} | "
                   f"{show(e['call'] / g)} | {show((e['call'] - e['team']) / g)} |")
    out.append('')


def b4(ztable, out):
    out += ['## 7. B4, literally', '',
            'The bet: on Eco and dense MQ one or two stages hold most of the 8-worker call\'s '
            'serial seconds. Read on the stage clocks (elimination\'s serial parts as one stage) '
            'and on the parts.', '',
            '| Row | serial@8 | of the call | largest stage | two largest | largest part | two '
            'largest parts |', '|---|--:|--:|---|---|---|---|']
    for row in ROWS:
        if row not in ztable:
            continue
        e = ztable[row][8]
        total = e['serial']
        stage = {'bookkeeping': e['bookkeeping'], 'symbolic': e['symbolic'],
                 'elimination, serial': e['setup'] + e['settle'] + e['serial pass'],
                 'interreduction': e['interreduction'], 'other': e['other']}
        part = {k: e[k] for k in SERIAL}

        def top(d):
            r = sorted(d, key=lambda k: -d[k])
            return (f"{r[0]} {pct(d[r[0]] / total)}",
                    f"{r[0]} + {r[1]} {pct((d[r[0]] + d[r[1]]) / total)}")
        name = f"**`{row}`**" if row in B4_ROWS else f"`{row}`"
        out.append(f"| {name} | {show(total, 3)} | {pct(total / e['call'])} | "
                   + ' | '.join(top(stage) + top(part)) + ' |')
    out.append('')


def tables(path, jobs):
    everything = [json.loads(line) for line in gzip.open(path, 'rt')]
    known = list(dict.fromkeys(r['job'] for r in everything))
    if not jobs:
        sound = [j for j in known if not next(r for r in everything if r['job'] == j)['session_void']]
        jobs = sound or known
    assert set(jobs) <= set(known), (jobs, known)
    # Every table but the off-arm control reads the sessions that hold the staged arm.
    staged = {r['job'] for r in everything if r['arm'] == SIG}
    off_arm = Records([r for r in everything if r['job'] in jobs])
    R = Records([r for r in everything if r['job'] in jobs and r['job'] in staged])
    out = ['# M39 T: worker scaling by stage against grobx (#1609)', '',
           'Generated by `table.py tables records.jsonl.gz`; do not edit by hand.', '',
           f"Sessions read: {', '.join(f'`{j}`' for j in jobs)}. {len(off_arm.all)} attempts; "
           'dropped: '
           + (', '.join(f'{v} {k}' for k, v in sorted(off_arm.dropped.items())) or 'none') + '.',
           '']
    sessions(everything, jobs, out)
    calls(R, out)
    controls(R, off_arm, out)
    ztable = zeebra_tables(R, out)
    serial_table(ztable, out)
    gtable = grobx_tables(R, out)
    side_by_side(ztable, gtable, out)
    b4(ztable, out)
    print('\n'.join(out))


if __name__ == '__main__':
    if len(sys.argv) >= 4 and sys.argv[1] == 'extract':
        extract(sys.argv[2:-1], sys.argv[-1])
    elif len(sys.argv) >= 3 and sys.argv[1] == 'tables':
        tables(sys.argv[2], sys.argv[3:])
    else:
        sys.exit(__doc__)
