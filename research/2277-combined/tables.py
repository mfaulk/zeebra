#!/usr/bin/env python3
"""M45 S, the combined read (#2277): records, ledger and tables of the jobs `plan.py` declares.

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py ledger JOB_DIR...            # child wall spent, in seconds, against the 21,600 s budget
    tables.py tables records.jsonl.gz > tables.md

`extract` is #2018's (through #2273's module) with the point fields of the reply added. Arms pair
per repetition inside one job on the engine's `call_ns` and the solver's peak resident size
(`tools/bench_stats.py`), as in the four S reads. The gates are plan section 4's: a cell is *over*
when its median paired call ratio is above 1.02 and *fails* when the whole 95% interval is; the
median paired peak ratio is at most 1.10 and no pair's is above 1.25.
"""
import argparse
import collections
import gzip
import hashlib
import importlib.util
import json
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / 'tools'))
import bench_stats as bs  # noqa: E402

spec = importlib.util.spec_from_file_location('t2273', HERE.parent / '2273-signature-switches' / 'tables.py')
t2273 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t2273)
t2242 = t2273.t2242
BUDGET = 21600
TIME_BOUND, PEAK_BOUND, PEAK_WORST = 1.02, 1.10, 1.25
POINT = ('point', 'point_route', 'point_outcome', 'point_reason', 'point_returned_by', 'point_verified',
         'ranked_on_bilinear')
PAIRS = [('cand', 'z0'), ('ranked', 'cand'), ('ranked', 'z0'), ('final', 'z0')]
TITLES = dict(
    guard="Guards: M40's 24 rows", ctl="#2276's six point controls", kb='Bisection: the KoalaBear Poseidon2 R_P = 2 point controls, one escape flag an arm', named="#2018's four conventional guards (forced `--engine f4`)",
    d2401='P3, P4: the D = 2,401 point', phos='`gen-phosphorylation-7`', wide='Bilinear 4×12',
    air='F1: AIR chain heights 1–4, basis', airpt='P1: AIR chain heights 1 and 2, point',
    ks='R1: nine Kipnis–Shamir rows', ksslow='R1: the four Kipnis–Shamir rows Z0 does not finish in 120 s (candidate alone)',
    d16807='P3, P4: the D = 16,807 point', k13="Katsura-13 lex, default route", k13walk='P5: Katsura-13 lex, forced classical walk',
    rp3='Poseidon2 R_P = 3 basis (conventional F4 ships)', sp='Ranked rule: seeded sparse bilinear rows',
    sp8='Ranked rule: seeded sparse bilinear 8×8, 8 workers', b8='Ranked rule: bilinear 8×8 at BabyBear')


def extract(a):
    t2242.t2018.extract(a)
    records = [json.loads(line) for line in gzip.open(a.out, 'rt')]
    replies = {}
    for job_dir in a.job_dirs:
        tries = collections.Counter()
        for text in (job_dir / 'journal' / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') != 'exit':
                continue
            attempt = f"{job_dir.name}:{line['index']}:{tries[line['index']]}"
            tries[line['index']] += 1
            out = gzip.open(job_dir / 'journal' / 'blobs' / f"{line['stdout']}.gz").read().decode().strip()
            try:
                replies[attempt] = json.loads(out.splitlines()[-1]) if out else {}
            except ValueError:
                replies[attempt] = {}
    with gzip.open(a.out, 'wt') as f:
        for r in records:
            reply = replies.get(r['attempt'], {})
            r.update({k: reply.get(k) for k in POINT})
            coordinates = reply.get('coordinates')
            r['coordinates_sha256'] = (hashlib.sha256(json.dumps(coordinates).encode()).hexdigest()
                                       if coordinates is not None else None)
            f.write(json.dumps(r, sort_keys=True) + '\n')


def load(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    # Attempts left out by hand, with the reason (README, *Changed after staging*).
    excluded = json.loads((HERE / 'excluded.json').read_text()) if (HERE / 'excluded.json').exists() else {}
    for r in records:
        if r['attempt'] in excluded:
            r['flagged'], r['reasons'] = True, (r.get('reasons') or []) + [excluded[r['attempt']]]
        r['pair'] = r['rep']
        r['rep'] = f"{r['job']}:{r['rep']}"
        r['group'], _, r['arm'] = r['arm'].partition('-')
        r['short'] = r['label'].removeprefix('m45-s-combined-')
    return records


def clean(r):
    return r['complete'] and not r['flagged']


def cells_of(records, group):
    by = collections.defaultdict(lambda: collections.defaultdict(list))
    for r in records:
        if r['group'] == group and clean(r):
            by[(r['instance'], r['workers'])][r['arm']].append(r)
    return by


def pair(cells, num, den, label):
    return (t2242.ratio(cells, t2242.call, num, den, label),
            t2242.ratio(cells, t2242.peak, num, den, label + ' peak'))


def verdict(t, p):
    marks = []
    if t['ci'].lo > TIME_BOUND:
        marks.append('**FAIL**')
    elif t['ci'].median > TIME_BOUND:
        marks.append('over')
    if p and (p['ci'].median > PEAK_BOUND or p['worst'] > PEAK_WORST):
        marks.append('**PEAK**')
    return ', '.join(marks) or 'pass'


def block(records, group):
    by = cells_of(records, group)
    if not by:
        return
    print(f'### {TITLES.get(group, group)} (`{group}`)\n')
    print('| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | '
          'Peak ratio (median / worst) | Gate |')
    print('|---|--:|---|--:|--:|--:|--:|--:|--:|---|')
    summary = collections.defaultdict(list)
    for (inst, w), cells in sorted(by.items()):
        done = False
        others = sorted(set(cells) - {'z0', 'cand', 'ranked', 'final'})
        for num, den in PAIRS + [(o, d) for o in others for d in ('z0', 'cand')]:
            t, p = pair(cells, num, den, f'{group} {inst} {w} {num} {den}')
            if t is None:
                continue
            done = True
            pm = f'{p["ci"].median:.3f} / {p["worst"]:.3f}' if p else '-'
            print(f'| `{inst}` | {w} | `{num}` ÷ `{den}` | {t["n"]} | {t["den"] / 1e9:.3f} | {t["num"] / 1e9:.3f} | '
                  f'{t2242.fmt(t["ci"])} | {t["worst"]:.3f} | {pm} | {verdict(t, p)} |')
            summary[(num, den)].append((t['ci'].median, inst, w, t, p))
        if not done:
            for arm, rs in sorted(cells.items()):
                clocks = [t2242.call(r) for r in rs]
                print(f'| `{inst}` | {w} | `{arm}` alone | {len(rs)} | - | {statistics.median(clocks) / 1e9:.3f} | - | - | - | - |')
    print()
    for (num, den), got in summary.items():
        worst = max(got)
        over = [g for g in got if g[0] > TIME_BOUND]
        fail = [g for g in got if g[3]['ci'].lo > TIME_BOUND]
        peaks = [g[4] for g in got if g[4]]
        print(f'- `{num}` ÷ `{den}`: {len(got)} cells; worst {worst[0]:.3f} (`{worst[1]}` at {worst[2]}); '
              f'{len(over)} over {TIME_BOUND}, {len(fail)} with the interval above it; '
              + (f'worst median peak {max(p["ci"].median for p in peaks):.3f}, worst pair peak '
                 f'{max(p["worst"] for p in peaks):.3f}.' if peaks else 'no peak.'))
    print()


def scaling(records):
    """T32 / T8 on bilinear 4x12, paired by repetition inside one job, one line an arm."""
    by = collections.defaultdict(lambda: collections.defaultdict(dict))
    for r in records:
        if r['group'] == 'wide' and clean(r) and 'bilinear-4x12' in r['instance']:
            by[(r['instance'], r['arm'])][r['workers']][r['rep']] = t2242.call(r)
    print('### Bilinear 4×12: T32 ÷ T8, paired by repetition\n')
    print('| Row | Arm | Pairs | T8 (s) | T32 (s) | T32 ÷ T8 [95%] | Worst pair |')
    print('|---|---|--:|--:|--:|--:|--:|')
    for (inst, arm), w in sorted(by.items()):
        reps = sorted(set(w.get(8, {})) & set(w.get(32, {})))
        if not reps:
            continue
        rs = bs.paired_ratios({k: w[32][k] for k in reps}, {k: w[8][k] for k in reps})
        ci = bs.paired_ratio(rs, seed=f'{inst} {arm} t32/t8')
        print(f'| `{inst}` | `{arm}` | {len(reps)} | {statistics.median(w[8][k] for k in reps) / 1e9:.3f} | '
              f'{statistics.median(w[32][k] for k in reps) / 1e9:.3f} | {t2242.fmt(ci)} | {max(rs):.3f} |')
    print()


def tables(a):
    records = load(a.records)
    good = [r for r in records if clean(r)]
    total = sum((r['process_wall_ns'] or 0) for r in records) / 1e9
    print('# M45 S, the combined read: tables (#2277)\n')
    print(f'{len(records)} attempts, {len(good)} complete and unflagged, {sum(r["flagged"] for r in records)} flagged, '
          f'{total:.0f} s ({total / 3600:.2f} h) of child wall against a budget of {BUDGET} s.\n')
    print('## 0. Ledger\n\n| Job | Id | Mode | Attempts | Complete and unflagged | Child wall (s) | Hours |\n|---|---|---|--:|--:|--:|--:|')
    jobs = collections.defaultdict(list)
    for r in records:
        jobs[(r['short'], r['job'], r['mode'])].append(r)
    for (label, job, mode), rs in jobs.items():
        wall = sum((r['process_wall_ns'] or 0) for r in rs) / 1e9
        print(f'| `{label}` | `{job}` | {mode} | {len(rs)} | {sum(map(clean, rs))} | {wall:.0f} | {wall / 3600:.2f} |')
    print(f'| **total** | | | {len(records)} | {len(good)} | {total:.0f} | {total / 3600:.2f} |\n')
    print('## 1. Ratios\n')
    print('`cand` is the candidate tree with no flag, `ranked` the same binary under `--ranked-on-bilinear`, '
          '`final` the final tree with no flag, `z0` Z0. Seconds are medians of the engine\'s `call_ns`. '
          f'Gate: *over* is a median above {TIME_BOUND}; **FAIL** is an interval wholly above it; **PEAK** is a median '
          f'peak ratio above {PEAK_BOUND} or a pair above {PEAK_WORST}.\n')
    groups = list(dict.fromkeys(g for g in TITLES if any(r['group'] == g for r in records)))
    groups += sorted({r['group'] for r in records} - set(groups))
    for group in groups:
        block(records, group)
    scaling(records)
    print('## 2. Verification\n')
    digests = collections.defaultdict(lambda: collections.defaultdict(set))
    points = collections.defaultdict(lambda: collections.defaultdict(set))
    # The timed reply does not carry the rule's decision; the route census (`routes.tsv`) does.
    census = collections.defaultdict(set)
    routes = pathlib.Path(__file__).with_name('routes.tsv')
    if routes.exists():
        rows = [line.split('\t') for line in routes.read_text().splitlines()[1:]]
        for _, row, _, arm, _, _, rule, *_ in rows:
            if arm == 'ranked':
                name, field = row.split('@')
                census[f'{field}/{name}'].add(rule == 'True')
    for r in good:
        digests[(r['group'], r['instance'])][r['arm']].add(r.get('digest'))
        answer = (r.get('point_outcome') or r.get('point'), r.get('coordinates_sha256'), r.get('point_verified'))
        if answer[0] is not None:
            points[(r['group'], r['instance'])][r['arm']].add(answer)
    print('| Group | Row | Basis or lex digest across arms and clean attempts | Point | Ranked rule in the census |\n|---|---|---|---|---|')
    for key, arms in sorted(digests.items()):
        every = set().union(*arms.values())
        pts = set().union(*points[key].values()) if key in points else set()
        if every == {None}:
            # The orchestrated point route returns no basis; Z0's complete route does.
            basis = 'none returned'
        elif len(every - {None}) == 1:
            basis = 'one digest' + (' (arms that return one)' if None in every else '')
        else:
            basis = f'**DIVERGENT** {len(every - {None})}'
        if pts:
            answers = {(o, c) for o, c, _ in pts}
            unverified = [p for p in pts if p[0] == 'found' and p[2] is False]
            point = (f'{", ".join(sorted({str(o) for o, _ in answers}))}; '
                     + ('one point' if len({c for _, c in answers if c}) <= 1 else '**DIVERGENT points**')
                     + ('; **UNVERIFIED**' if unverified else ''))
        else:
            point = '-'
        rule = {(True,): 'fires', (False,): 'does not fire'}.get(tuple(sorted(census.get(key[1], ()))), '-' if key[1] not in census else 'by worker count')
        print(f'| `{key[0]}` | `{key[1]}` | {basis} ({len(arms)} arms) | {point} | {rule} |')
    bad = [r for r in records if not clean(r)]
    print('\n## 3. Not timed\n')
    if not bad:
        print('Every attempt completed unflagged.')
    for r in bad:
        print(f'- {r["instance"]} `{r["group"]}-{r["arm"]}` w{r["workers"]} rep {r["rep"]}: '
              f'{r["status"]}{", flagged " + str(r["reasons"]) if r["flagged"] else ""}')


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='cmd', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+', type=pathlib.Path)
    e.add_argument('--out', required=True)
    led = sub.add_parser('ledger')
    led.add_argument('job_dirs', nargs='*', type=pathlib.Path)
    t = sub.add_parser('tables')
    t.add_argument('records')
    a = p.parse_args()
    if a.cmd == 'extract':
        extract(a)
    elif a.cmd == 'ledger':
        by = t2273.spent(a.job_dirs) if a.job_dirs else {}
        for job, s in by.items():
            print(f'{job} {s:.0f}', file=sys.stderr)
        print(f'{sum(by.values()):.0f}')
    else:
        tables(a)


if __name__ == '__main__':
    main()
