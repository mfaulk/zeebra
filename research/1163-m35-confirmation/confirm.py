#!/usr/bin/env python3
"""#1163 (M35 G): the untouched confirmation read of ZF against grobx, frozen before any of it is run.

    confirm.py inputs   --qualify BIN --out DIR
    confirm.py manifest --inputs DIR --zf BIN --zf-commit SHA --job r-9|r-3|exact|u-1|u-5|u-3 \
                        [--pass1 records.jsonl] > manifest.json
    confirm.py extract  --job-dir DIR --inputs DIR --out records.jsonl
    confirm.py score    records.jsonl [records.jsonl ...]

The rows, arms, repetitions and rules are README.md's *Protocol*; this file is its executable form.
"""
import argparse
import copy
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
sys.path.insert(0, str(ROOT / 'research' / '1200-m35-publication'))
import bench_stats  # noqa: E402
import campaign  # noqa: E402

public = campaign.public
WIDE64 = 18446744073709551263
# Rungs and supports no M35 package has read: R1 at a second 64-bit prime and one rung up; R2 the
# same. `wide64` (2^64 - 353) and `w59` (2^64 - 59) are both `PrimeFieldElement64<P>`.
R1 = ['gen-chandrasekhar-h-11@wide64', 'gen-chandrasekhar-h-12@wide64', 'gen-chandrasekhar-h-13@wide64',
      'gen-chandrasekhar-h-14@p64']
R2 = ['katsura-12@wide64', 'eco-12@wide64', 'eco-13@wide64', 'katsura-13@w59', 'eco-14@w59']
LONG = {'gen-chandrasekhar-h-14@p64', 'eco-14@w59'}
REGIMES = {'R1': R1, 'R2': R2}
Z0 = dict(commit='ee691468', tag='measured/1200-harness',
          binary='/buildcache/cargo-target/zeebra-1200/pub/release/examples/m34_matrix')
GROBX_BIN = '/buildcache/cargo-target/zeebra-grobx-8005a2a1/release/grobx-driver'
ZEEBRA = ('zf1', 'z0', 'zf16')
CAP_S = campaign.CAP_S
SEED = 1163
SHORT_S = 60


def lineage(rid):
    row = rid.split('@')[0]
    return 'chandrasekhar-h' if row.startswith('gen-chandrasekhar-h') else row.rsplit('-', 1)[0]


def eco_equations(n, p):
    """`benchmark_systems::eco::<N>` as record equations: m33_qualify instantiates N <= 13 only."""
    def mono(*indices):
        e = [0] * n
        for i in indices:
            e[i] += 1
        return tuple(e)
    system = []
    for lag in range(1, n):
        terms = {mono(lag - 1, n - 1): 1, mono(): -lag % p}
        for j in range(n - lag - 1):
            terms[mono(j, j + lag, n - 1)] = 1
        system.append(terms)
    system.append({mono(): 1, **{mono(j): 1 for j in range(n - 1)}})
    return [[{'exponents': list(k), 'coefficient': [str(c % p)]} for k, c in sorted(t.items()) if c % p]
            for t in system]


def eco_record(row, field, qualify, family):
    n = int(row.rsplit('-', 1)[1])
    template = campaign.panel_catalog.generated(family, 'eco-13', field, qualify, None)
    p = int(template['field']['characteristic'])
    assert sorted(map(json.dumps, eco_equations(13, p))) == sorted(map(json.dumps, template['equations'])), \
        'eco_equations(13) disagrees with m33_qualify'
    rec = dict(template, id=f'{row}@{field}', variables=[f'x{i}' for i in range(1, n + 1)],
               equations=eco_equations(n, p),
               generator={'call': ['confirm.py', 'eco_equations', str(n), str(p)], 'z0': None,
                          'zeebra_input_digest': None})
    rec['lineage'] = dict(template['lineage'], formulation_id=f'{family["lineage"]}/{row}')
    rec['lineage']['support_id'] = campaign.panel_catalog.corpus_lineage.support_digest(rec)
    rec['normalized_input_digest'] = campaign.panel_catalog.corpus_lineage.input_digest(rec)
    return rec


def untouched_ids():
    cohorts = json.loads((ROOT / 'research/m34-gate-h/s0/cohorts.json').read_text())
    return sorted(rid for rid, split in cohorts['assignments'].items() if split == 'untouched')


def inputs(a):
    panel = json.loads(public.PANEL.read_text())
    entries = json.loads(public.INPUTS.read_text())
    m35 = json.loads((ROOT / 'research/1162-m35-baseline/panel.json').read_text())
    records = []
    for rid in R1:
        row, field = rid.split('@')
        n = int(row.rsplit('-', 1)[1])
        base = next(p for p in panel['problems'] if p['id'] == 'gen-chandrasekhar-h-13')
        problem = copy.deepcopy(base)
        problem.update(id=row, formulation_id=f'chandrasekhar-h/n={n},c=51/50', family_parameters=dict(n=n))
        problem['generator_parameters']['n'] = n
        entry = public.problem_entry(problem, panel, entries)
        prime = WIDE64 if field == 'wide64' else int(panel['fields'][field])
        records.append(public.reduce_record(problem, entry, field, prime))
    for rid in R2:
        row, field = rid.split('@')
        family = next(f for f in m35['families'] if f['lineage'] == lineage(rid))
        records.append(eco_record(row, field, a.qualify, family) if row == 'eco-14'
                       else campaign.panel_catalog.generated(family, row, field, a.qualify, None))
    catalogs = {}
    for path in json.loads((ROOT / 'research/m34-gate-h/s0/cohorts.json').read_text())['catalogs']:
        catalogs.update({r['id']: r for r in json.loads((ROOT / path).read_text())})
    records += [catalogs[rid] for rid in untouched_ids()]
    for r in records:
        print(r['id'], len(r['variables']), len(r['equations']), r['field']['characteristic'], file=sys.stderr)
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    (out / 'catalog.json').write_text(json.dumps(records, sort_keys=True) + '\n')
    campaign.inputs(argparse.Namespace(catalog=out / 'catalog.json', out=out))


def zeebra(name, binary, commit, workers):
    arm = campaign.zeebra_arm('adaptive', binary, commit)
    arm['argv'] = [x if x != '1' else str(workers) for x in arm['argv']]
    return dict(arm, name=name, workers=[workers])


def cells(job, pass1):
    """(record id, arm) for one job, as README.md's protocol fixes them."""
    r = [rid for rid in R1 + R2 if (rid in LONG) == (job == 'r-3')]
    if job in ('r-9', 'r-3'):
        return [(rid, arm) for rid in r for arm in ('zf1', 'z0', 'zf16', 'grobx')]
    if job == 'exact':
        return [(rid, 'grobx-certified') for rid in R1 + R2]
    if job == 'u-1':
        return [(rid, arm) for rid in untouched_ids() for arm in ('zf1', 'grobx')]
    first = defaultdict(dict)
    for rec in pass1:
        first[rec['id']][rec['arm']] = rec
    out = []
    for rid in untouched_ids():
        arms = first.get(rid, {})
        if set(arms) != {'zf1', 'grobx'} or any(v['status'] != 'complete' or v['contaminated']
                                                 for v in arms.values()):
            continue  # censored, failed or contaminated in pass 1: not repeated
        short = max(v['process_wall_ns'] for v in arms.values()) < SHORT_S * 1e9
        if short == (job == 'u-5'):
            out += [(rid, 'zf1'), (rid, 'grobx')]
    return out


def manifest(a):
    pass1 = read_jsonl(a.pass1) if a.pass1 else []
    chosen = cells(a.job, pass1)
    by_arm = defaultdict(list)
    for rid, arm in chosen:
        by_arm[arm].append(campaign.key(rid))
    builders = dict(zf1=lambda: zeebra('zf1', a.zf, a.zf_commit, 1),
                    zf16=lambda: zeebra('zf16', a.zf, a.zf_commit, 16),
                    z0=lambda: zeebra('z0', Z0['binary'], Z0['commit'], 1),
                    grobx=lambda: dict(campaign.grobx_arm('grobx', GROBX_BIN, 'grobx'), workers=[1]),
                    **{'grobx-certified': lambda: dict(campaign.grobx_arm('grobx-certified', GROBX_BIN,
                                                                          'grobx_certified'), workers=[1])})
    arms = [dict(builders[arm](), instances=sorted(names)) for arm, names in sorted(by_arm.items())]
    instances = []
    for rid in sorted({rid for rid, _ in chosen}):
        d = Path(a.inputs, campaign.key(rid))
        files = dict(record='record.json', grobx='grobx.json', grobx_certified='grobx-certified.json')
        instances.append(dict(name=campaign.key(rid), params=dict(id=rid),
                              inputs={k: dict(path=str(d / f), sha256=campaign.sha(d / f)) for k, f in files.items()}))
    reps = {'r-9': 9, 'r-3': 3, 'exact': 3, 'u-1': 1, 'u-5': 4, 'u-3': 2}[a.job]
    workers = sorted({w for arm in arms for w in arm['workers']})
    m = dict(schema='bench-job-manifest-v1', mode='publication',
             context=dict(issue=1163, agent=a.agent, job=a.job), arms=arms, instances=instances,
             run=dict(workers=workers, cpus=a.cpus, repetitions=reps, interleave='rotate', seeds=[0], retries=0,
                      mode_wait_seconds=3600,
                      limits=dict(wall_seconds=CAP_S + 30, kill_after_seconds=30, rss_bytes=campaign.CAP_BYTES,
                                  live_bytes=None, output_bytes=campaign.OUTPUT_BYTES)))
    json.dump(m, sys.stdout, indent=1)
    print()
    print(f'{a.job}: {len(instances)} instances, {len(chosen) * reps} attempts', file=sys.stderr)


def extract(a):
    campaign.ZEEBRA_ARMS = {name: 'adaptive' for name in ZEEBRA}
    campaign.extract(a)


def read_jsonl(path):
    opener = gzip.open if str(path).endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f]


def load(paths):
    rows = defaultdict(lambda: defaultdict(list))
    raw = []
    for path in paths:
        for rec in read_jsonl(path):
            raw.append(rec)
            if rec['status'] == 'complete' and not rec['contaminated']:
                rows[rec['id']][rec['arm']].append(rec)
    return rows, raw


def seconds(recs):
    return [r['call_ns'] / 1e9 for r in recs]


def geo(values):
    return math.exp(statistics.mean(math.log(v) for v in values))


def aggregate(ids, samples, rng):
    """Geometric mean within each lineage, then across lineages; percentile bootstrap over attempts."""
    def point(draw):
        by = defaultdict(list)
        for rid in ids:
            by[lineage(rid)].append(draw(rid))
        return geo([geo(v) for v in by.values()])
    est = point(lambda rid: statistics.median(samples[rid][0]) / statistics.median(samples[rid][1]))
    draws = sorted(point(lambda rid: statistics.median(rng.choices(samples[rid][0], k=len(samples[rid][0])))
                         / statistics.median(rng.choices(samples[rid][1], k=len(samples[rid][1]))))
                   for _ in range(bench_stats.DRAWS))
    return est, draws[int(0.025 * len(draws))], draws[int(0.975 * len(draws)) - 1]


def score(a):
    rows, raw = load(a.records)
    rng = random.Random(SEED)
    print('## Regime rows\n')
    print('| Row | Regime | n zf1/grobx | ZF s | grobx s | R | 95% | ZF/Z0 | ZF16/grobx | ZF/exact grobx '
          '| RSS ZF/grobx MiB | digests | route |')
    print('|' + '---|' * 13)
    verdicts = {}
    for name, ids in REGIMES.items():
        ok_ids = [rid for rid in ids if rows[rid]['zf1'] and rows[rid]['grobx']]
        for rid in ids:
            arm = rows[rid]
            if not (arm['zf1'] and arm['grobx']):
                print(f'| `{rid}` | {name} | {len(arm["zf1"])}/{len(arm["grobx"])} | — | — | incomplete |' + ' |' * 7)
                continue
            r = bench_stats.independent_ratio(seconds(arm['zf1']), seconds(arm['grobx']), seed=f'{SEED}/{rid}')
            extra = []
            for num, den in (('zf1', 'z0'), ('zf16', 'grobx'), ('zf1', 'grobx-certified')):
                if arm[num] and arm[den]:
                    c = bench_stats.independent_ratio(seconds(arm[num]), seconds(arm[den]), seed=f'{SEED}/{rid}/{num}/{den}')
                    extra.append(f'{c.median:.3f} ({c.lo:.3f}–{c.hi:.3f})')
                else:
                    extra.append('—')
            digests = {x['basis_sha256'] for k in ('zf1', 'z0', 'zf16', 'grobx', 'grobx-certified') for x in arm[k]}
            rss = [statistics.median(x['peak_rss_bytes'] for x in arm[k]) / 2**20 for k in ('zf1', 'grobx')]
            routes = sorted({str(x.get('route')) for x in arm['zf1']})
            print(f'| `{rid}` | {name} | {len(arm["zf1"])}/{len(arm["grobx"])} | '
                  f'{statistics.median(seconds(arm["zf1"])):.3f} | {statistics.median(seconds(arm["grobx"])):.3f} | '
                  f'{r.median:.3f} | {r.lo:.3f}–{r.hi:.3f} | {" | ".join(extra)} | {rss[0]:.0f} / {rss[1]:.0f} | '
                  f'{"agree" if len(digests) == 1 else f"DISAGREE ({len(digests)})"} | {", ".join(routes)} |')
        verdicts[name] = ok_ids
    print('\n## Regime scores (plan §3, §9.10)\n')
    print('| Regime | Score | Geometric mean | 95% | Largest row median | Gate | Verdict |')
    print('|---|---|---:|---|---:|---|---|')
    for name, ids in REGIMES.items():
        complete = verdicts[name]
        for label, num, den, gate in (('R = ZF ÷ grobx', 'zf1', 'grobx', 'competitive'),
                                      ('ZF ÷ Z0', 'zf1', 'z0', 'core'),
                                      ('ZF16 ÷ grobx', 'zf16', 'grobx', 'latency')):
            have = [rid for rid in complete if rows[rid][num] and rows[rid][den]]
            if not have:
                print(f'| {name} | {label} | — | — | — | {gate} | incomplete (0/{len(ids)} rows) |')
                continue
            samples = {rid: (seconds(rows[rid][num]), seconds(rows[rid][den])) for rid in have}
            est, lo, hi = aggregate(have, samples, rng)
            worst = max(statistics.median(s[0]) / statistics.median(s[1]) for s in samples.values())
            if len(have) != len(ids):
                # Reported so the size of the gap on the rows that did finish is visible; the gate is
                # not scored on a subset, so the verdict stays incomplete.
                print(f'| {name} | {label} | ({est:.3f}) | ({lo:.3f}–{hi:.3f}) | ({worst:.3f}) | {gate} | '
                      f'incomplete ({len(have)}/{len(ids)} rows); figures in brackets are the completed rows '
                      f'only, not a gate |')
                continue
            if gate == 'competitive':
                ok = est <= 1.05 and hi <= 1.10 and worst <= 1.10
                rule = 'geo ≤ 1.05, upper ≤ 1.10, every row ≤ 1.10'
                stretch = est <= 2 / 3 and hi < 0.75 and worst <= 1
                verdict = ('met' if ok else 'missed') + ('; stretch met' if stretch else '')
            elif gate == 'core':
                ok, rule = 1 / est >= 1.15 and hi < 1, 'gain ≥ 1.15×, upper < 1 (per family below)'
                verdict = 'met' if ok else 'missed'
            else:
                ok, rule = est <= 1.0 and hi < 1, 'geo ≤ 1.0, upper < 1'
                verdict = 'met' if ok else 'missed'
            print(f'| {name} | {label} | {est:.3f} | {lo:.3f}–{hi:.3f} | {worst:.3f} | {rule} | {verdict} |')
    print('\n## Core improvement per family (ZF ÷ Z0; §3 row 2 needs two families ≥ 1.15×, upper < 1)\n')
    fams = defaultdict(list)
    for rid in R1 + R2:
        if rows[rid]['zf1'] and rows[rid]['z0']:
            fams[lineage(rid)].append(rid)
    for fam, ids in sorted(fams.items()):
        samples = {rid: (seconds(rows[rid]['zf1']), seconds(rows[rid]['z0'])) for rid in ids}
        est, lo, hi = aggregate(ids, samples, rng)
        print(f'- {fam}: ZF/Z0 = {est:.3f} ({lo:.3f}–{hi:.3f}), gain {1 / est:.3f}×, '
              f'{"qualifies" if 1 / est >= 1.15 and hi < 1 else "does not qualify"}')
    untouched(rows, raw, rng)


def untouched(rows, raw, rng):
    ids = untouched_ids()
    print('\n## Untouched M34 cohort (diagnostic; ZF ÷ grobx at one worker)\n')
    status = defaultdict(lambda: defaultdict(int))
    for rec in raw:
        if rec['id'] in ids:
            status[rec['arm']]['contaminated' if rec['contaminated'] else str(rec['status'])] += 1
    print('Attempt outcomes:', {arm: dict(s) for arm, s in sorted(status.items())})
    print('\n| Row | Family | n | ZF s | grobx s | R | 95% | RSS ZF/grobx MiB | digests |')
    print('|---|---|---:|---:|---:|---:|---|---|---|')
    fam_of = {}
    for path in json.loads((ROOT / 'research/m34-gate-h/s0/cohorts.json').read_text())['catalogs']:
        fam_of.update({r['id']: r['lineage']['family_id'] for r in json.loads((ROOT / path).read_text())})
    ratios, disagree, censored = defaultdict(list), [], []
    for rid in ids:
        arm = rows[rid]
        if not (arm['zf1'] and arm['grobx']):
            seen = {r['arm']: r['status'] for r in raw if r['id'] == rid}
            censored.append((rid, seen))
            print(f'| `{rid}` | {fam_of[rid]} | — | — | — | — | — | — | {seen} |')
            continue
        r = bench_stats.independent_ratio(seconds(arm['zf1']), seconds(arm['grobx']), seed=f'{SEED}/{rid}')
        digests = {x['basis_sha256'] for k in ('zf1', 'grobx') for x in arm[k]}
        if len(digests) != 1:
            disagree.append(rid)
        ratios[fam_of[rid]].append(r.median)
        rss = [statistics.median(x['peak_rss_bytes'] for x in arm[k]) / 2**20 for k in ('zf1', 'grobx')]
        print(f'| `{rid}` | {fam_of[rid]} | {r.n}/{r.n_ref} | {statistics.median(seconds(arm["zf1"])):.3f} | '
              f'{statistics.median(seconds(arm["grobx"])):.3f} | {r.median:.3f} | {r.lo:.3f}–{r.hi:.3f} | '
              f'{rss[0]:.0f} / {rss[1]:.0f} | {"agree" if len(digests) == 1 else "DISAGREE"} |')
    fam_geo = {f: geo(v) for f, v in ratios.items()}
    print(f'\nFamily-weighted geometric mean R over {len(fam_geo)} families: {geo(fam_geo.values()):.3f}')
    for f, v in sorted(fam_geo.items()):
        print(f'- {f}: {v:.3f} over {len(ratios[f])} rows')
    print(f'Digest disagreements: {disagree or "none"}; rows without a completed pair: {len(censored)}')


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='cmd', required=True)
    i = sub.add_parser('inputs')
    i.add_argument('--qualify', required=True)
    i.add_argument('--out', required=True)
    m = sub.add_parser('manifest')
    m.add_argument('--inputs', required=True)
    m.add_argument('--zf', required=True)
    m.add_argument('--zf-commit', required=True)
    m.add_argument('--job', required=True, choices=('r-9', 'r-3', 'exact', 'u-1', 'u-5', 'u-3'))
    m.add_argument('--pass1')
    m.add_argument('--agent', default='synchronous-mapping-dove@research/1163-m35-confirmation')
    m.add_argument('--cpus', default='8-23')
    e = sub.add_parser('extract')
    e.add_argument('--job-dir', required=True)
    e.add_argument('--inputs', required=True)
    e.add_argument('--out', required=True)
    s = sub.add_parser('score')
    s.add_argument('records', nargs='+')
    a = p.parse_args()
    {'inputs': inputs, 'manifest': manifest, 'extract': extract, 'score': score}[a.cmd](a)


if __name__ == '__main__':
    main()
