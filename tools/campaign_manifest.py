#!/usr/bin/env python3
"""#1442 gaps 5 and 7: the challenge campaign's rows and tier presets (research/1442-campaign/).

    tools/campaign_manifest.py check
    tools/campaign_manifest.py catalog --bin DIR [--gamba DIR] [--air DIR] [--row ID ...] > catalog.json
    tools/campaign_manifest.py flags --tier discovery --engine adaptive

`check` validates the manifest and rebuilds the Chandrasekhar-H and permutation rows, which need
no binary. A permutation row (#1731) is refused when the frontier rule excludes it.
`catalog` regenerates rows with the `sig_f4_study` and `m33_qualify` examples in DIR, refuses any
whose identity is not the frozen one, and writes the `m34_matrix --catalog` file. MinRank fixtures
are GPL-3.0 and are read from `--gamba DIR`; the catalog then holds them, so do not commit it.
`catalog --freeze` writes the identities into the manifest instead: for new rows only.
`flags` prints a tier's `m34_matrix` flags and the limits of its `bench-job` manifest.

`selected-384` (#1729) is not a row's tier: it is one re-attempt of a rung that stopped on
`selected`'s 256 GiB ceiling alone, and its records are labelled with its own name.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import air_chain_corpus  # noqa: E402
import campaign_record  # noqa: E402
import corpus_lineage  # noqa: E402
import m34_public_corpus as public  # noqa: E402
import permutation_corpus  # noqa: E402

MANIFEST = ROOT / 'research/1442-campaign/manifest.json'
SCHEMA = 'campaign-manifest-v1'
TIERS = ('default', 'discovery', 'selected', 'selected-384')
# tier -> the tier it re-attempts once, with only the memory ceiling raised (M41 plan §5).
RETRY_TIERS = {'selected-384': 'selected'}
TASKS = ('T-GB', 'T-GB-conv', 'T-PT1', 'T-PTALL')
# `quoted` rows are M36/M37 panel rows: the campaign cites their records and never runs them (#1441).
ROLES = ('smoke', 'control', 'quoted', 'initial', 'next', 'stretch', 'separate')
# 1731 is M41's permutation-model family; its MQ, MinRank and bilinear rows stay under their issues.
FAMILY_ISSUES = (1443, 1444, 1445, 1446, 1447, 1448, 1449, 1450, 1451, 1452, 1731, 1746)
GENERATORS = ('sig_f4_study', 'm33_qualify')
# Rows that need no binary: `check` rebuilds them.
SELF_BUILT = ('chandrasekhar-h', 'permutation')
# M41 plan, section 5: a row's side, declared before any run. Rows from before M41 name none.
SPLITS = ('development', 'confirmation')
ADMISSION = ('live_budget_mb', 'matrix_side', 'conversion_mb', 'conversion_dimension')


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


def build(row, binaries=None, gamba=None, air=None):
    """The row's record from its source, under the row's id. `None` when its inputs were not given."""
    source, kind = row['source'], row['source']['kind']
    if kind == 'chandrasekhar-h':
        record = chandrasekhar_record(source)
    elif kind == 'permutation':
        record = permutation_corpus.record(source['name'], source['field'], campaign_record.head())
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
    ids = [r['id'] for r in m['rows']]
    _require(len(set(ids)) == len(ids), 'row ids must be unique')
    for r in m['rows']:
        name, source = r['id'], r['source']
        _require(re.fullmatch('[A-Za-z0-9._@-]+', name), f'{name}: not a plain id')
        _require(r['issue'] in FAMILY_ISSUES, f'{name}: {r["issue"]} is not a family issue')
        _require(r['role'] in ROLES and r['task'] in TASKS, f'{name}: unknown role or task')
        _require(r['tier'] in TIERS and r['tier'] not in RETRY_TIERS if r['role'] != 'quoted' else r['tier'] is None,
                 f'{name}: a row names its first tier, never a retry tier, and a quoted row names none')
        _require(source['kind'] in GENERATORS + SELF_BUILT + ('gamba', 'air-chain'), f'{name}: unknown source')
        _require(r.get('split', SPLITS[0]) in SPLITS, f'{name}: split must be one of {SPLITS}')
        if source['kind'] == 'permutation':
            reason = permutation_corpus.refusal(source['name'], source['field'])
            _require(reason is None, f'{name}: {reason}')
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
    for issue in FAMILY_ISSUES:
        roles = {r['role'] for r in m['rows'] if r['issue'] == issue}
        _require('initial' in roles, f'#{issue} has no initial rung')


def check_identity(row, record):
    got = identity(record)
    if got != row['identity']:
        changed = sorted(k for k in got if got[k] != row['identity'].get(k))
        raise ValueError(f'{row["id"]}: regenerated row differs from the manifest in {", ".join(changed)}')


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
    show = sub.add_parser('flags', help="a tier's runner flags and job limits")
    show.add_argument('--tier', choices=TIERS, required=True)
    show.add_argument('--engine', default='adaptive')
    args = parser.parse_args()
    if args.command in ('check', 'catalog') and args.air and args.bin is None:
        parser.error('--air requires --bin')
    m = json.loads(MANIFEST.read_text())
    if args.command == 'flags':
        print(' '.join(flags(m, args.tier, args.engine)))
        print(json.dumps(job_limits(m, args.tier)))
        return
    if args.command == 'check':
        validate(m)
        for row in m['rows']:
            if row['source']['kind'] in SELF_BUILT:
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
    main()
