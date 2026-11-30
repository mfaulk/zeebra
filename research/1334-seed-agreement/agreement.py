#!/usr/bin/env python3
"""#1334: every probabilistic route returns the exact basis, by digest, at three seeds (plan §6, §8 rule 8).

    agreement.py run --binary <m34_matrix> [--out records.jsonl] [--arms a,b] [--ids x,y]
    agreement.py check records.jsonl[.gz]
    agreement.py catalog --from <#1333 catalog.json>     # rewrite catalog.json from a rebuilt panel catalog

`run` solves each row in `ROWS` once per arm, seed and worker count, and exits 1 if any attempt
fails `failures`: a basis that differs from #1333's exact reference digest, an attempt that did not
complete, or a whole-call bound missing or weaker than the plan's target. Exit 2 is a harness
failure, never a pass.
"""
import argparse
import gzip
import hashlib
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PANEL = ROOT / 'research' / '1333-m36-panel'
sys.path.insert(0, str(ROOT / 'research' / 'm36-scoreboard'))
from scoreboard import BOUND_TARGET  # noqa: E402

# One line per probabilistic route: the `m34_matrix` arguments that select it. The seed and the
# worker count are appended per attempt. The handover (#1324), the signature mode (#1323) and
# parallel screening (#1325) join here when they exist.
ARMS = {
    'f4-monte-carlo': ['--engine', 'mc'],
}
SEEDS = (1, 2, 3)
WORKERS = (1, 4)
WALL_S = 120

# The panel's laptop-sized development rows (README.md): conventional F4 completes them, since
# `f4_monte_carlo` always runs conventional F4.
ROWS = (
    'gen-chandrasekhar-h-11@w59', 'gen-chandrasekhar-h-11@goldilocks', 'gen-chandrasekhar-h-11@m31',
    'eco-12@w59', 'eco-12@goldilocks', 'eco-12@m31',
    'mq-full-11-s0@w59', 'mq-full-11-s0@goldilocks', 'mq-full-11-s0@m31',
)


def references():
    """#1333's exact `reduced-basis-v1` digests, by row id."""
    with gzip.open(PANEL / 'records' / 'reference.jsonl.gz', 'rt') as f:
        refs = [json.loads(line) for line in f]
    return {r['id']: r['basis_sha256'] for r in refs if r['status'] == 'complete'}


def bits(record_id):
    p = int(json.loads((PANEL / 'panel.json').read_text())['fields'][record_id.split('@')[1]]['characteristic'])
    return 64 if p.bit_length() > 32 else 31


def failures(records, refs, rows=ROWS, arms=ARMS):
    """Every reason the set is not green, one string each. Empty means every cell agreed."""
    found = []
    seen = {}
    for r in records:
        cell = f"{r['id']} {r['arm']} seed={r['seed_asked']} workers={r['workers']}"
        seen[(r['id'], r['arm'], r['seed_asked'], r['workers'])] = True
        if r.get('status') != 'complete':
            found.append(f'{cell}: {r.get("status")} {r.get("error") or ""}'.rstrip())
            continue
        if r.get('seed') != str(r['seed_asked']) or r.get('seed_source') != 'Fixed':
            found.append(f'{cell}: ran at seed {r.get("seed")} ({r.get("seed_source")}), not the fixed seed asked')
        if r.get('basis_sha256') != refs.get(r['id']):
            found.append(f'{cell}: basis {r.get("basis_sha256")} is not the exact {refs.get(r["id"])}')
        bound = r.get('failure_bound')
        target = BOUND_TARGET[bits(r['id'])]
        if bound is None:
            found.append(f'{cell}: no failure_bound')
        elif float(bound) > target:
            found.append(f'{cell}: failure_bound {bound} is weaker than the target {target:e}')
    for rid in rows:
        for arm in arms:
            for seed in SEEDS:
                for workers in WORKERS:
                    if (rid, arm, seed, workers) not in seen:
                        found.append(f'{rid} {arm} seed={seed} workers={workers}: not run')
    return found


def catalog_digests_agree(records):
    """Ids whose record is not the one #1333 published, by `normalized_input_digest`."""
    published = json.loads((PANEL / 'catalog-digests.json').read_text())['records']
    return [r['id'] for r in records if published.get(r['id']) != r['normalized_input_digest']]


def attempt(binary, rid, arm, seed, workers):
    argv = [binary, '--catalog', str(HERE / 'catalog.json'), '--id', rid, *ARMS[arm],
            '--seed', str(seed), '--workers', str(workers), '--wall-s', str(WALL_S)]
    done = subprocess.run(argv, capture_output=True, timeout=WALL_S + 60)
    try:
        reply = json.loads(done.stdout.decode().strip().splitlines()[-1])
    except (ValueError, IndexError):
        reply = dict(status='crashed', error=done.stderr.decode(errors='replace')[-400:])
    keep = ('status', 'error', 'route', 'basis_sha256', 'failure_bound', 'seed', 'seed_source',
            'failed_blocks', 'screening', 'call_ns')
    return dict(id=rid, arm=arm, seed_asked=seed, workers=workers, **{k: reply.get(k) for k in keep})


def read_records(path):
    opener = gzip.open if str(path).endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f if line.strip()]


def run(a):
    arms = a.arms.split(',') if a.arms else list(ARMS)
    ids = a.ids.split(',') if a.ids else list(ROWS)
    catalog = json.loads((HERE / 'catalog.json').read_text())
    stale = catalog_digests_agree(catalog)
    if stale or {r['id'] for r in catalog} != set(ROWS):
        print(f'catalog.json is not the panel rows: {stale}', file=sys.stderr)
        return 2
    records = []
    out = open(a.out, 'w') if a.out else None
    for rid in ids:
        for arm in arms:
            for seed in SEEDS:
                for workers in WORKERS:
                    r = attempt(a.binary, rid, arm, seed, workers)
                    records.append(r)
                    print(f'{rid} {arm} seed={seed} workers={workers}: {r["status"]} {r["failure_bound"]}',
                          file=sys.stderr, flush=True)
                    if out:
                        out.write(json.dumps(r, sort_keys=True) + '\n')
    if out:
        out.close()
    return report(records, failures(records, references(), rows=ids, arms=arms))


def report(records, found):
    for line in found:
        print('FAIL', line)
    print(f'{len(records)} attempts, {len(found)} failures')
    return 1 if found else 0


def check(a):
    records = read_records(a.records)
    return report(records, failures(records, references()))


def make_catalog(a):
    records = {r['id']: r for r in json.loads(Path(getattr(a, 'from')).read_text())}
    chosen = [records[rid] for rid in ROWS]
    assert not catalog_digests_agree(chosen), 'the rebuilt catalog is not the published one'
    assert all(r['lineage']['split'] == 'development' for r in chosen)
    (HERE / 'catalog.json').write_text('[\n' + ',\n'.join(json.dumps(r, sort_keys=True) for r in chosen) + '\n]\n')
    print(hashlib.sha256((HERE / 'catalog.json').read_bytes()).hexdigest())
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest='command', required=True)
    p = sub.add_parser('run')
    p.add_argument('--binary', required=True)
    p.add_argument('--out')
    p.add_argument('--arms')
    p.add_argument('--ids')
    p.set_defaults(func=run)
    p = sub.add_parser('check')
    p.add_argument('records')
    p.set_defaults(func=check)
    p = sub.add_parser('catalog')
    p.add_argument('--from', required=True)
    p.set_defaults(func=make_catalog)
    a = parser.parse_args(argv)
    try:
        return a.func(a)
    except (OSError, subprocess.SubprocessError) as e:
        print(f'harness failure: {e}', file=sys.stderr)
        return 2


if __name__ == '__main__':
    sys.exit(main())
