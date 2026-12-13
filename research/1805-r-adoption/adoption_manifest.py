#!/usr/bin/env python3
"""Derive a bench-job manifest for an M42 adoption read from package A's Z0 jobs.

    adoption_manifest.py --base JOBDIR [--base JOBDIR ...] --issue N --label L --agent ID \
        --budget-s S --repetitions R --workers 8,16 [--row NAME ...] [--wall-s N | --wall ROW=S ...] \
        [--mode dev|publication] [--inputs DIR] \
        --arm 'NAME|BINARY|COMMIT|FEATURES|extra argv ...[|ROW,ROW[|WORKERS]]' [--arm ...]

JOBDIR is a submitted job's directory, or a manifest file package A wrote and did not submit;
`--base` repeats, and the first names the command line and the limits. The rows, their records
(the copies the base job kept, checked by hash), the tier's limits and the Zeebra command line are
the base job's, so a cell here is package A's cell with other arms.

An arm's extra argv is appended; an option the base line already carries is replaced, and
`-option` drops one with its value. An arm may name the rows and the worker counts it runs.
`--wall-s`, or `--wall ROW=SECONDS` for each row, lowers the solver's wall (and the job's, 60 s
above the largest) when a forced arm is only asked whether it finishes inside a bound. FEATURES is
the `--features` list the binary was built with, or empty.
"""
import argparse
import hashlib
import json
import pathlib

A_INPUTS = '/buildcache/cargo-target/zeebra-1804/work/inputs'


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def merged(base, extra):
    """`base` with each `--option value` of `extra` replacing the base's, the rest appended."""
    out, i = list(base), 0
    while i < len(extra):
        flag = extra[i]
        if flag.startswith('-') and not flag.startswith('--'):  # `-option`: drop it and its value
            at = out.index('-' + flag)
            del out[at:at + (2 if at + 1 < len(out) and not out[at + 1].startswith('--') else 1)]
            i += 1
            continue
        value = extra[i + 1] if i + 1 < len(extra) and not extra[i + 1].startswith('-') else None
        if flag in out and value is not None:
            out[out.index(flag) + 1] = value
        elif flag not in out:
            out += [flag] if value is None else [flag, value]
        i += 1 if value is None else 2
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--base', type=pathlib.Path, required=True, action='append')
    p.add_argument('--issue', type=int, required=True)
    p.add_argument('--label', required=True)
    p.add_argument('--agent', required=True)
    p.add_argument('--budget-s', type=int, required=True)
    p.add_argument('--repetitions', type=int, required=True)
    p.add_argument('--workers', required=True)
    p.add_argument('--row', action='append', default=[])
    p.add_argument('--wall-s', type=int)
    p.add_argument('--wall', action='append', default=[], metavar='ROW=SECONDS',
                   help="a row's own solver wall, in place of --wall-s")
    p.add_argument('--mode', choices=('dev', 'publication'), default='dev')
    p.add_argument('--arm', action='append', required=True)
    p.add_argument('--cpus', default='8-39', help='the placement; for a dev job a shape, moved to a free lane')
    p.add_argument('--inputs', help="a copy of package A's inputs directory, for a manifest file")
    p.add_argument('--job-prefix', default='m42-adoption', help="the job name's prefix, before the label")
    a = p.parse_args()
    job, base, instances = None, None, []
    for source in a.base:
        this = json.loads((source if source.is_file() else source / 'manifest.json').read_text())
        if job is None:
            job = this
            base = next(arm for arm in job['arms'] if arm.get('library', 'zeebra') == 'zeebra')
        for item in this['instances']:
            if a.row and item['name'] not in a.row:
                continue
            record = item['inputs']['record']
            kept = (source / 'inputs' / item['name'].replace('/', '__') / 'record'
                    / pathlib.Path(record['path']).name)
            if source.is_file():  # never submitted: the records where the manifest names them
                kept = pathlib.Path(record['path'].replace(A_INPUTS, a.inputs) if a.inputs else record['path'])
            if not kept.is_file() or sha(kept) != record['sha256']:
                raise SystemExit(f'{kept}: not the record of {item["name"]}')
            instances.append(dict(item, inputs=dict(record=dict(path=str(kept), sha256=record['sha256']))))
    missing = set(a.row) - {item['name'] for item in instances}
    if missing or not instances:
        raise SystemExit(f'rows not in the base jobs: {sorted(missing)}')
    limits = dict(job['run']['limits'], aggregate_wall_seconds=a.budget_s)
    argv = list(base['argv'])
    walls = dict(item.split('=') for item in a.wall)
    if walls:
        if set(walls) != {item['name'] for item in instances}:
            raise SystemExit('--wall names every row or none')
        for item in instances:
            item['params'] = dict(item['params'], wall=walls[item['name']])
        argv = merged(argv, ['--wall-s', '{wall}'])
        limits['wall_seconds'] = max(int(w) for w in walls.values()) + 60
    elif a.wall_s:
        argv = merged(argv, ['--wall-s', str(a.wall_s)])
        limits['wall_seconds'] = a.wall_s + 60
    arms = []
    for spec in a.arm:
        name, binary, commit, features, *rest = spec.split('|')
        extra = rest[0].split() if rest else []
        only_rows = rest[1].split(',') if len(rest) > 1 and rest[1] else None
        only_workers = [int(w) for w in rest[2].split(',')] if len(rest) > 2 and rest[2] else None
        feature_flag = f' --features {features}' if features else ''
        arms.append(dict(
            name=name, commit=commit, binary=binary, sha256=sha(binary), library='zeebra',
            contract=base.get('contract'),
            build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                       recipe=f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                              f'cargo build --release --locked{feature_flag} --example m34_matrix'),
            argv=merged(argv, extra),
            **(dict(instances=only_rows) if only_rows else {}),
            **(dict(workers=only_workers) if only_workers else {})))
    run = dict(job['run'], workers=[int(w) for w in a.workers.split(',')], cpus=a.cpus,
               placement='whole-ccd', repetitions=a.repetitions, interleave='rotate', seeds=[0],
               retries=0, mode_wait_seconds=600, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=a.issue, agent=a.agent, job=f'{a.job_prefix}-{a.label}'),
                          arms=arms, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
