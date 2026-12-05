#!/usr/bin/env python3
"""Write the inputs and a bench-job manifest for M39 package A (#1605, #1599).

    manifest.py one-worker --from DIR --inputs DIR --z0 BIN --m38-z0 BIN --grobx BIN --agent ID
    manifest.py counts     --from DIR --inputs DIR --z0 BIN --grobx BIN --agent ID

`--from` holds #1549's saved requests for the 22 development rows (`<field>/<row>/record.json` and
`grobx.json`). Each row's directory under `--inputs` gets those two and the requests derived from
`grobx.json`: `exact_reduction`, and both grobx arms at 4 and 8 threads. `one-worker` is the scored
read (E31, the E64 guard, D31) with M38's Z0 as a paired arm; `counts` is #1599's grid, X31's
baseline.
"""
import argparse
import hashlib
import json
import pathlib
import shutil

Z0 = '6cf14a21fa133651f8c22427ee98c29f25cac1fd'
M38_Z0 = 'a70aa22a48e11f6818e001ea76f6b583fe93ddb1'
GROBX = '0ac297af76c594162e0de80578be9a84e0d3d795'
FIELDS = ('m31', 'w59')
ROWS = ('eco-12', 'eco-13', 'gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12',
        'gen-chandrasekhar-h-13', 'katsura-12', 'katsura-13', 'mq-full-11-s0', 'mq-full-12-s0',
        'noon-9', 'noon-10')
THREADS = (4, 8)
WORKERS = (1, 4, 8, 16)
DERIVED = {'grobx_exact': dict(exact_reduction=True)}
for _t in THREADS:
    DERIVED[f'grobx_t{_t}'] = dict(workers=_t)
    DERIVED[f'grobx_exact_t{_t}'] = dict(workers=_t, exact_reduction=True)
GROBX_FLAGS = 'thin LTO, codegen-units 16, -C target-cpu=x86-64-v3'
GROBX_RECIPE = (f'grobx 0.202.1: git archive {Z0} tools/external/grobx-driver; '
                "RUSTFLAGS='-C target-cpu=x86-64-v3' cargo build --release --locked")


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def instance(source, inputs, field, row):
    out = inputs / field / row
    out.mkdir(parents=True, exist_ok=True)
    for name in ('record.json', 'grobx.json'):
        shutil.copyfile(source / field / row / name, out / name)
    base = json.loads((out / 'grobx.json').read_text())
    if base.get('workers') != 1 or base.get('exact_reduction'):
        raise SystemExit(f'{field}/{row}: grobx.json is not the one-thread default request')
    for key, overrides in DERIVED.items():
        (out / f'{key}.json').write_text(json.dumps(dict(base, **overrides)))
    files = dict(record='record.json', grobx='grobx.json', **{k: f'{k}.json' for k in DERIVED})
    return dict(name=f'{field}/{row}', params=dict(id=f'{row}@{field}'),
                inputs={k: dict(path=str(out / f), sha256=sha(out / f)) for k, f in files.items()})


def zeebra(name, commit, binary, workers):
    return dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe=f'git archive {commit} | tar -x; '
                                  'cargo build --release --locked --example m34_matrix'),
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                      '--wall-s', '300', '--engine', 'adaptive'],
                workers=list(workers), library='zeebra')


def grobx(name, binary, key, threads):
    return dict(name=name, commit=GROBX, binary=binary, sha256=sha(binary),
                build=dict(profile='release', flags=GROBX_FLAGS, recipe=GROBX_RECIPE,
                           comparand=GROBX_RECIPE),
                argv=['{inputs[' + key + ']}'], workers=[threads], library=name)


def arms(job, a):
    if job == 'one-worker':
        return [zeebra('zeebra-exact', Z0, a.z0, [1]),
                zeebra('zeebra-m38-z0', M38_Z0, a.m38_z0, [1]),
                grobx('grobx-exact', a.grobx, 'grobx_exact', 1),
                grobx('grobx', a.grobx, 'grobx', 1)], [1]
    out = [zeebra('zeebra-exact', Z0, a.z0, WORKERS),
           grobx('grobx-exact-t1', a.grobx, 'grobx_exact', 1),
           grobx('grobx-t1', a.grobx, 'grobx', 1)]
    for t in THREADS:
        out.append(grobx(f'grobx-exact-t{t}', a.grobx, f'grobx_exact_t{t}', t))
        out.append(grobx(f'grobx-t{t}', a.grobx, f'grobx_t{t}', t))
    return out, list(WORKERS)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('job', choices=('one-worker', 'counts'))
    p.add_argument('--from', dest='source', type=pathlib.Path, required=True)
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    p.add_argument('--z0', required=True)
    p.add_argument('--m38-z0')
    p.add_argument('--grobx', required=True)
    p.add_argument('--agent', required=True)
    p.add_argument('--repetitions', type=int)
    p.add_argument('--job', dest='label')
    a = p.parse_args()
    if a.job == 'one-worker' and not a.m38_z0:
        p.error('one-worker needs --m38-z0')
    job_arms, workers = arms(a.job, a)
    repetitions = a.repetitions or {'one-worker': 5, 'counts': 3}[a.job]
    instances = [instance(a.source, a.inputs, f, r) for f in FIELDS for r in ROWS]
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1605, agent=a.agent, job=a.label or f'm39-a-{a.job}'),
        arms=job_arms, instances=instances,
        run=dict(workers=workers, cpus='8-23', repetitions=repetitions, interleave='rotate',
                 seeds=[0], retries=0, mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


if __name__ == '__main__':
    main()
