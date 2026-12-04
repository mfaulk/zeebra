#!/usr/bin/env python3
"""Write the inputs and a bench-job manifest for M38's confirmation read on BabyBear (#1573).

    manifest.py confirm   --from DIR --inputs DIR --zeebra BIN --z0 BIN --grobx BIN --agent ID
    manifest.py multicore --from DIR --inputs DIR --zeebra BIN --grobx BIN --agent ID

`--from` holds M37's saved requests for the untouched rows (`babybear/<row>/record.json` and
`grobx.json`), the ones M37's package I read (#1425). Each row's directory under `--inputs` gets
those two and the requests derived from `grobx.json`: `exact_reduction`, and both grobx arms at 8
and 16 threads. `confirm` is the scored read at one worker; `multicore` is the reported column.
"""
import argparse
import hashlib
import json
import pathlib
import shutil

ZEEBRA = 'a12af7bd290e31db8384c689c0842afa557b8850'
Z0 = 'a70aa22a48e11f6818e001ea76f6b583fe93ddb1'
GROBX = '0ac297af76c594162e0de80578be9a84e0d3d795'
FIELD = 'babybear'
ROWS = ('eco-12', 'eco-13', 'eco-14', 'gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12',
        'gen-chandrasekhar-h-13', 'gen-chandrasekhar-h-14', 'katsura-12', 'katsura-13',
        'mq-full-11-s0', 'mq-full-12-s0', 'noon-9', 'noon-10')
# The Z0 control skips the two rows over 40 s a call: it is a check that the default has not
# moved, not a score.
Z0_SKIPS = ('eco-14', 'gen-chandrasekhar-h-14')
THREADS = (8, 16)
DERIVED = {'grobx_exact': dict(exact_reduction=True)}
for _t in THREADS:
    DERIVED[f'grobx_t{_t}'] = dict(workers=_t)
    DERIVED[f'grobx_exact_t{_t}'] = dict(workers=_t, exact_reduction=True)
GROBX_FLAGS = 'thin LTO, codegen-units 16, -C target-cpu=x86-64-v3'
GROBX_RECIPE = (f'grobx 0.202.1: git archive {ZEEBRA} tools/external/grobx-driver; '
                "RUSTFLAGS='-C target-cpu=x86-64-v3' cargo build --release --locked")


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def derive(request, overrides):
    """The request with `overrides` applied; every other field unchanged."""
    return dict(request, **overrides)


def instance(source, inputs, row):
    out = inputs / FIELD / row
    out.mkdir(parents=True, exist_ok=True)
    for name in ('record.json', 'grobx.json'):
        shutil.copyfile(source / FIELD / row / name, out / name)
    base = json.loads((out / 'grobx.json').read_text())
    for key, overrides in DERIVED.items():
        (out / f'{key}.json').write_text(json.dumps(derive(base, overrides)))
    files = dict(record='record.json', grobx='grobx.json', **{k: f'{k}.json' for k in DERIVED})
    return dict(name=f'{FIELD}/{row}', params=dict(id=f'{row}@{FIELD}'),
                inputs={k: dict(path=str(out / f), sha256=sha(out / f)) for k, f in files.items()})


def zeebra(name, commit, binary, workers, instances=None):
    arm = dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
               build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                          recipe=f'git archive {commit} | tar -x; '
                                 'cargo build --release --locked --example m34_matrix'),
               argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                     '--wall-s', '300', '--engine', 'adaptive'],
               workers=list(workers), library='zeebra')
    if instances is not None:
        arm['instances'] = instances
    return arm


def grobx(name, binary, key, threads):
    return dict(name=name, commit=GROBX, binary=binary, sha256=sha(binary),
                build=dict(profile='release', flags=GROBX_FLAGS, recipe=GROBX_RECIPE,
                           comparand=GROBX_RECIPE),
                argv=['{inputs[' + key + ']}'], workers=[threads], library=name)


def arms(job, a):
    if job == 'confirm':
        control = [f'{FIELD}/{row}' for row in ROWS if row not in Z0_SKIPS]
        return [zeebra('zeebra-exact', ZEEBRA, a.zeebra, [1]),
                zeebra('zeebra-z0', Z0, a.z0, [1], control),
                grobx('grobx-exact', a.grobx, 'grobx_exact', 1),
                grobx('grobx', a.grobx, 'grobx', 1)], [1]
    out = [zeebra('zeebra-exact', ZEEBRA, a.zeebra, [4, 8, 16])]
    for t in THREADS:
        out.append(grobx(f'grobx-exact-t{t}', a.grobx, f'grobx_exact_t{t}', t))
        out.append(grobx(f'grobx-t{t}', a.grobx, f'grobx_t{t}', t))
    return out, [4, 8, 16]


def main():
    p = argparse.ArgumentParser()
    p.add_argument('job', choices=('confirm', 'multicore'))
    p.add_argument('--from', dest='source', type=pathlib.Path, required=True)
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    p.add_argument('--zeebra', required=True)
    p.add_argument('--z0')
    p.add_argument('--grobx', required=True)
    p.add_argument('--agent', required=True)
    p.add_argument('--repetitions', type=int)
    a = p.parse_args()
    if a.job == 'confirm' and not a.z0:
        p.error('confirm needs --z0')
    job_arms, workers = arms(a.job, a)
    repetitions = a.repetitions or dict(confirm=5, multicore=3)[a.job]
    instances = [instance(a.source, a.inputs, row) for row in ROWS]
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1573, agent=a.agent, job=f'm38-i-{a.job}'),
        arms=job_arms, instances=instances,
        run=dict(workers=workers, cpus='8-23', repetitions=repetitions, interleave='rotate',
                 seeds=[0], retries=0, mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


if __name__ == '__main__':
    main()
