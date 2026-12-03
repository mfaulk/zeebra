#!/usr/bin/env python3
"""Write the inputs and the bench-job manifest for the grobx 0.155.1 against 0.202.1 read (#1549).

    manifest.py --from DIR --inputs DIR --old BIN --gated BIN --new BIN --zeebra BIN --agent ID \\
                [--repetitions N] > manifest.json

`--from` holds M37's saved requests (`<field>/<row>/grobx.json` and `record.json`). Each row's
directory under `--inputs` gets those two and three requests derived from `grobx.json`:
`exact_reduction`, 16 threads, and both. The old drivers read `grobx.json` only.
"""
import argparse
import hashlib
import json
import pathlib
import shutil

OLD = '8005a2a1670a7264617a6f49eeb2618d7fa21701'
NEW = '0ac297af76c594162e0de80578be9a84e0d3d795'
ZEEBRA = 'c2f024395d32bfb77700ab2fdb1804e884cdd78f'
GATE_PATCH = 'e565321f8fd205c795d3e84e3aae3654b7b74665d3f734e43281b9b044a102f7'
ROWS = ('eco-12', 'eco-13', 'gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12',
        'gen-chandrasekhar-h-13', 'katsura-12', 'katsura-13', 'mq-full-11-s0', 'mq-full-12-s0',
        'noon-9', 'noon-10')
FIELDS = ('m31', 'w59')
DERIVED = {'grobx_exact': dict(exact_reduction=True), 'grobx_t16': dict(workers=16),
           'grobx_exact_t16': dict(workers=16, exact_reduction=True)}
FLAGS = 'thin LTO, codegen-units 16, -C target-cpu=x86-64-v3'


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def derive(request, overrides):
    """The request with `overrides` applied; every other field unchanged."""
    return dict(request, **overrides)


def instance(source, inputs, field, row):
    out = inputs / field / row
    out.mkdir(parents=True, exist_ok=True)
    for name in ('record.json', 'grobx.json'):
        shutil.copyfile(source / field / row / name, out / name)
    base = json.loads((out / 'grobx.json').read_text())
    for key, overrides in DERIVED.items():
        (out / f'{key}.json').write_text(json.dumps(derive(base, overrides)))
    files = dict(record='record.json', grobx='grobx.json', **{k: f'{k}.json' for k in DERIVED})
    return dict(name=f'{field}/{row}', params=dict(id=f'{row}@{field}'),
                inputs={k: dict(path=str(out / f), sha256=sha(out / f)) for k, f in files.items()})


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--from', dest='source', type=pathlib.Path, required=True)
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    for name in ('old', 'gated', 'new', 'zeebra', 'agent'):
        p.add_argument(f'--{name}', required=True)
    p.add_argument('--repetitions', type=int, default=5)
    a = p.parse_args()

    def grobx(name, commit, binary, key, workers, recipe):
        return dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
                    build=dict(profile='release', flags=FLAGS, recipe=recipe, comparand=recipe),
                    argv=['{inputs[' + key + ']}'], workers=[workers], library=name)

    old = 'grobx 0.155.1: tools/external/grobx-driver at 02487dce, cargo build --release --locked'
    new = 'grobx 0.202.1: tools/external/grobx-driver at c2f02439, cargo build --release --locked'
    arms = [
        grobx('grobx-0155', OLD, a.old, 'grobx', 1, old),
        grobx('grobx-0155-gated', OLD, a.gated, 'grobx', 1,
              f'{old}; MODIFIED: #714 random-test gates, patch sha256 {GATE_PATCH} (#1332)'),
        grobx('grobx-0202', NEW, a.new, 'grobx', 1, new),
        grobx('grobx-0202-exact', NEW, a.new, 'grobx_exact', 1, new),
        grobx('grobx-0202-t16', NEW, a.new, 'grobx_t16', 16, new),
        grobx('grobx-0202-exact-t16', NEW, a.new, 'grobx_exact_t16', 16, new),
        dict(name='zeebra-exact', commit=ZEEBRA, binary=a.zeebra, sha256=sha(a.zeebra),
             build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                        recipe=f'git archive {ZEEBRA} | tar -x; '
                               'cargo build --release --example m34_matrix'),
             argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                   '--wall-s', '300', '--engine', 'adaptive'],
             workers=[1, 16], library='zeebra'),
    ]
    instances = [instance(a.source, a.inputs, f, r) for f in FIELDS for r in ROWS]
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1549, agent=a.agent, job='grobx-0202'),
        arms=arms, instances=instances,
        run=dict(workers=[1, 16], cpus='8-23', repetitions=a.repetitions, interleave='rotate',
                 seeds=[0], retries=0, mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


if __name__ == '__main__':
    main()
