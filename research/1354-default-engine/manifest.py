#!/usr/bin/env python3
"""Write the bench-job manifests of M40 package D's deciding read (#1354).

    manifest.py kernel --from DIR --inputs DIR --m34 BIN --commit C --agent ID
    manifest.py panel  --panel BIN --commit C --agent ID
    manifest.py routes --catalog FILE --inputs DIR --m34 BIN --commit C --agent ID

`kernel` is plan §5's five kernel rows, one rung down (see KERNEL), at 2^31 - 1 through `m34_matrix`, from #1549's saved
requests under `--from` (`m31/<row>/record.json`). `panel` is the rest of D's panel through
`default_engine_panel`: GF(65521), GF(32003), Cyclic-7 and -8, inputs under six variables, and
graded-lex, lex and block orders. Both have two arms from one binary, `default` and `conventional`,
at 1 and 8 workers, and are the gate. `routes` is not: it times the forced signature engine
against conventional F4 on rows a rule keeps on conventional F4, for #1249 and the crossover.
"""
import argparse
import hashlib
import json
import pathlib
import shutil

# One rung below plan §5's: at 9 repetitions conventional F4's one-worker calls on Katsura-13 (past
# the 300 s wall) and dense MQ-12 (243 s) alone exceed D's 2.5 bench hours.
KERNEL = ('eco-12', 'katsura-12', 'gen-chandrasekhar-h-12', 'mq-full-11-s0', 'noon-9')
# (field, row, order): what each row is on the panel for.
PANEL = (
    ('gf65521', 'katsura-11', 'grevlex'), ('gf65521', 'eco-12', 'grevlex'),
    ('gf65521', 'noon-8', 'grevlex'), ('gf65521', 'cyclic-7', 'grevlex'),
    ('gf32003', 'katsura-11', 'grevlex'), ('gf32003', 'eco-12', 'grevlex'),
    ('gf32003', 'noon-8', 'grevlex'), ('gf32003', 'reimer-6', 'grevlex'),
    ('m31', 'cyclic-7', 'grevlex'), ('m31', 'cyclic-8', 'grevlex'),
    ('m31', 'katsura-5', 'grevlex'), ('m31', 'cyclic-5', 'grevlex'),
    ('m31', 'eco-5', 'grevlex'), ('m31', 'noon-5', 'grevlex'), ('gf32003', 'katsura-4', 'grevlex'),
    ('m31', 'katsura-11', 'grlex'), ('m31', 'noon-8', 'grlex'),
    ('m31', 'katsura-6', 'lex'), ('m31', 'cyclic-6', 'lex'),
    ('m31', 'katsura-8', 'block'), ('m31', 'eco-11', 'block'),
)
# `bench_stats.regression_verdict` reports `stopped` below n = 9.
REPETITIONS = 9
# Catalog ids of rows `DegreeSpread` and `WorkerCrossover` keep on conventional F4.
ROUTES = ('cyclic-7@m31', 'cyclic-8@m31', 'mq-random-10-s10@m31')
WALL = 300
FLAGS = 'thin LTO, codegen-units 16 (Cargo.toml)'


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def arm(name, commit, binary, example, features, argv, workers=None):
    build = f'cargo build --release --locked{features} --example {example}'
    out = dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
               build=dict(profile='release', flags=FLAGS,
                          recipe=f'git archive {commit} | tar -x; {build}'),
               argv=argv, library='zeebra')
    if workers:
        out['workers'] = list(workers)
    return out


def m34(name, engine, a, features='', workers=None):
    return arm(name, a.commit, a.m34, 'm34_matrix', features,
               ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                '--wall-s', str(WALL), '--engine', engine], workers)


def record(source, inputs, name, ident):
    out = inputs / name
    out.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, out / 'record.json')
    return dict(name=name, params=dict(id=ident),
                inputs=dict(record=dict(path=str(out / 'record.json'),
                                        sha256=sha(out / 'record.json'))))


def job(a):
    if a.job == 'kernel':
        arms = [m34('default', 'adaptive', a), m34('conventional', 'f4', a)]
        instances = [record(a.source / 'm31' / row / 'record.json', a.inputs, f'm31/{row}',
                            f'{row}@m31') for row in KERNEL]
        return arms, instances, [1, 8], REPETITIONS
    if a.job == 'panel':
        argv = ['--row', '{row}', '--field', '{field}', '--order', '{order}', '--workers',
                '{workers}', '--wall-s', str(WALL), '--engine']
        arms = [arm(name, a.commit, a.panel, 'default_engine_panel', '', argv + [name])
                for name in ('default', 'conventional')]
        instances = [dict(name=f'{field}/{row}/{order}', params=dict(field=field, row=row, order=order))
                     for field, row, order in PANEL]
        return arms, instances, [1, 8], REPETITIONS
    features = ' --features research-sigf4'
    arms = [m34('signature', 'sig', a, features), m34('conventional', 'f4', a, features)]
    instances = [record(a.catalog, a.inputs, ident.replace('@', '/'), ident) for ident in ROUTES]
    return arms, instances, [1, 8, 16], 3


def main():
    p = argparse.ArgumentParser()
    p.add_argument('job', choices=('kernel', 'panel', 'routes'))
    p.add_argument('--from', dest='source', type=pathlib.Path)
    p.add_argument('--catalog', type=pathlib.Path)
    p.add_argument('--inputs', type=pathlib.Path)
    p.add_argument('--m34')
    p.add_argument('--panel')
    p.add_argument('--commit', required=True)
    p.add_argument('--agent', required=True)
    p.add_argument('--mode', choices=('publication', 'dev'), default='publication')
    p.add_argument('--repetitions', type=int)
    p.add_argument('--cpus', default='8-23')
    a = p.parse_args()
    needs = dict(kernel=('source', 'inputs', 'm34'), panel=('panel',),
                 routes=('catalog', 'inputs', 'm34'))[a.job]
    for name in needs:
        if getattr(a, name) is None:
            p.error(f'{a.job} needs --{"from" if name == "source" else name}')
    arms, instances, workers, repetitions = job(a)
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode=a.mode,
        context=dict(issue=1354, agent=a.agent, job=f'm40-d-{a.job}'),
        arms=arms, instances=instances,
        run=dict(workers=workers, cpus=a.cpus, repetitions=a.repetitions or repetitions,
                 interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=3600,
                 limits=dict(wall_seconds=WALL + 30, kill_after_seconds=30,
                             rss_bytes=17179869184, live_bytes=None,
                             output_bytes=1073741824))), indent=1))


if __name__ == '__main__':
    main()
