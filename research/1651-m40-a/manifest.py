#!/usr/bin/env python3
"""Write the inputs and a bench-job manifest for M40 package A (#1651).

    manifest.py one-worker --from DIR --inputs DIR --z0 BIN --m39-z0 BIN --m39-f BIN --grobx BIN --agent ID
    manifest.py counts     --from DIR --inputs DIR --z0 BIN --sig BIN --grobx BIN --agent ID

`--from` holds #1549's saved requests for the 22 development rows; the instances and the grobx arms
are M39 package A's (`../1605-m39-a/manifest.py`), so the two baselines compare row for row.
`one-worker` is the scored read (E31, the E64 guard, D31) with M39's F as a paired arm on every
row and M39's Z0 on the rows at 2³¹ − 1, where the band acts. `counts` is the X31 and X64 grid,
with the forced signature engine and its stage clocks (`--sig`, the `research-sigf4` build) at 1,
4 and 8 workers on the kernel rows.
"""
import argparse
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve()
_spec = importlib.util.spec_from_file_location(
    'm39_a_manifest', HERE.parents[1] / '1605-m39-a' / 'manifest.py')
m39 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(m39)

Z0 = 'ddee84183bb01b738ca922fa1ab595e00b0eeece'
M39_Z0 = '6cf14a21fa133651f8c22427ee98c29f25cac1fd'
M39_F = '55320494ffd9acd3e4d990eb0a0ccb5e398f163d'
KERNEL = ('eco-13', 'katsura-13', 'gen-chandrasekhar-h-13', 'mq-full-12-s0', 'noon-9')
STAGE_WORKERS = (1, 4, 8)
GROBX_RECIPE = (f'grobx 0.202.1: git archive {Z0} tools/external/grobx-driver; '
                "RUSTFLAGS='-C target-cpu=x86-64-v3' cargo build --release --locked")


def zeebra(name, commit, binary, workers, features=None, flags=('--engine', 'adaptive'),
           instances=None):
    build = 'cargo build --release --locked --example m34_matrix' + (
        f' --features {features}' if features else '')
    arm = dict(name=name, commit=commit, binary=binary, sha256=m39.sha(binary),
               build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                          recipe=f'git archive {commit} | tar -x; {build}'),
               argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                     '--wall-s', '300', *flags],
               workers=list(workers), library='zeebra')
    if instances:
        arm['instances'] = list(instances)
    return arm


def grobx(name, binary, key, threads):
    return dict(name=name, commit=m39.GROBX, binary=binary, sha256=m39.sha(binary),
                build=dict(profile='release', flags=m39.GROBX_FLAGS, recipe=GROBX_RECIPE,
                           comparand=GROBX_RECIPE),
                argv=['{inputs[' + key + ']}'], workers=[threads], library=name)


def arms(job, a):
    if job == 'one-worker':
        return [zeebra('zeebra-exact', Z0, a.z0, [1]),
                zeebra('zeebra-m39-f', M39_F, a.m39_f, [1]),
                zeebra('zeebra-m39-z0', M39_Z0, a.m39_z0, [1],
                       instances=[f'm31/{row}' for row in m39.ROWS]),
                grobx('grobx-exact', a.grobx, 'grobx_exact', 1),
                grobx('grobx', a.grobx, 'grobx', 1)], [1]
    out = [zeebra('zeebra-exact', Z0, a.z0, m39.WORKERS),
           zeebra('zeebra-sig', Z0, a.sig, STAGE_WORKERS, features='research-sigf4',
                  flags=('--engine', 'sig', '--stages'),
                  instances=[f'm31/{row}' for row in KERNEL]),
           grobx('grobx-exact-t1', a.grobx, 'grobx_exact', 1),
           grobx('grobx-t1', a.grobx, 'grobx', 1)]
    for t in m39.THREADS:
        out.append(grobx(f'grobx-exact-t{t}', a.grobx, f'grobx_exact_t{t}', t))
        out.append(grobx(f'grobx-t{t}', a.grobx, f'grobx_t{t}', t))
    return out, list(m39.WORKERS)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('job', choices=('one-worker', 'counts'))
    p.add_argument('--from', dest='source', type=pathlib.Path, required=True)
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    p.add_argument('--z0', required=True)
    p.add_argument('--sig')
    p.add_argument('--m39-z0')
    p.add_argument('--m39-f')
    p.add_argument('--grobx', required=True)
    p.add_argument('--agent', required=True)
    p.add_argument('--repetitions', type=int)
    p.add_argument('--job', dest='label')
    a = p.parse_args()
    if a.job == 'one-worker' and not (a.m39_z0 and a.m39_f):
        p.error('one-worker needs --m39-z0 and --m39-f')
    if a.job == 'counts' and not a.sig:
        p.error('counts needs --sig')
    job_arms, workers = arms(a.job, a)
    repetitions = a.repetitions or {'one-worker': 5, 'counts': 3}[a.job]
    instances = [m39.instance(a.source, a.inputs, f, r) for f in m39.FIELDS for r in m39.ROWS]
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1651, agent=a.agent, job=a.label or f'm40-a-{a.job}'),
        arms=job_arms, instances=instances,
        run=dict(workers=workers, cpus='8-23', repetitions=repetitions, interleave='rotate',
                 seeds=[0], retries=0, mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


if __name__ == '__main__':
    main()
