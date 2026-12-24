#!/usr/bin/env python3
"""Write the inputs and the bench-job manifest of the 31-bit re-attribution against grobx (#1970).

    manifest.py plan --set bench|laptop --bin DIR --matrix BIN --team BIN --grobx BIN --inputs DIR
                     --commit SHA --agent ID [--field F ...] [--row ROW ...] [--workers 1,8]
                     [--repetitions 3] [--mode publication|dev] [--cpus 8-15] [--wall-s S]
                     [--budget-s S] > manifest.json
    manifest.py check manifest.json
    manifest.py --self-test

`plan` generates every row at every field, writes each one's catalog record and grobx requests
under `--inputs`, and prints one `bench-job-manifest-v1`. A cell `m34_matrix --route-only` refuses
(a shape the harness does not instantiate) is left out, named on stderr and listed in the
manifest's `context.skipped`; every other instance records the dispatcher's route in its lineage. `--bin` holds the generators
(`sig_f4_study`, `m33_qualify`). `--matrix` is `m34_matrix` built from a `git archive` of
`--commit` with `--release --features research-sigf4`; `--team` is the same example with
`--features research-team-idle`, whose `--team-idle` reply carries per-stage thread-seconds;
`--grobx` is `tools/external/grobx-driver` built with `--release` at the pin in its `Cargo.toml`.

`check` runs `tools/bench-job`'s own `validate` on a manifest: the schema, every binary's and
input's SHA-256, the build stamps in publication mode, and every cell's argv. It needs no
`/buildcache`, no `taskset` and no reservation, so it runs on macOS; exit 0 valid, 1 refused, 2
when the validator could not be loaded.

The arms, each cell three times with the arm order rotated (`run.interleave`):

| Arm | Binary | What |
|---|---|---|
| `zeebra-exact` | `--matrix` | `--engine adaptive`: the scored dispatcher |
| `zeebra-sig` | `--matrix` | `--engine sig --stages`: the signature route forced, with its stage clocks, remainder split, product counts and `band_rows` |
| `zeebra-team` | `--team` | `--engine sig --stages --team-idle`, above one worker only: per-stage thread-seconds |
| `grobx-exact-tN` | `--grobx` | `exact_reduction`, N threads, digest-only, with its round report |

`../1970-31bit-reattribution/run.py` runs the same manifest by direct invocation where
`bench-job` cannot run (macOS); `tables.py` reads either's records.
"""
import argparse
import importlib.machinery
import importlib.util
import json
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402
import campaign_record  # noqa: E402
import m34_public_corpus as public  # noqa: E402
from research_records import sha256_file  # noqa: E402

ISSUE = 1970
FIELDS = {'m31': 2147483647, 'babybear': 2013265921, 'koalabear': 2130706433}
# The issue's rows, and the small rungs the laptop stage reads in their place.
SETS = {
    'bench': ('katsura-13', 'eco-13', 'gen-chandrasekhar-h-13', 'mq-full-12-s0', 'mq-full-14-s0',
              'mq-dense-20-s20'),
    'laptop': ('katsura-12', 'katsura-13', 'eco-12', 'eco-13', 'gen-chandrasekhar-h-12',
               'gen-chandrasekhar-h-13', 'mq-full-11-s0', 'mq-full-12-s0', 'mq-dense-16-s16',
               'mq-dense-20-s20'),
}
LAPTOP_FIELDS = ('m31', 'babybear')
# family prefix -> (label, generator). `mq-full` is the dense wide-corpus row (n equations in n
# variables), `mq-dense` the planted one (2n equations): their results do not transfer. Katsura
# and Eco come from `m33_qualify`, as the M36 and M37 panels' rows do: `sig_f4_study` generates
# neither at BabyBear or KoalaBear, and at 2^31 - 1 the two give the same system.
FAMILIES = {'katsura': ('Katsura', 'm33_qualify'), 'eco': ('Eco', 'm33_qualify'),
            'gen-chandrasekhar-h': ('Chandrasekhar-H', 'chandrasekhar-h'),
            'mq-full': ('dense MQ', 'm33_qualify'), 'mq-dense': ('planted MQ', 'sig_f4_study')}
CHANDRASEKHAR_C = [51, 50]
TIER = 'discovery'
GIB = 1 << 30


def family(row):
    """(label, generator) of a row name."""
    return next(v for k, v in FAMILIES.items() if re.fullmatch(k + r'-\d+(-s\d+)?', row))


def size(row):
    return int(re.search(r'-(\d+)(-s\d+)?$', row)[1])


def build(row, field, binaries, revision):
    """The row's `corpus-instance-v1` record at `field`, under the id `row@field`."""
    generator = family(row)[1]
    if generator == 'chandrasekhar-h':
        record = campaign.chandrasekhar_record(dict(n=size(row), c=CHANDRASEKHAR_C, field=field,
                                                    characteristic=str(FIELDS[field])))
    else:
        call = [str(pathlib.Path(binaries) / generator)]
        if generator == 'sig_f4_study':
            call += ['--generate', '--engine', 'f4']
        call += ['--field', field, '--name', row, '--input-only']
        out = subprocess.run(call, capture_output=True, text=True)
        if out.returncode:
            raise ValueError(f'{row}@{field}: {" ".join(call)}: {out.stderr.strip()[-300:]}')
        # The generated system is the last line; `sig_f4_study` may print a note before it.
        record = campaign_record.record(json.loads(out.stdout.splitlines()[-1]), generator, revision)
    record = dict(record, id=f'{row}@{field}', task='T-GB')
    # A row the challenge campaign also holds is held to the identity frozen there.
    frozen = next((r for r in json.loads(campaign.MANIFEST.read_text())['rows']
                   if r['id'] == record['id'] and r['task'] == 'T-GB'), None)
    if frozen is not None:
        campaign.check_identity(frozen, record)
    return record


def grobx_request(record, threads, wall_s, rss_bytes):
    """grobx's exact arm on `record`: no row is ruled zero by a random draw, digest-only reply."""
    return dict(variables=record['variables'], generators=public.generator_texts(record),
                modulus=int(record['field']['characteristic']), order='grevlex', workers=threads,
                mode='raw', exact_reduction=True, digest_only=True, wall_ns=wall_s * 10**9,
                rss_bytes=rss_bytes)


def instance(row, field, record, inputs, workers, wall_s, rss_bytes):
    out = pathlib.Path(inputs) / field / row
    out.mkdir(parents=True, exist_ok=True)
    files = {'record': json.dumps([record])}
    for t in workers:
        files[f'grobx_exact_t{t}'] = json.dumps(grobx_request(record, t, wall_s, rss_bytes))
    for key, text in files.items():
        (out / f'{key}.json').write_text(text + '\n')
    return dict(name=f'{field}/{row}', params=dict(id=record['id']),
                lineage=dict(family=family(row)[0],
                             normalized_input_digest=record['normalized_input_digest']),
                inputs={k: dict(path=str(out / f'{k}.json'), sha256=sha256_file(out / f'{k}.json'))
                        for k in files})


def route(matrix, inst, flags):
    """(`route`, the dispatcher's route) of an instance, or (its status, the error): `m34_matrix
    --route-only` decides without solving, and refuses a shape the harness does not instantiate."""
    out = subprocess.run([str(matrix), '--catalog', inst['inputs']['record']['path'], '--id',
                          inst['params']['id'], '--workers', '1', *flags, '--route-only'],
                         capture_output=True, text=True, timeout=600)
    try:
        reply = json.loads(out.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        raise ValueError(f"{inst['name']}: --route-only printed no reply: {out.stderr.strip()[-300:]}")
    if reply.get('status') == 'route':
        return 'route', str(reply.get('route'))
    return str(reply.get('status')), str(reply.get('error'))


def zeebra_arm(name, binary, commit, features, flags, workers):
    return dict(name=name, commit=commit, binary=str(binary), sha256=sha256_file(binary),
                contract='T-GB', workers=list(workers), library='zeebra',
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe=f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                                  f'cargo build --release --locked --features {features} '
                                  '--example m34_matrix'),
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                      *flags])


def grobx_arm(binary, commit, threads, pin):
    recipe = (f'grobx {pin}: git archive {commit} tools/external/grobx-driver | tar -x; '
              'cargo build --release --locked')
    return dict(name=f'grobx-exact-t{threads}', commit=pin, binary=str(binary),
                sha256=sha256_file(binary), contract='T-GB', workers=[threads],
                library='grobx-exact',
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (the driver\'s Cargo.toml)',
                           recipe=recipe, comparand=recipe),
                argv=['{inputs[grobx_exact_t' + str(threads) + ']}'])


def grobx_pin():
    """The grobx revision `tools/external/grobx-driver/Cargo.toml` links."""
    text = (ROOT / 'tools/external/grobx-driver/Cargo.toml').read_text()
    return re.search(r'grobx = \{[^}]*rev = "([0-9a-f]{40})"', text)[1]


def job(a):
    m = json.loads(campaign.MANIFEST.read_text())
    tier = m['tiers'][TIER]
    wall_s = a.wall_s or tier['solver_wall_seconds']
    limits = dict(campaign.job_limits(m, TIER), kill_after_seconds=60, live_bytes=None,
                  output_bytes=GIB)
    if a.wall_s:
        limits['wall_seconds'] = a.wall_s + (tier['wall_seconds'] - tier['solver_wall_seconds'])
    if a.budget_s:
        limits['aggregate_wall_seconds'] = a.budget_s
    rows = a.row or SETS[a.set]
    fields = a.field or (LAPTOP_FIELDS if a.set == 'laptop' else tuple(FIELDS))

    def flags(engine, *more):
        # The tier's explicit limits, as the campaign's forced arms state them (#1759).
        out = campaign.flags(m, TIER, engine)
        out[out.index('--wall-s') + 1] = str(wall_s)
        return out + list(more)

    instances, skipped = [], []
    for field in fields:
        for row in rows:
            inst = instance(row, field, build(row, field, a.bin, a.commit), a.inputs, a.workers,
                            wall_s, limits['rss_bytes'])
            status, said = route(a.matrix, inst, flags('adaptive'))
            if status != 'route':
                # A cell the harness refuses has no Zeebra side: it is left out and said so.
                skipped.append(dict(instance=inst['name'], status=status, reason=said))
                print(f"manifest.py: skipped {inst['name']}: {said}", file=sys.stderr)
                continue
            inst['lineage']['dispatcher_route'] = said
            instances.append(inst)

    team = [w for w in a.workers if w > 1]
    arms = [zeebra_arm('zeebra-exact', a.matrix, a.commit, 'research-sigf4', flags('adaptive'),
                       a.workers),
            zeebra_arm('zeebra-sig', a.matrix, a.commit, 'research-sigf4',
                       flags('sig', '--stages'), a.workers)]
    if team:
        arms.append(zeebra_arm('zeebra-team', a.team, a.commit, 'research-team-idle',
                               flags('sig', '--stages', '--team-idle'), team))
    arms += [grobx_arm(a.grobx, a.commit, t, grobx_pin()) for t in a.workers]
    return dict(schema='bench-job-manifest-v1', mode=a.mode,
                context=dict(issue=ISSUE, agent=a.agent, job=f'31bit-reattribution-{a.set}',
                             skipped=skipped),
                arms=arms, instances=instances,
                run=dict(workers=list(a.workers), cpus=a.cpus, repetitions=a.repetitions,
                         interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=14400,
                         limits=limits))


def bench_job():
    """`tools/bench-job` as a module: its `validate`, `expand` and `argv` are the job's own."""
    loader = importlib.machinery.SourceFileLoader('bench_job', str(ROOT / 'tools' / 'bench-job'))
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader('bench_job', loader))
    loader.exec_module(module)
    return module


def check(path):
    try:
        bj = bench_job()
    except Exception as e:  # the validator itself did not load: not a verdict on the manifest
        print(f'manifest.py: could not load tools/bench-job: {e}', file=sys.stderr)
        return 2
    m = json.loads(pathlib.Path(path).read_text())
    try:
        bj.validate(m)
    except bj.JobError as e:
        print(f'refused: {e}', file=sys.stderr)
        return 1
    cells = bj.expand(m)
    print(f"valid: {m['mode']} job {m['context']['job']}, {len(m['instances'])} instances, "
          f"{len(m['arms'])} arms, {len(cells)} attempts")
    return 0


def self_test():
    assert family('katsura-13') == ('Katsura', 'm33_qualify')
    assert family('gen-chandrasekhar-h-13')[1] == 'chandrasekhar-h'
    assert family('mq-full-12-s0')[0] == 'dense MQ' and family('mq-dense-20-s20')[0] == 'planted MQ'
    assert [size(r) for r in SETS['bench']] == [13, 13, 13, 12, 14, 20]
    assert re.fullmatch('[0-9a-f]{40}', grobx_pin())
    record = build('gen-chandrasekhar-h-4', 'babybear', None, None)
    assert record['id'] == 'gen-chandrasekhar-h-4@babybear' and len(record['variables']) == 4
    request = grobx_request(record, 8, 60, GIB)
    assert request['exact_reduction'] and request['workers'] == 8 and request['modulus'] == FIELDS['babybear']
    assert len(request['generators']) == 4 and request['wall_ns'] == 60 * 10**9
    arm = grobx_arm(__file__, 'a' * 40, 8, 'b' * 40)
    assert arm['argv'] == ['{inputs[grobx_exact_t8]}'] and arm['workers'] == [8]
    print('manifest.py: self-test passed')


def main():
    if sys.argv[1:] == ['--self-test']:
        return self_test()
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    plan = sub.add_parser('plan')
    plan.add_argument('--set', choices=sorted(SETS), required=True)
    for flag in ('--bin', '--matrix', '--team', '--grobx', '--inputs', '--commit', '--agent'):
        plan.add_argument(flag, required=True)
    plan.add_argument('--field', action='append', choices=sorted(FIELDS))
    plan.add_argument('--row', action='append')
    plan.add_argument('--workers', type=lambda s: [int(w) for w in s.split(',')], default=[1, 8])
    plan.add_argument('--repetitions', type=int, default=3)
    plan.add_argument('--mode', choices=('publication', 'dev'), default='publication')
    plan.add_argument('--cpus', default='8-15', help='one CCD of the bench host: 8 workers, no SMT sibling')
    plan.add_argument('--wall-s', type=int, help="the solver's wall; default the discovery tier's")
    plan.add_argument('--budget-s', type=int, help="the job's aggregate wall")
    chk = sub.add_parser('check')
    chk.add_argument('manifest')
    a = p.parse_args()
    if a.command == 'check':
        return check(a.manifest)
    if not re.fullmatch('[0-9a-f]{40}', a.commit):
        p.error('--commit takes the full 40-hex commit the binaries were built from')
    print(json.dumps(job(a), indent=1))


if __name__ == '__main__':
    sys.exit(main())
