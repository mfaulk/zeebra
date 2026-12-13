#!/usr/bin/env python3
"""The plan of M43's frontier campaign (#1910) as code: the rungs, and one bench-job manifest a job.

    plan.py rungs                                  the declared rung table, as Markdown
    plan.py zeebra LABEL --row ID [--row ID ...] --remaining-s N COMMON
    plan.py comparands LABEL --row ID [--row ID ...] [--only grobx|msolve] --remaining-s N COMMON

    COMMON: --commit C --zeebra BIN --runner BIN --grobx BIN --msolve BIN --bin DIR --gamba DIR
            --air DIR --work DIR --agent ID [--mode publication|dev]

`zeebra` writes the Zeebra attempts of the rows named: 32 workers, the selected tier's explicit
limits, `--stages --heartbeat`, so an attempt stopped at its wall keeps its stage split. `comparands`
writes each comparand's attempt at the same rows under the same tier, at the worker count the rung
table declares, through `examples/comparand_arm` (`T-GB`) or grobx's driver on the lex route
(`T-GB-conv`). A comparand the table marks `None` is not entered, and the table says why.

`--remaining-s` is what is left of the side's budget of child wall (14 hours Zeebra, 10 hours the
comparands). It is the job's aggregate cap, which `bench-job` charges ahead by one attempt's cap, so
a job can never pass it. When less than the tier's wall is left, the attempt's wall is what is left
and its record is a budget stop, not a tier outcome.
"""
import argparse
import hashlib
import importlib.util
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402
import campaign_record  # noqa: E402

CPUS = '8-39'
TIER = 'selected'
ZEEBRA_WORKERS = 32
KILL_AFTER = 60
ZEEBRA_BUDGET_S, COMPARAND_BUDGET_S = 14 * 3600, 10 * 3600
GROBX = '0ac297af76c594162e0de80578be9a84e0d3d795'
PINS = dict(
    grobx="grobx 0.202.1 (0ac297af): git archive ddee8418 tools/external/grobx-driver; "
          "RUSTFLAGS='-C target-cpu=x86-64-v3' cargo build --release --locked (M40 package A)",
    msolve='msolve 0.11.0 as tools/external/provision.sh installs it')

# The order is plan §11.6's. (row, family, grobx workers, msolve workers, Zeebra hours, comparand
# hours): a comparand's count is the one it was fastest at on the rung below, or on the nearest
# row package A read (m43-a-z0.md §7); the hours are this plan's estimates, a wall-length attempt
# where nothing bounds it. A count of 0 enters the arm to record its typed refusal.
RUNGS = (
    ('poseidon2-rf2-rp4-s0@goldilocks', 'Poseidon2 R_F=2, Goldilocks', 16, 0, 4.0, 4.0),
    ('poseidon2-air-chain-3@babybear', 'Poseidon2 AIR chain, BabyBear', 16, 32, 0.1, 1.0),
    ('poseidon2-air-chain-4@babybear', 'Poseidon2 AIR chain, BabyBear', 16, 32, 0.2, 1.0),
    ('mq-dense-22-s22@m31', 'planted MQ, 2^31 - 1', 32, 16, 0.1, 0.3),
    ('mq-dense-24-s24@gf31', 'planted MQ, GF(31)', 32, 32, 0.5, 0.7),
    ('gamba-minrank_d_2_p_2_q_11_r_2-15', 'MinRank d=2, GF(32003)', 8, 32, 0.05, 0.1),
    ('bilinear-9x9-s1@babybear', 'bilinear, 31-bit', 16, 32, 4.0, 2.0),
    ('bilinear-8x8-s1@goldilocks', 'bilinear, 64-bit', 16, 0, 1.0, 0.5),
    ('mq-full-16-s0@m31', 'dense MQ, 2^31 - 1', 16, 32, 1.5, 0.3),
    ('mq-full-16-s0@goldilocks', 'dense MQ, Goldilocks', 16, 0, 2.0, 0.1),
    ('feistel-mimc-r10@w59', 'Feistel-MiMC, 2^64 - 59', 8, None, 0.1, 0.0),
)
NOT_ENTERED = {
    ('feistel-mimc-r10@w59', 'msolve'):
        'refused by its bound, characteristic<2147483648; comparand_arm reads T-GB rows only, so no arm is run',
}
UNATTEMPTED = (('MinRank d=3 q=10, GF(32003)', 'no verified input (m43-rung-inputs.md §3)'),)


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def recipe(commit, example):
    return (f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release '
            f'--locked -j24 --example {example}')


def record_of(a, row):
    """The row's catalog record, built once and kept under `--work` (the chain's is a gigabyte),
    and checked against the manifest's frozen identity every time it is used."""
    kept = a.work / 'kept' / f"{row['id']}.json"
    if kept.is_file():
        record = json.loads(kept.read_text())
    else:
        record = campaign.build(row, a.bin, a.gamba, a.air)
        if record is None:
            raise SystemExit(f"{row['id']}: its generator needs --bin, --gamba or --air")
        kept.parent.mkdir(parents=True, exist_ok=True)
        kept.write_text(json.dumps(record))
    campaign.check_identity(row, record)
    return record


def walls(m, remaining):
    """The attempt's wall and the solver's inside it: the tier's, or what the budget has left."""
    tier = m['tiers'][TIER]
    wall = min(tier['wall_seconds'], remaining - KILL_AFTER)
    if wall < 600:
        raise SystemExit(f'{remaining} s left: no attempt is entered on less than ten minutes')
    solver = tier['solver_wall_seconds'] if wall == tier['wall_seconds'] else wall - wall // 30
    return wall, solver, wall < tier['wall_seconds']


def tier_flags(m, engine, solver):
    out = campaign.flags(m, TIER, engine)
    out[out.index('--wall-s') + 1] = str(solver)
    return out


def zeebra_arm(a, task, names, solver):
    build = dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                 recipe=recipe(a.commit, 'm34_matrix'))
    argv = (['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task',
             campaign.RUNNER_TASKS[task]] + tier_flags(a.m, 'adaptive', solver)
            + ['--stages', '--heartbeat', '{heartbeat}'])
    if task == 'T-GB':
        argv += ['--memory-ceiling', '{rss_bytes}']
    return dict(name=f'zeebra-{campaign.RUNNER_TASKS[task]}-{TIER}', commit=a.commit, binary=a.zeebra,
                sha256=sha(a.zeebra), contract=task, instances=list(names), workers=[ZEEBRA_WORKERS],
                library='zeebra', configuration='dispatcher', build=build, argv=argv)


def comparand_arm(a, kind, workers, names, solver, label):
    binary = str(pathlib.Path(getattr(a, kind)).resolve())
    build = dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                 recipe=recipe(a.commit, 'comparand_arm'),
                 comparand=f'{PINS[kind]}; {binary}, sha256 {sha(binary)}')
    flags = campaign.comparand_flags(a.m, TIER, kind)
    flags[flags.index('--wall-s') + 1] = str(solver)
    return dict(name=f'{kind}-gb-{TIER}-w{workers}', commit=a.commit, binary=a.runner, sha256=sha(a.runner),
                contract='T-GB', instances=list(names), workers=[workers], library=kind, configuration=TIER,
                build=build,
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}'] + flags + [
                    '--binary', binary, '--work-dir',
                    f'{a.work}/comparand/{label}/{kind}/{{instance}}-{{workers}}-{{rep}}'])


def grobx_lex(a, row, record, workers, wall, inputs):
    """grobx's driver on a converting row, the route M42 package A read `T-GB-conv` rows by
    (`research/1804-z0/manifest.py`, `grobx_arm('lex', ...)`), under this tier's limits."""
    spec = importlib.util.spec_from_file_location('z0_1804', HERE.parent / '1804-z0' / 'manifest.py')
    z0 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(z0)
    limits = dict(wall_seconds=wall, rss_bytes=a.m['tiers'][TIER]['rss_bytes'])
    path = pathlib.Path(inputs) / campaign.name(row) / f'grobx_lex_t{workers}.json'
    path.write_text(json.dumps(z0.grobx_request(record, 'lex', workers, limits)))
    arm = dict(name=f'grobx-lex-{TIER}-w{workers}', commit=GROBX, binary=a.grobx, sha256=sha(a.grobx),
               contract='T-GB-conv', instances=[campaign.name(row)], workers=[workers], library='grobx',
               library_version='0.202.1', configuration=TIER,
               build=dict(profile='release', recipe=PINS['grobx'], comparand=PINS['grobx'],
                          flags='thin LTO, codegen-units 16, -C target-cpu=x86-64-v3'),
               argv=['{inputs[grobx_lex]}'])
    return arm, dict(path=str(path), sha256=sha(path))


def rungs_table():
    lines = ['| # | Row | Family | Zeebra at | grobx at | msolve at | Zeebra h | Comparands h |',
             '|--:|---|---|--:|---|---|--:|--:|']
    for n, (row, family, grobx, msolve, zh, ch) in enumerate(RUNGS, 1):
        cell = lambda w, kind: ('not entered' if w is None else 'refusal recorded' if w == 0 else str(w))
        lines.append(f'| {n} | `{row}` | {family} | {ZEEBRA_WORKERS} | {cell(grobx, "grobx")} | '
                     f'{cell(msolve, "msolve")} | {zh:g} | {ch:g} |')
    lines.append(f'| | **sum of the estimates** | | | | | {sum(r[4] for r in RUNGS):g} | '
                 f'{sum(r[5] for r in RUNGS):g} |')
    return '\n'.join(lines)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('kind', choices=('rungs', 'zeebra', 'comparands'))
    p.add_argument('label', nargs='?')
    p.add_argument('--row', action='append', default=[])
    p.add_argument('--only', choices=('grobx', 'msolve'))
    p.add_argument('--remaining-s', type=int)
    for flag in ('--commit', '--zeebra', '--runner', '--grobx', '--msolve', '--bin', '--gamba', '--air',
                 '--agent'):
        p.add_argument(flag)
    p.add_argument('--work', type=pathlib.Path)
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    if a.kind == 'rungs':
        print(rungs_table())
        return
    campaign_record.head = lambda: a.commit  # the generators are the commit's, not this checkout's
    a.m = json.loads(campaign.MANIFEST.read_text())
    rows = {r['id']: r for r in a.m['rows']}
    declared = {r[0]: r for r in RUNGS}
    strange = [r for r in a.row if r not in declared]
    if strange or not a.row or not a.label:
        raise SystemExit(f'a label and declared rows, not {", ".join(strange) or "none"}')
    wall, solver, short = walls(a.m, a.remaining_s)
    inputs = a.work / 'inputs' / a.label
    instances, arms = [], []
    for rid in a.row:
        row = rows[rid]
        record = record_of(a, row)
        item = campaign.instance(row, record, inputs)
        names = [campaign.name(row)]
        if a.kind == 'zeebra':
            arms.append(zeebra_arm(a, row['task'], names, solver))
        else:
            for kind, workers in (('grobx', declared[rid][2]), ('msolve', declared[rid][3])):
                if workers is None or (a.only and a.only != kind):
                    continue
                if row['task'] == 'T-GB':
                    # A refusal is typed before anything is spawned; the arm still needs a count.
                    arms.append(comparand_arm(a, kind, workers or 8, names, solver, a.label))
                else:
                    arm, lex = grobx_lex(a, row, record, workers, wall, inputs)
                    item['inputs']['grobx_lex'] = lex
                    arms.append(arm)
        instances.append(item)
    merged = {}
    for arm in arms:  # one arm a name; it reads every row that declares it
        kept = merged.setdefault(arm['name'], arm)
        if kept is not arm:
            kept['instances'] += arm['instances']
    limits = dict(campaign.job_limits(a.m, TIER), wall_seconds=wall, kill_after_seconds=KILL_AFTER,
                  live_bytes=None, aggregate_wall_seconds=a.remaining_s, output_bytes=1 << 30)
    run = dict(workers=sorted({w for arm in merged.values() for w in arm['workers']}), cpus=CPUS,
               placement='whole-ccd', repetitions=1, interleave='rotate', seeds=[0], retries=0,
               mode_wait_seconds=600, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=1910, agent=a.agent, job=f'm43-f-{a.label}',
                                       budget_stop=short),
                          arms=list(merged.values()), instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
