#!/usr/bin/env python3
"""M44 F's frontier queue (#2159, #2138) as code: one bench-job manifest a job.

    plan.py cells                                   the declared cell table, as Markdown
    plan.py job LABEL --work DIR --agent ID [--mode publication|dev]

Comparand outcomes do not depend on Zeebra's tree, so these jobs run before the final tree exists.
The runner is Z0's `comparand_arm` (`9b61b171`, the binary M44 A ran the AIR chain through), so no
build is needed; each attempt keeps its directory and the comparand's own clock is read from it
(#2027). Inputs are M43 F's records, re-checked against the manifest's frozen identity. Job `z` is
Zeebra's two arms on the final integrated tree, built after #2250's verdict.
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

CPUS = '8-39'
TIER = 'selected'
KILL_AFTER = 60
JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
RUNNER_COMMIT = '9b61b17146f98443ad2b1c0fb4346b9183c4b0ba'
RUNNER = '/buildcache/cargo-target/zeebra-1908/target/release/examples/comparand_arm'
GROBX_COMMIT = '0ac297af76c594162e0de80578be9a84e0d3d795'
BINARIES = dict(
    grobx='/buildcache/cargo-target/zeebra-1908/comparands/grobx-driver',
    grobx_air='/buildcache/cargo-target/zeebra-2151-driver/comparands/grobx-driver',
    msolve=str(pathlib.Path.home() / '.local/opt/zeebra-ext/bin/msolve'))
PINNED = dict(grobx='9d23bd7193018b872bf928b75820413a5d93491a8d0f168f1a88e5135a5dc89f',
              grobx_air='2258840b3910cc08f684cd8623183edee5c96f29ad29a76fc3d8b05f2e456caa',
              msolve='557470de2e13aaa214fd6380600b3fedadc05c2ed203f6afa29a8b172abb6c8d')
PINS = dict(
    grobx="grobx 0.202.1 (0ac297af), M40 package A's driver build (M40-M43 rows)",
    grobx_air="grobx 0.202.1 (0ac297af), #2168's driver at bffdecae, M40's recipe (reads AIR heights 3-4)",
    msolve='msolve 0.11.0 as tools/external/provision.sh installs it, -g 2 -l 2')
# M43 F's jobs hold each row's record as the attempt read it.
RECORDS = {
    'bilinear-9x9-s1@babybear': '3a1d1dab3e32',
    'poseidon2-rf2-rp4-s0@goldilocks': '9ed056b65e50',
    'poseidon2-air-chain-3@babybear': '9ed056b65e50',
    'poseidon2-air-chain-4@babybear': '87daf8cafa81',
    'mq-full-16-s0@goldilocks': '7c22a159e1ef',
    'bilinear-8x8-s1@goldilocks': '1a2e8a2d75b0',
    'feistel-mimc-r10@w59': '33283314d84b',
    'mq-full-16-s0@m31': '022eaf819dce',
}

# (job, row, comparand, workers, issue, standing). Workers: #2159 asks for equal 32-worker arms on
# its two rows; #2138's cells keep M43 F's declared counts so they backfill M43's table. A job's
# instances run in the order listed, so its cheap cells run first.
CELLS = (
    ('f1', 'bilinear-9x9-s1@babybear', 'grobx', 32, 2159, 'mandatory'),
    ('f2', 'poseidon2-rf2-rp4-s0@goldilocks', 'msolve', 32, 2159, 'mandatory (typed refusal)'),
    ('f2', 'poseidon2-rf2-rp4-s0@goldilocks', 'grobx', 32, 2159, 'mandatory'),
    ('c1', 'poseidon2-air-chain-3@babybear', 'grobx_air', 16, 2138, 'plan item 2'),
    ('c1', 'poseidon2-air-chain-4@babybear', 'grobx_air', 16, 2138, 'plan item 2'),
    ('c1', 'feistel-mimc-r10@w59', 'grobx', 8, 2138, 'plan item 2 (lex route)'),
    ('c1', 'mq-full-16-s0@goldilocks', 'grobx', 16, 2138, 'plan item 2'),
    ('c1', 'bilinear-8x8-s1@goldilocks', 'grobx', 16, 2138, 'plan item 2'),
    ('c2', 'mq-full-16-s0@m31', 'grobx', 16, 2138, 'plan item 2, outside the cut'),
    ('c2', 'mq-full-16-s0@m31', 'msolve', 32, 2138, 'plan item 2, outside the cut'),
    ('f3', 'bilinear-9x9-s1@babybear', 'msolve', 32, 2159, 'mandatory unless M43 F f566f7279ce1 is reused'),
    ('z', 'bilinear-9x9-s1@babybear', 'zeebra_ranked8', 32, 2159, 'mandatory, final tree'),
    ('z', 'poseidon2-rf2-rp4-s0@goldilocks', 'zeebra', 32, 2159, 'mandatory, final tree'),
)
# The final integrated tree: `main` after #2250 (PR #2252). 9x9 runs the ranked cascade (#2137) with
# eight-row band claims, #2250's faster width on bilinear BabyBear (0.950x on 8x8, same digest); both
# stay opt-in, so R_P = 4 runs the default route.
ZEEBRA_COMMIT = '2d4da7d0847b4de78a8737c92c339313d18e1947'
ZEEBRA = '/buildcache/cargo-target/zeebra-2159/zarm/target/release/examples/m34_matrix'
ZEEBRA_EXTRA = dict(zeebra=[], zeebra_ranked8=['--ranked-cascade', '--band-width', '8'])
# Each job's aggregate cap: one attempt's cap per long cell plus slack for the short ones.
SLACK_S = dict(f1=0, f2=600, c1=1800, c2=0, f3=0, z=0)
LONG_CELLS = dict(f1=1, f2=1, c1=2, c2=2, f3=1, z=2)


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def record_of(m, rid):
    row = next(r for r in m['rows'] if r['id'] == rid)
    path = JOBS_ROOT / RECORDS[rid] / 'inputs' / campaign.name(row).replace('/', '__') / 'record' / 'record.json'
    record = json.loads(path.read_text())[0]
    campaign.check_identity(row, record)
    return row, record


def cap_s(m):
    return m['tiers'][TIER]['wall_seconds'] + KILL_AFTER


def comparand_arm(m, kind, workers, work, label):
    binary = BINARIES[kind]
    engine = 'grobx' if kind.startswith('grobx') else kind
    flags = campaign.comparand_flags(m, TIER, engine)
    build = dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                 recipe=f'git archive {RUNNER_COMMIT} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                        'cargo build --release --locked -j24 --example comparand_arm (M43 A, m44-z0.md §1.2)',
                 comparand=f'{PINS[kind]}; {binary}, sha256 {PINNED[kind]}')
    return dict(name=f'{kind.replace("_", "-")}-gb-{TIER}-w{workers}', commit=RUNNER_COMMIT, binary=RUNNER,
                sha256=sha(RUNNER), contract='T-GB', instances=[], workers=[workers], library=engine,
                configuration=TIER, build=build,
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}'] + flags + [
                    '--binary', binary, '--work-dir', f'{work}/comparand/{label}/{kind}/{{instance}}-{{workers}}-{{rep}}'])


def zeebra_arm(m, kind):
    """Zeebra at the selected tier with the stage split and heartbeat, so a stopped attempt keeps
    its last completed batch."""
    build = dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                 recipe=f'git archive {ZEEBRA_COMMIT} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                        'cargo build --release --locked -j24 --example m34_matrix (empty target dir)')
    argv = (['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb']
            + campaign.flags(m, TIER, 'adaptive') + ['--stages', '--heartbeat', '{heartbeat}',
                                                     '--memory-ceiling', '{rss_bytes}'] + ZEEBRA_EXTRA[kind])
    return dict(name=f'{kind.replace("_", "-")}-gb-{TIER}', commit=ZEEBRA_COMMIT, binary=ZEEBRA, sha256=sha(ZEEBRA),
                contract='T-GB', instances=[], workers=[32], library='zeebra', configuration='dispatcher',
                build=build, argv=argv)


def grobx_lex(m, row, record, workers, inputs):
    """grobx's driver on a converting row, M42 A's and M43 F's route for `T-GB-conv` rows."""
    spec = importlib.util.spec_from_file_location('z0_1804', ROOT / 'research' / '1804-z0' / 'manifest.py')
    z0 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(z0)
    limits = dict(wall_seconds=m['tiers'][TIER]['wall_seconds'], rss_bytes=m['tiers'][TIER]['rss_bytes'])
    path = pathlib.Path(inputs) / campaign.name(row) / f'grobx_lex_t{workers}.json'
    path.write_text(json.dumps(z0.grobx_request(record, 'lex', workers, limits)))
    arm = dict(name=f'grobx-lex-{TIER}-w{workers}', commit=GROBX_COMMIT, binary=BINARIES['grobx'],
               sha256=sha(BINARIES['grobx']), contract='T-GB-conv', instances=[], workers=[workers],
               library='grobx', library_version='0.202.1', configuration=TIER,
               build=dict(profile='release', recipe=PINS['grobx'], comparand=PINS['grobx'],
                          flags='thin LTO, codegen-units 16, -C target-cpu=x86-64-v3'),
               argv=['{inputs[grobx_lex]}'])
    return arm, dict(path=str(path), sha256=sha(path))


def cells_table(m):
    cap = cap_s(m) / 3600
    lines = ['| Job | Row | Solver | Workers | Issue | Standing | Worst case (h) |',
             '|---|---|---|--:|--:|---|--:|']
    for job, rid, kind, w, issue, standing in CELLS:
        worst = 0 if 'refusal' in standing else cap
        lines.append(f'| {job} | `{rid}` | {kind} | {w} | #{issue} | {standing} | {worst:.2f} |')
    lines.append('')
    lines.append('| Job | Aggregate cap (h) |')
    lines.append('|---|--:|')
    for job in SLACK_S:
        lines.append(f'| {job} | {(LONG_CELLS[job] * cap_s(m) + SLACK_S[job]) / 3600:.2f} |')
    return '\n'.join(lines)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('kind', choices=('cells', 'job'))
    p.add_argument('label', nargs='?', choices=sorted(SLACK_S))
    p.add_argument('--work', type=pathlib.Path)
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    m = json.loads(campaign.MANIFEST.read_text())
    if a.kind == 'cells':
        print(cells_table(m))
        return
    if not (a.label and a.work and a.agent):
        raise SystemExit('job needs a label, --work and --agent')
    for kind in {c[2] for c in CELLS if c[0] == a.label} & set(BINARIES):
        path = BINARIES[kind]
        if not pathlib.Path(path).is_file() or sha(path) != PINNED[kind]:
            raise SystemExit(f'{path} is not the pinned {kind} build')
    inputs = a.work / 'inputs' / a.label
    instances, arms, issues = {}, {}, set()
    for job, rid, kind, workers, issue, _ in CELLS:
        if job != a.label:
            continue
        issues.add(issue)
        row, record = record_of(m, rid)
        item = instances.get(rid) or campaign.instance(row, record, inputs)
        if kind.startswith('zeebra'):
            arm = zeebra_arm(m, kind)
        elif row['task'] == 'T-GB':
            arm = comparand_arm(m, kind, workers, a.work, a.label)
        else:
            arm, lex = grobx_lex(m, row, record, workers, inputs)
            item['inputs']['grobx_lex'] = lex
        arm = arms.setdefault(arm['name'], arm)
        arm['instances'].append(campaign.name(row))
        instances[rid] = item
    aggregate = LONG_CELLS[a.label] * cap_s(m) + SLACK_S[a.label]
    limits = dict(campaign.job_limits(m, TIER), kill_after_seconds=KILL_AFTER, live_bytes=None,
                  aggregate_wall_seconds=aggregate, output_bytes=1 << 30)
    run = dict(workers=sorted({w for arm in arms.values() for w in arm['workers']}), cpus=CPUS,
               placement='whole-ccd', repetitions=1, interleave='rotate', seeds=[0], retries=0,
               mode_wait_seconds=600, limits=limits)
    issue = 2159 if 2159 in issues else 2138
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=issue, agent=a.agent, job=f'm44-f-{a.label}'),
                          arms=list(arms.values()), instances=list(instances.values()), run=run), indent=1))


if __name__ == '__main__':
    main()
