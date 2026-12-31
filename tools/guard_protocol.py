#!/usr/bin/env python3
"""The guard gate that tells a binary-layout move from an engine regression (#2590).

    guard_protocol.py build COMMIT --tree NAME --dir DIR --out build-NAME.json
    guard_protocol.py manifest floor|screen|layout --build build-z0.json [--build build-final.json] \
        --agent ID --issue N [--workers 1,8,32] [--rows ROW:WORKERS,...] [--mode dev] > job.json
    guard_protocol.py floor RECORDS... --tree z0 --out floor.json
    guard_protocol.py due RECORDS... --num final --den z0          # ROW:WORKERS,... owed a layout read
    guard_protocol.py gate RECORDS... --num final --den z0 --floor floor.json

The rule is `docs/research/external-comparison-protocol.md` section 7.6, and its constants below are
fixed before a baseline's guards are read. RECORDS are the `records.jsonl.gz` of a study's
`tables.py extract`. A guard arm is named `<group>-<tree>[.l<N>]`, where the group starts with
`guard`; layout 0 (no suffix) is the release link as it ships and layout N the same compile linked
with its function sections shuffled by seed N. A pair is one repetition of one job. `manifest`
takes rows, command line, limits and placement from M46's guard job, so a read under this rule
differs from M46's only in its arms.

`gate` and `due` exit 0, 1 or 2: `gate` 0 when every cell and set passes, 1 when one fails, 2 when
a read is owed or could not be made; `due` 0 with cells listed, 1 with none, 2 when it could not read.
"""
import argparse
import collections
import gzip
import hashlib
import json
import math
import os
import pathlib
import re
import shutil
import statistics
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import bench_stats as bs  # noqa: E402

BAR = 1.02          # the milestone plans' guard bar, read on the layout-averaged ratio
SCREEN = 1.015      # a default-link ratio above this is not decided on the default links
CAP = 1.05          # no measured floor widens the bar past this
SET_BAR = 1.01      # the geometric mean of one worker count's cells
SIGMAS = 2
LAYOUTS = 3
SCREEN_PAIRS = 3
LAYOUT_PAIRS = 9
FLOOR_REPS = 3
PASSING = ('pass', 'layout-move', 'inside-floor')
FAILING = ('fail', 'digest')
UNDECIDED = ('due', 'short', 'read')
EXAMPLE = 'm34_matrix'
ATTEMPT_CAP = 330      # M46's guard attempt cap, seconds
ATTEMPT_OVERHEAD = 3   # the harness's snapshots and start-up, seconds an attempt
ESTIMATES = HERE.parent / 'research/2460-integration/records-s1.jsonl.gz'
TEMPLATE = HERE.parent / 'research/2460-integration/jobs/guards-67392ef6aeac.json'
PINNED = '/buildcache/bench-jobs/pinned'
ARM = re.compile(r'^guard[^-]*-(?P<tree>.+?)(?:\.l(?P<layout>\d+))?$')

Floor = collections.namedtuple('Floor', 's rows layouts tree per_row')
Cell = collections.namedtuple('Cell', 'row workers outcome stage default engine limit spread note')
SetGate = collections.namedtuple('SetGate', 'outcome mean cells')
Result = collections.namedtuple('Result', 'cells sets status')


class Unreadable(Exception):
    """The records cannot answer the question; never 'nothing is wrong'."""


def parse_arm(name):
    """(tree, layout) of a guard arm, or None for any other arm."""
    m = ARM.match(name or '')
    return (m['tree'], int(m['layout'] or 0)) if m else None


def cells_of(records):
    """(row, workers) -> (tree, layout) -> pair key -> record, over complete unflagged guard attempts."""
    by = collections.defaultdict(lambda: collections.defaultdict(dict))
    for r in records:
        arm = parse_arm(r.get('arm'))
        if arm and r.get('complete') and not r.get('flagged') and r.get('clock_ns'):
            by[(r['instance'], r['workers'])][arm][f"{r['job']}:{r['rep']}"] = r
    return by


def _medians(cell, tree, layouts):
    """The log of each layout arm's median time over the repetitions that hold every one of them."""
    arms = [cell.get((tree, i), {}) for i in range(layouts)]
    reps = sorted(set.intersection(*(set(a) for a in arms)))
    return reps, [math.log(statistics.median(a[k]['clock_ns'] for k in reps)) for a in arms] if reps else []


def floors(records, tree, layouts=LAYOUTS):
    """workers -> Floor: the root mean over rows of the sample variance of one tree's log arm medians."""
    by = collections.defaultdict(dict)
    for (row, workers), cell in sorted(cells_of(records).items()):
        if not any(t == tree and i > 0 for t, i in cell):
            continue
        reps, logs = _medians(cell, tree, layouts)
        if len(reps) < FLOOR_REPS:
            raise Unreadable(f'floor: {row} at {workers} workers holds {len(reps)} repetitions with all '
                             f'{layouts} layouts of `{tree}`; {FLOOR_REPS} are needed')
        by[workers][row] = statistics.variance(logs)
    if not by:
        raise Unreadable(f'floor: no layout arms of `{tree}` in the records')
    return {w: Floor(s=math.sqrt(statistics.fmean(v.values())), rows=len(v), layouts=layouts, tree=tree,
                     per_row={row: math.sqrt(x) for row, x in v.items()}) for w, v in by.items()}


def write_floors(found, path):
    body = dict(schema='guard-layout-floor-v1',
                floors={str(w): f._asdict() for w, f in sorted(found.items())})
    pathlib.Path(path).write_text(json.dumps(body, indent=1, sort_keys=True) + '\n')


def read_floors(path):
    try:
        body = json.loads(pathlib.Path(path).read_text())
        if body.get('schema') != 'guard-layout-floor-v1':
            raise ValueError('not a guard-layout-floor-v1 file')
        return {int(w): Floor(**f) for w, f in body['floors'].items()}
    except (OSError, ValueError, KeyError, TypeError) as e:
        raise Unreadable(f'floor file {path}: {e}') from None


def fmt(ci):
    return f'{ci.median:.3f} [{ci.lo:.3f}, {ci.hi:.3f}]'


def _decide(row, workers, cell, num, den, found, layouts):
    arms = {k: v for k, v in cell.items() if k[0] in (num, den)}
    digests = {r.get('digest') for reps in arms.values() for r in reps.values()}
    a, b = cell.get((num, 0), {}), cell.get((den, 0), {})
    pairs = sorted(set(a) & set(b))
    default = None
    if pairs:
        default = bs.paired_ratio([a[k]['clock_ns'] / b[k]['clock_ns'] for k in pairs],
                                  seed=f'guard {row} {workers} {num} {den}')
    make = lambda outcome, stage, **kw: Cell(row, workers, outcome, stage, default, kw.get('engine'),  # noqa: E731
                                             kw.get('limit'), kw.get('spread'), kw.get('note', ''))
    if len(digests) > 1 or None in digests:
        return make('digest', 'screen', note=f'{len(digests)} basis digests')
    full = [cell.get((t, i), {}) for t in (num, den) for i in range(layouts)]
    reps = sorted(set.intersection(*(set(x) for x in full)))
    if len(reps) >= LAYOUT_PAIRS:
        if found is None:
            return make('read', 'layout')
        if workers not in found:
            raise Unreadable(f'gate: {row} at {workers} workers has a layout read and the floor file '
                             f'has no floor at {workers} workers')
        mean = lambda tree, k: statistics.fmean(  # noqa: E731
            math.log(cell[(tree, i)][k]['clock_ns']) for i in range(layouts))
        engine = bs.paired_ratio([math.exp(mean(num, k) - mean(den, k)) for k in reps],
                                 seed=f'guard {row} {workers} {num} {den} layouts')
        own = math.sqrt(statistics.fmean(statistics.variance(
            [math.log(statistics.median(cell[(t, i)][k]['clock_ns'] for k in reps)) for i in range(layouts)])
            for t in (num, den)))
        spread = max(found[workers].s, own)
        limit = min(BAR * math.exp(SIGMAS * spread * math.sqrt(2 / layouts)), CAP)
        if engine.median <= BAR:
            outcome = 'layout-move' if default.median > BAR else 'pass'
        else:
            outcome = 'fail' if engine.median > limit else 'inside-floor'
        return make(outcome, 'layout', engine=engine, limit=limit, spread=spread)
    # #2658: a cell holding layout repetitions but fewer than nine full ones stays due, and is
    # not decided on the default links: the layout job's l0 pairs would pool with the screen's
    # and can pass a cell the incomplete layout read left undecided.
    if any(i > 0 for (_, i) in arms):
        return make('due', 'layout', note=f'{len(reps)} of {LAYOUT_PAIRS} layout repetitions')
    if len(pairs) < SCREEN_PAIRS:
        return make('short', 'screen', note=f'{len(pairs)} clean pairs of the default links')
    if default.median <= SCREEN:
        return make('pass', 'screen')
    return make('due', 'screen', note=f'{len(reps)} of {LAYOUT_PAIRS} layout repetitions')


def gate(records, num, den, found, layouts=LAYOUTS):
    """Every guard cell holding an arm of `num` and of `den`, decided, and one set gate a worker count.
    `found` is the floors by worker count; None leaves a cell with a layout read undecided (`due`)."""
    cells = [_decide(row, workers, cell, num, den, found, layouts)
             for (row, workers), cell in sorted(cells_of(records).items())
             if {t for t, _ in cell} >= {num, den}]
    if not cells:
        raise Unreadable(f'gate: no guard cell holds both `{num}` and `{den}`')
    sets = {}
    for w in sorted({c.workers for c in cells}):
        mine = [c for c in cells if c.workers == w]
        if any(c.outcome in UNDECIDED for c in mine):
            sets[w] = SetGate('due', None, len(mine))
            continue
        ratios = [(c.engine or c.default).median for c in mine if c.outcome != 'digest']
        mean = math.exp(statistics.fmean(map(math.log, ratios))) if ratios else None
        sets[w] = SetGate('fail' if mean is not None and mean > SET_BAR else 'pass', mean, len(mine))
    if any(c.outcome in FAILING for c in cells) or any(s.outcome == 'fail' for s in sets.values()):
        status = 1
    elif not all(passes(c) for c in cells):
        status = 2
    else:
        status = 0
    return Result(cells, sets, status)


def passes(cell):
    return cell.outcome in PASSING


def due(result):
    return [f'{c.row}:{c.workers}' for c in result.cells if c.outcome == 'due']


def table(result, num, den):
    lines = [f'| Row | Workers | Default links, `{num}` ÷ `{den}` [95%] (pairs) | Layout-averaged [95%] (pairs) | '
             f'Spread | Limit | Stage | Outcome |', '|---|--:|--:|--:|--:|--:|---|---|']
    for c in result.cells:
        d = f'{fmt(c.default)} ({c.default.n})' if c.default else '-'
        e = f'{fmt(c.engine)} ({c.engine.n})' if c.engine else '-'
        spread = f'{c.spread:.4f}' if c.spread is not None else '-'
        limit = f'{c.limit:.4f}' if c.limit is not None else '-'
        outcome = c.outcome if passes(c) else f'**{c.outcome}**'
        lines.append(f'| `{c.row}` | {c.workers} | {d} | {e} | {spread} | {limit} | {c.stage} | '
                     f'{outcome}{": " + c.note if c.note else ""} |')
    lines.append('')
    for w, s in result.sets.items():
        mean = f'{s.mean:.4f}' if s.mean is not None else 'not scored'
        mine = [c for c in result.cells if c.workers == w]
        count = collections.Counter(c.outcome for c in mine)
        lines.append(f'- {w} workers, {s.cells} cells: geometric mean {mean} against {SET_BAR}, set '
                     f'{s.outcome}; ' + ', '.join(f'{n} {o}' for o, n in sorted(count.items())) + '.')
    return '\n'.join(lines)


def load(paths):
    records = []
    for path in paths:
        try:
            with gzip.open(path, 'rt') as handle:
                records += [json.loads(line) for line in handle if line.strip()]
        except (OSError, ValueError) as e:
            raise Unreadable(f'{path}: {e}') from None
    return records


# The manifests.

def read_build(path):
    """A `build` record: {tree, commit, sha256, layouts: {l0: digest, ...}, recipe}."""
    try:
        built = json.loads(pathlib.Path(path).read_text())
        if not (built['tree'] and built['commit'] and built['layouts']['l0'] == built['sha256']):
            raise ValueError('l0 is not the record\'s sha256')
        return built
    except (OSError, ValueError, KeyError, TypeError) as e:
        raise Unreadable(f'build file {path}: {e}') from None


def template():
    """M46's guard job (`67392ef6aeac`): M40's 24 rows, their command line, limits and placement."""
    return json.loads(TEMPLATE.read_text())


def estimates():
    """(row, workers) -> seconds: the median wall of M46's guard attempts on Z0 (`v0.11.0`)."""
    walls = collections.defaultdict(list)
    with gzip.open(ESTIMATES, 'rt') as handle:
        for line in handle:
            r = json.loads(line)
            if r['arm'].startswith('guard') and r['arm'].endswith('-z0') and r.get('process_wall_ns'):
                walls[(r['instance'], r['workers'])].append(r['process_wall_ns'] / 1e9)
    return {k: statistics.median(v) for k, v in walls.items()}


def manifest(job, builds, *, agent, issue, store, workers=(1, 8, 32), cells=None, mode='publication',
             repetitions=None, layouts=LAYOUTS):
    """A bench-job manifest for one stage of the protocol. `builds` is tree -> build record, in arm order.

    floor:  every layout of one tree on the guard rows at `workers`, FLOOR_REPS repetitions.
    screen: `l0` of each tree on the guard rows at `workers`, SCREEN_PAIRS repetitions.
    layout: every layout of each tree on `cells` [(row, workers)], one group a worker count,
            LAYOUT_PAIRS repetitions."""
    base = template()
    guard_rows = [i['name'] for i in base['instances']]
    table = {i['name']: i for i in base['instances']}
    shape = base['arms'][0]
    if job == 'floor' and len(builds) != 1:
        raise Unreadable('manifest: a floor is one tree\'s layouts; give one --build')
    if job in ('screen', 'layout') and len(builds) != 2:
        raise Unreadable(f'manifest: {job} reads a tree against its baseline; give two --build')
    if job == 'layout':
        if not cells:
            raise Unreadable('manifest: layout needs --rows ROW:WORKERS,...')
        unknown = sorted({row for row, _ in cells} - set(guard_rows))
        if unknown:
            raise Unreadable(f'manifest: not guard rows: {", ".join(unknown)}')
        by = collections.defaultdict(list)
        for row, w in cells:
            by[w].append(row)
        groups = [(f'guard{w}', [w], rows) for w, rows in sorted(by.items())]
    else:
        groups = [('guard', sorted(workers), guard_rows)]
    names = range(layouts) if job in ('floor', 'layout') else [None]
    reps = repetitions or dict(floor=FLOOR_REPS, screen=SCREEN_PAIRS, layout=LAYOUT_PAIRS)[job]
    walls, arms, used = estimates(), [], []
    estimate = 0.0
    for prefix, group_workers, rows in groups:
        used += [r for r in rows if r not in used]
        for tree, built in builds.items():
            for i in names:
                digest = built['layouts'][f'l{i or 0}']
                binary = pathlib.Path(store) / 'sha256' / digest / EXAMPLE
                if not binary.is_file():
                    raise Unreadable(f'manifest: {tree} l{i or 0} ({digest[:12]}) is not in the pinned store {store}')
                arms.append(dict(shape, name=f'{prefix}-{tree}' + ('' if i is None else f'.l{i}'),
                                 commit=built['commit'], binary=str(binary), sha256=digest,
                                 build=dict(shape['build'], recipe=built['recipe']), workers=group_workers,
                                 instances=rows))
                estimate += reps * sum(walls.get((r, w), ATTEMPT_CAP) + ATTEMPT_OVERHEAD
                                       for r in rows for w in group_workers)
    instances = [table[n] for n in used]
    limits = dict(base['run']['limits'], aggregate_wall_seconds=math.ceil(1.5 * estimate) + ATTEMPT_CAP + 30)
    widest = max(w for _, ws, _ in groups for w in ws)
    run = dict(base['run'], workers=sorted({w for _, ws, _ in groups for w in ws}),
               cpus='8-23' if mode == 'dev' and widest <= 16 else base['run']['cpus'], repetitions=reps,
               limits=limits)
    return dict(schema='bench-job-manifest-v1', mode=mode,
                context=dict(issue=issue, agent=agent, job=f'guard-{job}-' + '-'.join(builds)),
                arms=arms, instances=instances, run=run)


# The builds.

def build_command(layout, example, jobs=24):
    """Layout 0 is the study recipe unchanged. Layout N passes one more argument to the example's
    own rustc call, a linker flag: the library and every dependency are the artifacts layout 0 used."""
    if layout == 0:
        return ['cargo', 'build', '--release', '--locked', f'-j{jobs}', '--example', example]
    return ['cargo', 'rustc', '--release', '--locked', f'-j{jobs}', '--example', example, '--',
            '-C', f'link-arg=-Wl,--shuffle-sections=.text*={layout}']


def _functions(nm_text):
    """[(address, size, name)] of the defined function symbols in `nm -S --defined-only` output."""
    out = []
    for line in nm_text.splitlines():
        parts = line.split(None, 3)
        if len(parts) == 4 and parts[2] in 'tT':
            out.append((int(parts[0], 16), int(parts[1], 16), parts[3]))
    return out


def relink_problem(default_nm, variant_nm):
    """Why `variant` is not the default link's code in another order, or None."""
    a, b = _functions(default_nm), _functions(variant_nm)
    if not a or not b:
        return 'no function symbols to compare (a stripped binary cannot be checked)'
    sizes = lambda fs: collections.Counter((name, size) for _, size, name in fs)  # noqa: E731
    sa, sb = sizes(a), sizes(b)
    if sa != sb:
        name = sorted((sa - sb) + (sb - sa))[0][0]
        return f'the two binaries are not one compile: function `{name}` differs in size or presence'
    order = lambda fs: [name for _, _, name in sorted(fs)]  # noqa: E731
    if order(a) == order(b):
        return 'the functions are in the same order: the link was not shuffled'
    return None


def sha256_file(path):
    digest = hashlib.sha256()
    with open(path, 'rb') as handle:
        for block in iter(lambda: handle.read(1 << 20), b''):
            digest.update(block)
    return digest.hexdigest()


def build(a):
    root = HERE.parent
    git = lambda *args: subprocess.run(['git', '-C', str(root), *args], capture_output=True, text=True)  # noqa: E731
    resolved = git('rev-parse', '--verify', f'{a.commit}^{{commit}}')
    if resolved.returncode:
        raise Unreadable(f'build: {a.commit} is not a commit')
    commit = resolved.stdout.strip()
    work = pathlib.Path(a.dir)
    if work.exists() and any(work.iterdir()):
        raise Unreadable(f'build: {work} is not empty; a layout build starts from an empty directory')
    quiet = subprocess.run([str(HERE / 'bench-job'), 'quiet-needed'], capture_output=True, text=True)
    if quiet.returncode == 0:
        raise Unreadable('build: a job needs the box quiet (`tools/bench-job quiet-needed`):\n' + quiet.stdout)
    if quiet.returncode != 1:
        raise Unreadable(f'build: `tools/bench-job quiet-needed` failed with status {quiet.returncode}')
    for sub in ('src', 'tmp', 'out'):
        (work / sub).mkdir(parents=True)
    archive = subprocess.Popen(['git', '-C', str(root), 'archive', commit], stdout=subprocess.PIPE)
    subprocess.run(['tar', '-x', '-C', str(work / 'src')], stdin=archive.stdout, check=True)
    if archive.wait():
        raise Unreadable(f'build: git archive {commit} failed')
    env = dict(os.environ, CARGO_TARGET_DIR=str(work / 'target'), RUSTC_WRAPPER='', CARGO_INCREMENTAL='0',
               TMPDIR=str(work / 'tmp'))
    env.pop('RUSTFLAGS', None)
    built = work / 'target' / 'release' / 'examples' / a.example

    def link(layout, keep):
        command = build_command(layout, a.example, a.jobs)
        done = subprocess.run([str(HERE / 'bench-job'), 'build-lock', '--', *command], cwd=work / 'src', env=env)
        if done.returncode:
            raise Unreadable(f'build: `{" ".join(command)}` exited {done.returncode}')
        target = work / 'out' / keep / a.example
        target.parent.mkdir()
        shutil.copy2(built, target)
        return target

    nm = lambda path: subprocess.run(['nm', '-S', '--defined-only', str(path)], capture_output=True,  # noqa: E731
                                     text=True, check=True).stdout
    paths = {f'l{i}': link(i, f'l{i}') for i in range(a.layouts)}
    digests = {name: sha256_file(path) for name, path in paths.items()}
    if len(set(digests.values())) != len(digests):
        raise Unreadable('build: two layouts are the same bytes')
    default_nm = nm(paths['l0'])
    for name, path in paths.items():
        problem = relink_problem(default_nm, nm(path)) if name != 'l0' else None
        if problem:
            raise Unreadable(f'build: {name}: {problem}')
    if not a.no_pin:
        for name, path in paths.items():
            subprocess.run([sys.executable, str(HERE / 'pinned_store.py'), 'put', str(path), '--note',
                            f'{a.note or "guard layout"}: {a.tree}.{name} at {commit}'], check=True,
                           stdout=sys.stderr)
    recipe = (f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
              + ' '.join(build_command(0, a.example, a.jobs))
              + '; layout N: ' + ' '.join(build_command(1, a.example, a.jobs)).replace('=1', '=N')
              + ' (tools/guard_protocol.py build)')
    record = dict(tree=a.tree, commit=commit, sha256=digests['l0'], layouts=digests, recipe=recipe)
    if a.expect_sha256:
        record['expected_sha256'] = a.expect_sha256
        record['reproduces_expected'] = digests['l0'] == a.expect_sha256
    text = json.dumps(record, sort_keys=True)
    pathlib.Path(a.out).write_text(text + '\n')
    print(text)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    b = sub.add_parser('build', help='one tree in LAYOUTS links, checked and pinned')
    b.add_argument('commit')
    b.add_argument('--tree', required=True, help='the arm name the manifests use, e.g. z0 or final')
    b.add_argument('--dir', required=True, help='an empty directory outside the worktree and $HOME')
    b.add_argument('--out', required=True, help='build-<tree>.json')
    b.add_argument('--layouts', type=int, default=LAYOUTS)
    b.add_argument('--example', default='m34_matrix')
    b.add_argument('--jobs', type=int, default=24)
    b.add_argument('--expect-sha256', help='a pinned default link to compare layout 0 with; recorded, not required')
    b.add_argument('--note')
    b.add_argument('--no-pin', action='store_true', help='leave the binaries under --dir/out')
    f = sub.add_parser('floor', help="the layout floor of one tree's layout arms, a worker count")
    f.add_argument('records', nargs='+')
    f.add_argument('--tree', required=True)
    f.add_argument('--out', required=True)
    f.add_argument('--layouts', type=int, default=LAYOUTS)
    m = sub.add_parser('manifest', help='a bench-job manifest for the floor, the screen or a layout read')
    m.add_argument('job', choices=('floor', 'screen', 'layout'))
    m.add_argument('--build', action='append', required=True,
                   help='build-<tree>.json; the baseline first for screen and layout, which take two')
    m.add_argument('--agent', required=True)
    m.add_argument('--issue', type=int, required=True)
    m.add_argument('--workers', default='1,8,32', help='floor and screen: comma-separated worker counts')
    m.add_argument('--rows', help='layout: comma-separated ROW:WORKERS cells, as `due` prints them')
    m.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    m.add_argument('--repetitions', type=int, help='in place of the stage\'s count: a cut, recorded with the read')
    m.add_argument('--layouts', type=int, default=LAYOUTS)
    for name, text in (('due', 'the cells owed a layout read, as ROW:WORKERS,...'), ('gate', 'every cell decided')):
        g = sub.add_parser(name, help=text)
        g.add_argument('records', nargs='+')
        g.add_argument('--num', required=True, help='the tree under test')
        g.add_argument('--den', required=True, help='the baseline tree')
        g.add_argument('--floor', required=name == 'gate')
        g.add_argument('--layouts', type=int, default=LAYOUTS)
    a = p.parse_args()
    try:
        if a.command == 'build':
            build(a)
            return 0
        if a.command == 'manifest':
            builds = {}
            for path in a.build:
                built = read_build(path)
                if built['tree'] in builds:
                    raise Unreadable(f'manifest: two build files for tree `{built["tree"]}`')
                builds[built['tree']] = built
            cells = [(c.rsplit(':', 1)[0], int(c.rsplit(':', 1)[1])) for c in a.rows.split(',')] if a.rows else None
            print(json.dumps(manifest(a.job, builds, agent=a.agent, issue=a.issue,
                                      store=os.environ.get('ZEEBRA_PINNED_STORE') or PINNED,
                                      workers=[int(w) for w in a.workers.split(',')], cells=cells, mode=a.mode,
                                      repetitions=a.repetitions, layouts=a.layouts), indent=1))
            return 0
        records = load(a.records)
        if a.command == 'floor':
            found = floors(records, a.tree, a.layouts)
            write_floors(found, a.out)
            for w, fl in sorted(found.items()):
                worst = max(fl.per_row, key=fl.per_row.get)
                print(f'{w} workers: floor {fl.s:.4f} over {fl.rows} rows of `{fl.tree}`, {fl.layouts} layouts; '
                      f'widest row {worst} at {fl.per_row[worst]:.4f}')
            return 0
        result = gate(records, a.num, a.den, read_floors(a.floor) if a.floor else None, a.layouts)
        if a.command == 'due':
            cells = due(result)
            print(','.join(cells))
            return 0 if cells else 1
        print(table(result, a.num, a.den))
        return result.status
    except Unreadable as e:
        print(f'guard_protocol: {e}', file=sys.stderr)
        return 2
    except subprocess.CalledProcessError as e:
        print(f'guard_protocol: {e}', file=sys.stderr)
        return 2


if __name__ == '__main__':
    sys.exit(main())
