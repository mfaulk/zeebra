#!/usr/bin/env python3
"""M45 S, the dispatch rules (#2275): every job of the read, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] > job.json
    plan.py --list

Two rules, each a flag of one binary (the S tree's `m34_matrix`, `measured/m45-s-tree`):
R1 `--bilinear-conventional` (#1850) and R2 `--sparse-bilinear-conventional` (#1858). Arms:

- `off`: `--engine adaptive`, no flag. Neither flag has a `--no-` form; both options default off.
  On every row of the rule jobs `--route-only` reads `Signature` for it at every count
  (`routes.tsv`), so it is also the forced signature route as the dispatcher configures it. The
  pinned binary is built without `research-sigf4` and has no `--engine sig`.
- `f4`: `--engine f4`, conventional F4 forced.
- `r1`, `r2`, `both`: `--engine adaptive` with the rule's flag, or both.
- `z0`: Z0's binary (`7c194615`) under the guard command line.

Jobs. A cell is a row at a worker count; a pair is two arms of a cell in one repetition.

- `guards`, 3 repetitions: `z0`, `off`, `both` on M40's 24 guard rows at 1 and 8 workers, M44 I's
  command line. Neither rule fires on a guard row (`routes.tsv`).
- `r1`, 3: the 13 Kipnis-Shamir rows at 1, 8 and 32. `f4` and `r1` on all; `off` on the nine
  whose signature route M43 R saw finish inside 20 s; `r2` at 1 and 8 (R2 fires on 11 of them).
  **Cancelled at attempt 83 of 393**: its `r2` arm also ran on `m7-n7-k6-r4-s1`, which R2 does not
  fire on, so the arm took the signature route there and stopped at the wall (130 s of a 900 s
  estimate each time). The 82 completed attempts stay in the record.
- `r1-rest`, 3, **added when `r1` was cancelled**: `r1` again with `r2` on the 11 rows it fires
  on. Its pairs pool with `r1`'s.
- `r1-slow`, 1: `f4`, `r1`, `off` on the four rows whose signature route M43 R did not see finish
  inside 20 s, at 1, 8 and 32. A cut: three repetitions of a 120 s stop are 0.8 h for one outcome.
- `r1-small`, 15: `off`, `r1`, `f4` on `gen-phosphorylation-7@p31` at 1, 8 and 32, a 20 ms call
  that M43 R also read 15 times.
- `r2`, 3: `f4`, `r2`, `off` at 1 and 8 on the 15 rows R2 fires on: 14 fitted, one held out.
- `r2-heldout`, 1: the same arms on the eight held-out rows R2 leaves on the signature route. The
  first cut the budget asks for: on a row a rule does not fire on, `r2` and `off` are one route.

- `guard-reread`, 6, **added after the guard pass** and before any rule job was read:
  `gen-chandrasekhar-h-14@babybear` at one worker, where `both ÷ z0` read 1.0203 on three pairs
  (1.030, 1.020, 1.017) on a route neither rule changes, and `gen-chandrasekhar-h-11@babybear` at
  one worker, where a flagged attempt left two pairs. The same three arms; the pairs pool with
  `guards`, as M43 R re-read its one guard cell over the bound (`m43-r-adoption.md` 2.5).

Every rule attempt has `--wall-s 120`; the harness stops it 10 s later and the job at 150 s.
Estimates are child wall, from M44 I's guard arms, M43 R's records and #1858's development reads.
"""
import argparse
import json
import pathlib
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
BUDGET_HOURS = 4.3
Z0 = dict(commit='7c194615dbc4f5d875fb2a78a1a71ddc3fdb3922',
          sha256='15273c653ba9271fd4b7ece9b631dfbfdee45973d9f70e471308a4885489aa5a')
S_TREE = dict(commit='dc6cdf8892a8ada8ceb8f403dddd7a98cdca1bd0',
              sha256='e252f5efbadf732d6206c0e29b7c3227f347fec58f2b16eadb46883db9fe2b2c')
GUARD_REREAD = ('babybear/gen-chandrasekhar-h-14', 'babybear/gen-chandrasekhar-h-11')
GUARD_JOB = '95a5a066c982'  # M44 I's guard job: the 24 rows, the command line, the limits
RULE_ARGV = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb',
             '--wall-s', '120']
FLAGS = dict(off=[], r1=['--bilinear-conventional'], r2=['--sparse-bilinear-conventional'],
             both=['--bilinear-conventional', '--sparse-bilinear-conventional'])
RULE_CAP, RULE_KILL = 150, 30
# M43 R (`m43-r-adoption.md` 2.3): the forced signature route was not inside 20 s on these four.
KS_SLOW = ('gf31/minrank-ks-m7-n7-k6-r4-s1', 'gf31/minrank-ks-m8-n8-k6-r4-s1',
           'm31/minrank-ks-m9-n9-k5-r5-s1', 'gf31/minrank-ks-m9-n9-k6-r5-s1')
# The two Kipnis-Shamir rows R2 does not fire on (`routes.tsv`).
KS_R2_QUIET = ('gf31/minrank-ks-m6-n6-k4-r3-s1', 'gf31/minrank-ks-m7-n7-k6-r4-s1')
# The one held-out row of #1858's refit that the rule fires on (`routes.tsv`).
SPARSE_HELD_OUT_FIRED = ('babybear/bilinear-6x8-s6-m21-d150',)
# name: repetitions, the child wall expected (s), the charge-ahead budget (s).
JOBS = {
    'guards': dict(reps=3, estimate=3530),      # 3 arms x 392 s x 3 (m45-a-baseline.md 1)
    'r1': dict(reps=3, estimate=900),           # f4 and r1 134 s, r2 56 s, off 103 s a repetition
    'r1-rest': dict(reps=3, estimate=850),      # f4 and r1 134 s, r2 41 s, off 103 s a repetition
    'r1-slow': dict(reps=1, estimate=1570),     # off: 12 cells at the 120 s cap at worst; f4, r1 130 s
    'r1-small': dict(reps=15, estimate=10),     # 9 cells of 20 ms
    'r2': dict(reps=3, estimate=5140),          # f4 and r2 131 s each, off 1,450 s a repetition
    'r2-heldout': dict(reps=1, estimate=1200),  # f4 255 s, off and r2 470 s each
    'guard-reread': dict(reps=6, estimate=1010),  # 3 arms x (55 s + 0.6 s) x 6
}


def stored(digest):
    out = subprocess.run([str(ROOT / 'tools/pinned_store.py'), 'get', digest], capture_output=True, text=True)
    if out.returncode:
        raise SystemExit(f'{digest}: not in the pinned store ({out.stderr.strip()})')
    return out.stdout.strip()


def instance(name, row_id, digest):
    return dict(name=name, params=dict(id=row_id), inputs=dict(record=dict(path=stored(digest), sha256=digest)))


def guard_rows():
    """M40's 24 guard rows as M44 I's guard job named them, each from the pinned store by hash."""
    m = json.loads((JOBS_ROOT / GUARD_JOB / 'manifest.json').read_text())
    names = next(a for a in m['arms'] if a['name'] == 'guard-final')['instances']
    by_name = {i['name']: i for i in m['instances']}
    return [instance(n, by_name[n]['params']['id'], by_name[n]['inputs']['record']['sha256']) for n in names]


def rule_rows():
    """Set -> instances, from `inputs.json` (`rows.py`)."""
    sets = {}
    for r in json.loads((HERE / 'inputs.json').read_text()):
        sets.setdefault(r['set'], []).append(instance(r['name'], r['id'], r['sha256']))
    return sets


def all_rows():
    return [('guard', i) for i in guard_rows()] + [(k, i) for k, rows in rule_rows().items() for i in rows]


def template():
    m = json.loads((JOBS_ROOT / GUARD_JOB / 'manifest.json').read_text())
    return next(a for a in m['arms'] if a['name'] == 'guard-final'), m['run']


def arm(name, binary, argv, rows, workers):
    base, _ = template()
    recipe = (f"git archive {binary['commit']} | tar -x; RUSTC_WRAPPER=\"\" CARGO_INCREMENTAL=0 "
              "cargo build --release --locked -j24 --example m34_matrix (research/2161-integration/build.sh)")
    return dict(name=name, library='zeebra', configuration=name, commit=binary['commit'],
                binary=stored(binary['sha256']), sha256=binary['sha256'],
                build=dict(base['build'], recipe=recipe), argv=argv,
                instances=[i['name'] for i in rows], workers=workers)


def rule_arm(name, rows, workers):
    engine = 'f4' if name == 'f4' else 'adaptive'
    return arm(name, S_TREE, RULE_ARGV + ['--engine', engine] + FLAGS.get(name, []), rows, workers)


def job(name):
    base, base_run = template()
    sets = rule_rows()
    ks = sets['ks-fitted'] + sets['ks-held-out']
    fired = sets['sparse-fitted'] + [i for i in sets['sparse-held-out'] if i['name'] in SPARSE_HELD_OUT_FIRED]
    if name in ('guards', 'guard-reread'):
        rows, workers = guard_rows(), [1, 8]
        if name == 'guard-reread':
            rows, workers = [i for i in rows if i['name'] in GUARD_REREAD], [1]
        arms = [arm('z0', Z0, base['argv'], rows, workers), arm('off', S_TREE, base['argv'], rows, workers),
                arm('both', S_TREE, base['argv'] + FLAGS['both'], rows, workers)]
        limits = dict(base_run['limits'])
    else:
        limits = dict(base_run['limits'], wall_seconds=RULE_CAP, kill_after_seconds=RULE_KILL)
        if name in ('r1', 'r1-rest'):
            rows, workers = ks, [1, 8, 32]
            quick = [i for i in ks if i['name'] not in KS_SLOW]
            fires = rows if name == 'r1' else [i for i in ks if i['name'] not in KS_R2_QUIET]
            arms = [rule_arm('f4', rows, workers), rule_arm('r1', rows, workers),
                    rule_arm('off', quick, workers), rule_arm('r2', fires, [1, 8])]
        elif name == 'r1-slow':
            rows, workers = [i for i in ks if i['name'] in KS_SLOW], [1, 8, 32]
            arms = [rule_arm(a, rows, workers) for a in ('f4', 'r1', 'off')]
        elif name == 'r1-small':
            rows, workers = sets['phosphorylation'], [1, 8, 32]
            arms = [rule_arm(a, rows, workers) for a in ('off', 'r1', 'f4')]
        elif name == 'r2':
            rows, workers = fired, [1, 8]
            arms = [rule_arm(a, rows, workers) for a in ('f4', 'r2', 'off')]
        else:
            rows = [i for i in sets['sparse-held-out'] if i['name'] not in SPARSE_HELD_OUT_FIRED]
            workers = [1, 8]
            arms = [rule_arm(a, rows, workers) for a in ('f4', 'r2', 'off')]
    j = JOBS[name]
    cap = limits['wall_seconds'] + limits['kill_after_seconds']
    limits['aggregate_wall_seconds'] = j['estimate'] + cap
    run = dict(base_run, workers=workers, cpus='8-39', placement='whole-ccd', repetitions=j['reps'],
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=600, limits=limits)
    return arms, rows, run


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS))
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    if a.list or not a.job:
        total = 0
        for name, j in JOBS.items():
            arms, rows, run = job(name)
            cells = sum(len(x['instances']) * len(x['workers']) for x in arms)
            total += j['estimate']
            print(f"{name}: {j['reps']} repetitions, {cells * j['reps']} attempts, estimate "
                  f"{j['estimate'] / 3600:.2f} h, stops at {run['limits']['aggregate_wall_seconds'] / 3600:.2f} h")
        print(f'total estimate {total / 3600:.2f} h of {BUDGET_HOURS}')
        return
    arms, rows, run = job(a.job)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=2275, agent=a.agent, job=f'm45-s-dispatch-{a.job}'),
                          arms=arms, instances=rows, run=run), indent=1))


if __name__ == '__main__':
    main()
