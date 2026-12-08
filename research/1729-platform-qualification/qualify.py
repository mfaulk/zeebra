#!/usr/bin/env python3
"""The platform qualification of #1729, without taking a CPU from any other session.

    research/1729-platform-qualification/qualify.py --bin .../release/examples/m34_matrix \\
        --commit <sha the binary was built from> --scratch /buildcache/.../qual > record.json

It runs `tools/bench-job` against its real `systemd --user`, topology and memory, with one
substitution: `bench-reserve` is a pass-through that changes no cpuset, and the session's
announcements go to a file. So every check of a whole-box session runs here except the cpuset
fence itself. README.md names the command that completes that step.
"""
import argparse
import datetime
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BENCH_JOB = ROOT / 'tools/bench-job'
PLACEMENT = ROOT / 'tools/bench_placement.py'
CATALOG = ROOT / 'research/m34-public-corpus/catalog.json'
ROW = 'gen-chandrasekhar-h-6@p31'
TWO_CCDS = '8-23,72-87'
MIB, GIB = 1 << 20, 1 << 30
RESERVE = '''#!/bin/sh
# Pass-through: logs what bench-job asked for and changes no cpuset.
case "$1" in
  status) echo status=released; exit 1 ;;
  reserve|release) echo "$1 $2" >>"$QUAL_LOG"; exit 0 ;;
  run) ;;
  *) exit 64 ;;
esac
echo "run $3 exclusive=${ZEEBRA_BENCH_RESERVE_EXCLUSIVE:-}" >>"$QUAL_LOG"
shift 3
[ -z "${QUAL_CONFINE:-}" ] || exec taskset -c "$QUAL_CONFINE" "$@"
exec "$@"
'''
ANNOUNCE = '#!/bin/sh\necho "$1|$2|$3" >>"$QUAL_ANNOUNCED"\n'
# Holds argv[1] MiB in each of argv[2] children, which lead their own sessions as a verifier might.
HOG = '''#!/usr/bin/env python3
# zeebra-build-profile: profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=none
import subprocess, sys, time
mb, kids, hold = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
procs = [subprocess.Popen([sys.executable, __file__, str(mb), '0', str(hold)], start_new_session=True)
         for _ in range(kids)]
if not kids:
    block = bytearray(mb << 20)
    for i in range(0, len(block), 4096):
        block[i] = 1
    time.sleep(hold)
rc = max([p.wait() for p in procs] or [0])
print('{"status":"ok"}')
sys.exit(rc)
'''


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def sh(argv, env=None, **kw):
    r = subprocess.run([str(a) for a in argv], capture_output=True, text=True, env=env, **kw)
    return dict(argv=[str(a) for a in argv], rc=r.returncode, stdout=r.stdout.strip()[-600:], stderr=r.stderr.strip()[-600:])


def journal(job_dir):
    sys.path.insert(0, str(ROOT / 'tools/external'))
    import attempt_journal as aj
    state = aj.load(job_dir / 'journal')
    attempts = []
    for a in state['attempts']:
        md = a['metadata']
        try:
            child = json.loads(a['stdout'].decode().strip().splitlines()[-1])
        except (ValueError, IndexError):
            child = {}
        attempts.append(dict(cell=a['cell'], status=a['status'], exit=md['exit'], cpus=md['cpus'],
                             session=md.get('session'), cgroup=md.get('cgroup'),
                             child_affinity=child.get('affinity'), child_workers=child.get('workers'),
                             child_status=child.get('status')))
    return dict(stop=state['stop'], attempts=attempts)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--bin', type=Path, required=True)
    p.add_argument('--commit', required=True)
    p.add_argument('--scratch', type=Path, required=True)
    a = p.parse_args()
    scratch = a.scratch.resolve()
    scratch.mkdir(parents=True, exist_ok=True)
    for name, text in (('reserve.sh', RESERVE), ('announce.sh', ANNOUNCE), ('hog.py', HOG)):
        (scratch / name).write_text(text)
        (scratch / name).chmod(0o755)
    env = dict(os.environ, ZEEBRA_BENCH_JOBS=str(scratch / 'jobs'), ZEEBRA_BENCH_JOB_RESERVE=str(scratch / 'reserve.sh'),
               ZEEBRA_BENCH_JOB_ANNOUNCE=str(scratch / 'announce.sh'), QUAL_LOG=str(scratch / 'reserve.log'),
               QUAL_ANNOUNCED=str(scratch / 'announced.log'), ZEEBRA_BENCH_PERF='')
    bench_job = lambda *args, **over: sh([sys.executable, BENCH_JOB, *args], dict(env, **over))

    def submit(name, manifest):
        path = scratch / f'{name}.json'
        path.write_text(json.dumps(manifest, indent=1))
        r = bench_job('submit', path)
        if r['rc'] != 0:
            sys.exit(f'submit {name}: {r["stderr"]}')
        return r['stdout'].split()[-1]

    context = dict(issue=1729, agent='platform-qualification')
    solver = dict(name='zeebra', commit=a.commit, binary=str(a.bin.resolve()), sha256=sha(a.bin),
                  build=dict(profile='release', flags='', recipe=f'git archive {a.commit} | tar -x && cargo build '
                             f'--release --features research-sigf4 --example m34_matrix'),
                  argv=['--catalog', '{input}', '--id', '{id}', '--engine', 'adaptive', '--workers', '{workers}',
                        '--require-pinned'])
    row = dict(name='chandrasekhar-h-6-p31', path=str(CATALOG), sha256=sha(CATALOG), params=dict(id=ROW))
    plan = json.loads(sh([sys.executable, PLACEMENT, 'plan', '--workers', '32,64', '--smt-workers', '128'])['stdout'])
    record = dict(schema='platform-qualification-v1', issue=1729, commit=a.commit,
                  machine=os.uname().nodename, at=datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds'),
                  reservation=sh([ROOT / 'tools/bench-reserve.sh', 'status']), placement_plan=plan)

    # 1. A 64-worker launch confined to two CCDs fails placement validation, three ways.
    record['confined_launch'] = dict(
        two_ccds=TWO_CCDS,
        placement_check=sh(['taskset', '-c', TWO_CCDS, sys.executable, PLACEMENT, 'check', '--workers', '64',
                            '--cpus', '0-63']),
        placement_check_unconfined=sh([sys.executable, PLACEMENT, 'check', '--workers', '64', '--cpus', '0-63']),
        solver=sh(['taskset', '-c', TWO_CCDS, a.bin, '--catalog', CATALOG, '--id', ROW, '--workers', '64',
                   '--require-pinned']))
    placed = dict(schema='bench-job-manifest-v1', mode='dev', context=context, arms=[solver], instances=[row],
                  run=dict(cpus='0-63', workers=[64], placement='whole-ccd', repetitions=1,
                           limits=dict(wall_seconds=60, rss_bytes=4 * GIB)))
    job = submit('confined', placed)
    record['confined_launch']['bench_job'] = dict(job=job, run=bench_job('run', job, QUAL_CONFINE=TWO_CCDS),
                                                  journal=journal(scratch / 'jobs' / job))

    # 2. A whole-box session, rehearsed: window, announcements, memory check, masks, one cgroup each.
    now = datetime.datetime.now(datetime.timezone.utc)
    at = lambda minutes: (now + datetime.timedelta(minutes=minutes)).isoformat(timespec='seconds')
    whole = dict(schema='bench-job-manifest-v1', mode='dev', context=context, arms=[solver], instances=[row],
                 run=dict(cpus=plan['cpus'], workers=plan['workers'], smt_workers=plan['smt_workers'],
                          session='whole-box', repetitions=1,
                          limits=dict(wall_seconds=60, rss_bytes=4 * GIB, memory_max_bytes=4 * GIB + 256 * MIB)))
    job = submit('whole-box', whole)
    outside = bench_job('run', job)
    declared = bench_job('window', 'declare', '--start', at(-1), '--end', at(30), '--tracker', '1738',
                         '--note', 'Qualification rehearsal of #1729: no CCD is reserved.')
    inside = bench_job('run', job)
    record['whole_box_rehearsal'] = dict(
        job=job, outside_a_window=outside, window=json.loads(declared['stdout']), run=inside,
        reserve_calls=(scratch / 'reserve.log').read_text().splitlines(),
        announced=[line.split('|')[0] for line in (scratch / 'announced.log').read_text().splitlines()],
        journal=journal(scratch / 'jobs' / job))
    bench_job('window', 'clear')

    # 3. One cgroup, 256 MiB: 160 MiB in one child fits, in two children it does not.
    hog = dict(name='children', commit=a.commit, binary=str(scratch / 'hog.py'), sha256=sha(scratch / 'hog.py'),
               build=dict(profile='release', flags='', recipe='none', comparand='a fixture that holds memory in its children'),
               argv=['160', '{kids}', '3'])
    capped = dict(schema='bench-job-manifest-v1', mode='dev', context=context, arms=[hog],
                  instances=[dict(name='one-child', params=dict(kids='1')), dict(name='two-children', params=dict(kids='2'))],
                  run=dict(cpus='24-25', workers=[1], repetitions=1,
                           limits=dict(wall_seconds=60, memory_max_bytes=256 * MIB)))
    job = submit('memory-cap', capped)
    record['memory_cap'] = dict(job=job, cap_bytes=256 * MIB, run=bench_job('run', job),
                                journal=journal(scratch / 'jobs' / job),
                                scopes_left=sh(['systemctl', '--user', 'list-units', 'zb-attempt-*', '--all',
                                                '--no-legend'])['stdout'])
    json.dump(record, sys.stdout, indent=1, sort_keys=True)
    sys.stdout.write('\n')


if __name__ == '__main__':
    main()
