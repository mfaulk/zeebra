"""Run M42's six signature rows with the live counters on and off, paired, for #1953.

Emits one line per attempt in the shape `tools/bench_team_compare.py` reads. Placement is a plain
`taskset` list: these are development reads, not `bench-job` attempts on reserved CCDs.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
INPUTS = Path('/buildcache/bench-jobs/19d1c3b42b95/inputs')
ROWS = {
    'bilinear-4x12-s1@babybear': 'babybear__bilinear-4x12-s1',
    'mq-full-14-s0@babybear': 'babybear__mq-full-14-s0',
    'mq-dense-20-s20@m31': 'm31__mq-dense-20-s20',
    'mq-full-13-s0@goldilocks': 'goldilocks__mq-full-13-s0',
    'mq-dense-20-s20@gf31': 'gf31__mq-dense-20-s20',
    'gamba-minrank_d_3_p_2_q_8_r_2-15': 'gamba__gamba-minrank_d_3_p_2_q_8_r_2-15',
}
# The M42 manifests' discovery-tier flags (research/1806-team-idle/jobs/).
FLAGS = ['--task', 'gb', '--wall-s', '1740', '--live-budget-mb', '68720',
         '--matrix-side', '100000000', '--conversion-mb', '68720',
         '--conversion-dimension', '40000', '--memory-ceiling', str(64 << 30)]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('binary', type=Path)
    p.add_argument('--workers', type=int, required=True)
    p.add_argument('--cpus', required=True)
    p.add_argument('--reps', type=int, default=2)
    p.add_argument('--engine', default='sig')
    p.add_argument('--job', required=True)
    p.add_argument('--inputs', type=Path, default=INPUTS)
    p.add_argument('--row', action='append', help='restrict to these ids')
    p.add_argument('--arms', default='on,off', help='which of on and off to run, in rotated order')
    p.add_argument('--label', default='', help='suffix to the arm names, for --extra arms')
    p.add_argument('--extra', default='', help='further m34_matrix flags, space separated')
    a = p.parse_args()
    commit = subprocess.check_output(['git', '-C', ROOT, 'rev-parse', 'HEAD'], text=True).strip()
    sha = hashlib.sha256(a.binary.read_bytes()).hexdigest()
    rows = [r for r in ROWS if not a.row or r in a.row]
    for rep in range(a.reps):
        for i, row in enumerate(rows):
            arms = a.arms.split(',')
            if (rep + i) % 2:
                arms.reverse()
            for arm in arms:
                record = a.inputs / ROWS[row] / 'record/record.json'
                cmd = ['taskset', '-c', a.cpus, a.binary, '--catalog', record, '--id', row,
                       '--workers', str(a.workers), '--engine', a.engine, *FLAGS,
                       *a.extra.split()]
                if arm == 'on':
                    cmd.append('--team-idle')
                load1 = os.getloadavg()[0]
                out = subprocess.run(cmd, capture_output=True, text=True)
                if out.returncode != 0:
                    print(f'{row} {arm} rep {rep}: rc {out.returncode}: {out.stderr[-400:]}',
                          file=sys.stderr)
                    continue
                reply = json.loads(out.stdout)
                reply.update(arm=arm + a.label, job=a.job, lane=a.cpus, rep=rep, commit=commit,
                             binary_sha256=sha, mode='dev', flagged=False, load1=load1)
                print(json.dumps(reply, separators=(',', ':')), flush=True)


if __name__ == '__main__':
    main()
