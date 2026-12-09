#!/usr/bin/env python3
"""Run package M's heap count (#1735): one line per (row, worker count) in `runs.jsonl`.

    count.py --binary M34_MATRIX --inputs DIR --out runs.jsonl [--rows ID...] [--workers N...]

`--binary` is `m34_matrix` built with `--features research-heap-count,research-sigf4`, and
`--inputs` holds `<family>/<row>/record.json` as package C's manifest wrote them. Each run is
pinned to the first N cores and takes the discovery tier's explicit limits. This is a count of
allocated bytes, not a timing: the binary is not a timed one and the box need not be quiet.
"""
import argparse
import json
import pathlib
import subprocess
import sys

LIMITS = ['--wall-s', '1740', '--live-budget-mb', '68720', '--matrix-side', '100000000',
          '--conversion-mb', '68720', '--conversion-dimension', '40000']
# (directory under --inputs, record id, engine)
ROWS = (('babybear/bilinear-4x12-s1', 'bilinear-4x12-s1@babybear', 'sig'),
        ('goldilocks/mq-full-13-s0', 'mq-full-13-s0@goldilocks', 'sig'),
        ('gamba/gamba-minrank_d_3_p_2_q_8_r_2-15', 'gamba-minrank_d_3_p_2_q_8_r_2-15', 'sig'),
        ('babybear/mq-full-14-s0', 'mq-full-14-s0@babybear', 'sig'),
        ('goldilocks/poseidon2-rf2-rp3-s0', 'poseidon2-rf2-rp3-s0@goldilocks', 'adaptive'))


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--binary', required=True)
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    p.add_argument('--out', required=True)
    p.add_argument('--rows', nargs='*')
    p.add_argument('--workers', nargs='*', type=int, default=[1, 8, 32, 64])
    a = p.parse_args()
    with open(a.out, 'a') as out:
        for directory, rid, engine in ROWS:
            if a.rows and rid not in a.rows:
                continue
            for workers in a.workers:
                argv = ['taskset', '-c', f'0-{workers - 1}', a.binary,
                        '--catalog', str(a.inputs / directory / 'record.json'), '--id', rid,
                        '--workers', str(workers), '--task', 'gb', '--stages',
                        '--engine', engine] + LIMITS
                run = subprocess.run(argv, capture_output=True, text=True)
                try:
                    reply = json.loads(run.stdout)
                except ValueError:
                    reply = {'status': 'no-reply', 'stderr': run.stderr[-400:]}
                reply.pop('coordinates', None)
                out.write(json.dumps(dict(row=rid, workers=workers, exit=run.returncode,
                                          reply=reply), sort_keys=True) + '\n')
                out.flush()
                print(rid, workers, reply.get('status'), reply.get('heap_peak_bytes'),
                      reply.get('heap_peak_other_threads_bytes'), file=sys.stderr, flush=True)


if __name__ == '__main__':
    main()
