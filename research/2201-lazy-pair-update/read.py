"""Run the four local builds in rotating order, comparing answers before reporting times."""
import json
import pathlib
import statistics
import subprocess
import sys


def read(root):
    arms = ['before', 'after', 'base', 'groups']
    for row, catalog in [('cyclic-7@m31', 'cat.json'), ('cyclic-5@m31', 'cat.json'),
                         ('poseidon2-air-chain-1@babybear', 'cat1.json'),
                         ('poseidon2-air-chain-2@babybear', 'cat2.json')]:
        workers = '8' if len(sys.argv) > 2 else '1'
        if workers == '8' and row != 'cyclic-7@m31':
            continue
        for rep in range(12 if workers == '8' else len(arms)):
            for arm in arms[rep % 4:] + arms[:rep % 4]:
                cmd = [root / ('bin-' + arm), '--catalog', root / catalog, '--id', row,
                       '--engine', 'f4', '--workers', workers, '--task', 'gb', '--stages',
                       '--live-budget-mb', '68720', '--matrix-side', '100000000', '--wall-s', '900']
                reply = json.loads(subprocess.check_output(cmd))
                if reply['status'] != 'complete' or not reply['basis_sha256']:
                    raise ValueError(reply)
                print(json.dumps(dict(arm=arm, rep=rep, reply=reply)), flush=True)


def summarize():
    rows = {}
    for line in sys.stdin:
        record = json.loads(line)
        reply = record['reply']
        rows.setdefault(reply['id'], {}).setdefault(record['arm'], []).append(reply)
    for row, arms in rows.items():
        answers = {(r['basis_sha256'], r['counters']['pairs_inserted'],
                    r['counters']['pairs_reduced']) for runs in arms.values() for r in runs}
        if len(answers) != 1:
            raise ValueError((row, answers))
        for arm, runs in arms.items():
            pairs = statistics.median(r['remainder_stages']['pairs_ns'] for r in runs)
            call = statistics.median(r['call_ns'] for r in runs)
            print(row, arm, len(runs), runs[0]['counters']['pair_lcms'], pairs / 1e6, call / 1e6)


if __name__ == '__main__':
    if len(sys.argv) >= 2:
        read(pathlib.Path(sys.argv[1]).resolve())
    else:
        summarize()
