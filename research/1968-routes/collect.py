"""Run each arm in a fresh process, rotating order across repetitions."""
import gzip
import json
import subprocess
import sys

FAMILIES = {
    'dense': ['katsura-9', 'katsura-10', 'katsura-11', 'pquad-9-1', 'pquad-10-1'],
    'chain': ['wd-3-8', 'wd-3-10', 'wdns-3-8', 'wdnr-3-8', 'powers'],
    'cyclic': ['cyclic-7'],
}
ARMS = ['adaptive', 'classical', 'wiedemann']
CAPS = (1, 8)


def schedule():
    for rep in range(3):
        for family, names in FAMILIES.items():
            for name in names:
                for workers in CAPS:
                    for arm in ARMS[rep:] + ARMS[:rep]:
                        yield rep, family, name, workers, arm


if __name__ == '__main__':
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
    with gzip.open(sys.argv[2], 'xt') as out:
        for rep, family, name, workers, arm in schedule():
            print(rep, name, workers, arm, flush=True)
            row = json.loads(subprocess.check_output([
                sys.argv[1], '--family', name, '--arm', arm, '--workers', str(workers),
                '--modulus', '65537', '--budget', 'lifted']))
            row.update(rep=rep, family=family, commit=commit)
            print(json.dumps(row, sort_keys=True), file=out, flush=True)
            assert row['status'] == 'complete' and row['basis_m33'], row
