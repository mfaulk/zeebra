#!/usr/bin/env python3
"""Write the small Katsura conversion rows' records and a base manifest for `adoption_manifest.py` (#1845).

    small_base.py STUDY COMMIT K13_JOB OUTPUT > base.json

STUDY is `sig_f4_study` built from COMMIT with `research-sigf4` (Z0's generator). Each row is the
generator's `--input-only` row through `campaign_record.record`, under the id and task the
campaign's conversion rows carry (`conv-katsura-N@wide64`, `T-GB-conv`). The command line and the
limits are those of K13_JOB, package A's conversion job on Katsura-13, so a cell here is that
job's cell on a smaller quotient. The base manifest is not submitted.
"""
import hashlib
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_record  # noqa: E402

FIELD = 'wide64'
SIZES = (10, 11, 12)


def main():
    study, commit, k13, output = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3]), pathlib.Path(sys.argv[4])
    job = json.loads((k13 / 'manifest.json').read_text())
    base = next(arm for arm in job['arms'] if arm.get('library', 'zeebra') == 'zeebra')
    instances = []
    for n in SIZES:
        path = output / FIELD / f'conv-katsura-{n}' / 'record.json'
        if not path.is_file():
            path.parent.mkdir(parents=True, exist_ok=True)
            lines = subprocess.run(
                [study, '--generate', '--engine', 'f4', '--field', FIELD, '--name', f'katsura-{n}', '--input-only'],
                check=True, capture_output=True, text=True, timeout=600).stdout.splitlines()
            record = campaign_record.record(json.loads(lines[-1]), 'sig_f4_study', commit)
            path.write_text(json.dumps([dict(record, id=f'conv-katsura-{n}@{FIELD}', task='T-GB-conv')]))
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        instances.append(dict(name=f'{FIELD}/conv-katsura-{n}', params=dict(id=f'conv-katsura-{n}@{FIELD}'),
                              inputs=dict(record=dict(path=str(path), sha256=digest))))
    arm = dict(name='zeebra-lex', library='zeebra', contract=base.get('contract'), argv=base['argv'])
    print(json.dumps(dict(schema='bench-job-manifest-v1', arms=[arm], instances=instances,
                          run=dict(limits=job['run']['limits'])), indent=1))


if __name__ == '__main__':
    main()
