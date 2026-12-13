#!/usr/bin/env python3
"""Write the Noon rows' catalog records and a base manifest for `adoption_manifest.py` (#1843).

    noon_base.py STUDY COMMIT OUTPUT > base.json

STUDY is `sig_f4_study` built from COMMIT with `research-sigf4` (Z0's generator). Each row is
written as `research/1843-small-prime-lane-rule/run.py inputs` writes it: the generator's
`--input-only` row through `campaign_record.record`, here stamped with the generator's commit.
The base manifest is not submitted. It carries the rows, the guard jobs' command line and their
limits, so `research/1805-r-adoption/adoption_manifest.py --base base.json` derives a job from it
as it does from one of package A's.
"""
import hashlib
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_record  # noqa: E402

ROWS = [f'noon-{n}@gf32003' for n in (6, 7, 8, 9)] + ['noon-7@gf7681', 'noon-8@gf7681']
ARGV = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--wall-s', '300',
        '--engine', 'adaptive']
LIMITS = dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184, live_bytes=None,
              output_bytes=1 << 30)


def main():
    study, commit, output = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3])
    instances = []
    for row in ROWS:
        stem, field = row.split('@')
        path = output / field / stem / 'record.json'
        if not path.is_file():
            path.parent.mkdir(parents=True, exist_ok=True)
            lines = subprocess.run(
                [study, '--generate', '--engine', 'f4', '--field', field, '--name', stem, '--input-only'],
                check=True, capture_output=True, text=True, timeout=600).stdout.splitlines()
            record = campaign_record.record(json.loads(lines[-1]), 'sig_f4_study', commit)
            path.write_text(json.dumps([record]))
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        instances.append(dict(name=f'{field}/{stem}', params=dict(id=row),
                              inputs=dict(record=dict(path=str(path), sha256=digest))))
    arm = dict(name='zeebra-guard', library='zeebra', contract='T-GB', argv=ARGV)
    print(json.dumps(dict(schema='bench-job-manifest-v1', arms=[arm], instances=instances,
                          run=dict(limits=LIMITS)), indent=1))


if __name__ == '__main__':
    main()
