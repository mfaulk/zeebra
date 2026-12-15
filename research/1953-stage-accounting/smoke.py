"""Verify live opt-in replies against plain solves for #1953, emitting the measured JSONL."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import bench_team
import minrank_corpus


def records(revision):
    for line in (ROOT / 'research/1789-minrank/smoke.jsonl').read_text().splitlines()[1:]:
        row = json.loads(line)
        if row['characteristic'] != '2147483647' or row['variables'] not in (9, 13):
            continue
        data = minrank_corpus.record(row['id'], revision)
        if data['normalized_input_digest'] != row['normalized_input_digest']:
            raise ValueError(f"{row['id']} changed")
        yield data, row['references']['singular']['reduced_basis_digest']


def run(binary):
    revision = subprocess.check_output(['git', '-C', ROOT, 'rev-parse', 'HEAD'], text=True).strip()
    inputs = list(records(revision))
    if len(inputs) != 4:
        raise ValueError('expected four narrow MinRank inputs')
    with tempfile.TemporaryDirectory() as tmp:
        catalog = Path(tmp) / 'catalog.json'
        catalog.write_text(json.dumps([record for record, _ in inputs]))
        for record, expected in inputs:
            for workers in (1, 8):
                for engine in ('sig', 'adaptive', 'f4', 'cap16'):
                    cmd = [binary, '--catalog', catalog, '--id', record['id'],
                           '--engine', engine, '--workers', str(workers)]
                    plain = json.loads(subprocess.check_output(cmd))
                    measured = json.loads(subprocess.check_output([*cmd, '--team-idle']))
                    if ('team_idle' in plain or plain['basis_sha256'] != expected
                            or measured['basis_sha256'] != expected):
                        raise ValueError((record['id'], workers, engine))
                    bench_team.account(measured)
                    print(json.dumps(measured, separators=(',', ':')), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    run(parser.parse_args().binary)
