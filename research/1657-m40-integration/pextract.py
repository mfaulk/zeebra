#!/usr/bin/env python3
"""panel.py's run_extract, with parse_reply fanned out over a process pool. Same records, same
order, same bytes."""
import gzip
import importlib.util
import json
import sys
import time
from multiprocessing import Pool
from pathlib import Path

PANEL = Path(sys.argv[1]).resolve()
JOB, INPUTS, OUT = sys.argv[2], sys.argv[3], sys.argv[4]
sys.path.insert(0, str(PANEL.parent))
spec = importlib.util.spec_from_file_location('panel', PANEL)
panel = importlib.util.module_from_spec(spec)
spec.loader.exec_module(panel)
import attempt_journal as aj  # noqa: E402

state = aj.load(Path(JOB) / 'journal')
flagged = set(((state['stop'] or {}).get('contamination') or {}).get('flagged', {}))
header = json.loads((Path(JOB) / 'manifest.json').read_text())
task = header['context']['job'].rsplit('-', 1)[1].upper()
attempts = state['attempts']


def one(i):
    attempt = attempts[i]
    cell, md = attempt['cell'], attempt['metadata']
    record = json.loads(Path(INPUTS, cell['instance'], 'record.json').read_text())[0]
    verdict_ = (md.get('contamination') or {}).get('verdict')
    stdout = attempt['stdout'].decode(errors='replace')
    stderr = attempt['stderr'].decode(errors='replace')
    t = time.time()
    ns, digest, extra = (panel.parse_reply(cell['arm'], task, stdout, stderr, record)
                         if attempt['status'] == 'ok' else (None, None, {}))
    print(f'{i} {cell["instance"]} {cell["arm"]} w{cell["workers"]} {time.time() - t:.1f}s', file=sys.stderr, flush=True)
    return dict(instance=cell['instance'], task=task, arm=cell['arm'], workers=cell['workers'],
                rep=cell['rep'], attempt=md['attempt_id'], status=attempt['status'], ns=ns,
                process_wall_ns=md['process_wall_ns'], solver_peak_rss_bytes=md.get('solver_peak_rss_bytes'),
                digest=digest, guarantee=panel.ARMS[cell['arm']]['guarantee'],
                contaminated=bool(verdict_ and verdict_['contaminated']) or md['attempt_id'] in flagged,
                **extra)


if __name__ == '__main__':
    with Pool(int(sys.argv[5]) if len(sys.argv) > 5 else 32) as pool:
        out = pool.map(one, range(len(attempts)), chunksize=1)
    payload = ''.join(json.dumps(r, sort_keys=True) + '\n' for r in out).encode()
    Path(OUT).write_bytes(gzip.compress(payload, mtime=0))
    print(f'{len(out)} attempts -> {OUT}', file=sys.stderr)
