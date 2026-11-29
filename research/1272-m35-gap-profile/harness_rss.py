#!/usr/bin/env python3
"""#1272: how much of a recorded peak RSS is `m34_matrix` rendering the basis for its digest.

    harness_rss.py --bin M34_MATRIX --catalog CATALOG --cpu N ID...

#1163's records took peak RSS over the whole `m34_matrix` process, which builds the reduced
basis' text for `reduced-basis-v1` after the library call returns. This samples the solver's
resident memory (the sampler of `profile.py`) and splits the peak at the end of the call.
"""
import argparse
import importlib.util
import json
from pathlib import Path

spec = importlib.util.spec_from_file_location('gap_profile', Path(__file__).with_name('profile.py'))
gap_profile = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gap_profile)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--bin', required=True)
    p.add_argument('--catalog', required=True)
    p.add_argument('--cpu', type=int, required=True)
    p.add_argument('--engine', default='adaptive')
    p.add_argument('ids', nargs='+')
    a = p.parse_args()
    for rid in a.ids:
        argv = [a.bin, '--catalog', a.catalog, '--id', rid, '--engine', a.engine, '--workers', '1',
                '--wall-s', '300']
        out, wall, _, rc, series = gap_profile.run(argv, a.cpu, 400, 0.02)
        row = json.loads(out.strip().splitlines()[-1])
        call = row['call_ns'] / 1e9
        # The process is launch, catalog read, the call, the digest, exit: the call ends `call`
        # seconds after it starts, and the catalog read before it is milliseconds.
        through = [m for t, m in series if t <= call]
        print(json.dumps(dict(id=rid, rc=rc, status=row.get('status'), route=row.get('route'),
                              process_wall_s=round(wall, 3), call_s=round(call, 3),
                              peak_through_call_mib=max(through) if through else None,
                              peak_mib=max(m for _, m in series),
                              reported_peak_mib=round((row.get('peak_rss_bytes') or 0) / 2 ** 20, 1))))


if __name__ == '__main__':
    main()
