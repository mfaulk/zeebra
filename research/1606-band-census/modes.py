#!/usr/bin/env python3
"""#1606 item 4: the two modes of `sparse_arm_screen`'s band figure.

    modes.py run   --screen SPARSE_ARM_SCREEN --out LINES [--processes 10] [--cpu 56]
                   [--samples A.sample,B.sample] [--rounds 15] [--sample-ms 50] [--env K=V ...]
                   [--wrap 'setarch -R']
    modes.py table LINES ...
    modes.py summary LABEL=LINES ...

`run` starts the screen `--processes` times, each a fresh process pinned to `--cpu`, with
`--band-offsets 0,8,16,24`, and appends each process's last stdout line to LINES. With no
`--samples` each process captures Eco-13 and Katsura-12 as M38's screen did (the binary then
needs `research-lane-census`). `--wrap` puts a command before the screen's, inside the pinning:
`setarch -R` runs it without address-space randomization. `table` prints, per process and family, where the allocator put
`grobx-band`'s cells modulo 64, the shipped loop's time over the band's, and the same for each
placed band of the same process. `summary` prints one line per set and family: the least and
greatest ratio of the unplaced band by where its cells landed, and of the placed bands.

A diagnostic timing: the ratios are paired inside a process, and the nanoseconds are not
publication figures.
"""
import argparse
import json
import os
import subprocess
import sys

OFFSETS = (0, 8, 16, 24)


def run(a):
    argv = ['taskset', '-c', str(a.cpu)] + a.wrap.split() + [a.screen, '--rounds', str(a.rounds), '--sample-ms',
            str(a.sample_ms), '--band-offsets', ','.join(map(str, OFFSETS))]
    if a.samples:
        argv += ['--samples', a.samples]
    else:
        argv += ['--families', 'eco-13,katsura-12', '--products', '4000000', '--window', '64']
    env = dict(os.environ, **dict(kv.split('=', 1) for kv in a.env))
    with open(a.out, 'a') as out:
        for k in range(a.processes):
            done = subprocess.run(argv, capture_output=True, text=True, env=env)
            if done.returncode != 0:
                sys.exit(f'process {k}: exit {done.returncode}\n{done.stderr[-2000:]}')
            line = json.loads(done.stdout.strip().splitlines()[-1])
            line['env'] = a.env
            line['wrap'] = a.wrap
            out.write(json.dumps(line, sort_keys=True) + '\n')
            out.flush()
            print(k, file=sys.stderr, flush=True)


def table(a):
    print('| Process | Family | Cells at (mod 64) | Offset in 32 | shipped ns | band ns | shipped ÷ band | '
          + ' | '.join(f'÷ band@{b}' for b in OFFSETS) + ' |')
    print('|--:|---|--:|--:|--:|--:|--:|' + '--:|' * len(OFFSETS))
    k = 0
    by_offset = {}
    for path in a.lines:
        for text in open(path):
            if not text.strip():
                continue
            line = json.loads(text)
            k += 1
            for read in line['reads']:
                v = read['variants']
                at = read['band_address_mod64']
                band = v['grobx-band']
                by_offset.setdefault((read['family'], at % 32), []).append(band['vs_shipped'])
                placed = ' | '.join(f"{v[f'grobx-band@{b}']['vs_shipped']:.3f}" for b in OFFSETS)
                print(f"| {k} | {read['family']} | {at} | {at % 32} | {v['shipped']['ns_per_entry']:.3f} "
                      f"| {band['ns_per_entry']:.4f} | {band['vs_shipped']:.3f} | {placed} |")
    print()
    print('| Family | Cells\' offset in 32 | Processes | shipped ÷ band, least | greatest |')
    print('|---|--:|--:|--:|--:|')
    for (family, offset), ratios in sorted(by_offset.items()):
        print(f'| {family} | {offset} | {len(ratios)} | {min(ratios):.3f} | {max(ratios):.3f} |')


def summary(a):
    """Per set of processes and family: the unplaced band by where its cells landed, and the
    placed bands, each as the least and greatest ratio over the set."""
    def span(xs):
        return f'{min(xs):.2f}–{max(xs):.2f}' if xs else '–'
    print('| Set | Family | Reads | Cells on a 32-byte boundary: reads | shipped ÷ band | 16 past: reads '
          '| shipped ÷ band | ÷ band@0 | ÷ band@8, @16, @24 | shipped ns | band@0 ns | band@16 ns |')
    print('|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
    for item in a.lines:
        label, _, path = item.rpartition('=')
        reads = {}
        for text in open(path):
            if text.strip():
                for read in json.loads(text)['reads']:
                    reads.setdefault(read['family'], []).append(read)
        for family, rs in reads.items():
            on = [r['variants']['grobx-band']['vs_shipped'] for r in rs if r['band_address_mod64'] % 32 == 0]
            off = [r['variants']['grobx-band']['vs_shipped'] for r in rs if r['band_address_mod64'] % 32 == 16]
            other = len(rs) - len(on) - len(off)
            if other:
                sys.exit(f'{path}: {other} reads of {family} at another offset')
            at0 = [r['variants']['grobx-band@0']['vs_shipped'] for r in rs]
            rest = [r['variants'][f'grobx-band@{b}']['vs_shipped'] for r in rs for b in (8, 16, 24)]
            ns = lambda name: span([r['variants'][name]['ns_per_entry'] for r in rs])
            print(f'| {label or path} | {family} | {len(rs)} | {len(on)} | {span(on)} | {len(off)} | {span(off)} '
                  f'| {span(at0)} | {span(rest)} | {ns("shipped")} | {ns("grobx-band@0")} | {ns("grobx-band@16")} |')


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='command', required=True)
    r = sub.add_parser('run')
    r.add_argument('--screen', required=True)
    r.add_argument('--out', required=True)
    r.add_argument('--processes', type=int, default=10)
    r.add_argument('--cpu', type=int, default=56)
    r.add_argument('--samples', default='')
    r.add_argument('--rounds', type=int, default=15)
    r.add_argument('--sample-ms', type=int, default=50)
    r.add_argument('--env', action='append', default=[])
    r.add_argument('--wrap', default='')
    r.set_defaults(go=run)
    t = sub.add_parser('table')
    t.add_argument('lines', nargs='+')
    t.set_defaults(go=table)
    m = sub.add_parser('summary')
    m.add_argument('lines', nargs='+', help='LABEL=LINES')
    m.set_defaults(go=summary)
    a = p.parse_args()
    a.go(a)


if __name__ == '__main__':
    main()
