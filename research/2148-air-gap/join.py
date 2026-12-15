#!/usr/bin/env python3
"""Join `perf script` samples to #2148's phase marks: join.py SAMPLES PHASES [--json OUT].

SAMPLES is `perf script -F tid,time,ip,sym --ns` of a `perf record -k mono -e cycles:u` run; PHASES
is the `ZB_PHASE_LOG` file of the same run. Each sample between the first mark and `end` is
charged to the phase that was open at its time, and its symbol to a mechanism class. Samples of
threads other than the solver's are counted apart (one worker: there are none).
"""
import json
import re
import sys
from bisect import bisect_right
from collections import Counter, defaultdict

CLASSES = [
    ('comparison (MonomialOrder::cmp)', re.compile(r'MonomialOrder>::cmp|monomial_order')),
    ('copy (memmove/memcpy)', re.compile(r'memmove|memcpy')),
    ('zeroing (memset)', re.compile(r'memset')),
    ('allocation (malloc/free/realloc)',
     re.compile(r'^(_int_|malloc|free|realloc|cfree|calloc|__libc_|alloc::raw_vec|.*finish_grow)')),
    ('hashing and hash tables', re.compile(r'hashbrown|hash_one|Hasher|monomial_hash|sip')),
    ('compare bytes (memcmp)', re.compile(r'memcmp|bcmp')),
]


def classify(symbol):
    for name, pattern in CLASSES:
        if pattern.search(symbol):
            return name
    return symbol


def short(symbol):
    symbol = re.sub(r'<[^<>]*>', '', symbol)
    symbol = re.sub(r'<[^<>]*>', '', symbol)
    return symbol[:90]


def main():
    samples_path, phases_path = sys.argv[1], sys.argv[2]
    marks = []
    for line in open(phases_path):
        ns, tag = line.split()
        marks.append((int(ns), tag))
    times = [ns for ns, _ in marks]
    start, end = marks[0][0], marks[-1][0]
    by_phase = defaultdict(Counter)
    phase_total = Counter()
    pattern = re.compile(r'^\s*(\S+)\s+(\d+)\.(\d+):\s+[0-9a-f]+\s+(.*)$')
    outside = 0
    for line in open(samples_path):
        match = pattern.match(line)
        if not match:
            continue
        ns = int(match.group(2)) * 1_000_000_000 + int(match.group(3).ljust(9, '0')[:9])
        if ns < start or ns >= end:
            outside += 1
            continue
        phase = marks[bisect_right(times, ns) - 1][1]
        symbol = match.group(4).strip() or '[unknown]'
        by_phase[phase][classify(symbol)] += 1
        phase_total[phase] += 1
    total = sum(phase_total.values())
    clocked = {}
    for (ns, tag), (next_ns, _) in zip(marks, marks[1:]):
        clocked[tag] = clocked.get(tag, 0) + next_ns - ns
    print(f'samples in the call: {total}; outside it: {outside}; call {(end - start) / 1e9:.3f} s')
    print()
    print('| Phase | Marked time (s) | Share of call | Samples |')
    print('|---|--:|--:|--:|')
    for phase, ns in sorted(clocked.items(), key=lambda kv: -kv[1]):
        print(f'| {phase} | {ns / 1e9:.3f} | {100 * ns / (end - start):.1f}% | {phase_total[phase]} |')
    print()
    for phase, counter in sorted(by_phase.items(), key=lambda kv: -phase_total[kv[0]]):
        print(f'### {phase} ({100 * phase_total[phase] / total:.1f}% of samples)')
        print()
        print('| Mechanism or symbol | Share of phase | Share of call |')
        print('|---|--:|--:|')
        for name, count in counter.most_common(8):
            print(f'| {short(name)} | {100 * count / phase_total[phase]:.1f}% | {100 * count / total:.1f}% |')
        print()
    if '--json' in sys.argv:
        out = sys.argv[sys.argv.index('--json') + 1]
        with open(out, 'w') as handle:
            json.dump({'call_s': (end - start) / 1e9, 'samples': total,
                       'phases': {p: dict(c) for p, c in by_phase.items()},
                       'marked_ns': clocked}, handle, indent=1, sort_keys=True)


if __name__ == '__main__':
    main()
