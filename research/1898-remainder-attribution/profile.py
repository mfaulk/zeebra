#!/usr/bin/env python3
"""The calling thread's symbols from a `perf script -F pid,tid,ip,sym` stream on stdin.

    perf script -i perf.data -F pid,tid,ip,sym | profile.py [TOP]

Prints the calling thread's share of the process's samples, then its TOP symbols (default 25)
as a share of the process and of the calling thread. The calling thread is the one whose tid is
the pid. Generic parameters and hashes are cut from a symbol so that one function is one line.
"""
from collections import Counter
import re
import sys


def short(symbol):
    symbol = re.sub(r'::h[0-9a-f]{16}$', '', symbol)
    # Innermost brackets first: generic arguments go, a qualified self type `<T as Trait>` or
    # `<T>` keeps its type.
    while True:
        found = re.search(r'<([^<>]*)>', symbol)
        if not found:
            break
        before = symbol[found.start() - 1] if found.start() else ' '
        if before.isalnum() or before in '_:':
            keep = ''
        else:
            keep = found.group(1).split(' as ')[0]
        symbol = symbol[:found.start()] + keep + symbol[found.end():]
    symbol = symbol.replace('zeebra::grobner::sigf4::', '').replace('zeebra::', '')
    return symbol.strip() or '[unknown]'


def main():
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 25
    total, calling = 0, Counter()
    for line in sys.stdin:
        parts = line.split(None, 2)
        if len(parts) < 2 or '/' not in parts[0]:
            continue
        pid, tid = parts[0].split('/')
        total += 1
        if pid == tid:
            rest = parts[2].strip() if len(parts) > 2 else ''
            calling[short(rest)] += 1
    mine = sum(calling.values())
    if not total:
        raise SystemExit('no samples')
    print(f'samples {total}, calling thread {mine} ({100 * mine / total:.1f}% of the process)')
    print('| Symbol | of the process | of the calling thread |')
    print('|---|--:|--:|')
    for symbol, count in calling.most_common(top):
        print(f'| `{symbol}` | {100 * count / total:.2f}% | {100 * count / mine:.1f}% |')


if __name__ == '__main__':
    main()
