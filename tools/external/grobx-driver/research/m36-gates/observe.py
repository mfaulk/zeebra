#!/usr/bin/env python3
"""#1332: check a grobx driver reply against its arm by what the run reports, not the flags asked.

`observed(arm, reply)` is None when the reply is what the arm claims, else the reason it is not.
It reads the call report's `run` lines, whose mode grobx names from the predicates its reduction
decides by, and the gated build's draw count. Apply it to complete replies only.
"""

RANDOM_MODES = ('combinations', 'tests', 'sketches')
GATED, PLAIN = 'grobx-gated', 'grobx-plain'
STOCK = ('grobx', 'grobx-certified', PLAIN)


def run_lines(report):
    """Each `run` line of a call report as {key: value}."""
    out = []
    for line in (report or '').splitlines():
        words = line.split()
        if len(words) > 1 and words[1] == 'run':
            out.append(dict(w.split('=', 1) for w in words[2:] if '=' in w))
    return out


def observed(arm, reply):
    runs = run_lines(reply.get('report'))
    if not runs:
        return 'no run line in the report'
    modified = reply.get('configuration') == 'modified'
    if arm == GATED:
        gates = reply.get('research_gates') or {}
        if not modified:
            return 'not the modified build'
        if gates.get('random_tests') is not False:
            return 'random tests not closed'
        if gates.get('draws') != 0:
            return f'{gates.get("draws")} random draws'
        random = [r.get('reduce') for r in runs if r.get('reduce') in RANDOM_MODES]
        if random:
            return f'run took {random[0]}'
        return None
    if arm in STOCK and (modified or 'research_gates' in reply):
        return 'a modified build on a stock arm'
    if arm == PLAIN and any((r.get('engine'), r.get('engine-by')) != ('plain', 'signatures-off') for r in runs):
        return 'a run that is not plain-only'
    return None
