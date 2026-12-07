#!/usr/bin/env python3
"""Renders the README's comparison charts from M40's committed records (#1561).

    tools/readme-charts.py --write    regenerate docs/charts/*.svg
    tools/readme-charts.py --check    exit 1 if a committed SVG differs from a fresh render

Each bar is a ratio of median call times, Zeebra over grobx's exact arm, at the same thread count
on both sides. Every row the read measured is charted, losing rows included. A new milestone
read replaces RECORDS, COMMIT and the PANELS' read names, then --write.
"""
import argparse
import gzip
import json
import math
import statistics
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RECORDS = ROOT / 'research/1657-m40-integration/records.jsonl.gz'
OUT = ROOT / 'docs/charts'
COMMIT = '420b39ee'
SOURCE = (f'Measured at {COMMIT} (M40), grobx 0.202.1, both built --release. '
          'Threadripper PRO 5995WX, median of 3 runs.')
COUNTS = (1, 8)
PANELS = (
    {'title': 'BabyBear (p = 15·2²⁷ + 1, 31-bit)', 'read': 'm40-i-confirm', 'field': 'babybear',
     'grobx': {1: 'grobx-exact', 8: 'grobx-exact-t8'}},
    {'title': '64-bit prime (p = 2⁶⁴ − 59)', 'read': 'm40-i-guard', 'field': 'w59',
     'grobx': {1: 'grobx-exact-t1', 8: 'grobx-exact-t8'}},
)
THEMES = {
    'light': {'surface': '#fcfcfb', 'ink': '#0b0b0b', 'ink2': '#52514e', 'muted': '#898781',
              'grid': '#e1e0d9', 'axis': '#c3c2b7', 'series': {1: '#2a78d6', 8: '#eb6834'}},
    'dark': {'surface': '#1a1a19', 'ink': '#f0efec', 'ink2': '#c3c2b7', 'muted': '#898781',
             'grid': '#2c2c2a', 'axis': '#383835', 'series': {1: '#3987e5', 8: '#d95926'}},
}
LO, HI = 1 / 8, 2  # axis domain, log scale
WIDTH, LABEL_W, RIGHT = 760, 190, 24
ROW_H, BAR_H = 22, 7


def load(path):
    with gzip.open(path, 'rt') as f:
        return [json.loads(line) for line in f]


def clean(r):
    return r['complete'] and not r['flagged'] and not r['session_void']


def ratios(records, panel):
    """{row: {count: median Zeebra seconds / median grobx exact seconds}}."""
    times = {}
    for r in records:
        if r['read'] != panel['read'] or r['field'] != panel['field'] or not clean(r):
            continue
        w = r['workers']
        if r['arm'] == 'zeebra-exact':
            side = 'z'
        elif r['arm'] == panel['grobx'].get(w):
            side = 'g'
        else:
            continue
        times.setdefault((r['row'], w, side), []).append(r['ns'])
    out = {}
    for (row, w, side) in times:
        if side == 'z' and w in COUNTS and (row, w, 'g') in times:
            z = statistics.median(times[(row, w, 'z')])
            g = statistics.median(times[(row, w, 'g')])
            out.setdefault(row, {})[w] = z / g
    return {row: out[row] for row in sorted(out)}


def x(v):
    span = WIDTH - LABEL_W - RIGHT
    v = min(max(v, LO), HI)
    return LABEL_W + span * (math.log2(v) - math.log2(LO)) / (math.log2(HI) - math.log2(LO))


def esc(s):
    return s.replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;')


def render(records, theme):
    t = THEMES[theme]
    body, y = [], 16
    body.append(f'<text x="0" y="{y}" class="h">Zeebra time ÷ grobx time, exact against exact. '
                'Below 1, Zeebra is faster.</text>')
    y += 22
    for w in COUNTS:  # legend
        lx = LABEL_W + (0 if w == 1 else 150)
        body.append(f'<rect x="{lx}" y="{y - 9}" width="12" height="{BAR_H + 3}" rx="2" '
                    f'fill="{t["series"][w]}"/>')
        body.append(f'<text x="{lx + 18}" y="{y}" class="s">{w} thread{"s" if w > 1 else ""} '
                    'each</text>')
    y += 14
    for panel in PANELS:
        rows = ratios(records, panel)
        y += 22
        body.append(f'<text x="0" y="{y}" class="p">{esc(panel["title"])}</text>')
        y += 10
        top = y
        for row, rs in rows.items():
            body.append(f'<text x="{LABEL_W - 8}" y="{y + ROW_H / 2 + 4}" text-anchor="end" '
                        f'class="s">{esc(row)}</text>')
            for i, w in enumerate(COUNTS):
                if w not in rs:
                    continue
                by = y + 3 + i * (BAR_H + 2)
                a, b = sorted((x(1), x(rs[w])))
                body.append(f'<rect x="{a:.1f}" y="{by}" width="{max(b - a, 1):.1f}" '
                            f'height="{BAR_H}" rx="2" fill="{t["series"][w]}">'
                            f'<title>{esc(row)}, {w} thread{"s" if w > 1 else ""}: '
                            f'{rs[w]:.2f}</title></rect>')
            y += ROW_H
        grid = []
        for v, label in ((0.125, '⅛'), (0.25, '¼'), (0.5, '½'), (1, '1'), (2, '2')):
            colour = t['axis'] if v == 1 else t['grid']
            grid.append(f'<line x1="{x(v):.1f}" y1="{top}" x2="{x(v):.1f}" y2="{y}" '
                        f'stroke="{colour}" stroke-width="{1.5 if v == 1 else 1}"/>')
            grid.append(f'<text x="{x(v):.1f}" y="{y + 14}" text-anchor="middle" '
                        f'class="m">{label}×</text>')
        body[len(body) - 3 * len(rows):len(body) - 3 * len(rows)] = grid
        y += 22
    y += 12
    body.append(f'<text x="0" y="{y}" class="m">{esc(SOURCE)}</text>')
    height = y + 10
    style = (f'.h{{font:600 14px sans-serif;fill:{t["ink"]}}}'
             f'.p{{font:600 13px sans-serif;fill:{t["ink"]}}}'
             f'.s{{font:12px sans-serif;fill:{t["ink2"]}}}'
             f'.m{{font:11px sans-serif;fill:{t["muted"]}}}')
    return (f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" height="{height}" '
            f'viewBox="-12 -4 {WIDTH + 24} {height + 8}" role="img" '
            'aria-label="Zeebra against grobx: ratio of call times per benchmark row">\n'
            f'<style>{style}</style>\n'
            f'<rect x="-12" y="-4" width="{WIDTH + 24}" height="{height + 8}" rx="6" '
            f'fill="{t["surface"]}"/>\n' + '\n'.join(body) + '\n</svg>\n')


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = ap.parse_args()
    records = load(RECORDS)
    stale = []
    for theme in THEMES:
        path = OUT / f'vs-grobx-{theme}.svg'
        svg = render(records, theme)
        if args.write:
            OUT.mkdir(parents=True, exist_ok=True)
            path.write_text(svg)
        elif not path.exists() or path.read_text() != svg:
            stale.append(path.relative_to(ROOT))
    if stale:
        print(f'stale: {", ".join(map(str, stale))}; run tools/readme-charts.py --write',
              file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
