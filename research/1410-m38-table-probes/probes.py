"""probes.py <dir>: #1410's study tables, re-taken on M38's main, from pown-*.line and p32-*.line.

Definitions follow research/1410-monomial-table-probes/probes.py, plus `source`: the source
term's entry that `intern_times` reads for its monomial and hash under id-backed terms (#1240)."""
import json
import os
import sys

d0 = sys.argv[1]
rows = ['katsura-12', 'mq-full-12-s0', 'gen-chandrasekhar-h-12']
KINDS = ('home', 'next', 'compare', 'insert', 'stamp', 'source')


def load(prefix, r):
    with open(os.path.join(d0, f'{prefix}-{r}@m31.line')) as f:
        return json.load(f)


print('| Row | Lookups | Hit | Slots/lookup | 1 / 2 / 3 / 4+ slots | Max | Compares/lookup | '
      'False compares | Repeat in batch | Source reads/lookup | Entries | Slots | Load | Entry B | '
      'Table KiB | Max exponent |')
print('|---|' + '---:|' * 15)
for r in rows:
    d = load('pown', r)
    L = d['lookups']
    lens = ' / '.join(f'{x / L:.3f}' for x in d['lengths'])
    kib = (d['entries'] * d['entry_bytes'] + d['slots'] * 8) / 1024
    print(f"| {r}@m31 | {L / 1e6:.1f} M | {d['hits'] / L:.4f} | {d['slots_read'] / L:.3f} | "
          f"{lens} | {d['max_length']} | {d['compares'] / L:.4f} | {d['false_compares']} | "
          f"{d['repeats_in_batch'] / d['interns']:.4f} | {d['sources'] / L:.4f} | {d['entries']} | "
          f"{d['slots']} | {d['entries'] / d['slots']:.3f} | {d['entry_bytes']} | {kib:.0f} | "
          f"{d['max_exponent']} |")
print()
print('| Row | Entry B | Cache | Home-slot miss | Compare miss | Source miss | Both missed per hit | '
      'Table misses per lookup |')
print('|---|---:|---|---:|---:|---:|---:|---:|')
for r in rows:
    for prefix in ('pown', 'p32'):
        d = load(prefix, r)
        t, L = d['touches'], d['lookups']
        for c, m in d['misses'].items():
            if c == '32MiB':
                continue
            tot = sum(m[k] for k in KINDS)
            print(f"| {r}@m31 | {d['entry_bytes']} | {c} | {m['home'] / t['home']:.3f} | "
                  f"{m['compare'] / t['compare']:.3f} | {m['source'] / max(t['source'], 1):.3f} | "
                  f"{m['hit_both_missed'] / d['hits']:.3f} | {tot / L:.3f} |")
