"""probes.py <dir>: the study tables from p64-*.line and p32-*.line."""
import json, sys, os
d0 = sys.argv[1]
rows = ['katsura-12', 'mq-full-12-s0', 'gen-chandrasekhar-h-12']
print('| Row | Lookups | Hit | Slots/lookup | 1 / 2 / 3 / 4+ slots | Max | Compares/lookup | False compares | Repeat in batch | Entries | Slots | Load | Table KiB | Max exponent |')
print('|---|' + '---:|' * 13)
for r in rows:
    d = json.load(open(os.path.join(d0, f'p64-{r}.line')))
    L = d['lookups']
    lens = ' / '.join(f'{x / L:.3f}' for x in d['lengths'])
    kib = (d['entries'] * d['entry_bytes'] + d['slots'] * 8) / 1024
    print(f"| {r}@m31 | {L / 1e6:.1f} M | {d['hits'] / L:.4f} | {d['slots_read'] / L:.3f} | {lens} | {d['max_length']} | "
          f"{d['compares'] / L:.4f} | {d['false_compares']} | {d['repeats_in_batch'] / d['interns']:.4f} | {d['entries']} | "
          f"{d['slots']} | {d['entries'] / d['slots']:.3f} | {kib:.0f} | {d['max_exponent']} |")
print()
print('| Row | Entry bytes | Cache | Home-slot miss | Compare miss | Both missed per hit | Table misses per lookup |')
print('|---|---:|---|---:|---:|---:|---:|')
for r in rows:
    for e in (64, 32):
        d = json.load(open(os.path.join(d0, f'p{e}-{r}.line')))
        t, L = d['touches'], d['lookups']
        for c, m in d['misses'].items():
            if c == '32MiB':
                continue
            tot = sum(m[k] for k in ('home', 'next', 'compare', 'insert', 'stamp'))
            print(f"| {r}@m31 | {e} | {c} | {m['home'] / t['home']:.3f} | {m['compare'] / t['compare']:.3f} | "
                  f"{m['hit_both_missed'] / d['hits']:.3f} | {tot / L:.3f} |")
