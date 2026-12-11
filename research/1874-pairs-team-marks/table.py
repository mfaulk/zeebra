"""table.py records.jsonl: medians per row and arm, and the counts each arm shares with `off`."""
import json
import statistics
import sys

COUNTS = ('batches', 'pairs_created', 'pairs_singular', 'rejected_product', 'rejected_koszul',
          'rejected_zero_row', 'rejected_rewrite', 'rejected_duplicate', 'targets', 'reducer_rows',
          'reductions_to_zero', 'signature_basis_elements', 'elements_added')
ARMS = ('off', 'base-on', 'on16', 'on32', 'on64', 'on128')

recs = [json.loads(line) for line in open(sys.argv[1])]
rows = []
for r in recs:
    if r['id'] not in rows:
        rows.append(r['id'])


def key(r):
    c = r['reply']['counters']
    return (r['reply']['basis_sha256'],) + tuple(c[k] for k in COUNTS)


bad = [r for r in recs if r['rc'] != 0 or not isinstance(r['reply'], dict)
       or r['reply'].get('status') != 'complete']
print(f'{len(recs)} attempts, {len(bad)} failed')
for row in rows:
    mine = [r for r in recs if r['id'] == row and r not in bad]
    off = [key(r) for r in mine if r['label'] == 'off']
    print(f'\n### {row}\n')
    print('| Arm | n | call s | bookkeeping s | insertion s | call ÷ off | bookkeeping ÷ off | blocks | peak RSS GiB | counts = off |')
    print('|---|--:|--:|--:|--:|--:|--:|--:|--:|---|')
    base = None
    for arm in ARMS:
        a = [r for r in mine if r['label'] == arm]
        if not a:
            continue
        call = statistics.median(r['reply']['call_ns'] for r in a) / 1e9
        book = statistics.median(r['reply']['counters']['bookkeeping_ns'] for r in a) / 1e9
        ins = statistics.median(r['reply']['counters']['bookkeeping_ns']
                                - r['reply']['counters']['bookkeeping_select_ns'] for r in a) / 1e9
        rss = max(r['rss_bytes'] for r in a) / 2**30
        blocks = sorted({r['reply']['counters']['pairs_team_blocks'] for r in a})
        same = all(key(r) == off[0] for r in a) and len(set(off)) == 1
        if arm == 'off':
            base = (call, book)
        print(f'| `{arm}` | {len(a)} | {call:.2f} | {book:.2f} | {ins:.2f} | {call / base[0]:.3f} | '
              f'{book / base[1]:.3f} | {",".join(map(str, blocks))} | {rss:.2f} | {"yes" if same else "NO"} |')
    if off:
        c = dict(zip(('basis',) + COUNTS, off[0]))
        print(f"\nrejected_koszul {c['rejected_koszul']:,}, rejected_zero_row {c['rejected_zero_row']:,}, "
              f"pairs_created {c['pairs_created']:,}")
