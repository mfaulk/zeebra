"""count_table.py RECORDS.jsonl...: the compaction count as a Markdown table (medians).

A record's `count` is the fourteen counters of the measuring commit, in its order: `end_round`
ns, its ns in buckets that held a mark, buckets compacted, entries passed, entries removed,
rounds; then ns, calls, entries passed and entries removed of `admit`'s compaction inside a
round, and the same four outside one.
"""
import collections
import json
import statistics
import sys

cells = collections.defaultdict(list)
for path in sys.argv[1:]:
    for line in open(path):
        r = json.loads(line)
        reply = r['reply']
        if r['rc'] != 0 or not isinstance(reply, dict) or reply.get('status') != 'complete':
            print('bad', r['id'], r['label'], r['workers'], r['rc'], str(reply)[:200], file=sys.stderr)
            continue
        cells[(r['id'], r['workers'], r['label'])].append(r)

print('| Row | Workers | Team | n | Call s | `pairs` + `criteria` s | of it on the team s | '
      '`update` s | `end_round` ms | buckets / passed / removed | in-round `admit` ms | '
      'calls / passed / removed | Both ÷ pair loop | outside-round `admit` ms | '
      'calls / passed / removed | ÷ call | `elimination_settle` s |')
print('|---|--:|---|--:|--:|--:|--:|--:|--:|---|--:|---|--:|--:|---|--:|--:|')
for (rid, workers, label), rs in sorted(cells.items()):
    m = lambda f: statistics.median(f(r) for r in rs)
    st = lambda k: m(lambda r: r['reply']['remainder_stages'][k]) / 1e9
    c = lambda i: m(lambda r: r['count'][i])
    call = m(lambda r: r['reply']['call_ns']) / 1e9
    loop = st('pairs_ns') + st('criteria_ns')
    digests = {r['reply']['basis_sha256'] for r in rs}
    assert len(digests) == 1, (rid, digests)
    inside = (c(0) + c(6)) / 1e9
    print(f"| `{rid}` | {workers} | {label} | {len(rs)} | {call:.2f} | {loop:.3f} | "
          f"{st('pairs_team_ns'):.3f} | {st('update_ns'):.3f} | {c(0) / 1e6:.2f} | "
          f"{c(2):.0f} / {c(3):.0f} / {c(4):.0f} | {c(6) / 1e6:.2f} | "
          f"{c(7):.0f} / {c(8):.0f} / {c(9):.0f} | {inside / loop:.4f} | {c(10) / 1e6:.1f} | "
          f"{c(11):.0f} / {c(12):.0f} / {c(13):.0f} | {c(10) / 1e9 / call:.4f} | "
          f"{st('elimination_settle_ns'):.3f} |")
