import json, sys, statistics as st
S = sys.argv[1]
R = [json.loads(l) for l in open(f'{S}/runs.jsonl')]
med = lambda xs: st.median(xs) if xs else float('nan')
def sel(**k): return [r for r in R if all(r[a] == b for a, b in k.items())]
print('## call (ms), medians of 3')
print('| h | w | Zeebra plain | staged | grobx plain | grobx default | Z/plain | Z/default | route | digest |')
for h in sorted({r['height'] for r in R}):
    for w in (1, 8):
        z = [r['reply']['call_ns']/1e6 for r in sel(height=h, workers=w, arm='plain')]
        zs = [r['reply']['call_ns']/1e6 for r in sel(height=h, workers=w, arm='staged')]
        gp = [float(r['probe']['secs'])*1e3 for r in sel(height=h, workers=w, arm='grobx-plain')]
        gd = [float(r['probe']['secs'])*1e3 for r in sel(height=h, workers=w, arm='grobx-default')]
        rep = sel(height=h, workers=w, arm='plain')[0]['reply']
        digs = {r['reply']['basis_sha256'][:8] for r in sel(height=h) if r['arm'] in ('plain','staged')}
        print(f"| {h} | {w} | {med(z):.1f} | {med(zs):.1f} | {med(gp):.1f} | {med(gd):.1f} | {med(z)/med(gp):.2f} | {med(z)/med(gd):.2f} | {rep['route']} team {rep['team']} | {','.join(digs)} |")
print('\n## staged split (ms), medians')
keys_st = ['symbolic_ns','construction_ns','elimination_ns','forward_ns','backward_ns','extraction_ns','interreduction_ns','total_ns']
keys_rm = ['setup_ns','selection_ns','pairs_ns','criteria_ns','update_ns','other_ns','pairs_team_ns','setup_sort_ns']
print('| h | w | call | dispatch | ' + ' | '.join(k[:-3] for k in keys_st + keys_rm) + ' |')
for h in sorted({r['height'] for r in R}):
    for w in (1, 8):
        rs = [r['reply'] for r in sel(height=h, workers=w, arm='staged')]
        call = med([x['call_ns'] for x in rs])/1e6
        tot = med([x['stages']['total_ns'] for x in rs])/1e6
        vals = [med([x['stages'][k] for x in rs])/1e6 for k in keys_st] + [med([x['remainder_stages'][k] for x in rs])/1e6 for k in keys_rm]
        print(f"| {h} | {w} | {call:.1f} | {call-tot:.1f} | " + ' | '.join(f'{v:.1f}' for v in vals) + ' |')
print('\n## counters (1 worker)')
ck = ['batches','pairs_reduced','zero_rows','reducer_rows','total_columns','initial_nonzeros','final_nonzeros','row_operations','coefficient_products','backward_products','divisor_queries','divisor_scan_steps','monomials_enqueued','pair_updates','pairs_inserted','pair_candidates','pair_divisibility_tests','pair_prefiltered','gebauer_moller','inserted_terms','max_matrix_rows','max_matrix_columns','max_live_nonzeros']
hs = sorted({r['height'] for r in R})
print('| counter | ' + ' | '.join(f'h{h}' for h in hs) + ' |')
for k in ck:
    print(f'| {k} | ' + ' | '.join(str(sel(height=h, workers=1, arm="staged")[0]["reply"]["counters"].get(k)) for h in hs) + ' |')
print('\n## peak RSS (MB, /usr/bin/time, median)')
for h in hs:
    for w in (1, 8):
        f = lambda arm: med([r['max_rss'] for r in sel(height=h, workers=w, arm=arm)])/2**20
        route = med([r['max_rss'] for r in sel(height=h, arm='route')])/2**20
        print(f"h{h} w{w}: plain {f('plain'):.0f} route-only {route:.0f} grobx-plain {f('grobx-plain'):.0f} grobx-default {f('grobx-default'):.0f}")
