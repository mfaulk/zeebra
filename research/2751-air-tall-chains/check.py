"""#2751: frozen predictions against the height 5-8 probes. python3 check.py <scratch>"""
import json, sys, re, statistics as st
S = sys.argv[1]
P = json.load(open(f'{S}/predictions.frozen.json'))
M = [json.loads(l) for l in open(f'{S}/mem.jsonl')]
R = [json.loads(l) for l in open(f'{S}/runs.jsonl')]
def g(h, w, e):
    f = f'{S}/grobx/h{h}-e{e}-w{w}.txt' if h > 4 else f'{S}/grobx/h{h}-e{e}-r1.txt'
    if h <= 4:
        xs = [float(r['probe']['secs']) for r in R if r['height']==h and r['workers']==w and r['arm']==('grobx-plain' if e==0 else 'grobx-default')]
        return st.median(xs)
    return float(re.search(r'secs=([0-9.]+)', open(f).read().splitlines()[-1]).group(1))
print('| h | w | predicted call (s) | probe call (s) | probe ÷ predicted | batches pred/probe | columns pred/probe | input GB pred/probe | call increment MB pred/probe | grobx plain (s) | grobx default (s) | Zeebra ÷ default |')
for h in range(1, 9):
    for w in (1, 8):
        ms = [m for m in M if m['height']==h and m['workers']==w]
        call = st.median([m['call_ns'] for m in ms])/1e9
        inp = st.median([m['footprint_before'] for m in ms])/1e9
        inc = st.median([m['footprint_peak']-m['footprint_before'] for m in ms])/1e6
        m0 = ms[0]
        if h >= 5:
            k = str(h)
            pc = P[f'call_ms_w{w}'][k]/1e3
            row = f"| {h} | {w} | {pc:.2f} | {call:.2f} | {call/pc:.3f} | {P['batches']['pred'][k]}/{m0['batches']} | {P['total_columns']['pred'][k]}/{m0['total_columns']} | {P['input_footprint_gb'][k]:.2f}/{inp:.2f} | {P['call_increment_mb'][k]}/{inc:.0f} |"
        else:
            row = f"| {h} | {w} | fit | {call:.2f} | | fit/{m0['batches']} | fit/{m0['total_columns']} | fit/{inp:.2f} | fit/{inc:.0f} |"
        gp, gd = g(h, w, 0), g(h, w, 1)
        print(row + f" {gp:.2f} | {gd:.2f} | {call/gd:.2f} |")
wall = {h: st.median([r['wall_s'] for r in R if r['height']==h and r['arm']=='plain']) for h in range(1,5)}
print('m34_matrix attempt wall (s, plain, incl. catalog parse):', wall)
print('pair_candidates probe vs pred:', {m['height']: (m['pair_candidates'], P['pair_candidates']['pred'].get(str(m['height']))) for m in M if m['workers']==1 and m['height']>=5})
print('initial_nonzeros probe vs pred:', {m['height']: (m['initial_nonzeros'], P['initial_nonzeros']['pred'].get(str(m['height']))) for m in M if m['workers']==1 and m['height']>=5})
