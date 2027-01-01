import re, sys, collections
lines = open(sys.argv[1]).read().split('Call graph:')[1].split('Total number in stack')[0].splitlines()
pat = re.compile(r'^([\s+!:|]*?)(\d+) (\S+)')
nodes = []
for l in lines:
    m = pat.match(l)
    if not m: continue
    depth = len(m.group(1)); n = int(m.group(2)); name = re.sub(r'::h[0-9a-f]{16}$', '', m.group(3))
    nodes.append((depth, n, name))
def children(target, maxshow=14):
    agg = collections.Counter(); total = 0
    for i, (d, n, name) in enumerate(nodes):
        if target in name:
            # skip if an ancestor also matches (avoid double count): check stack
            total += n
            for d2, n2, name2 in nodes[i+1:]:
                if d2 <= d: break
                # direct children: the first depth greater than d
                pass
            # direct children
            cd = None
            for d2, n2, name2 in nodes[i+1:]:
                if d2 <= d: break
                if cd is None: cd = d2
                if d2 == cd: agg[name2] += n2
    print(f'== {target}: {total}')
    for k, v in agg.most_common(maxshow): print(f'   {v:6d} {k[:150]}')
for t in sys.argv[2:]: children(t)
