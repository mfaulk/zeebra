"""#1569: self samples by function inside the subtree of frames matching ROOT, from a macOS `sample`
file.

    python3 subtree.py FILE ROOT [TOTALROOT]
"""
import re
import sys
from collections import defaultdict

path, root = sys.argv[1], sys.argv[2]
total_root = sys.argv[3] if len(sys.argv) > 3 else 'sigf4::engine::run_as'
line_re = re.compile(r'^([\s+!:|]*)(\d+) (.+?)  \(in ')

nodes = []  # (depth, count, name)
in_tree = False
for line in open(path):
    if line.startswith('Call graph:'):
        in_tree = True
        continue
    if not in_tree:
        continue
    if line.startswith('Total number in stack') or line.startswith('Sort by top'):
        break
    m = line_re.match(line)
    if not m:
        continue
    depth = len(m.group(1))
    name = re.sub(r'::h[0-9a-f]{16}$', '', m.group(3))
    nodes.append((depth, int(m.group(2)), name))


def short(name):
    name = name.replace('$LT$', '<').replace('$GT$', '>').replace('$C$', ',').replace('$u20$', ' ')
    return name[-90:]


selfs = defaultdict(int)
root_total = 0
call_total = 0
stack = []  # (depth, inside_root)
for i, (depth, count, name) in enumerate(nodes):
    while stack and stack[-1][0] >= depth:
        stack.pop()
    inside = bool(stack and stack[-1][1])
    is_root = root in name and not inside
    if is_root:
        root_total += count
    if total_root in name and not any(s[2] for s in stack):
        call_total += count
    # children counts
    child_sum = 0
    for d2, c2, _ in nodes[i + 1:]:
        if d2 <= depth:
            break
    j = i + 1
    while j < len(nodes) and nodes[j][0] > depth:
        # direct children: next deeper level
        child_depth = nodes[i + 1][0] if i + 1 < len(nodes) else None
        if nodes[j][0] == child_depth:
            child_sum += nodes[j][1]
        j += 1
    if inside or is_root:
        selfs[short(name)] += count - child_sum
    stack.append((depth, inside or is_root, total_root in name))

print(f'{root}: {root_total} samples; {total_root}: {call_total} samples '
      f'({100 * root_total / max(call_total, 1):.1f}% of the call)')
for name, c in sorted(selfs.items(), key=lambda kv: -kv[1])[:14]:
    if c > 0:
        print(f'  {c:6d} {100 * c / max(root_total, 1):5.1f}%  {name}')
