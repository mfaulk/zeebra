import collections, sys
t = collections.defaultdict(list)
for line in open(sys.argv[1]):
    p = line.split()
    if p[0] == 'MISMATCH': print(line.strip()); continue
    t[(p[0], p[1])].append(int(p[3]))
names = sorted({k[0] for k in t}, key=lambda s: (s.split('-')[0], s.split('-')[1], int(s.split('-')[2])))
print("| job | before ms | after ms | after/before |")
for n in names:
    b = min(t[(n,'before')]) / 1e6; a = min(t[(n,'after')]) / 1e6
    print(f"| {n} | {b:.2f} | {a:.2f} | {a/b:.3f} |")
