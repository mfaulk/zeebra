import re, sys

# Generators' degree, term and density features from an msolve input file.
for path in sys.argv[1:]:
    lines = open(path).read().split("\n")
    variables = lines[0].split(",")
    gens = [g.strip() for g in "".join(lines[2:]).split(",") if g.strip()]
    appear, terms, degmax, per = set(), 0, 0, []
    for g in gens:
        ts = [t for t in re.split(r"(?<!\^)[+-]", g) if t.strip()]
        terms += len(ts)
        d = 0
        for t in ts:
            deg = 0
            for v in re.findall(r"(x\d+)(?:\^(\d+))?", t):
                appear.add(v[0])
                deg += int(v[1] or 1)
            d = max(d, deg)
        degmax = max(degmax, d)
        per.append((len(ts), d))
    v = len(appear)
    cap = len(gens) * (v + 2) * (v + 1) // 2
    print(path.split("/")[-1], "gens", len(gens), "vars", v, "maxdeg", degmax,
          "share %.3f" % (terms / cap), "min terms", min(p[0] for p in per),
          "deg<2 gens", sum(1 for p in per if p[1] < 2))
