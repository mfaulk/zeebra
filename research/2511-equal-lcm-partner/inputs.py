"""inputs.py DIR: Katsura-9..11 and Cyclic-7, 8 over 2^31 - 1 in the msolve input format."""
import sys, os
out = sys.argv[1]
P = 2147483647
def katsura(n):
    # variables x0..xn, n+1 eqs (Katsura-n)
    xs = [f"x{i}" for i in range(n + 1)]
    def x(i):
        i = abs(i)
        return xs[i] if i <= n else None
    eqs = ["+".join(f"2*{x(i)}" if i else x(0) for i in range(-n, n + 1) if x(i)) + "-1"]
    eqs = ["x0+" + "+".join(f"2*{xs[i]}" for i in range(1, n + 1)) + "-1"]
    for m in range(n):
        terms = []
        for i in range(-n, n + 1):
            a, b = x(i), x(m - i)
            if a and b:
                terms.append(f"{a}*{b}")
        eqs.append("+".join(terms) + f"-{xs[m]}")
    return xs, eqs
def cyclic(n):
    xs = [f"x{i}" for i in range(n)]
    eqs = []
    for k in range(1, n):
        eqs.append("+".join("*".join(xs[(i + j) % n] for j in range(k)) for i in range(n)))
    eqs.append("*".join(xs) + "-1")
    return xs, eqs
for name, (xs, eqs) in {**{f"katsura-{n}": katsura(n) for n in (9, 10, 11)}, **{f"cyclic-{n}": cyclic(n) for n in (7, 8)}}.items():
    with open(os.path.join(out, name + ".ms"), "w") as f:
        f.write(",".join(xs) + "\n" + str(P) + "\n" + ",\n".join(eqs) + "\n")
