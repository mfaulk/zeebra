# Runs every call in the Sage column of docs/guide/rosetta.md (#2362), so the column is checked
# and not written from memory. Each check prints "ok" or "FAIL" with its row; the exit status is
# the number of failures.
#
#     sage tools/reference/2362-rosetta.sage
#
# Last run with SageMath 10.10.

from sage.matrix.berlekamp_massey import berlekamp_massey

failures = 0


def row(name, check):
    """Run one row's calls. `check` returns a truth value, or raises."""
    global failures
    try:
        result = check()
    except Exception as error:  # a call that does not exist is the failure being looked for
        result = False
        name = f"{name}: {type(error).__name__}: {error}"
    if result:
        print(f"ok    {name}")
    else:
        failures += 1
        print(f"FAIL  {name}")


def raises(call):
    try:
        call()
    except Exception:
        return True
    return False


# ---- Finite fields ----
F = GF(13)
a = F(5)
Rx = PolynomialRing(GF(2), "x")
x = Rx.gen()
K = GF(2^8, "a", modulus=x^8 + x^4 + x^3 + x + 1)
m13 = PolynomialRing(GF(13), "x").irreducible_element(4)
L = GF(13^4, "a", modulus=m13)
g = F.multiplicative_generator()

row("GF(p)", lambda: F.order() == 13 and GF(21888242871839275222246405745257275088548364400416034343698204186575808495617).order() > 2^253)
row("GF(2^k) with a modulus", lambda: K.order() == 256 and K.modulus() == x^8 + x^4 + x^3 + x + 1)
row("GF(p^k) with a modulus", lambda: L.order() == 13^4)
row("element from an integer, from text", lambda: F(5) == F("5"))
row("integer representative", lambda: ZZ(a) == 5)
row("order, characteristic", lambda: (F.order(), F.characteristic()) == (13, 13) and K.characteristic() == 2)
row("inverse, power", lambda: a^-1 == F(8) and a^12 == 1)
row("random element", lambda: F.random_element() in F)
row("all elements", lambda: len(list(F)) == 13)
row("multiplicative generator", lambda: g.multiplicative_order() == 12)
row("root of unity", lambda: F.zeta(6).multiplicative_order() == 6)
row("is_square, sqrt", lambda: F(3).is_square() and not F(2).is_square() and F(3).sqrt()^2 == 3)
row("frobenius", lambda: K.gen().frobenius() == K.gen()^2)
row("trace, norm", lambda: K.gen().trace() in GF(2) and K.gen().norm() in GF(2))
row("minpoly", lambda: K.gen().minpoly() == x^8 + x^4 + x^3 + x + 1)
row("multiplicative order", lambda: a.multiplicative_order() == 4)
row("degree over the prime field", lambda: K.degree() == 8 and K.gen().minpoly().degree() == 8)
row("is a generator", lambda: (K.gen() + 1).multiplicative_order() == K.order() - 1 and K.gen().multiplicative_order() == 51)
row("discrete log", lambda: g^(a.log(g)) == a)
row("nth root", lambda: F(8).nth_root(3)^3 == 8)
row("run-time GF(p^k)", lambda: GF(3^5).order() == 243)
row("factor an integer", lambda: list(factor(360)) == [(2, 3), (3, 2), (5, 1)])

# ---- Univariate polynomials ----
R.<x> = GF(13)[]
f = x^2 - 1
g2 = x^2 + 3*x + 2
h = x^3 + 2
points = [(F(1), f(1)), (F(2), f(2)), (F(3), f(3))]
fib = [F(v) for v in [0, 1, 1, 2, 3, 5, 8, 13]]

row("R.<x> = GF(13)[]", lambda: R.base_ring() == F and x.parent() is R)
row("from roots", lambda: prod(x - r for r in [F(1), F(12)]) == f)
row("degree, leading coefficient", lambda: (f.degree(), f.leading_coefficient()) == (2, 1))
row("evaluate", lambda: f(F(3)) == 8 and [f(p) for p in [1, 2, 3]] == [0, 3, 8])
row("arithmetic", lambda: (f + g2).degree() == 2 and (f * g2).degree() == 4 and (f^3).degree() == 6)
row("quo_rem", lambda: f.quo_rem(g2) == (f // g2, f % g2))
row("gcd, lcm", lambda: f.gcd(g2) == x + 1 and f.lcm(g2) * (x + 1) == f * g2)
row("xgcd", lambda: (lambda d, u, v: d == u*f + v*g2 and d == x + 1)(*f.xgcd(g2)))
row("resultant", lambda: f.resultant(g2) == 0)
row("compose", lambda: f(x + 1) == x^2 + 2*x)
row("f(g) mod h", lambda: f(g2) % x == 3)
row("power_mod", lambda: power_mod(x, 13, f) == x)
row("factor", lambda: len(g2.factor()) == 2)
row("roots", lambda: sorted(f.roots(multiplicities=False)) == [1, 12])
row("is_irreducible", lambda: (x^2 + 2).is_irreducible() and not f.is_irreducible())
row("lagrange_polynomial", lambda: R.lagrange_polynomial(points) == f)
row("berlekamp_massey", lambda: berlekamp_massey(fib) == x^2 - x - 1)
row("derivative", lambda: f.derivative() == 2*x)
row("discriminant", lambda: f.discriminant() == 4)
row("is_squarefree", lambda: g2.is_squarefree() and not (f^2).is_squarefree() and R(0).is_squarefree())
row("inverse_mod", lambda: (g2.inverse_mod(h) * g2) % h == 1 and raises(lambda: g2.inverse_mod(f)))
row("crt", lambda: crt([R(1), R(2)], [x, x + 1]) == 1 - x)
row("rational_reconstruction", lambda: (x^3 + x^2).rational_reconstruction(x^4, 2, 1) == (-x^2, x - 1))
# Sage returns the Euclidean row whether or not it is a fraction in lowest terms.
row("rational_reconstruction, not reduced", lambda: (x^3 + x^2).rational_reconstruction(x^4, 1, 2) == (0, x^2))
row("irreducible_element", lambda: R.irreducible_element(5).is_irreducible())
row("first_lexicographic", lambda: R.irreducible_element(5, algorithm="first_lexicographic") == x^5 + 4*x + 2)
row("ffnbirred", lambda: pari.ffnbirred(13, 5) == 74256)
row("primitive polynomial", lambda: R.irreducible_element(3, algorithm="primitive").is_primitive())
row("is_primitive", lambda: (x^2 + 2).is_irreducible() and not (x^2 + 2).is_primitive())
row("cyclotomic_polynomial", lambda: R.cyclotomic_polynomial(7) == sum(x^i for i in range(7)))
row("cyclotomic factor pattern", lambda: [(g.degree(), e) for g, e in R.cyclotomic_polynomial(7).factor()] == [(2, 1)] * 3)
row("conway_polynomial", lambda: conway_polynomial(13, 3) == x^3 + 2*x + 11)

# ---- Multivariate polynomials ----
R3.<x,y,z> = PolynomialRing(GF(32003), order="degrevlex")
f = x^2*y + 3*x*z + 2
shared = x + y

row("ring with degrevlex", lambda: R3.term_order().name() == "degrevlex")
row("lex, deglex", lambda: PolynomialRing(GF(32003), "x, y, z", order="lex").term_order().name() == "lex" and PolynomialRing(GF(32003), "x, y, z", order="deglex").term_order().name() == "deglex")
row("weighted order", lambda: PolynomialRing(GF(32003), "x, y, z", order=TermOrder("wdegrevlex", (1, 2, 4))).ngens() == 3)
row("block order", lambda: PolynomialRing(GF(32003), "x, y, z", order=TermOrder("lex", 1) + TermOrder("degrevlex", 2)).ngens() == 3)
row("degree", lambda: (f.degree(), f.degree(x)) == (3, 2))
row("evaluate", lambda: f(1, 2, 3) == 13)
row("subs", lambda: f.subs(z=0) == x^2*y + 2)
row("substitute polynomials", lambda: (x*y)(x + y, x - y, z) == x^2 - y^2)
row("derivative", lambda: f.derivative(x) == 2*x*y + 3*z)
row("lm, lc, lt", lambda: (f.lm(), f.lc(), f.lt()) == (x^2*y, 1, x^2*y))
row("terms", lambda: len(list(f)) == 3)
row("gcd", lambda: ((x - z)*shared).gcd((y*z + 1)*shared) == shared)
row("exact division", lambda: ((x - z)*shared) // shared == x - z)
row("content in a variable", lambda: (x*y^2 + x).polynomial(y).content_ideal().gen(0) == x)
# No row for a multivariate squarefree decomposition: `squarefree_part` raises AttributeError.
row("factor", lambda: len(((x - z)*shared).factor()) == 2)
row("reduce by a list", lambda: (x^2*y + y).reduce([x*y - 1]) == x + y)
row("names at run time", lambda: PolynomialRing(GF(7), ["a", "b"]).ngens() == 2)

# ---- Linear algebra ----
F541 = GF(541)
A = matrix(F541, [[1, 2], [3, 4]])
B = matrix(F541, [[1, 2, 0, 3], [0, 0, 1, 4], [1, 2, 1, 7]])
b = vector(F541, [3, 4, 7])

row("matrix", lambda: A.dimensions() == (2, 2) and A[1, 0] == 3)
row("zero, identity", lambda: zero_matrix(F541, 2, 3).rank() == 0 and identity_matrix(F541, 2) == A * A.inverse())
row("product, power", lambda: A * A == A^2)
row("transpose", lambda: A.transpose()[0, 1] == 3)
row("augment, stack", lambda: A.augment(A).dimensions() == (2, 4) and A.stack(A).dimensions() == (4, 2))
row("rank, det, inverse", lambda: A.rank() == 2 and A.det() == -2 and A.inverse() == A^-1)
row("echelon_form, rref", lambda: A.echelon_form() == identity_matrix(F541, 2) and A.rref() == A.echelon_form())
row("pivots", lambda: B.pivots() == (0, 2))
row("row_space, column_space", lambda: B.row_space().basis_matrix() == matrix(F541, [[1, 2, 0, 3], [0, 0, 1, 4]]) and B.column_space().basis_matrix() == matrix(F541, [[1, 0, 1], [0, 1, 1]]))
row("right_kernel", lambda: B.right_kernel().basis_matrix() == B.right_kernel_matrix() and (B * B.right_kernel_matrix().transpose()).is_zero())
row("left_kernel, kernel", lambda: B.left_kernel() == B.kernel() and B.left_kernel().basis_matrix() == matrix(F541, [[1, 1, 540]]))
row("solve_right", lambda: B * B.solve_right(b) == b)
row("LU", lambda: (lambda P, L, U: P * L * U == A)(*A.LU()))
D = diagonal_matrix(F541, [2, 2, 5])
row("charpoly, minpoly", lambda: A.charpoly().list() == [539, 536, 1] and A.minpoly() == A.charpoly() and D.minpoly().list() == [10, 534, 1])
row("eigenvalues in the field", lambda: A.eigenvalues(extend=False) == [] and sorted(set(D.eigenvalues(extend=False))) == [2, 5])
row("is_diagonalizable", lambda: D.is_diagonalizable() and not A.is_diagonalizable())
row("rational_form", lambda: D.rational_form() == matrix(F541, [[2, 0, 0], [0, 0, 531], [0, 1, 7]]))
row("rational_form invariants", lambda: D.rational_form(format="invariants") == [[539, 1], [10, 534, 1]])
row("is_similar", lambda: D.is_similar(D.rational_form()) and not D.is_similar(diagonal_matrix(F541, [2, 5, 5])))
row("sparse matrix", lambda: matrix(F541, 2, 3, sparse=True).is_sparse())

# ---- Ideals ----
R2 = PolynomialRing(GF(32003), "x, y", order="degrevlex")
x, y = R2.gens()
I = R2.ideal([x^2 - y, y^3 - 1])
G = I.groebner_basis()
point = R2.ideal([x, y])
line = R2.ideal([x])
mixed = R2.ideal([x*y, x^2 - x])
squares = R2.ideal([x^2, y^2])

row("groebner_basis", lambda: len(G) == 2)
row("toy buchberger", lambda: R2.ideal(I.groebner_basis("toy:buchberger2")) == I)
row("basis_is_groebner", lambda: Ideal(G).basis_is_groebner())
row("transformed_basis fglm", lambda: len(I.transformed_basis("fglm")) >= 1)
row("reduce", lambda: (x^6 - 1).reduce(G) == 0 and I.reduce(x^6 - 1) == 0)
row("membership", lambda: x^6 - 1 in I and x - 1 not in I)
row("radical membership", lambda: x + y in squares.radical())
row("inclusion, equality", lambda: line <= point and point == R2.ideal([x + y, x - y]))
row("is_one", lambda: not I.is_one() and R2.ideal([x, x - 1]).is_one())
row("sum, product, power", lambda: point + line == point and point * line == R2.ideal([x^2, x*y]) and point^2 == R2.ideal([x^2, x*y, y^2]))
row("intersection", lambda: point.intersection(line) == line)
row("quotient", lambda: mixed.quotient(R2.ideal(x)) == R2.ideal([x - 1, y]))
row("saturation", lambda: mixed.saturation(R2.ideal(x))[0] == R2.ideal([x - 1, y]))
row("elimination_ideal", lambda: I.elimination_ideal([x]) == R2.ideal([y^3 - 1]))
row("dimension", lambda: I.dimension() == 0 and line.dimension() == 1)
row("vector_space_dimension", lambda: I.vector_space_dimension() == 6)
row("normal_basis", lambda: len(I.normal_basis()) == 6)
row("quotient ring", lambda: R2.quotient(I).gen(0)^6 == 1)
row("hilbert_series", lambda: squares.hilbert_series() == (lambda t: 1 + 2*t + t^2)(squares.hilbert_series().parent().gen()))
row("hilbert_polynomial", lambda: line.homogenize().hilbert_polynomial().degree() <= 1)
row("radical", lambda: squares.radical() == point)
row("is radical", lambda: squares.radical() != squares and I.radical() == I)
row("primary_decomposition", lambda: len(mixed.primary_decomposition()) == 2)
row("primary decomposition, zero-dimensional", lambda: len(I.primary_decomposition()) == 4 and [(Q.vector_space_dimension(), P == point) for Q, P in squares.complete_primary_decomposition()] == [(4, True)])
row("minimal_associated_primes", lambda: len(I.minimal_associated_primes()) == 4)
row("syzygy_module", lambda: I.syzygy_module().nrows() >= 1)
row("lift", lambda: (lambda c: c[0]*(x^2 - y) + c[1]*(y^3 - 1) == x^6 - 1)((x^6 - 1).lift(I)))

# ---- Solving ----
Rs = PolynomialRing(GF(2147483647), "x, y", order="degrevlex")
x, y = Rs.gens()
S = Rs.ideal([x^2 - 4, y - x])
Rb = PolynomialRing(GF(2), "x, y")
xb, yb = Rb.gens()


row("variety", lambda: len(S.variety()) == 2 and S.variety()[0][x] in GF(2147483647))
row("no point over the base field", lambda: Rs.ideal([x^2 + 1, y]).variety() == [])
row("variety of a curve raises", lambda: raises(lambda: Rs.ideal([x*y - 1]).variety()))
row("FieldIdeal", lambda: len((Rb.ideal([xb*yb]) + sage.rings.ideal.FieldIdeal(Rb)).variety()) == 3)
row("eliminant", lambda: S.elimination_ideal([x]).gens()[0] == y^2 - 4)
# Sage refuses a multivariate resultant above characteristic 2^29, so this row is over GF(32003).
row("bivariate resultant", lambda: (lambda x, y: (y^2 - 4).resultant(y - x, y) == x^2 - 4)(*R2.gens()))
row("variety over an extension", lambda: len(Rs.ideal([x^2 + 1, y]).variety(GF(2147483647^2))) == 2)

# ---- Codes ----
Fc = GF(17)
C = codes.GeneralizedReedSolomonCode(Fc.list()[1:17], 10)
msg = vector(Fc, range(1, 11))
word = C.encode(msg)
received = copy(word)
received[2] += 9
received[7] += 3

row("GeneralizedReedSolomonCode", lambda: (C.length(), C.dimension(), C.minimum_distance()) == (16, 10, 7))
row("encode", lambda: word in C)
row("decode_to_code, decode_to_message", lambda: C.decode_to_code(received) == word and C.decode_to_message(received) == msg)
row("ErrorErasure decoder", lambda: C.decoder("ErrorErasure") is not None)
row("syndrome, membership", lambda: C.syndrome(word).is_zero() and received not in C)
row("LinearCode", lambda: codes.LinearCode(C.generator_matrix()).dimension() == 10)

# The [5, 2] binary code and the BCH code of the page's second codes block.
Gl = matrix(GF(2), [[1, 0, 1, 1, 0], [0, 1, 0, 1, 1]])
L = codes.LinearCode(Gl)
row("generator, parity check, dual", lambda: (L.generator_matrix() * L.parity_check_matrix().transpose()).is_zero() and L.dual_code().dimension() == 3)
row("from_parity_check_matrix", lambda: codes.from_parity_check_matrix(L.parity_check_matrix()) == L)
row("systematic_generator_matrix, standard_form", lambda: L.systematic_generator_matrix() == Gl and L.standard_form()[0].generator_matrix() == Gl)
row("linear code minimum_distance", lambda: L.minimum_distance() == 3)
row("weight_distribution", lambda: L.weight_distribution() == [1, 0, 0, 2, 1, 0])
row("Syndrome decoder", lambda: (lambda w: L.decoder("Syndrome").decode_to_code(w + vector(GF(2), [0, 0, 0, 0, 1])) == w)(vector(GF(2), [1, 1]) * Gl))
row("covering radius", lambda: L.decoder("Syndrome").maximum_error_weight() == 2)
row("HammingCode, its dual, a repetition code", lambda: (codes.HammingCode(GF(2), 3).dimension(), codes.HammingCode(GF(2), 3).dual_code().dimension(), codes.LinearCode(ones_matrix(GF(2), 1, 5)).minimum_distance()) == (4, 3, 5))
row("CyclicCode", lambda: (lambda x: codes.CyclicCode(generator_pol=x^3 + x + 1, length=7).dimension() == 4)(polygen(GF(2))))
F16 = GF(16, "a", modulus=polygen(GF(2))^4 + polygen(GF(2)) + 1)
B = codes.BCHCode(GF(2), 15, 5, offset=1, primitive_root=F16.gen())
row("BCHCode", lambda: (B.length(), B.dimension()) == (15, 7))
row("BCH decode_to_code", lambda: (lambda w, e: B.decode_to_code(w + e) == w)(vector(GF(2), [1, 0, 1, 1, 0, 0, 1]) * B.generator_matrix(), vector(GF(2), [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])))

# ---- Not planned ----
row("characteristic 0", lambda: PolynomialRing(QQ, "x, y, z").characteristic() == 0)
row("EllipticCurve", lambda: EllipticCurve(GF(13), [1, 1]).order() > 0)
row("positive-dimensional primary decomposition", lambda: len(R2.ideal([x*y]).primary_decomposition()) == 2)

print(f"{failures} failure(s)")
sys.exit(int(failures))
