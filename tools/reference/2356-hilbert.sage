# Hilbert series, dimension, degree and Hilbert polynomial of a fixed list of ideals (#2356).
#
# Run:
#   sage tools/reference/2356-hilbert.sage > src/grobner/hilbert/invariants_reference.txt
#
# The test beside `src/grobner/hilbert/invariants.rs` replays every line: it computes a Gröbner
# basis of the same generators over the same field in Zeebra and compares what `HilbertSeries`
# reports. Last run with SageMath 10.10, which answers through libSingular 4.4.
#
# One line per field and ideal, fields separated by `|`:
#
#   field | kind | name | variables | generators | numerator | reduced | dim | degree | polynomial
#
# - `kind` is `graded` for a homogeneous ideal, read as it stands, or `affine` for an inhomogeneous
#   one, read through the homogenization of its degree-reverse-lexicographic basis in one more
#   variable. The series columns of an `affine` line are those of the homogenized ideal.
# - `numerator` is the numerator over `(1 - t)^n`, `n` the number of variables of the ring the
#   series is taken in, lowest degree first. `reduced` is the numerator after cancelling.
# - `dim` is `I.dimension()` of the ideal as given, `-1` for the unit ideal. For an `affine` line
#   the homogenized ideal has one more.
# - `degree` is Singular's `mult` of the ideal the series is taken of.
# - `polynomial` is `hilbert_polynomial()`'s coefficients, lowest degree first.

from sage.libs.singular.function import singular_function

FIELDS = [
    ("32003", GF(32003)),
    ("2", GF(2)),
    ("2^8", GF(2^8, "a")),
    ("13^4", GF(13^4, "a")),
    ("18446744069414584321", GF(2^64 - 2^32 + 1)),
    (
        "bn254",
        GF(21888242871839275222246405745257275088548364400416034343698204186575808495617),
    ),
]

NAMES = ["x", "y", "z", "w", "u", "v"]

CASES = [
    ("graded", "twisted-cubic", 4, ["x*z - y^2", "y*w - z^2", "x*w - y*z"]),
    ("graded", "fat-point-on-a-line", 2, ["x^2", "x*y"]),
    ("graded", "two-quadrics", 4, ["x^2 + y^2 + z^2 + w^2", "x*y + z*w"]),
    ("graded", "pure-powers", 3, ["x^2", "y^3", "z^2"]),
    ("graded", "plane-and-embedded-point", 3, ["x^2", "x*y", "x*z"]),
    ("graded", "cubic-curve", 3, ["x^3 + y^3 + z^3"]),
    # The second generator is the square of x + y + z, which is the first in characteristic 2.
    (
        "graded",
        "square-in-characteristic-2",
        3,
        ["x^2 + y^2 + z^2", "x^2 + y^2 + z^2 + 2*x*y + 2*x*z + 2*y*z"],
    ),
    # Loses terms in characteristic 13.
    ("graded", "thirteen", 3, ["13*x^2 + y*z", "x*y + 13*z^2", "13*x*z + 13*y^2 + z^2"]),
    # The 2x2 minors of a generic 2x3 matrix: the Segre threefold.
    ("graded", "segre", 6, ["x*v - y*u", "x*w - z*u", "y*w - z*v"]),
    ("affine", "twisted-cubic", 3, ["y - x^2", "z - x^3"]),
    ("affine", "six-points", 2, ["x^2 - y", "y^3 - 1"]),
    ("affine", "parabola", 2, ["x^2 + y + 1"]),
    ("affine", "line-and-point", 2, ["x*y", "x^2 - x"]),
    ("affine", "unit", 2, ["x", "x - 1"]),
    (
        "affine",
        "katsura-3",
        3,
        ["x + 2*y + 2*z - 1", "x^2 + 2*y^2 + 2*z^2 - x", "2*x*y + 2*y*z - y"],
    ),
    (
        "affine",
        "cyclic-4",
        4,
        [
            "x + y + z + w",
            "x*y + y*z + z*w + w*x",
            "x*y*z + y*z*w + z*w*x + w*x*y",
            "x*y*z*w - 1",
        ],
    ),
]

mult = singular_function("mult")


def integers(polynomial):
    return " ".join(str(c) for c in polynomial.list()) or "0"


def line(tag, field, kind, name, n, generators):
    ring = PolynomialRing(field, NAMES[:n], order="degrevlex")
    ideal = ring.ideal([ring(g) for g in generators])
    dimension = ideal.dimension()
    taken = ideal
    if kind == "affine":
        # Homogenizing the generators alone would give a smaller ideal: homogenize a basis under
        # a degree order.
        taken = ideal.groebner_basis()[0].homogenize().parent().ideal(
            [g.homogenize() for g in ideal.groebner_basis()]
        )
    series = taken.hilbert_series()
    # Sage writes the denominator as a power of t - 1; put it back as a power of 1 - t.
    sign = series.denominator()(0)
    reduced = series.numerator() * sign
    basis = taken.ring().ideal(taken.groebner_basis())
    degree = mult(basis, attributes={basis: {"isSB": 1}})
    polynomial = taken.hilbert_polynomial()
    return "|".join(
        [
            tag,
            kind,
            name,
            str(n),
            ", ".join(generators),
            integers(taken.hilbert_numerator()),
            integers(reduced),
            str(dimension),
            str(degree),
            integers(polynomial),
        ]
    )


for tag, field in FIELDS:
    for kind, name, n, generators in CASES:
        print(line(tag, field, kind, name, n, generators))
