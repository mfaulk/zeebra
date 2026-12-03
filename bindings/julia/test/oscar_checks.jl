# The interface against Oscar's own answers. Needs a `zeebra` binary and an environment that holds
# Oscar, JSON and this package:
#
#     ZEEBRA=target/release/zeebra julia --project=<env> bindings/julia/test/oscar_checks.jl

using Oscar
using Test
import JSON
import Zeebra

const M31 = 2^31 - 1
const BN254 =
    ZZ(21888242871839275222246405745257275088548364400416034343698204186575808495617)
const CATALOG = joinpath(@__DIR__, "../../../research/m34-public-corpus/catalog.json")
# Records above this size, as JSON text, are left out, to keep the run short.
const MAX_RECORD = 4_000
# 15 variables, which the binary does not serve, and a row past the matrix column cap (#1134).
const UNSERVED = ["sd-robot-rr@p31", "sd-ellipsoid-m2@p31"]

"Both are the reduced basis, which is unique up to order."
function agrees(I, ordering, name)
    ours = Zeebra.groebner_basis(I; ordering = name, time_limit = 60)
    theirs = groebner_basis(I; ordering, complete_reduction = true)
    monic = [inv(leading_coefficient(f; ordering)) * f for f in theirs]
    return length(ours) == length(monic) && Set(ours) == Set(monic)
end

"The public-corpus system of a record, its coefficients read as integers near zero, over GF(p)."
function corpus_ideal(record, p)
    width = length(record["equations"][1][1]["exponents"])
    q = parse(BigInt, record["field"]["characteristic"])
    R, _ = polynomial_ring(GF(p), width)
    polynomials = map(record["equations"]) do equation
        context = MPolyBuildCtx(R)
        for term in equation
            c = parse(BigInt, only(term["coefficient"]))
            push_term!(context, base_ring(R)(c > q ÷ 2 ? c - q : c), Int.(term["exponents"]))
        end
        finish(context)
    end
    return ideal(R, polynomials)
end

@testset "public corpus at GF($p)" for p in (32003, M31)
    records = filter(JSON.parsefile(CATALOG)) do record
        record["field"]["characteristic"] == string(M31) &&
            record["id"] ∉ UNSERVED &&
            length(JSON.json(record)) < MAX_RECORD
    end
    @test length(records) >= 30
    for record in records
        I = corpus_ideal(record, p)
        @test agrees(I, degrevlex(base_ring(I)), :degrevlex)
    end
end

@testset "coefficient types" begin
    # `GF` gives Nemo's generic finite field; `Native.GF` the word-size and the wide prime fields.
    for F in (GF(M31), Native.GF(32003), Native.GF(ZZ(32003)), GF(BN254), Native.GF(BN254))
        R, (a, b, c, d) = polynomial_ring(F, ["a", "b", "c", "d"])
        I = ideal(R, [a^2 + b * c - 3, b^2 - a * d + 1, c^2 + a * b - 2 * a + 5, d - a * b])
        basis = Zeebra.groebner_basis(I)
        @test all(f -> parent(f) === R, basis)
        @test ideal(R, basis) == I
    end
end

@testset "lex, points and the eliminant" begin
    R, (x, y) = polynomial_ring(GF(32003), ["x0_1", "y"])
    I = ideal(R, [x^2 - 4, y - x - 1])
    @test agrees(I, lex(R), :lex)
    F = base_ring(R)
    @test Set(Zeebra.solutions(I)) == Set([[F(2), F(3)], [F(-2), F(-1)]])
    @test Zeebra.eliminant(I) == (y - 3) * (y + 1)
    @test isempty(Zeebra.solutions(ideal(R, [one(R)])))
    @test Zeebra.groebner_basis(ideal(R, [one(R)])) == [one(R)]
    @test Zeebra.groebner_basis(ideal(R, [zero(R)])) == [zero(R)]
end

@testset "refusals" begin
    for F in (QQ, GF(2, 8), GF(ZZ(2)^255 - 19))
        R, (x, y) = polynomial_ring(F, ["x", "y"])
        @test_throws Zeebra.ZeebraUnsupported Zeebra.groebner_basis(ideal(R, [x, y]))
    end
    R, (x, y) = polynomial_ring(GF(7), ["x", "y"])
    @test_throws Zeebra.ZeebraUnsupported Zeebra.solutions(ideal(R, [x * y]))
    S, _ = polynomial_ring(GF(M31), 10)
    I = [change_base_ring(GF(M31), f; parent = S) for f in gens(katsura(9))]
    @test_throws Zeebra.ZeebraBudgetExceeded Zeebra.groebner_basis(I; time_limit = 0.001)
end
