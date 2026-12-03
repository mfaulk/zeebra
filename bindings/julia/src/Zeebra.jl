"""
Gröbner bases and point solving over prime fields for AbstractAlgebra, Nemo and Oscar ideals, by
the `zeebra` binary (docs/guide/julia.md). Nothing is exported, because Oscar exports a
`groebner_basis` too.
"""
module Zeebra

using AbstractAlgebra

include("cli.jl")

"The representative of a prime-field element in `[0, p)`."
residue(c::AbstractAlgebra.FinFieldElem) = BigInt(AbstractAlgebra.lift(c))

function checked_ring(R)
    R isa MPolyRing || throw(ZeebraUnsupported("$R is not a multivariate polynomial ring"))
    F = base_ring(R)
    if !(F isa AbstractAlgebra.Field) || iszero(characteristic(F)) || !is_finite(F)
        throw(ZeebraUnsupported("$F is not a finite field"))
    end
    if order(F) != characteristic(F)
        throw(ZeebraUnsupported("$F is an extension field, which zeebra does not serve"))
    end
    nvars(R) > 0 || throw(ZeebraUnsupported("the ring has no variables"))
    return R
end

"The ring and the nonzero generators, of which the zero ideal has none."
generators(I::AbstractAlgebra.Ideal) = checked_ring(base_ring(I)), filter(!iszero, gens(I))

function generators(F::AbstractVector{<:MPolyRingElem})
    isempty(F) && throw(ArgumentError("an empty vector does not name its ring"))
    R = checked_ring(parent(first(F)))
    all(f -> parent(f) == R, F) || throw(ArgumentError("the polynomials are in different rings"))
    return R, filter(!iszero, F)
end

function run_task(task, R, system; options...)
    terms = [[(residue(c), e) for (c, e) in zip(coefficients(f), exponent_vectors(f))] for f in system]
    return run_binary(task, nvars(R), characteristic(base_ring(R)), terms; options...)
end

function polynomials(output, R)
    F = base_ring(R)
    return map(parse_polynomials(output, nvars(R))) do terms
        context = MPolyBuildCtx(R)
        for (c, e) in terms
            push_term!(context, F(c), e)
        end
        finish(context)
    end
end

"""
    groebner_basis(I; ordering = :degrevlex, time_limit, threads, binary)

The reduced Gröbner basis of `I`, an ideal or a vector of polynomials, by increasing leading
monomial. `ordering` is `:degrevlex` or `:lex`, whatever the ring's internal ordering is. `:lex`
converts by FGLM, so it needs a zero-dimensional ideal.
"""
function groebner_basis(I; ordering::Symbol = :degrevlex, options...)
    tasks = (degrevlex = "gb", lex = "lex")
    haskey(tasks, ordering) ||
        throw(ZeebraUnsupported("the ordering $ordering is not :degrevlex or :lex"))
    R, system = generators(I)
    isempty(system) && return [zero(R)]
    return polynomials(run_task(tasks[ordering], R, system; options...), R)
end

"""
    solutions(I; time_limit, threads, binary)

Every point of `I` over the base field, each a vector of coordinates in the order of `gens(R)`.
"""
function solutions(I; options...)
    R, system = generators(I)
    isempty(system) && throw(ZeebraUnsupported("the zero ideal is positive-dimensional"))
    points = parse_points(run_task("solutions", R, system; options...), nvars(R))
    F = base_ring(R)
    return Vector{elem_type(F)}[[F(c) for c in point] for point in points]
end

"""
    eliminant(I; time_limit, threads, binary)

The monic generator of the elimination ideal in the last variable, as an element of `I`'s ring.
"""
function eliminant(I; options...)
    R, system = generators(I)
    isempty(system) && throw(ZeebraUnsupported("the zero ideal is positive-dimensional"))
    return only(polynomials(run_task("eliminant", R, system; options...), R))
end

end
