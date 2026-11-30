# M36 scoreboard arm for Groebner.jl (#1335): one grevlex basis, timed inside the process.
#
#   julia --startup-file=no -t N groebner-jl-m36.jl IN.ms default|certified
#
# IN.ms is msolve's input format: variables, characteristic, generators. `default` is
# Groebner.jl's randomized reducer, which states no failure bound; `certified` passes
# `certify=true`, its exact route. A two-generator warm-up in the same ring pays the first call's
# compilation before the clock starts. Prints one JSON line.
import Groebner
using AbstractAlgebra

function main(path, mode)
    lines = readlines(path)
    names = String.(split(strip(lines[1]), ','))
    p = parse(BigInt, strip(lines[2]))
    texts = [strip(t) for t in split(join(lines[3:end]), ',') if !isempty(strip(t))]
    F = AbstractAlgebra.GF(p <= typemax(Int) ? Int(p) : p)
    R, vars = AbstractAlgebra.polynomial_ring(F, names, internal_ordering=:degrevlex)
    scope = Module()
    for (name, v) in zip(names, vars)
        Core.eval(scope, :($(Symbol(name)) = $v))
    end
    system = [R(Core.eval(scope, Meta.parse(t))) for t in texts]
    certify = mode == "certified"
    order = Groebner.DegRevLex()
    warm = [vars[1]^2 + vars[end] - 1, vars[end]^2 - vars[1]]
    Groebner.groebner(warm; ordering=order, certify=certify)
    GC.gc()
    t0 = time_ns()
    basis = Groebner.groebner(system; ordering=order, certify=certify)
    solve_ns = time_ns() - t0
    text = "[" * join((replace(string(g), " " => "") for g in basis), ",") * "]"
    println("{\"status\":\"complete\",\"solve_ns\":", solve_ns, ",\"threads\":", Threads.nthreads(),
            ",\"certify\":", certify, ",\"elements\":", length(basis), ",\"basis\":\"", text, "\"}")
end

main(ARGS[1], ARGS[2])
