# Groebner.jl learn/apply in one persistent process (#2002).
#
#   julia --startup-file=no -t1 driver.jl STREAM [--batches=8,32] [--repeats=3] [--certificates=10]
#         [--spawn-ns=NS]
#
# Extends tools/external/groebner-jl-m36.jl, which times one cold grevlex basis per process, to a
# process that serves a whole stream of same-support systems. STREAM is
#
#   p nvars
#   <label> <system>        the first system is the learning source; the rest are destinations
#
# where <system> is #1990's integer layout (research/1990-round-replay/README.md, "Protocol and
# units"): equation count, then per equation its term count and, per term, a coefficient and an
# exponent vector. Systems go through Groebner.jl's low-level interface (`PolyRing`, exponent
# vectors, coefficients), so no AbstractAlgebra conversion is timed. Every figure is taken inside
# this process with time_ns(); the harness times the process from outside. Prints JSON lines.
#
# Routes over GF(p) in 0.10.11 (src/groebner/parameters.jl, src/groebner/groebner.jl):
#   randomized     default `linalg=:randomized`, no stated failure bound          probabilistic
#   certify        randomized F4, then a deterministic isgroebner check, retried   guaranteed
#   deterministic  `linalg=:deterministic`                                         guaranteed
#   learn          `groebner_learn`, deterministic linear algebra                  guaranteed
#   apply          `groebner_apply!`; `true` may be a false positive (interface.jl) probabilistic
# Every apply and batch-apply basis is compared with this process's own cold deterministic basis
# of the same destination, which shares no trace with the apply. The harness adds msolve.
#
# Groebner.jl is GPL-2.0 and an algorithmic reference only (external-provenance-policy.md §3.3):
# this script calls its public API from a separate process and copies nothing.

const T_ENTRY = time_ns()
const EPOCH_ENTRY = time()

import Groebner
import SHA
using LinearAlgebra

const T_LOADED = time_ns()

function option(name, default)
    for a in ARGS
        startswith(a, "--$name=") && return a[length(name)+4:end]
    end
    default
end

function json(x::AbstractString)
    io = IOBuffer()
    print(io, '"')
    for ch in x
        if ch == '"' || ch == '\\'
            print(io, '\\', ch)
        elseif ch < ' '
            print(io, "\\u", string(UInt16(ch), base=16, pad=4))
        else
            print(io, ch)
        end
    end
    print(io, '"')
    String(take!(io))
end
json(x::Bool) = x ? "true" : "false"
json(x::Nothing) = "null"
json(x::Real) = string(x)
json(x::Symbol) = json(string(x))
json(x::AbstractVector) = "[" * join(map(json, x), ",") * "]"
emit(pairs...) = (println("{" * join(("\"$k\":" * json(v) for (k, v) in pairs), ",") * "}"); flush(stdout))

function parse_system(ints::Vector{Int128}, nvars::Int)
    k = 1
    neq = Int(ints[k]); k += 1
    monoms = Vector{Vector{Vector{Int}}}(undef, neq)
    coeffs = Vector{Vector{UInt64}}(undef, neq)
    for e in 1:neq
        nt = Int(ints[k]); k += 1
        ms = Vector{Vector{Int}}(undef, nt)
        cs = Vector{UInt64}(undef, nt)
        for t in 1:nt
            cs[t] = UInt64(ints[k]); k += 1
            ms[t] = Int.(ints[k:k+nvars-1]); k += nvars
        end
        monoms[e] = ms
        coeffs[e] = cs
    end
    k == length(ints) + 1 || error("trailing integers in a system")
    (monoms, coeffs)
end

function read_stream(path)
    lines = filter(!isempty, strip.(readlines(path)))
    head = split(lines[1])
    p, nvars = parse(UInt64, head[1]), parse(Int, head[2])
    systems = Tuple{String, Vector{Vector{Vector{Int}}}, Vector{Vector{UInt64}}}[]
    for line in lines[2:end]
        fields = split(line)
        m, c = parse_system(parse.(Int128, fields[2:end]), nvars)
        push!(systems, (String(fields[1]), m, c))
    end
    (p, nvars, systems)
end

# `m33-basis-v1` (tools/external/basis_digest.py), the digest every M33 solver is compared by: each
# element monic, its terms ascending by exponent vector as LEB128 exponents then `coefficient;`, the
# encoded elements sorted as bytes and hashed with a u32 little-endian length prefix after a header.
function leb128!(io, e::Integer)
    while e >= 0x80
        write(io, UInt8(e & 0x7f | 0x80))
        e >>= 7
    end
    write(io, UInt8(e))
end

function digest(gb, p, nvars)
    monoms, coeffs = gb
    elements = Vector{UInt8}[]
    for (ms, cs) in zip(monoms, coeffs)
        isempty(ms) && continue
        lead = argmax(i -> (sum(Int, ms[i]), map(x -> -Int(x), reverse(ms[i]))), eachindex(ms))
        scale = invmod(BigInt(cs[lead]), BigInt(p))
        io = IOBuffer()
        for i in sortperm(ms)
            foreach(e -> leb128!(io, e), ms[i])
            print(io, mod(BigInt(cs[i]) * scale, p), ";")
        end
        push!(elements, take!(io))
    end
    sort!(elements)
    ctx = SHA.SHA256_CTX()
    SHA.update!(ctx, Vector{UInt8}("m33-basis-v1 $p $nvars\n"))
    for el in elements
        SHA.update!(ctx, collect(reinterpret(UInt8, [htol(UInt32(length(el)))])))
        SHA.update!(ctx, el)
    end
    bytes2hex(SHA.digest!(ctx))
end

same(a, b) = a[1] == b[1] && map(v -> UInt64.(v), a[2]) == map(v -> UInt64.(v), b[2])

timed(f) = (GC.gc(false); t = time_ns(); r = f(); (r, time_ns() - t))

const ORD = Groebner.DegRevLex()
cold(ring, m, c, route) = route === :certify ?
    Groebner.groebner(ring, m, c; ordering=ORD, certify=true) :
    Groebner.groebner(ring, m, c; ordering=ORD, linalg=route)

# A four-variable proxy in the fixture's ring: x1^2 + a x1 x2 + x2 + 1, x1^2 + b x1 x2 + x3 + c,
# x2^2 + x1 x3 + d x4, x3^2 + x4^2 + e x1. With `cancel` b = a, the x1 x2 pivot of the first matrix
# vanishes and an apply fails, so the recovery path is compiled before anything is timed.
# A guaranteed check of an apply's output that needs no second solve: the output is a Groebner basis
# (deterministic `isgroebner`) and every input reduces to zero modulo it. The output is built from
# the inputs, so it lies in their ideal; with both checks the two ideals are equal, and a reduced
# basis is unique.
function certificate(ring, gb, m, c)
    Groebner.isgroebner(ring, gb[1], gb[2]; ordering=ORD, certify=true) || return false
    _, nf = Groebner.normalform(ring, gb[1], gb[2], ring, m, c; ordering=ORD, check=false)
    all(isempty, nf) || all(v -> all(iszero, v), nf)
end

function proxy(nvars, p, shift; cancel=false)
    m(pairs...) = (v = zeros(Int, nvars); for (i, k) in pairs; v[i] += k; end; v)
    a, b, c, d, e = (UInt64(2 + shift + k) for k in 0:4)
    cancel && (b = a)
    monoms = [[m(1 => 2), m(1 => 1, 2 => 1), m(2 => 1), m()],
              [m(1 => 2), m(1 => 1, 2 => 1), m(3 => 1), m()],
              [m(2 => 2), m(1 => 1, 3 => 1), m(4 => 1)],
              [m(3 => 2), m(4 => 2), m(1 => 1)]]
    coeffs = [UInt64[1, a, 1, 1], UInt64[1, b, 1, c], UInt64[1, 1, d], UInt64[1, 1, e]]
    (monoms, coeffs)
end

attempt(f) = try
    f()
catch err
    err
end
error_text(r) = r isa Exception ? first(sprint(showerror, r), 200) : nothing

function main()
    path = ARGS[1]
    batches = [parse(Int, b) for b in split(option("batches", "8"), ",") if !isempty(b)]
    repeats = parse(Int, option("repeats", "3"))
    certificates = parse(Int, option("certificates", "10"))
    spawn_ns = parse(Int, option("spawn-ns", "0"))
    BLAS.set_num_threads(1)
    blas = BLAS.get_num_threads()
    emit("event" => "process", "julia" => string(VERSION), "groebner" => string(pkgversion(Groebner)),
         "threads" => Threads.nthreads(), "blas_threads" => blas,
         "workers_total" => Threads.nthreads() + blas, "entry_epoch" => EPOCH_ENTRY,
         "spawn_ns" => spawn_ns, "load_ns" => T_LOADED - T_ENTRY, "maxrss" => Sys.maxrss())

    (p, nvars, systems), parse_ns = timed(() -> read_stream(path))
    ring = Groebner.PolyRing(nvars, ORD, p)
    emit("event" => "input", "p" => p, "nvars" => nvars, "systems" => length(systems),
         "parse_ns" => parse_ns)

    # JIT, untimed for the comparison: every entry point once on the proxy, the failing apply and a
    # batch with a failing lane included, then once on the source itself so that the monomial and
    # coefficient types of the fixture are compiled. Results are discarded.
    nvars >= 4 || error("the proxy needs four variables")
    pm, pc = proxy(nvars, p, 0)
    for route in (:randomized, :deterministic, :certify)
        _, ns = timed(() -> cold(ring, pm, pc, route))
        emit("event" => "jit", "phase" => "proxy_groebner_$route", "ns" => ns)
    end
    (ptrace, _, _), ns = timed(() -> Groebner.groebner_learn(ring, pm, pc; ordering=ORD))
    emit("event" => "jit", "phase" => "proxy_learn", "ns" => ns)
    for cancel in (false, true)
        (ok, _), ns = timed(() -> Groebner.groebner_apply!(ptrace, ring, proxy(nvars, p, 1; cancel)...))
        emit("event" => "jit", "phase" => cancel ? "proxy_apply_failing" : "proxy_apply", "ns" => ns,
             "success" => ok)
    end
    for b in batches, cancel in (false, true)
        lanes = ntuple(i -> (ring, proxy(nvars, p, i; cancel=cancel && i == b)...), b)
        r, ns = timed(() -> attempt(() -> Groebner.groebner_apply!(ptrace, lanes)))
        emit("event" => "jit", "phase" => "proxy_batch_$(b)" * (cancel ? "_failing" : ""), "ns" => ns,
             "error" => error_text(r))
    end
    _, sm, sc = systems[1]
    for route in (:randomized, :deterministic, :certify)
        _, ns = timed(() -> cold(ring, sm, sc, route))
        emit("event" => "jit", "phase" => "source_groebner_$route", "ns" => ns)
    end
    (strace, _, _), ns = timed(() -> Groebner.groebner_learn(ring, sm, sc; ordering=ORD))
    emit("event" => "jit", "phase" => "source_learn", "ns" => ns)
    (_, ac), ns = timed(() -> Groebner.groebner_apply!(strace, ring, sm, sc))
    emit("event" => "jit", "phase" => "source_apply", "ns" => ns)
    ok, ns = timed(() -> certificate(ring, (strace.gb_support, ac), sm, sc))
    emit("event" => "jit", "phase" => "source_certificate", "ns" => ns, "success" => ok)
    for b in batches
        r, ns = timed(() -> attempt(() -> Groebner.groebner_apply!(strace, ntuple(_ -> (ring, sm, sc), b))))
        emit("event" => "jit", "phase" => "source_batch_$b", "ns" => ns, "error" => error_text(r))
    end
    strace = ptrace = nothing
    emit("event" => "rss", "phase" => "jit", "maxrss" => Sys.maxrss())

    # Warm full recomputation on the source, each route `repeats` times.
    label, sm, sc = systems[1]
    reference = nothing
    for route in (:deterministic, :randomized, :certify), rep in 1:repeats
        gb, ns = timed(() -> cold(ring, sm, sc, route))
        route === :deterministic && rep == 1 && (reference = gb)
        emit("event" => "cold", "label" => label, "route" => route, "rep" => rep, "ns" => ns,
             "elements" => length(gb[1]), "m33" => digest(gb, p, nvars), "match" => same(gb, reference))
    end
    emit("event" => "rss", "phase" => "source", "maxrss" => Sys.maxrss())

    (trace, lm, lc), learn_ns = timed(() -> Groebner.groebner_learn(ring, sm, sc; ordering=ORD))
    lgb = (lm, lc)
    trace_bytes = Base.summarysize(trace)
    emit("event" => "learn", "label" => label, "ns" => learn_ns, "elements" => length(lgb[1]),
         "m33" => digest(lgb, p, nvars), "match" => same(lgb, reference), "trace_bytes" => trace_bytes,
         "maxrss" => Sys.maxrss())

    # Single apply, one destination at a time, each checked against its own cold bases.
    # Keep each reference as its digest: a basis held as exponent vectors is ~17 MB on KoalaBear RP2,
    # and keeping 999 of them made the process's peak RSS the harness's, not Groebner.jl's.
    refs = Dict{String, String}()
    failures = 0
    certified = 0
    for (label, m, c) in systems[2:end]
        (ok, ac), apply_ns = timed(() -> Groebner.groebner_apply!(trace, ring, m, c))
        agb = (trace.gb_support, ac)
        dgb, det_ns = timed(() -> cold(ring, m, c, :deterministic))
        rgb, rand_ns = timed(() -> cold(ring, m, c, :randomized))
        match, cmp_ns = timed(() -> ok && same(agb, dgb))
        want = ok && certified < certificates
        cert, cert_ns = want ? timed(() -> certificate(ring, agb, m, c)) : (nothing, nothing)
        certified += want
        refs[label] = digest(dgb, p, nvars)
        failures += !ok
        emit("event" => "apply", "label" => label, "ns" => apply_ns, "success" => ok,
             "match" => match, "wrong" => ok && !match, "cold_deterministic_ns" => det_ns,
             "cold_randomized_ns" => rand_ns, "randomized_match" => same(rgb, dgb),
             "validation_ns" => det_ns + cmp_ns, "certificate" => cert, "certificate_ns" => cert_ns,
             "elements" => length(dgb[1]),
             "m33" => refs[label], "apply_m33" => ok ? digest(agb, p, nvars) : nothing)
    end
    emit("event" => "rss", "phase" => "apply", "maxrss" => Sys.maxrss(),
         "trace_bytes" => Base.summarysize(trace))

    # Batched apply over the same destinations, in consecutive groups of each supported size.
    dests = systems[2:end]
    for b in batches
        for start in 1:b:length(dests)-b+1
            group = dests[start:start+b-1]
            lanes = ntuple(i -> (ring, group[i][2], group[i][3]), b)
            r, ns = timed(() -> attempt(() -> Groebner.groebner_apply!(trace, lanes)))
            if r isa Exception
                emit("event" => "batch", "size" => b, "first" => group[1][1], "ns" => ns,
                     "success" => false, "error" => error_text(r))
                break
            end
            ok, cs = r
            gbs = [(trace.gb_support, cs[i]) for i in 1:b]
            matches = [ok && digest(gbs[i], p, nvars) == refs[group[i][1]] for i in 1:b]
            emit("event" => "batch", "size" => b, "first" => group[1][1], "ns" => ns,
                 "success" => ok, "matched" => count(matches), "wrong" => ok ? b - count(matches) : 0)
        end
    end
    emit("event" => "done", "applies" => length(dests), "failures" => failures,
         "trace_bytes" => Base.summarysize(trace), "maxrss" => Sys.maxrss(),
         "elapsed_ns" => time_ns() - T_ENTRY)
end

main()
