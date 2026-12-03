# The `zeebra` binary as a subprocess: its input, its output and its exit statuses. A polynomial
# here is a vector of `(coefficient, exponents)` pairs.

using Printf: @sprintf

"A run of the `zeebra` binary that gave no answer."
abstract type ZeebraError <: Exception end

"No `zeebra` binary was found."
struct ZeebraNotFound <: ZeebraError
    message::String
end

"Exit status 1: the binary rejected the input or the command line."
struct ZeebraBadInput <: ZeebraError
    message::String
end

"""
Exit status 2: the field or variable count is not served, or the ideal is positive-dimensional for
a task that needs a finite quotient.
"""
struct ZeebraUnsupported <: ZeebraError
    message::String
end

"Exit status 3: a time limit or computation budget stopped the run. Says nothing about the ideal."
struct ZeebraBudgetExceeded <: ZeebraError
    message::String
end

"Exit status 4, a signal, or output that does not parse: a defect."
struct ZeebraInternalError <: ZeebraError
    message::String
end

Base.showerror(io::IO, e::ZeebraError) = print(io, nameof(typeof(e)), ": ", e.message)

const STATUSES = Dict(1 => ZeebraBadInput, 2 => ZeebraUnsupported, 3 => ZeebraBudgetExceeded)

"`binary`, else `ENV[\"ZEEBRA\"]`, else `zeebra` on `PATH`."
function find_binary(binary = nothing)
    wanted = something(binary, get(ENV, "ZEEBRA", "zeebra"))
    found = Sys.which(wanted)
    found === nothing && throw(
        ZeebraNotFound("no executable $(repr(wanted)); run `cargo install zeebra`, or set ENV[\"ZEEBRA\"]"),
    )
    return found
end

"msolve's input format, with the variables named `x1, ..., x<width>`."
function format_input(width, characteristic, system)
    term((c, e)) = join([string(c); ["x$i^$d" for (i, d) in enumerate(e) if d != 0]], "*")
    polynomials = [join(map(term, p), "+") for p in system]
    names = join(("x$i" for i in 1:width), ",")
    return "$names\n$characteristic\n$(join(polynomials, ",\n"))\n"
end

unrecognized(what, text) =
    throw(ZeebraInternalError("unrecognized $what $(repr(first(text, 200)))"))

function answer_body(output)
    m = match(r"^#---\n\[([^#]*)\]:\s*\z"m, output)
    m === nothing && unrecognized("output", output)
    return m[1]
end

function parse_term(text, width)
    coefficient, factors = Iterators.peel(eachsplit(text, "*"))
    occursin(r"^[0-9]+$", coefficient) || unrecognized("term", text)
    exponents = zeros(Int, width)
    for factor in factors
        m = match(r"^x([0-9]+)\^([0-9]+)$", factor)
        i = m === nothing ? 0 : parse(Int, m[1])
        1 <= i <= width || unrecognized("term", text)
        exponents[i] = parse(Int, m[2])
    end
    return parse(BigInt, coefficient), exponents
end

"The bracketed list of polynomials in an answer."
parse_polynomials(output, width) = [
    [parse_term(term, width) for term in eachsplit(strip(polynomial), "+")] for
    polynomial in eachsplit(answer_body(output), ","; keepempty = false)
]

"The points of a `solutions` answer."
function parse_points(output, width)
    points = [
        [parse(BigInt, strip(c)) for c in eachsplit(m[1], ",")] for
        m in eachmatch(r"\[([0-9,\s]+)\]", answer_body(output))
    ]
    all(p -> length(p) == width, points) ||
        throw(ZeebraInternalError("a point has the wrong number of coordinates"))
    return points
end

"Run one task and return the text the binary wrote."
function run_binary(
    task, width, characteristic, system; time_limit = nothing, threads = nothing, binary = nothing
)
    command = `$(find_binary(binary)) -f - --task $task`
    time_limit === nothing || (command = `$command --time-limit $(@sprintf("%.6f", time_limit))`)
    threads === nothing || (command = `$command --threads $(Int(threads))`)
    input = IOBuffer(format_input(width, characteristic, system))
    out, err = IOBuffer(), IOBuffer()
    process = run(pipeline(ignorestatus(command); stdin = input, stdout = out, stderr = err); wait = false)
    try
        wait(process)
    catch
        # An interrupt stops the computation.
        kill(process, Base.SIGKILL)
        rethrow()
    end
    process.exitcode == 0 && process.termsignal == 0 && return String(take!(out))
    message = strip(String(take!(err)))
    if isempty(message)
        message = "exit status $(process.exitcode), signal $(process.termsignal)"
    end
    # A signal leaves exit code 0, which is not a key of `STATUSES`.
    throw(get(STATUSES, process.exitcode, ZeebraInternalError)(message))
end
