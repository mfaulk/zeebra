# Formats, parsing, exit statuses and refusals. Needs neither Oscar nor a `zeebra` binary:
#
#     julia --project=bindings/julia -e 'using Pkg; Pkg.test()'

using AbstractAlgebra
using Test
using Zeebra

const HEADER = "#Reduced Groebner basis data\n#---\n#field characteristic: 7\n#---\n"

"Call `f` with the path of a script that stands in for `zeebra`."
function with_script(f, body)
    mktempdir() do directory
        script = joinpath(directory, "zeebra")
        write(script, "#!/bin/sh\n$body\n")
        chmod(script, 0o755)
        f(script)
    end
end

@testset "formats" begin
    system = [[(3, [1, 2]), (1, [0, 0])], [(6, [0, 1])]]
    @test Zeebra.format_input(2, 7, system) == "x1,x2\n7\n3*x1^1*x2^2+1,\n6*x2^1\n"
    @test Zeebra.parse_polynomials(HEADER * "[1*x1^1*x2^1+2*x2^1,\n1*x2^3+6]:\n", 2) ==
          [[(1, [1, 1]), (2, [0, 1])], [(1, [0, 3]), (6, [0, 0])]]
    @test Zeebra.parse_polynomials(HEADER * "[1]:\n", 2) == [[(1, [0, 0])]]
    @test Zeebra.parse_points(HEADER * "[[1, 2],\n[3, 4]]:\n", 2) == [[1, 2], [3, 4]]
    @test Zeebra.parse_points(HEADER * "[[5]]:\n", 1) == [[5]]
    @test isempty(Zeebra.parse_points(HEADER * "[]:\n", 2))
    @test_throws Zeebra.ZeebraInternalError Zeebra.parse_points(HEADER * "[[5]]:\n", 2)
    for text in ("", "[1]:\n", HEADER * "[1*x1^1", HEADER * "[1*x3^1]:\n", HEADER * "[y]:\n")
        @test_throws Zeebra.ZeebraInternalError Zeebra.parse_polynomials(text, 2)
    end
end

@testset "statuses" begin
    for (status, expected) in (
        1 => Zeebra.ZeebraBadInput,
        2 => Zeebra.ZeebraUnsupported,
        3 => Zeebra.ZeebraBudgetExceeded,
        4 => Zeebra.ZeebraInternalError,
    )
        with_script("cat > /dev/null; echo why >&2; exit $status") do binary
            @test_throws expected("why") Zeebra.run_binary("gb", 1, 7, [[(1, [1])]]; binary)
        end
    end
    with_script("kill -9 \$\$") do binary
        @test_throws Zeebra.ZeebraInternalError Zeebra.run_binary("gb", 1, 7, [[(1, [1])]]; binary)
    end
    @test_throws Zeebra.ZeebraNotFound Zeebra.find_binary("/no/such/zeebra")
end

@testset "command and streams" begin
    # The arguments, then the input: more than a pipe buffer in each direction.
    with_script("echo \"\$@\"; cat") do binary
        system = [[(i, [i]) for i in 1:20_000]]
        output = Zeebra.run_binary("lex", 1, 32003, system; binary, time_limit = 1e-3, threads = 2)
        arguments, input = split(output, "\n"; limit = 2)
        @test arguments == "-f - --task lex --time-limit 0.001000 --threads 2"
        @test input == Zeebra.format_input(1, 32003, system)
    end
end

@testset "an interrupt kills the process" begin
    with_script("echo \$\$ > \"\$0.pid\"; exec sleep 60") do binary
        task = @async Zeebra.run_binary("gb", 1, 7, [[(1, [1])]]; binary)
        pid_file = binary * ".pid"
        @test timedwait(() -> isfile(pid_file) && filesize(pid_file) > 0, 10) === :ok
        pid = strip(read(pid_file, String))
        schedule(task, InterruptException(); error = true)
        @test_throws TaskFailedException wait(task)
        @test timedwait(() -> !success(pipeline(`kill -0 $pid`; stderr = devnull)), 10) === :ok
    end
end

@testset "AbstractAlgebra rings" begin
    R, (x, y) = polynomial_ring(GF(7), ["a", "b_1"])
    with_script("cat > /dev/null; printf '#---\\n[1*x2^1+3,\\n1*x1^2+6*x2^1]:\\n'") do binary
        @test Zeebra.groebner_basis([x^2 - y, y + 3]; binary) == [y + 3, x^2 - y]
    end
    with_script("cat > /dev/null; printf '#---\\n[[1, 2]]:\\n'") do binary
        @test Zeebra.solutions([x - 1, y - 2]; binary) == [[GF(7)(1), GF(7)(2)]]
    end
    @test Zeebra.groebner_basis([zero(R)]) == [zero(R)]
    @test_throws Zeebra.ZeebraUnsupported Zeebra.solutions([zero(R)])
    @test_throws Zeebra.ZeebraUnsupported Zeebra.groebner_basis([x]; ordering = :deglex)
    @test_throws ArgumentError Zeebra.groebner_basis(typeof(x)[])
    S, (z,) = polynomial_ring(GF(5), ["z"])
    @test_throws ArgumentError Zeebra.groebner_basis([x, z])
    for base in (QQ, ZZ)
        _, (u, v) = polynomial_ring(base, ["u", "v"])
        @test_throws Zeebra.ZeebraUnsupported Zeebra.groebner_basis([u, v])
    end
end
