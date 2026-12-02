"""The `zeebra` binary as a subprocess: its input, its output and its exit statuses.

Nothing here imports Sage. A polynomial is a list of ``(coefficient, exponents)`` pairs.
"""

import os
import re
import shutil
import subprocess


class ZeebraError(RuntimeError):
    """A run of the `zeebra` binary that gave no answer."""


class ZeebraNotFound(ZeebraError):
    """No `zeebra` binary was found."""


class ZeebraBadInput(ZeebraError):
    """Exit status 1: the binary rejected the input or the command line."""


class ZeebraUnsupported(ZeebraError):
    """Exit status 2: the field or variable count is not served, or the ideal is
    positive-dimensional for a task that needs a finite quotient."""


class ZeebraBudgetExceeded(ZeebraError):
    """Exit status 3: a time limit or computation budget stopped the run. Says nothing about
    the ideal."""


class ZeebraInternalError(ZeebraError):
    """Exit status 4, a signal, or output that does not parse: a defect."""


STATUSES = {1: ZeebraBadInput, 2: ZeebraUnsupported, 3: ZeebraBudgetExceeded}


def find_binary(binary=None):
    """`binary`, else ``$ZEEBRA``, else `zeebra` on ``PATH``."""
    wanted = binary or os.environ.get("ZEEBRA") or "zeebra"
    found = shutil.which(os.fspath(wanted))
    if found is None:
        raise ZeebraNotFound(
            f"no executable {wanted!r}; run `cargo install zeebra`, or set $ZEEBRA"
        )
    return found


def format_input(width, characteristic, system):
    """msolve's input format, with the variables named ``x1, ..., x<width>``."""

    def term(coefficient, exponents):
        factors = [str(coefficient)]
        factors += [f"x{i}^{e}" for i, e in enumerate(exponents, 1) if e]
        return "*".join(factors)

    polynomials = ["+".join(term(*t) for t in p) or "0" for p in system]
    names = ",".join(f"x{i}" for i in range(1, width + 1))
    return f"{names}\n{characteristic}\n" + ",\n".join(polynomials) + "\n"


def _body(output):
    match = re.search(r"^#---\n\[(.*)\]:\s*\Z", output, re.DOTALL | re.MULTILINE)
    if match is None:
        raise ZeebraInternalError(f"unrecognized output: {output[:200]!r}")
    return match.group(1)


def parse_polynomials(output, width):
    """The bracketed list of polynomials in an answer."""
    body = _body(output).strip()
    polynomials = []
    for text in filter(None, (part.strip() for part in body.split(","))):
        terms = []
        for term in text.split("+"):
            coefficient, *factors = term.split("*")
            exponents = [0] * width
            for factor in factors:
                match = re.fullmatch(r"x(\d+)\^(\d+)", factor)
                if match is None or not 1 <= int(match[1]) <= width:
                    raise ZeebraInternalError(f"unrecognized term {term!r}")
                exponents[int(match[1]) - 1] = int(match[2])
            if not coefficient.isdigit():
                raise ZeebraInternalError(f"unrecognized term {term!r}")
            terms.append((int(coefficient), tuple(exponents)))
        polynomials.append(terms)
    return polynomials


def parse_points(output, width):
    """The points of a ``solutions`` answer."""
    points = [
        tuple(int(value) for value in point.split(","))
        for point in re.findall(r"\[([\d,\s]+)\]", _body(output))
    ]
    if any(len(point) != width for point in points):
        raise ZeebraInternalError("a point has the wrong number of coordinates")
    return points


def run(task, width, characteristic, system, *, time_limit=None, threads=None, binary=None):
    """Run one task and return the text the binary wrote."""
    command = [find_binary(binary), "-f", "-", "--task", task]
    if time_limit is not None:
        command += ["--time-limit", format(float(time_limit), "f")]
    if threads is not None:
        command += ["--threads", str(int(threads))]
    # `subprocess.run` kills the child on any exception, so an interrupt stops the computation.
    finished = subprocess.run(
        command,
        input=format_input(width, characteristic, system),
        capture_output=True,
        text=True,
    )
    if finished.returncode != 0:
        message = finished.stderr.strip() or f"exit status {finished.returncode}"
        raise STATUSES.get(finished.returncode, ZeebraInternalError)(message)
    return finished.stdout
