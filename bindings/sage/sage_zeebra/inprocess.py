"""The `zeebra` Python package in this process: the same tasks and exceptions as `cli`.

Nothing here imports Sage. A polynomial is a list of ``(coefficient, exponents)`` pairs.
"""

from . import cli

TASKS = {
    "gb": "groebner_basis",
    "lex": "lex_basis",
    "eliminant": "eliminant",
    "solutions": "solutions",
}


def _package():
    try:
        import zeebra
    except ImportError as error:
        raise cli.ZeebraNotFound(
            f"the `zeebra` Python package does not import ({error}); build it from bindings/python"
        ) from error
    if not hasattr(zeebra, "groebner_basis"):
        raise cli.ZeebraNotFound(f"{zeebra} is not the `zeebra` Python package")
    return zeebra


def run(task, width, characteristic, system, *, time_limit=None, threads=None, binary=None):
    """Run one task: the points of ``solutions``, else a list of polynomials."""
    if binary is not None:
        raise TypeError("`binary` names a subprocess; the in-process transport runs none")
    zeebra = _package()
    # One declaration and one term grammar for both transports.
    names, _, polynomials = cli.format_input(width, characteristic, system).split("\n", 2)
    try:
        answer = getattr(zeebra, TASKS[task])(
            names.split(","),
            characteristic,
            polynomials.strip().split(",\n"),
            time_limit=time_limit,
            threads=threads,
        )
    except zeebra.InputError as error:
        raise cli.ZeebraBadInput(str(error)) from error
    except zeebra.UnsupportedError as error:
        raise cli.ZeebraUnsupported(str(error)) from error
    except zeebra.BudgetExceeded as error:
        raise cli.ZeebraBudgetExceeded(str(error)) from error
    except zeebra.ZeebraError as error:
        raise cli.ZeebraInternalError(str(error)) from error
    return [answer] if task == "eliminant" else answer
