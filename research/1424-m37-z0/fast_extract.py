"""M37 `extract` with grobx's full-text bases digested by the driver's Rust `basis_digests` (#1476)
instead of the Python parser, which needs hours on a journal of full replies.
Usage: fast_extract.py <repo> <digest-tool> --job-dir DIR --inputs DIR --out FILE"""
import argparse
import subprocess
import sys

repo, tool = sys.argv[1:3]
sys.path.insert(0, repo + '/tools')
sys.path.insert(0, repo + '/research/m36-scoreboard')
import m34_public_corpus as public  # noqa: E402
import scoreboard as sb  # noqa: E402

python_digest, python_parse = public.basis_digest, public.parse_grobx_basis


def digest(record, text):
    out = subprocess.run([tool, record['field']['characteristic'], record['order'], *record['variables']],
                         input=text.encode(), capture_output=True, check=True)
    return out.stdout.decode().strip()


# Self-check against the Python digest before trusting the tool.
check = {'field': {'characteristic': '32003', 'defining_polynomial': [], 'extension_degree': 1},
         'variables': ['x1', 'x2'], 'order': 'grevlex'}
text = '[2*x1*x2+4,\nx2^2+32002,\nx1^2+3*x2]:\n'
assert digest(check, text) == python_digest(check, python_parse(text, check['variables']))

public.parse_grobx_basis = lambda text, variables: text
public.basis_digest = digest

p = argparse.ArgumentParser()
p.add_argument('--job-dir')
p.add_argument('--inputs')
p.add_argument('--out')
sb.extract(p.parse_args(sys.argv[3:]))
